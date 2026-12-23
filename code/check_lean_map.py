"""Static audit of the Lean development and of the paper's formalization table.

Usage: python check_lean_map.py REPOSITORY_ROOT PAPER_TEX
Lean itself is not run. The script reads the sources and the recorded axiom
report, so it confirms consistency of the files and not that they compile.
"""
import re
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern",
             "opaque", "partial", "ofReduceBool", "reduceBool", "trustCompiler", "sorryAx",
             "debug.skipKernelTC", "run_cmd", "elab", "macro", "macro_rules"]


def strip_comments(text):
    """Remove nested block comments, line comments and string literals."""
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-":
            depth += 1
            i += 2
        elif two == "-/" and depth:
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif two == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def forbidden(text):
    code = strip_comments(text)
    return [t for t in FORBIDDEN if re.search(r"(?<![\w.])" + re.escape(t) + r"(?![\w'])", code)]


def flat(text):
    return re.sub(r"\s+", " ", text).strip()


def axiom_table(text):
    table = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'Clipping\.([^']+(?:'*))' depends on axioms: \[([^\]]*)\]", line.strip())
        assert m, f"unreadable line in AXIOMS.txt: {line!r}"
        table[m.group(1)] = {a.strip() for a in m.group(2).split(",")}
    return table


def bad_axioms(table):
    return [n for n, a in table.items() if not a <= ALLOWED]


root, paper = Path(sys.argv[1]), Path(sys.argv[2])
lean = root / "lean"
files = sorted((lean / "Clipping").glob("**/*.lean")) + [lean / "Clipping.lean"]
sources = {f: f.read_text(encoding="utf-8") for f in files}
for f, text in sources.items():
    assert not forbidden(text), (f.name, forbidden(text))
print(f"{len(files)} Lean files: none of {len(FORBIDDEN)} forbidden tokens outside comments")

# Every module is reachable from Clipping.lean, so `lake build` would check all of it.
name_of = {f: "Clipping." + ".".join(f.relative_to(lean / "Clipping").with_suffix("").parts)
           for f in files[:-1]}
imports = {name_of.get(f, "Clipping"): re.findall(r"^\s*(?:public )?import (Clipping\.\S+)",
                                                  strip_comments(t), re.M)
           for f, t in sources.items()}
seen, stack = set(), ["Clipping"]
while stack:
    mod = stack.pop()
    if mod not in seen:
        seen.add(mod)
        stack += imports[mod]
assert seen == set(imports), set(imports) - seen
print("every module is imported, directly or not, by Clipping.lean")

declared = []
for t in sources.values():
    declared += re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public)\s+)*"
                           r"(?:theorem|lemma)\s+(\S+)", strip_comments(t), re.M)
assert len(declared) == len(set(declared)) == 653
axioms = axiom_table((lean / "AXIOMS.txt").read_text(encoding="utf-8"))
queried = re.findall(r"^#print axioms Clipping\.(\S+)",
                     (lean / "Axioms.lean").read_text(encoding="utf-8"), re.M)
assert set(declared) == set(axioms) == set(queried)
assert not bad_axioms(axioms)
print("653 declared theorems = 653 queried = 653 reported, all with standard axioms only")

# The index quotes the source headers verbatim.
index = (lean / "STATEMENTS.md").read_text(encoding="utf-8")
entries = dict(re.findall(r"^### `([^`]+)`\n(.*?)(?=^##|\Z)", index, re.M | re.S))
assert set(entries) == set(declared)
source_flat = flat("\n".join(strip_comments(t) for t in sources.values()))
stale = []
for name, body in entries.items():
    block = re.search(r"```lean\n(.*?)```", body, re.S)
    header = flat(strip_comments(block.group(1)))
    header = header[header.index("theorem " + name):]
    if header.removesuffix(":= by").removesuffix(":=").strip() not in source_flat:
        stale.append(name)
assert not stale, stale
print("STATEMENTS.md: all 653 headers agree with the sources")


def signature(name):
    start = source_flat.index(f"theorem {name} ")
    return source_flat[start:source_flat.index(":= by", start)].strip()


# Hypotheses of the front-door theorems, copied from the audited text.
GENERIC = ("{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] "
           "(hE : 3 ≤ Module.finrank ℝ E) {B c : ℝ} (hB : K < B) (hc : 0 < c) : ∃ ")
for name in ("sharpness_poincare", "mean_isotropy_poincare"):
    assert signature(name).startswith(f"theorem {name} {GENERIC}")
one = signature("periodic_clipped_const_eigenvalues")
binders = re.findall(r"\((h\w*) :", one)
assert binders == ["hc", "hp", "hp1", "hf", "ha", "hconv", "hK", "hP", "hγ", "hper"], binders
assert "finrank ℝ E ≤ 2)" in one and "μ ≤ K * ν" in one and one.endswith("(t : ℝ) : γ t = γ 0")
assert signature("paper_orbit_phase").endswith("(h : PaperOrbit F γ T) : OrbitalPhase F γ")
assert "(L : E ≃ₗᵢ[ℝ] WithLp 2 (V ℝ × Z)) {B c : ℝ} (hB : K < B) (hc : 0 < c)" in \
    signature("balanced_branch")
assert "def K : ℝ := 5 + 4 * Real.sqrt 2" in source_flat
print("five front-door signatures carry exactly the audited hypotheses")

# Names cited in the paper.
MAIN = {"periodic_clipped_const_eigenvalues", "sharpness_poincare", "mean_isotropy_poincare",
        "paper_orbit_phase", "balanced_branch"}
cited = set(re.findall(r"\\lean\{([\w.']+)\}", paper.read_text(encoding="utf-8"))) - ALLOWED


def missing(names):
    return sorted(n for n in names if n not in entries or n not in axioms)


assert MAIN <= cited and not missing(cited), missing(cited)
print(f"{len(cited)} theorem names cited in the paper exist in STATEMENTS.md and AXIOMS.txt")

print("negative controls:")
controls = {
    "clean scan of a proof that uses sorry": not forbidden("theorem x : 1 = 2 := by\n  sorry\n"),
    "clean scan of an axiom declaration": not forbidden("axiom choice2 : False\n"),
    "standard axioms for a report with ofReduceBool": not bad_axioms(
        axiom_table("'Clipping.x' depends on axioms: [propext, Lean.ofReduceBool]")),
    "existence of a misspelled theorem": not missing({"sharpness_poincarre"}),
}
for name, passed in controls.items():
    assert not passed, name
    print(f"  control fails as it must: {name}")
assert not forbidden("-- sorry\n/- axiom /- nested -/ admit -/\ntheorem ok : True := trivial\n")
print("PASS check_lean_map")
