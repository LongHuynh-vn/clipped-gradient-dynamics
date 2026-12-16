"""Exact algebraic checks for the sharp clipping threshold. Requires SymPy."""
import sympy as s
import json
from itertools import product

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

def zero(a):
    if isinstance(a,s.MatrixBase):
        for v in a:zero(v)
    else:
        z=s.simplify(s.expand(a))
        if z!=0: raise ArithmeticError(z)
I=s.eye(3)
k,w=s.symbols('k w',positive=True)
delta=1-(k-1)**2/(8*(k+1))
zero(1+(k+1)*w**2/2-(k-1)*w/2-delta-(k+1)*(w-(k-1)/(2*(k+1)))**2/2)
K=5+4*s.sqrt(2)
zero(delta.subs(k,K))
zero(((k-1)/(2*(k+1))).subs(k,K)-(s.sqrt(2)-1))
# Derivative of area of an orthonormal tangent frame, with velocity -J.
J=s.Matrix(3,3,s.symbols('j:9'));h=s.Symbol('h')
B=(I-h*J)[:,:2]
zero(s.diff((B.T*B).det(),h).subs(h,0)+2*(J[0,0]+J[1,1]))
# In the plane the curl and trace are invariant under a simultaneous rotation.
v=s.symbols('v',real=True)
P=s.Matrix([[1-v*v,-2*v],[2*v,1-v*v]])/(1+v*v)
C=P*J[:2,:2]*P.T
zero(C.trace()-J[0,0]-J[1,1]);zero(C[0,1]-C[1,0]-J[0,1]+J[1,0])

# Use a parametrized Hessian and unit arrow; specialization occurs only at the end.
a,t,x,y,r=s.symbols('a t x y r',real=True)
A=a**2-1;D=a**2+1
H=s.Matrix([[A,t,2*a],[t,1-t*t,0],[2*a,0,A+4]])
u=s.Matrix([a,0,1])/s.sqrt(D)
zero(u.dot(u)-1)
R=s.Matrix([[0,-1,0],[1,0,0],[0,0,1]])
S=s.diag(1,1,-1)
group=[R**i*S**j for i,j in product(range(4),range(2))]
zero(sum((Q*u for Q in group),s.zeros(3,1)))
J=(I-u*u.T)*H
zero(J[:2,:2]-s.Matrix([[-1,t/D],[t,1-t**2]]))
M=sum((Q*H*Q.T for Q in group),s.zeros(3))/8
zero(M-s.diag((A+1-t**2)/2,(A+1-t**2)/2,A+4))
L=-sum((Q*J*Q.T for Q in group),s.zeros(3))/8
zero(L[:2,:2]-t**2*s.eye(2)/2+(D-1)*t*R[:2,:2]/(2*D))
zero(L[2,2]+a**2)
# Direct differentiation of the unaveraged radial component.
p=s.Matrix([x,y,0])
g=u+r*H.subs(t,0)*p
rad=-p.dot(g)/s.sqrt(s.expand(g.dot(g)).simplify())
def moment(i):
    return s.factor(s.simplify(s.diff(rad,r,i).subs(r,0)/s.factorial(i)))
zero(moment(1)-(x*x-y*y))
order3=moment(3)
cubic=s.expand((order3+order3.subs({x:-y,y:x},simultaneous=True))/2)
zero(cubic+(A+1)*((x**2+y**2)**2+4*D*x*x*y*y)/4)
alpha=s.sqrt(2+2*s.sqrt(2))
G=H.subs({a:alpha,t:0})
z=s.symbols('z')
zero(G.charpoly(z).as_expr()-(z-1)**2*(z-K))
zero((1/s.sqrt(D)).subs(a,alpha)-(s.sqrt(2)-1))
lo=(A+1)/4
hi=lo*(1+D)
ci=s.simplify((s.Rational(1,2)-hi/25).subs(a,alpha))
co=s.simplify((lo-s.Rational(1,2)).subs(a,alpha))
assert ci>0 and co>0
zero(1-4*x*x*y*y-(x*x-y*y)**2-(1-(x*x+y*y)**2))
# Verify the balancing formula for the mean Hessian and test four non-axis directions.
b=s.symbols('b',positive=True)
zero((8*M+2*(5*b*I-4*M))/10-b*I)
for q in [s.Rational(1,3),s.Rational(2,7),s.Rational(3,5),s.Rational(4,9)]:
    X,Y=(1-q*q)/(1+q*q),2*q/(1+q*q)
    zero(X**2+Y**2-1)
    zero(cubic.subs({x:X,y:Y})+a*a*(1+4*D*X**2*Y**2)/4)
# Certify all uniform bounds in the analytic estimate. SymPy compares algebraic real numbers.
# Condition numbers after balancing. Here m0 and m1 are the endpoints of
# the mean spectrum and L0 is the target mean eigenvalue.
m0,m1,L0,cap=s.symbols('m0 m1 L0 cap',positive=True)
zero(cap*(5*L0-4*m1)-(5*L0-4*m0)-(5*(cap-1)*L0-4*(cap*m1-m0)))
zero((cap*m1-m0)-(cap-1)*m1-(m1-m0))
zero(order3+(D*x**4+(2*a**4+3*a*a)*x*x*y*y-y**4)/2)
zero(ci-(s.Rational(17,50)-3*s.sqrt(2)/25))
zero(co-s.sqrt(2)/2)
assert ci>s.Rational(17,100) and co>s.Rational(7,10)
assert 1-11*s.Rational(1,10**10)>s.Rational(1,2)
print("Balancing: 5*(B-1)*lambda > 4*(B*max - min) suffices.")
def margins():
    eta=s.Rational(1,10**10)
    r=s.Rational(1,48)
    assert K+r+r**2<11
    d=11*r*s.Rational(6,5)
    assert d==s.Rational(11,40)
    assert 2*d+d**2<1 and (1+d)**2<9*(1-2*d-d**2)
    assert (K+1)*(1+eta)<12*(1-eta-eta**2)
    E=lambda j: 3*48**j*eta/(1-48*eta)
    assert 5*E(4)<s.Rational('.008') and 5*E(3)<s.Rational('.00017')
    assert ci>5*E(4) and co>5*E(4)
    assert s.sqrt(2)-1-5*E(3)>s.Rational('.4')
    assert hi.subs(a,alpha)-s.Rational(1,2)+5*E(4)<8
    assert -alpha**2/50+10*E(4)<-s.Rational('.08')
    assert 10*E(3)<s.Rational('.00034') and 8*10*E(3)<s.Rational('.08')*s.Rational('.4')
    assert alpha**2-(44*11+2)*eta>0 and 1-11*eta>s.Rational(1,2)
    return dict(parameter_cap=str(eta),radial_error=str(5*E(4)),angle_error=str(5*E(3)),
                radial_derivative_error=str(10*E(4)),angle_derivative_error=str(10*E(3)))
print(json.dumps(dict(verified=margins(), boundary=str(K), decimal=float(K), eigenvalues=['1','1',str(K)],
    planar_derivative=str(s.simplify(L[:2,:2])),vertical_derivative=str(s.simplify(L[2,2])),
    unaveraged_radial_cubic=str(order3),averaged_cubic=str(s.factor(cubic)),
    inner_limiting_margin=str(ci),outer_limiting_margin=str(co),
    limiting_clockwise_rate=str(s.simplify(((D-1)/(2*D)).subs(a,alpha)))),indent=2))
