"""Draw the three panels from clipped and ordinary quadratic gradients."""
import sys
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch
ink='#142F43';blue='#0072B2';orange='#BF4B19'; teal='#007A67'; dim='#475F70';line='#C7D5DB'; pale='#EFF4F6';sand='#F4D6A3'
mpl.rcParams.update({'font.family':'sans-serif','font.sans-serif':['DejaVu Sans'],'font.size':8,
    'axes.spines.right':False,'axes.spines.top':False, 'axes.labelsize':8,'axes.titlesize':9,
    'axes.titleweight':'bold','axes.labelcolor':ink,'axes.edgecolor':line,'axes.linewidth':.75,
    'xtick.color':dim,'ytick.color':dim,'text.color':ink,'xtick.labelsize':7.4,'ytick.labelsize':7.4,
    'axes.titlepad':8,'xtick.major.size':2.8,'ytick.major.size':2.8,'grid.color':line,'grid.linewidth':.45,
    'legend.frameon':False,'legend.fontsize':7.3,'lines.linewidth':1.45,'lines.solid_capstyle':'round',
    'pdf.fonttype':42,'ps.fonttype':42,'svg.fonttype':'none','mathtext.fontset':'dejavusans',
    'savefig.facecolor':'white','axes.unicode_minus':True,'figure.dpi':125})
def panel(ax,lab,title,at=1.04):
    ax.text(0,at,lab,transform=ax.transAxes,ha='left',va='bottom',weight='bold',size=10,color=ink)
    ax.annotate(title,xy=(0,at),xycoords='axes fraction',xytext=(14,.35),textcoords='offset points',ha='left',va='bottom',weight='bold',size=8.8,color=ink)
def axes(fig,rect,grid=False):
    a=fig.add_axes(rect);a.set_axisbelow(True)
    if grid:a.grid(True,axis='y',alpha=.7)
    return a
def arrow(ax,x,y,i,d=4,c=ink,size=9):
    p=FancyArrowPatch((x[i-d],y[i-d]),(x[i+d],y[i+d]),arrowstyle='-|>',mutation_scale=size,lw=1.25,color=c,shrinkA=0,shrinkB=0,zorder=6)
    ax.add_patch(p)
def make(h):return plt.figure(figsize=(183/25.4,h))
from scipy.integrate import solve_ivp
from matplotlib.patches import Circle
U=np.array([[0,-1,0],[1,0,0],[0,0,1]])
R=np.array([np.linalg.matrix_power(U,j).dot(np.diag([1,1,d])) for j in range(4) for d in [1,-1]])
a=np.array([4,2,7])
u=np.array([15,0,8])/17
H=np.eye(3)+63*np.outer(a,a)/np.dot(a,a)
assert np.allclose(np.linalg.eigvalsh(H),[1,1,64])
A=np.matmul(R.dot(H),R.transpose(0,2,1))
b=R.dot(u)
def v(P,clip):
    x=np.asarray(P).reshape(-1,2)
    g=np.einsum('kij,nj->nki',A[:,:,:2],x)+b
    if clip:g=g/np.maximum(1,4*np.linalg.norm(g,axis=2,keepdims=True))
    a=-g.mean(1)
    assert np.max(abs(a[:,2]))<1e-14
    return a[:,:2].reshape(P.shape)
def curve(c,q):
    f=lambda t,x:v(x,c)
    t=np.linspace(0,1.3 if not c else 16,1401)
    sol=solve_ivp(f,[t[0],t[-1]],q,t_eval=t,rtol=1.e-11,atol=1.e-13,method='DOP853')
    assert sol.success
    return sol.y
def graph(ax,c):
    for r in [.01,.02,.03,.04]:
        ax.add_patch(Circle((0,0),r,facecolor='none',edgecolor='#AFBFC9',lw=.6,ls=(0,(2,2)),zorder=0))
    if c:
        ax.add_patch(Circle((0,0),.04,facecolor='#FDF2E8',edgecolor=orange,lw=.6,zorder=-2))
        ax.add_patch(Circle((0,0),.01,facecolor='white',edgecolor=orange,lw=.6,zorder=-1))
    X,Y=np.meshgrid(np.linspace(-.04,.04,13),np.linspace(-.04,.04,13));P=np.stack([X,Y],axis=-1)
    W=v(P,c)
    W=W/np.maximum(1.e-12,np.linalg.norm(W,axis=-1,keepdims=True))
    ax.quiver(X,Y,W[:,:,0],W[:,:,1],angles='xy',scale_units='xy',scale=246,width=.0039,color='#8199A7',headwidth=3.65,headlength=4.2,pivot='mid',zorder=1)
    color=orange if c else blue
    path=curve(c,[.012,.003])
    path2=curve(c,[-.035,-.017])
    ax.plot(*path2,color=ink,lw=1.1,zorder=3)
    ax.plot(*path,color=color,lw=1.48,zorder=4)
    for p,col in [(path2,ink),(path,color)]:
        ax.scatter(*p[:,0],s=17,marker='o',color=col,zorder=6,edgecolors='white',linewidths=.6)
    if c:
        arrow(ax,*path,950,d=11,c=color)
        arrow(ax,*path2,62,d=8,c=ink)
    else:
        arrow(ax,*path2,110,d=25,c=ink)
    ax.plot(0,0,'P',ms=6.2,mec='white',mew=.7,color=ink,zorder=7)
    ax.set_aspect('equal')
    ax.set(xlim=(-.044,.044),ylim=(-.044,.044),xticks=[-.04,0,.04],yticks=[-.04,0,.04],xlabel='First weight')
    return np.stack([path,path2])
fig=make(2.74)
aa=[axes(fig,[i,.222,.241,.636]) for i in (.090,.396,.735)]
for a in aa[:2]:a.set_ylabel('Second weight' if a==aa[0]else '')
raw=graph(aa[0],False);clipped=graph(aa[1],True)
def title(a,k,s):panel(a,k,s,1.07)
title(aa[0],'A','Mean gradient')
title(aa[1],'B','Clip each gradient')
a=aa[2]
title(a,'C','Threshold for cycling')
k=np.linspace(1.,17.,501)
f=1-(k-1)**2/(8*(k+1))
cross=5+4*np.sqrt(2)
a.axhline(0,color=dim,ls=':',lw=1)
a.axvline(cross,color=dim,ls='--',lw=.95)
a.fill_between(k,0,f,where=f>=0,color='#DAEBF4',interpolate=True)
a.fill_between(k,0,f,where=f<0,color='#FDE5D2',interpolate=True)
a.plot(k,f,color=ink,lw=1.4)
a.scatter(cross,0,c=ink,s=17,zorder=5)
a.annotate(r'$5+4\sqrt{2}$',xy=(cross,0),xytext=(10.9,.76),size=7.6,ha='left')
a.text(2,.25,'No orbit',size=7.2,weight='bold',color=blue)
a.text(9.7,-.64,'Orbits\npossible',size=7.4,weight='bold',color=orange,ha='right')
a.set(xlim=(1,17),ylim=(-.86,1.15),ylabel=r'Plane trace bound  $\Delta$',xticks=[1,5,9,13,17],yticks=[-.75,0,.5,1.],xlabel='Individual condition number')
a.set_box_aspect(1)
fig.text(.090,.032,'Arrows show direction. Dots mark shared starts. The example uses κ = 64, chosen for visibility.',color=dim,fontsize=6.9)
rho=np.linalg.norm(clipped,axis=1)
assert np.isfinite(clipped).all() and np.allclose(f[0],1)
assert np.min(rho)>.01 and np.max(rho)<.04
assert np.max(np.linalg.norm(raw[:,:,-1],axis=1))<1e-6
print("Illustration: individual spectrum (1, 1, 64), cap 1/4, two starts")
print("Sampled radii on the clipped curves:",float(rho.min()),float(rho.max()))
fig.savefig(sys.argv[1],metadata={'CreationDate':None,'Creator':None,'Producer':None})
