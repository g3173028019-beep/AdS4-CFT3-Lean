import AdS4CFT3.MonopoleCurvature
import AdS4CFT3.MonopoleLandau
/-! The **local graded product differential**, applied to real smooth
factorized spinors on the two actual unit-quaternion Hopf total spaces.
The two horizontal operators commute across factors and the chiral sign
anticommutes on the first. This yields the nonzero massive 2×2 blocks
and unpaired chiral topological zero modes on S²×S². -/
noncomputable section
namespace AdS4CFT3.MonopoleProductOperator
open OneLoop.Frame MonopoleHorizontal
open scoped Quaternion
abbrev Spin:=Fin 2→H→ℂ
abbrev Bi:=Fin 2→Fin 2→H→H→ℂ
def chir (i:Fin 2):ℂ:=if i=0 then 1 else -1
def grade (f:Spin):Spin:=fun i x=>chir i*f i x
def hor (i:Fin 2): (H→ℂ)→H→ℂ:=if i=0 then lower else raise
def other (i:Fin 2):Fin 2:=Fin.rev i
def D (R:ℝ) (f:Spin):Spin:=fun i x=>hor i (f (other i)) x/(R:ℂ)
def prodD (R T:ℝ) (v:Bi):Bi:=fun i j x y=>
  hor i (fun u=>v (other i) j u y) x/(R:ℂ)+chir i*hor j (v i (other j) x) y/(T:ℂ)
def tensor (f g:Spin):Bi:=fun i j x y=>f i x*g j y
def Smooth (f:Spin):Prop:=∀i,Differentiable ℝ (f i)
theorem mulL (i:Fin 2) (c:ℂ) {f:H→ℂ} {x:H} (h:DifferentiableAt ℝ f x):
    hor i (fun u=>c*f u) x=c*hor i f x:=by
  unfold hor;split
  · unfold lower;rw [dscale c h,dscale c h];ring
  · unfold raise;rw [dscale c h,dscale c h];ring
theorem mulR (i:Fin 2) (c:ℂ) {f:H→ℂ} {x:H} (h:DifferentiableAt ℝ f x):
    hor i (fun u=>f u*c) x=hor i f x*c:=by
  rw [show (fun u=>f u*c)=(fun u=>c*f u) from funext (fun _=>mul_comm ..),mulL i c h,mul_comm]
theorem rule (R T:ℝ) (f g:Spin) (hf:Smooth f) (hg:Smooth g):
    prodD R T (tensor f g)=tensor (D R f) g+tensor (grade f) (D T g):=by
  funext i j x y
  change hor i (fun u=>f (other i) u*g j y) x/(R:ℂ)+chir i*hor j (fun u=>f i x*g (other j) u) y/(T:ℂ)=_
  rw [mulR i (g j y) (hf _ _),mulL j (f i x) (hg _ _)]
  change _=hor i (f (other i)) x/(R:ℂ)*g j y+chir i*f i x*(hor j (g (other j)) y/(T:ℂ));ring
theorem chir_other (i:Fin 2):chir (other i)= -chir i:=by fin_cases i <;>norm_num [chir,other,Fin.rev]
theorem square_chir (i:Fin 2):chir i*chir i=1:=by unfold chir;split <;>norm_num
theorem invol (f:Spin):grade (grade f)=f:=by funext i x;change chir i*(chir i*f i x)=_;rw [←mul_assoc,square_chir,one_mul]
theorem smoothGrade {f:Spin} (hf:Smooth f):Smooth (grade f):=fun i=>(differentiable_const _).mul (hf i)
theorem anticomm (R:ℝ) (f:Spin) (hf:Smooth f):D R (grade f)= -grade (D R f):=by
  funext i x;change hor i (fun u=>chir (other i)*f (other i) u) x/(R:ℂ)= -(chir i*(hor i (f (other i)) x/(R:ℂ)))
  rw [mulL _ _ (hf _ _),chir_other];ring
theorem tensor_left (c:ℂ) (f g:Spin):tensor (c • f) g=c • tensor f g:=by funext i j x y;change c*f i x*g j y=c*(f i x*g j y);ring
theorem tensor_right (c:ℂ) (f g:Spin):tensor f (c • g)=c • tensor f g:=by funext i j x y;change f i x*(c*g j y)=c*(f i x*g j y);ring
theorem grade_scale (c:ℂ) (f:Spin):grade (c • f)=c • grade f:=by funext i x;change chir i*(c*f i x)=c*(chir i*f i x);ring
/-- Each fixed signed eigenvector of factor 2 makes a two-dimensional block
[[u,v],[v,−u]] on factor 1 and its parity partner. -/
theorem massive_block (R T:ℝ) (f g:Spin) (hf:Smooth f) (hg:Smooth g) {u v:ℝ}
    (hu:D R f=(u:ℂ) • f) (hv:D T g=(v:ℂ) • g):
    prodD R T (tensor f g)=(u:ℂ) • tensor f g+(v:ℂ) • tensor (grade f) g ∧
    prodD R T (tensor (grade f) g)=(v:ℂ) • tensor f g-(u:ℂ) • tensor (grade f) g:=by
  constructor
  · rw [rule _ _ _ _ hf hg,hu,hv,tensor_left,tensor_right]
  · rw [rule _ _ _ _ (smoothGrade hf) hg,anticomm _ _ hf,hu,grade_scale,hv,invol,tensor_right]
    rw [show -((u:ℂ) • grade f)=(-(u:ℂ)) • grade f by simp,tensor_left];module

/-- Pure zero-mode tensors retain the **product** of the two chirality signs. -/
def biGrade (v:Bi):Bi:=fun i j x y=>chir i*chir j*v i j x y
theorem zero_block (R T:ℝ) (f g:Spin) (hf:Smooth f) (hg:Smooth g)
    (hu:D R f=0) (hv:D T g=0) {a b:ℂ} (hfa:grade f=a • f) (hgb:grade g=b • g):
    prodD R T (tensor f g)=0 ∧ biGrade (tensor f g)=(a*b) • tensor f g:=by
  constructor
  · rw [rule _ _ _ _ hf hg,hu,hv];funext i j x y;change 0*g j y+grade f i x*0=0;ring
  · funext i j x y
    have e:=congrFun (congrFun hfa i) x;have d:=congrFun (congrFun hgb j) y
    change chir i*f i x=a*f i x at e;change chir j*g j y=b*g j y at d
    change chir i*chir j*(f i x*g j y)=(a*b)*(f i x*g j y)
    linear_combination (chir j*g j y)*e+(a*f i x)*d
end AdS4CFT3.MonopoleProductOperator
#print axioms AdS4CFT3.MonopoleProductOperator.rule
#print axioms AdS4CFT3.MonopoleProductOperator.massive_block
