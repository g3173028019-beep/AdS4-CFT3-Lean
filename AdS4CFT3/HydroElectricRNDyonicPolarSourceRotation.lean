import AdS4CFT3.HydroElectricRNDyonicChaosMeasurement
/-!
# Which finite-momentum boundary sources rotate under AdS₄ Maxwell duality?

In bulk coordinates (v,r,x,y) take ε_vrxy=+√−g. For the action-normalized
charge flux J^μ=−√−g F^{rμ} and boundary induction
B^μ=(F_xy,F_yv,F_vx), the Hodge dual has (J,B)↦(−B,J). These are
densities, so the variation of the bulk metric in F raised is already
included. Rotating F to cF−s⋆F therefore mixes a boundary Dirichlet
source with a response, unlike the tensor-channel charge-angle map.
No boundary scalar-channel correlator is assumed here.
-/
noncomputable section
set_option maxHeartbeats 320000
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
namespace PolarDuality

structure Biv where
  vr:ℂ
  vx:ℂ
  vy:ℂ
  rx:ℂ
  ry:ℂ
  xy:ℂ
deriving Inhabited
structure Field where
  lower:Biv
  upper:Biv
deriving Inhabited
def bivAdd (c s:ℂ) (A B:Biv):Biv:=
  ⟨c*A.vr+s*B.vr,c*A.vx+s*B.vx,c*A.vy+s*B.vy,c*A.rx+s*B.rx,c*A.ry+s*B.ry,c*A.xy+s*B.xy⟩

/-- Lorentzian orientation gives a minus sign in the fully upper ε tensor. -/
def lowerStar (g:ℂ) (a:Biv):Biv:=
  ⟨g*a.xy,-g*a.ry,g*a.rx,g*a.vy,-g*a.vx,g*a.vr⟩
def upperStar (g:ℂ) (a:Biv):Biv:=
  ⟨-a.xy/g,a.ry/g,-a.rx/g,-a.vy/g,a.vx/g,-a.vr/g⟩
def star (g:ℂ) (f:Field):Field:=⟨lowerStar g f.upper,upperStar g f.lower⟩
def rotate (g c s:ℂ) (f:Field):Field:=
  ⟨bivAdd c (-s) f.lower (star g f).lower,bivAdd c (-s) f.upper (star g f).upper⟩

def induction (f:Field) (i:Fin 3):ℂ:=if i=0 then f.lower.xy else if i=1 then -f.lower.vy else f.lower.vx
def electricFlux (g:ℂ) (f:Field) (i:Fin 3):ℂ:=
  if i=0 then g*f.upper.vr else if i=1 then -g*f.upper.rx else -g*f.upper.ry

theorem hodge_square {g:ℂ} (nz:g≠0) (f:Field):
    (star g (star g f)).lower=bivAdd (-1) 0 f.lower f.lower ∧
    (star g (star g f)).upper=bivAdd (-1) 0 f.upper f.upper:=by
  cases f with
  | mk lo hi =>
    cases lo;cases hi;constructor <;>simp [star,lowerStar,upperStar,bivAdd,nz] <;>
      (repeat' apply And.intro) <;>field_simp [nz] <;>ring

theorem flux_dictionary {g:ℂ} (nz:g≠0) (f:Field) (i:Fin 3):
    induction (star g f) i=electricFlux g f i ∧ electricFlux g (star g f) i= -induction f i:=by
  fin_cases i <;>simp [induction,electricFlux,star,lowerStar,upperStar,nz] <;>field_simp [nz] <;>ring

theorem rotation {g:ℂ} (nz:g≠0) (c s:ℂ) (f:Field) (i:Fin 3):
    electricFlux g (rotate g c s f) i=c*electricFlux g f i+s*induction f i ∧
    induction (rotate g c s f) i=c*induction f i-s*electricFlux g f i:=by
  fin_cases i <;>simp [induction,electricFlux,rotate,star,lowerStar,upperStar,bivAdd,nz] <;>
    (repeat' apply And.intro) <;>field_simp [nz] <;>ring

/-- The independent variable e parameterizes arbitrary metric and gauge
perturbations at the cutoff. We do not keep √−g or F raised fixed. -/
theorem variation {g:ℝ→ℂ} {f:ℝ→Field} {e:ℝ} (gn:∀ᶠ y in 𝓝 e,g y≠0) (c s:ℂ) (i:Fin 3)
    {dj db:ℂ} (J:HasDerivAt (fun t=>electricFlux (g t) (f t) i) dj e)
    (B:HasDerivAt (fun t=>induction (f t) i) db e):
    HasDerivAt (fun t=>electricFlux (g t) (rotate (g t) c s (f t)) i) (c*dj+s*db) e ∧
    HasDerivAt (fun t=>induction (rotate (g t) c s (f t)) i) (c*db-s*dj) e:=by
  refine ⟨((J.const_mul c).fun_add (B.const_mul s)).congr_of_eventuallyEq ?_,
    ((B.const_mul c).fun_sub (J.const_mul s)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [gn] with t good using (rotation good c s (f t) i).1
  · filter_upwards [gn] with t good using (rotation good c s (f t) i).2

/-- At exp(νv+px) the remaining two tangential current components are
independent whenever ν≠0. One may not put both rotated electric and
magnetic perturbations to zero at fixed source. -/
def transverse (ν p:ℂ) (j:Fin 3→ℂ):Prop:=ν*j 0+p*j 1=0
def pack (ν p:ℂ) (x y:ℂ):Fin 3→ℂ:=fun i=>if i=0 then -p*x/ν else if i=1 then x else y

theorem source_coordinates {ν:ℂ} (nz:ν≠0) (p:ℂ) (f:Fin 3→ℂ):
    transverse ν p f ↔ f=pack ν p (f 1) (f 2):=by
  constructor
  · intro B;funext i;fin_cases i <;>norm_num [pack]
    unfold transverse at B;field_simp [nz];linear_combination (norm:=ring) B
  · intro eq;change ν*f 0+p*f 1=0
    have b:=congrFun eq 0;rw [b];simp [pack];field_simp [nz] <;>ring

theorem ward_covariance (ν p c s:ℂ) {J B:Fin 3→ℂ} (j:transverse ν p J) (b:transverse ν p B):
    transverse ν p (fun i=>c*J i+s*B i) ∧ transverse ν p (fun i=>c*B i-s*J i):=by
  unfold transverse at *;constructor
  · linear_combination (norm:=ring) c*j+s*b
  · linear_combination (norm:=ring) c*b-s*j

theorem pure_electric_target {n b:ℝ} (H:0<n^2+b^2):
    let Q:=normCharge n b;let c:=n/Q;let s:= -b/Q
    c^2+s^2=1 ∧ c*Q+s*0=n ∧ c*0-s*Q=b:=by
  have q:=Real.sqrt_pos.mpr H;have sq:=Real.sq_sqrt H.le
  dsimp only;unfold normCharge
  refine ⟨?_,?_,?_⟩ <;>field_simp [q.ne'] <;>nlinarith only [sq]

end PolarDuality
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
