import AdS4CFT3.ThermalHairPolarExteriorPolynomial

/-!
# A differentiable algebraic constraint chart for the polynomial Einstein pencil

The stationary Einstein–KG system uses the Hamiltonian to substitute
for the singular mixed row. Clear its denominators in the original
variables and retain the residual even off shell. In the regular
advanced chart its lapse coefficient is precisely 2r²S times the
frequency-dependent Schur determinant. This is the rank test required
to recover the missing lapse derivative from four independent
projected evolution equations, not merely a pointwise count.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
open Set Filter Complex
open scoped Topology

/-- Integer-normalized row. Writing it over addition/subtraction/product
lets the identical expression act on actual first jets as well as on
complex numbers; no second hand-expanded five-row Jacobian is needed. -/
def cov {K : Type*} [Add K] [Sub K] [Mul K] (o r d s Z p b γ lam z : K) : Fin 5→K :=
  let two:=o+o;let four:=two+two;let eight:=four+four
  ![two*z*s*(r*Z+lam*d-two*s+two*γ*r*r*p*p*s),
    s*(lam*d*Z+four*r*z*z),
    two*z*(r*r*Z*Z-two*r*s*Z-four*r*r*z*z-two*s*d*(lam+two)),
    two*z*(four*γ*r*r*s*d*b-eight*γ*r*s*s*p-two*γ*r*r*s*p*Z),
    (o-o)-eight*γ*z*s*p]

def dot {K : Type*} [Add K] [Mul K] (u v : Fin 5→K) :=u 0*v 0+u 1*v 1+u 2*v 2+u 3*v 3+u 4*v 4
def residual (r d s Z p b γ lam z : ℂ) (w : Cell) :=dot (cov 1 r d s Z p b γ lam z) w

def gap (r d s Z p γ lam z : ℂ) :=
  (lam*d/(2*r^2)+z/r)*(Z+2*z)-2*z*s*(1/r^2-γ*p^2)

theorem original_residual {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p b γ lam : ℂ) (w : Cell) :
    residual r d s Z p b γ lam z w=4*r^2*s*z*diagonal r d s Z p b γ lam z w:=by
  dsimp [residual,dot,cov,diagonal,offSlope,hamiltonLoad]
  field_simp [rn,sn,zn] <;> ring

theorem lapse_coefficient {r : ℂ} (rn : r≠0) (d s Z p b γ lam z : ℂ) :
    let A:=cov 1 r d s Z p b γ lam z
    A 0+A 1=2*r^2*s*gap r d s Z p γ lam z :=by
  dsimp [cov,gap];field_simp [rn] <;> ring

theorem reconstruction (A w : Cell) (n : A 0+A 1≠0) (j : dot A w=0) :
    w 0= -(A 1*(w 1-w 0)+A 2*w 2+A 3*w 3+A 4*w 4)/(A 0+A 1) :=by
  apply (eq_div_iff n).mpr;dsimp only [dot] at j;linear_combination (norm:=ring) j

theorem source_rank {r s : ℂ} (rn : r≠0) (sn : s≠0) (d Z p b γ lam z : ℂ)
    (gn : gap r d s Z p γ lam z≠0) :
    let A:=cov 1 r d s Z p b γ lam z;A 0+A 1≠0 :=by
  dsimp only;rw [lapse_coefficient rn];exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ rn)) sn) gn

structure Jet (x : ℝ) where
  f : ℝ→ℂ
  normal : ℂ
  derivative : HasDerivAt f normal x

namespace Jet
variable {x : ℝ}
def constant (c : ℂ) : Jet x:=⟨fun _=>c,0,hasDerivAt_const _ _⟩
def plus (a b : Jet x) : Jet x:=⟨fun r=>a.f r+b.f r,a.normal+b.normal,a.derivative.fun_add b.derivative⟩
def minus (a b : Jet x) : Jet x:=⟨fun r=>a.f r-b.f r,a.normal-b.normal,a.derivative.fun_sub b.derivative⟩
def times (a b : Jet x) : Jet x:=⟨fun r=>a.f r*b.f r,a.normal*b.f x+a.f x*b.normal,a.derivative.fun_mul b.derivative⟩
instance : Add (Jet x):=⟨plus⟩
instance : Sub (Jet x):=⟨minus⟩
instance : Mul (Jet x):=⟨times⟩
@[simp] theorem add_f (a b : Jet x) (t : ℝ) : (a+b).f t=a.f t+b.f t:=rfl
@[simp] theorem sub_f (a b : Jet x) (t : ℝ) : (a-b).f t=a.f t-b.f t:=rfl
@[simp] theorem mul_f (a b : Jet x) (t : ℝ) : (a*b).f t=a.f t*b.f t:=rfl
@[simp] theorem add_n (a b : Jet x) : (a+b).normal=a.normal+b.normal:=rfl
@[simp] theorem sub_n (a b : Jet x) : (a-b).normal=a.normal-b.normal:=rfl
@[simp] theorem mul_n (a b : Jet x) : (a*b).normal=a.normal*b.f x+a.f x*b.normal:=rfl
end Jet

def radJet (x : ℝ) : Jet x:=⟨fun t=>(t:ℂ),1,by simpa using (hasDerivAt_id' x).ofReal_comp⟩

structure GeometricJet (x : ℝ) (d s Z p b M : ℝ→ℂ) (γ : ℂ) : Prop where
  lapse : HasDerivAt d (d x*γ*x*(p x)^2) x
  speed : HasDerivAt s (Z x-γ*x*(p x)^2*s x) x
  redshift : HasDerivAt Z (2*(d x+s x)/(x:ℂ)^2-2*γ*(p x)^2*s x) x
  profile : HasDerivAt p (d x*b x/s x-2*p x/(x:ℂ)-Z x*p x/s x+γ*x*(p x)^3) x
  potential : HasDerivAt b (M x*p x) x

def rowCurve (d s Z p b : ℝ→ℂ) (γ lam z : ℂ) (r : ℝ) : Cell:=cov 1 r (d r) (s r) (Z r) (p r) (b r) γ lam z

def rowJet {x : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ} (G : GeometricJet x d s Z p b M γ) (lam z : ℂ) :=
  cov (Jet.constant 1) (radJet x) (Jet.mk d _ G.lapse) (Jet.mk s _ G.speed) (Jet.mk Z _ G.redshift)
    (Jet.mk p _ G.profile) (Jet.mk b _ G.potential) (Jet.constant γ) (Jet.constant lam) (Jet.constant z)

theorem rowJet_derivative {x : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ} (G : GeometricJet x d s Z p b M γ)
    (lam z : ℂ) (i : Fin 5) : HasDerivAt (fun t=>rowCurve d s Z p b γ lam z t i) ((rowJet G lam z i).normal) x :=by
  apply (rowJet G lam z i).derivative.congr_of_eventuallyEq
  filter_upwards with t;fin_cases i <;> rfl

#print axioms original_residual
#print axioms rowJet_derivative
end AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
