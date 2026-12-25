import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialSingle
/-!
# Threshold Darboux regularization of the homogeneous extremal optical mode

The zero-energy optical master has compact form g=x, where
x=1-u. Its optical superpotential is W=−x(6−8x+3x²).
The conjugate partner load is 2x(4−3x), vanishing linearly
at the double horizon zero. The precise coefficient identities
below give the nonsingular transformation of genuine compact
EF jets even at zero frequency. This is the threshold partner
rather than a small-frequency expansion of the original
horizon-normalized optical field.
-/
noncomputable section
set_option maxHeartbeats 200000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar.Extremal

def opticalG (x:ℝ):ℂ:=6-8*(x:ℂ)+3*(x:ℂ)^2
def opticalGD (x:ℝ):ℂ:= -8+6*(x:ℂ)
def opticalW (x:ℝ):ℂ:= -(x:ℂ)*opticalG x
def opticalWD (x:ℝ):ℂ:= -6+16*(x:ℂ)-9*(x:ℂ)^2
def opticalPartnerLoad (x:ℝ):ℂ:=2*(x:ℂ)*(4-3*(x:ℂ))
def opticalLoad (x:ℝ):ℂ:=12*(1-(x:ℂ))^2

lemma optical_p_factored (x:ℝ):(p 3 x:ℂ)=(x:ℂ)^2*opticalG x:=by
  unfold p f opticalG
  push_cast
  ring

lemma optical_G_deriv (x:ℝ):HasDerivAt opticalG (opticalGD x) x:=by
  have T:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply (((hasDerivAt_const x (6:ℂ)).fun_sub (T.const_mul 8)).fun_add ((T.fun_pow 2).const_mul 3)).congr_deriv
  unfold opticalGD
  norm_num
  ring

lemma optical_W_deriv (x:ℝ):HasDerivAt opticalW (opticalWD x) x:=by
  have T:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  apply (T.neg.fun_mul (optical_G_deriv x)).congr_deriv
  unfold opticalG opticalGD opticalWD
  simp only [Pi.neg_apply]
  ring

lemma optical_pD_exact (x:ℝ):-(fp 3 (1-x):ℂ)=
    2*(x:ℂ)*opticalG x+(x:ℂ)^2*opticalGD x:=by
  unfold fp opticalG opticalGD
  push_cast
  ring

theorem optical_darboux_factorization (x:ℝ):
    opticalPartnerLoad x=opticalG x+opticalWD x∧
      opticalLoad x=opticalG x-opticalWD x ∧
      (p 3 x:ℂ)*opticalG x=(opticalW x)^2:=by
  rw [optical_p_factored]
  simp only [opticalPartnerLoad,opticalLoad,opticalG,opticalW,opticalWD]
  constructor
  · ring
  constructor <;>ring

lemma optical_partner_nonnegative {x:ℝ} (X:x∈Icc 0 1):
    opticalPartnerLoad x=(2*x*(4-3*x):ℝ)∧0≤2*x*(4-3*x):=by
  refine ⟨by push_cast;rfl,mul_nonneg (by positivity [X.1]) (by linarith [X.2])⟩
lemma optical_partner_weight_bound {x:ℝ} (X:x∈Icc 0 1):
    ‖opticalPartnerLoad x‖≤8*x:=by
  obtain ⟨E,N⟩:=optical_partner_nonnegative X
  rw [E,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg N]
  nlinarith [sq_nonneg x]
lemma optical_partner_continuous:Continuous opticalPartnerLoad:=by
  unfold opticalPartnerLoad
  fun_prop

def darbouxOptical (s:ℂ) (Z D:ℝ→ℂ) (x:ℝ):ℂ:=
  -(p 3 x:ℂ)*D x+(opticalW x-s)*Z x
def darbouxOpticalD (s:ℂ) (Z D:ℝ→ℂ) (x:ℝ):ℂ:=
  -opticalG x*Z x+(opticalW x+s)*D x
def darbouxOpticalDD (s:ℂ) (Z D DD:ℝ→ℂ) (x:ℝ):ℂ:=
  -opticalGD x*Z x+(opticalWD x-opticalG x)*D x+(opticalW x+s)*DD x

lemma darboux_optical_derivatives {s:ℂ} {Z D DD:ℝ→ℂ} {x:ℝ}
    (A:HasDerivAt Z (D x) x) (B:HasDerivAt D (DD x) x)
    (P:(p 3 x:ℂ)*DD x+(-(fp 3 (1-x):ℂ)+2*s)*D x-opticalPartnerLoad x*Z x=0):
    HasDerivAt (darbouxOptical s Z D) (darbouxOpticalD s Z D x) x∧
    HasDerivAt (darbouxOpticalD s Z D) (darbouxOpticalDD s Z D DD x) x:=by
  constructor
  · apply (((pD 3 x).ofReal_comp.neg.fun_mul B).fun_add (((optical_W_deriv x).sub_const s).fun_mul A)).congr_deriv
    unfold darbouxOpticalD
    simp only [Pi.neg_apply]
    have Q:opticalPartnerLoad x=opticalG x+opticalWD x:=(optical_darboux_factorization x).1
    push_cast
    linear_combination (norm:=ring) -P-Z x*Q
  · apply (((optical_G_deriv x).neg.fun_mul A).fun_add (((optical_W_deriv x).add_const s).fun_mul B)).congr_deriv
    unfold darbouxOpticalDD
    simp only [Pi.neg_apply]
    ring

/-- The Darboux output solves the *original* optical compact
EF ODE, with no division by x or p in the jet transformation. -/
theorem darboux_optical_exact_equation (s:ℂ) (Z D DD:ℝ→ℂ) (x:ℝ)
    (P:(p 3 x:ℂ)*DD x+(-(fp 3 (1-x):ℂ)+2*s)*D x-opticalPartnerLoad x*Z x=0):
    (p 3 x:ℂ)*darbouxOpticalDD s Z D DD x+
        (-(fp 3 (1-x):ℂ)+2*s)*darbouxOpticalD s Z D x-
        load 3 0 0 x*darbouxOptical s Z D x=0:=by
  rw [homogeneous_optical_load]
  unfold darbouxOpticalDD darbouxOpticalD darbouxOptical
  rw [optical_pD_exact,optical_p_factored] at P ⊢
  simp only [opticalGD,opticalG,opticalWD,opticalW,opticalPartnerLoad] at P ⊢
  linear_combination (norm:=ring) ((s:ℂ)-(x:ℂ)*(6-8*(x:ℂ)+3*(x:ℂ)^2))*P

theorem darboux_optical_UV (s:ℂ) (Z D:ℝ→ℂ):
    darbouxOptical s Z D 1= -D 1-(1+s)*Z 1∧
    -darbouxOpticalD s Z D 1-s*darbouxOptical s Z D 1=(1+s+s^2)*Z 1+D 1:=by
  unfold darbouxOptical darbouxOpticalD opticalW opticalG p f
  norm_num
  constructor <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
