import AdS4CFT3.ThermalHairJostJacobiSystem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The double BF root makes the exact Jacobi transfer system integrable

The reference mode has X=r^(3/2) f=α log r+β+o(1), α≠0. Thus the
coefficient in y′ is of order 1/(r log²r), not 1/r, and the other
off-diagonal coefficient is O(log²r/r³). In particular neither
global energy finiteness nor UV boundedness of the new field has
to be added to the black-hole scattering problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter MeasureTheory Real
open scoped Topology

def bfWeight (x : ℝ) : ℂ := (x^(3/2:ℝ):ℝ)
def bfX (f : ℝ→ℂ) (x : ℝ) := bfWeight x*f x
def bfY (f : ℝ→ℂ) (x : ℝ) := 3*bfX f x/2+(x:ℂ)*bfWeight x*deriv f x
def logC (x : ℝ) : ℂ := Real.log x

structure BFTrace (f : ℝ→ℂ) (α β : ℂ) : Prop where
  response : Tendsto (fun x=>bfX f x-α*logC x) atTop (𝓝 β)
  slope : Tendsto (fun x=>logC x*(bfY f x-α)) atTop (𝓝 0)

lemma bfWeight_sq {x : ℝ} (h : 0<x) : (bfWeight x)^2=(x:ℂ)^3 := by
  have s:(x^(3/2:ℝ))^2=x^3:=by rw [←Real.rpow_mul_natCast h.le]; norm_num
  unfold bfWeight; exact_mod_cast s

lemma logC_inv_zero : Tendsto (fun t=>(logC t)⁻¹) atTop (𝓝 0) := by
  have t:=Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)).tendsto.comp (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero,logC] using t

lemma BFTrace.leading {f : ℝ→ℂ} {α β : ℂ} (H : BFTrace f α β) :
    Tendsto (fun x=>bfX f x/logC x) atTop (𝓝 α) := by
  have t:=(H.response.mul logC_inv_zero).add_const α
  rw [mul_zero,zero_add] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x p
  have n:logC x≠0:=Complex.ofReal_ne_zero.mpr (Real.log_pos p).ne'
  field_simp [n] <;> ring

lemma log_square_decay : Tendsto (fun x=>(logC x)^2/(x:ℂ)) atTop (𝓝 0) := by
  have t:Tendsto (fun x : ℝ=>(Real.log x)^2/x) atTop (𝓝 0):=by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1:ℝ) 0 2 one_ne_zero
  simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_zero,logC] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp t

variable {S : ℝ→ℝ} {f : ℝ→ℂ} {α β L : ℂ}

lemma alpha_coeff_identity {x : ℝ} (p : 1<x) (S : ℝ→ℝ) (f : ℝ→ℂ) :
    alphaCoeff S f x*((x:ℂ)*(logC x)^2)=
      (((S x:ℂ)/(x:ℂ)^2)*(bfX f x/logC x)^2)⁻¹ := by
  have xn:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (zero_lt_one.trans p).ne'
  have ln:logC x≠0:=Complex.ofReal_ne_zero.mpr (Real.log_pos p).ne'
  rw [alphaCoeff,bfX,div_pow,mul_pow,bfWeight_sq (zero_lt_one.trans p)]
  unfold principal; push_cast; simp only [mul_inv_rev,inv_div,div_eq_mul_inv,inv_mul_cancel₀] <;>
    field_simp [xn,ln] <;> ring

lemma beta_coeff_identity {x : ℝ} (p : 1<x) (S : ℝ→ℝ) (L : ℂ) (f : ℝ→ℂ) :
    betaCoeff S L f x*(x:ℂ)^2=
      L*((S x:ℂ)/(x:ℂ)^2)⁻¹*(bfX f x/logC x)^2*((logC x)^2/(x:ℂ)) := by
  have xn:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (zero_lt_one.trans p).ne'
  have ln:logC x≠0:=Complex.ofReal_ne_zero.mpr (Real.log_pos p).ne'
  rw [betaCoeff,bfX,div_pow,mul_pow,bfWeight_sq (zero_lt_one.trans p)]
  unfold density; push_cast; simp only [inv_div,div_eq_mul_inv] <;> field_simp [xn,ln] <;> ring

lemma normalized_coeff_limits (V : Tendsto (fun x : ℝ=>S x/x^2) atTop (𝓝 1))
    (H : BFTrace f α β) (n : α≠0) :
    Tendsto (fun x=>alphaCoeff S f x*((x:ℂ)*(logC x)^2)) atTop (𝓝 ((α^2)⁻¹)) ∧
    Tendsto (fun x=>betaCoeff S L f x*(x:ℂ)^2) atTop (𝓝 0) := by
  have v:Tendsto (fun x : ℝ=>(S x:ℂ)/(x:ℂ)^2) atTop (𝓝 1):=by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp V
  have left:=(v.mul (H.leading.pow 2)).inv₀ (mul_ne_zero one_ne_zero (pow_ne_zero 2 n))
  rw [one_mul] at left
  have right:=(((v.inv₀ one_ne_zero).const_mul L).mul (H.leading.pow 2)).mul log_square_decay
  rw [mul_zero] at right
  exact ⟨left.congr' ((eventually_gt_atTop (1:ℝ)).mono (fun x e=>(alpha_coeff_identity e S f).symm)),
    right.congr' ((eventually_gt_atTop (1:ℝ)).mono (fun x e=>(beta_coeff_identity e S L f).symm))⟩

#print axioms normalized_coeff_limits
end AdS4CFT3.Scalar.Thermal.Jost
