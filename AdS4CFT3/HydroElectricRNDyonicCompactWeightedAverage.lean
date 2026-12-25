import AdS4CFT3.PlanarPhase
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Module
/-!
# Bounded, horizon-regular radial integration for the coupled RN spectral doublet

Both primitive integration J and the weighted inverse H can be evaluated
on one fixed [0,1] interval. No parameter-dependent toroise exponential
or moving contour is used. This is the operator needed to perturb the
actual central RN odd wave in physical (η,s), including the endpoint u=1.
-/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
open AdS4CFT3.Planar
abbrev X:=DC.Space
abbrev Dom:=DC.Dom
abbrev EndX:=X→L[ℂ]X

def ray (u t:ℝ):ℝ:=1-(1-u)*t
theorem ray_mem {u t:ℝ} (hu:u∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) 1):ray u t∈Icc (0:ℝ) 1:=by
  unfold ray;constructor
  · nlinarith only [mul_nonneg hu.1 ht.1,ht.2]
  · linarith only [mul_nonneg (sub_nonneg.mpr hu.2) ht.1]

def term (F:X) (power:ℕ) (u t:ℝ):ℂ:=(t:ℂ)^power*DC.lift F (ray u t)
def avg (power:ℕ) (F:X) (u:ℝ):ℂ:=∫t in (0:ℝ)..1,term F power u t
theorem termC (F:X) (n:ℕ):Continuous (term F n).uncurry:=by
  change Continuous (fun x:ℝ×ℝ=>(x.2:ℂ)^n*DC.lift F (1-(1-x.1)*x.2))
  exact ((Complex.continuous_ofReal.comp continuous_snd).pow n).mul
    ((DC.liftC F).comp (continuous_const.sub ((continuous_const.sub continuous_fst).mul continuous_snd)))
theorem avgC (n:ℕ) (F:X):Continuous (avg n F):=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (termC F n) 0 1

def out (n:ℕ) (F:X):X:=⟨fun u=>avg n F u, (avgC n F).comp continuous_subtype_val⟩

theorem avgBound {t:ℝ} (ht:t∈Ioc (0:ℝ) 1) (F:X) (n:ℕ) (u:ℝ):
    ‖term F n u t‖≤‖F‖:=by
  unfold term;rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1.le]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) (norm_nonneg _)).trans
    (by simpa only [one_mul] using DC.lift_bound F (ray u t))

theorem out_bound (n:ℕ) (F:X):‖out n F‖≤‖F‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro u
  have b:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=term F n (u:ℝ))
    (a:=(0:ℝ)) (b:=1) (C:=‖F‖) (by intro t ht;rw [uIoc_of_le zero_le_one] at ht;exact avgBound ht F n u)
  change ‖∫x in (0:ℝ)..1,term F n (u:ℝ) x‖≤‖F‖
  simpa only [sub_zero,abs_one,mul_one] using b

lemma termAt (F:X) (n:ℕ) (u:ℝ):Continuous (term F n u):=
  Continuous.uncurry_left u (termC F n)

lemma term_add (F G:X) (n:ℕ) (u t:ℝ):term (F+G) n u t=term F n u t+term G n u t:=by
  change (t:ℂ)^n*(F (DC.clip _)+G (DC.clip _))=_;unfold term DC.lift;ring

lemma term_scalar (z:ℂ) (F:X) (n:ℕ) (u t:ℝ):term (z • F) n u t=z*term F n u t:=by
  change (t:ℂ)^n*(z*F (DC.clip _))=_;unfold term DC.lift;ring

def linear (n:ℕ):X→ₗ[ℂ]X where
  toFun:=out n
  map_add' F G:=by
    apply ContinuousMap.ext;intro u
    change (∫t in (0:ℝ)..1,term (F+G) n u t)=(∫t in (0:ℝ)..1,term F n u t)+∫t in (0:ℝ)..1,term G n u t
    rw [←intervalIntegral.integral_add ((termAt F n u).intervalIntegrable ..) ((termAt G n u).intervalIntegrable ..)]
    exact intervalIntegral.integral_congr (fun t _=>term_add F G n u t)
  map_smul' z F:=by
    apply ContinuousMap.ext;intro u
    change (∫t in (0:ℝ)..1,term (z • F) n u t)=z*(∫t in (0:ℝ)..1,term F n u t)
    rw [←intervalIntegral.integral_const_mul];exact intervalIntegral.integral_congr (fun t _=>term_scalar z F n u t)

def average (n:ℕ):EndX:=(linear n).mkContinuous 1 (fun F=>by
  change ‖out n F‖≤1*‖F‖;simpa only [one_mul] using out_bound n F)

def mult (F:X):EndX:=ContinuousLinearMap.mul ℂ X F
def coordinate:X:=⟨fun u=>(u:ℂ),Complex.continuous_ofReal.comp continuous_subtype_val⟩
def primitive:EndX:=(mult (1-coordinate)).comp (average 0)
/-- D is [gφ]⁻¹, and Φ is the normalized central seed φ. -/
def inverseFlux (D Φ:X):EndX:=(mult D).comp ((average 1).comp (mult Φ))

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd
