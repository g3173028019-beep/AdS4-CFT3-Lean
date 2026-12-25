import AdS4CFT3.ThermalHairPolarScalarVariation
import AdS4CFT3.ThermalHairJostJacobiSystem

/-!
# Exact advanced-time conjugation of polar radial derivatives

The two independent wave rows use the same principal r²S. For each
actual twice-regular amplitude no Hessian variation is assumed:
differentiate the coordinate transformation e^{zτ}h and its canonical
momentum. The singular z²r²/S term cancels at every exterior point,
with only 2zr²h′+2zr h remaining. No smooth extension in the
Schwarzschild coordinate of the optical phase is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def advancedWave (S : ℝ→ℝ) (z : ℂ) (h : ℝ→ℂ) (r : ℝ) :=
  deriv (polarMomentum S h) r+2*z*(r:ℂ)^2*deriv h r+2*z*(r:ℂ)*h r
def staticWavePart (S : ℝ→ℝ) (z : ℂ) (u : ℝ→ℂ) (r : ℝ) :=
  deriv (polarMomentum S u) r-z^2*(r:ℂ)^2/(S r:ℂ)*u r

variable {R : ℝ} {S τ : ℝ→ℝ} {h : ℝ→ℂ} {z : ℂ}

structure Clock (R : ℝ) (S τ : ℝ→ℝ) : Prop where
  speed : ∀ r,R<r → S r≠0
  optical : ∀ r,R<r → HasDerivAt τ (S r)⁻¹ r

lemma Clock.factor_jet (G : Clock R S τ) {r : ℝ} (e : R<r) :
    HasDerivAt (Jost.clockFactor z τ) (Jost.clockFactor z τ r*(z/(S r:ℂ))) r := by
  apply (((G.optical r e).ofReal_comp.const_mul z).cexp).congr_deriv
  simp [Jost.clockFactor,div_eq_mul_inv]

lemma Clock.field_jet (G : Clock R S τ) {r : ℝ} (e : R<r) (q : DifferentiableAt ℝ h r) :
    HasDerivAt (Jost.staticField z τ h)
      (Jost.clockFactor z τ r*(deriv h r+z*h r/(S r:ℂ))) r := by
  apply ((G.factor_jet e).fun_mul q.hasDerivAt).congr_deriv; ring

theorem Clock.momentum (G : Clock R S τ) {r : ℝ} (e : R<r) (q : DifferentiableAt ℝ h r) :
    polarMomentum S (Jost.staticField z τ h) r =
      Jost.clockFactor z τ r*(polarMomentum S h r+z*(r:ℂ)^2*h r) := by
  unfold polarMomentum
  rw [(G.field_jet e q).deriv]
  field_simp [Complex.ofReal_ne_zero.mpr (G.speed r e)] <;> ring

theorem Clock.wave_identity (G : Clock R S τ) (q : ∀ r,R<r → DifferentiableAt ℝ h r)
    {r : ℝ} (e : R<r) (mom : DifferentiableAt ℝ (polarMomentum S h) r) :
    staticWavePart S z (Jost.staticField z τ h) r=Jost.clockFactor z τ r*advancedWave S z h r := by
  have rr:HasDerivAt (fun x : ℝ=>(x:ℂ)) 1 r:=Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id' r)
  have k:=(((rr.fun_pow 2).const_mul z).fun_mul (q r e).hasDerivAt)
  have j:=(G.factor_jet (z:=z) e).fun_mul (mom.hasDerivAt.fun_add k)
  have eq:polarMomentum S (Jost.staticField z τ h) =ᶠ[𝓝 r] (fun t=>
      Jost.clockFactor z τ t*(polarMomentum S h t+z*(t:ℂ)^2*h t)):=by
    filter_upwards [Ioi_mem_nhds e] with t et using G.momentum et (q t et)
  unfold staticWavePart;rw [(j.congr_of_eventuallyEq eq).deriv]
  unfold advancedWave Jost.staticField
  unfold polarMomentum
  field_simp [Complex.ofReal_ne_zero.mpr (G.speed r e)] <;> ring

end AdS4CFT3.Scalar.Thermal.Polar
