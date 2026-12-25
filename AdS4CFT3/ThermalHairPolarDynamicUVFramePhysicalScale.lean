import AdS4CFT3.ThermalHairPolarDynamicUVCompletePotential
import AdS4CFT3.ThermalHairPolarDynamicCanonicalInverse
import AdS4CFT3.ThermalHairPolarDynamicPositiveKinetic
import AdS4CFT3.ThermalHairPolarDynamicFrequencyReducedChart

/-!
# Physical compactification of the genuine Einstein–KG radial frame

Reconstruct the original physical metric speed, redshift force and
scalar derivatives from a compactified state at inverse radius
rho=r^-2. These equations identify the compactified quantities
with the archived actual polar Darboux frame rather than a model
rational expression detached from the physical perturbation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Complex

def originalS (r:ℝ) (q:Data):ℂ:=((r^2*q.F:ℝ):ℂ)
def originalZ (r:ℝ) (q:Data):ℂ:=((2*r*q.F+E q/r:ℝ):ℂ)
def originalP (r:ℝ) (q:Data):ℂ:=((q.P/r^2:ℝ):ℂ)
def originalB (r:ℝ) (q:Data):ℂ:=((q.Q/r:ℝ):ℂ)

theorem original_ell (r:ℝ) (q:Data) (rn:r≠0):
    ell r q.d (originalS r q) (originalZ r q) q.lam=(q.L:ℂ):=by
  dsimp [ell,originalS,originalZ,E]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem original_total (r:ℝ) (q:Data) (rn:r≠0):
    total r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam=(T q:ℂ):=by
  unfold total
  rw [original_ell r q rn]
  dsimp [originalS,originalP,T]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem original_total_ne (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0):
    total r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam≠0:=by
  rw [original_total r q rn]
  exact Complex.ofReal_ne_zero.mpr tn

theorem original_formK (r:ℝ) (q:Data) (rn:r≠0):
    formK r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam=
      (Kform q:ℂ):=by
  unfold formK Kform
  rw [original_ell r q rn,original_total r q rn]
  push_cast
  ring

theorem original_formB_zero (r:ℝ) (q:Data) (rn:r≠0) (h:q.rho=(r⁻¹)^2):
    formB r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam 0=(r:ℂ)*(Bhat q:ℂ):=by
  unfold formB Bhat
  rw [original_total r q rn,h]
  dsimp [originalS,originalZ,originalP,originalB]
  push_cast
  have rc:((r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr rn
  ring_nf
  field_simp [rc] <;> ring

theorem original_formD_scaled (r:ℝ) (q:Data) (rn:r≠0) (h:q.rho=(r⁻¹)^2)
    (tn:T q≠0):
    formD r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(r:ℂ)^2*(Dhat q:ℂ):=by
  unfold formD Dhat
  rw [original_total r q rn,h]
  dsimp [originalS,originalZ,originalP,originalB,E]
  push_cast
  have rc:((r:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr rn
  have tc:((T q:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr tn
  field_simp [rc,tc] <;> ring

theorem original_determinant (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0):
    determinant r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(Delta q:ℂ):=by
  unfold determinant
  rw [momentum_det_exact _ _ _ _ _ _ _ _ (original_total_ne r q rn tn),original_total r q rn]
  dsimp [Delta]
  push_cast
  ring

theorem original_hc (r:ℝ) (q:Data) (rn:r≠0) (fn:q.F≠0) (tn:T q≠0)
    (h:q.rho=(r⁻¹)^2):
    hc r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam=
      (hC q:ℂ):=by
  unfold hc hC
  rw [original_total r q rn,h]
  dsimp [originalS,originalZ,E]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr fn,
    Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_hv_scaled (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0)
    (h:q.rho=(r⁻¹)^2):
    hv r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam=(r:ℂ)*(hV q:ℂ):=by
  unfold hv hV
  rw [original_total r q rn,h]
  dsimp [originalS,originalZ,originalP,originalB]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_hp_scaled (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0):
    hp r q.d (originalS r q) (originalZ r q) (originalP r q) q.gamma q.lam=
      (hP q:ℂ)/(r:ℂ)^2:=by
  unfold hp hP
  rw [original_total r q rn]
  dsimp [originalP]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr tn] <;> ring

theorem original_scalar_column_scaled (r:ℝ) (q:Data) (rn:r≠0) (tn:T q≠0)
    (h:q.rho=(r⁻¹)^2):
    let u:=decode r q.d (originalS r q) (originalZ r q) (originalP r q)
      (originalB r q) q.gamma q.lam 0 (phasePack 0 1 0 0)
    u.grav=0 ∧ u.scalar=1 ∧ u.area=(r:ℂ)*(Cunit q:ℂ) ∧
      u.normal=(r:ℂ)^3*(Punit q:ℂ):=by
  simp only [decode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three,
    mul_zero,mul_one,zero_sub,sub_zero,true_and]
  rw [original_formK r q rn,original_formB_zero r q rn h,original_formD_scaled r q rn h tn,
    original_determinant r q rn tn]
  unfold Cunit Punit
  push_cast
  constructor <;> ring

#print axioms original_total
#print axioms original_scalar_column_scaled
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
