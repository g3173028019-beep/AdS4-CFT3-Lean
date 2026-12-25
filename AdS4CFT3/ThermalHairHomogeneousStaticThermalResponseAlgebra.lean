import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Two-control static thermal source inversion and Maxwell relation

For a genuine static source map
     δT=t_a a+t_J J,
     δj=j_a a+j_J J,
prescribe temperature and Robin source independently
when determinant Δ=t_a j_J−t_J j_a≠0. This algebraic
lemma retains the actual independent thermal charge:
neither fixed temperature nor fixed Robin means J=0.
It also isolates the physical reciprocity relation
t_a=γ T(α_a j_J−α_J j_a), from which the mixed
fixed-temperature entropy and fixed-source scalar
susceptibilities obey Maxwell reciprocity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Complex

structure ThermalSourceMatrix where
  tA : ℂ
  tJ : ℂ
  jA : ℂ
  jJ : ℂ
  αA : ℂ
  αJ : ℂ

namespace ThermalSourceMatrix
variable (M:ThermalSourceMatrix)
def det:ℂ:=M.tA*M.jJ-M.tJ*M.jA
def temp (a J:ℂ):ℂ:=M.tA*a+M.tJ*J
def source (a J:ℂ):ℂ:=M.jA*a+M.jJ*J
def alpha (a J:ℂ):ℂ:=M.αA*a+M.αJ*J
def seed (t j:ℂ):ℂ:=(M.jJ*t-M.tJ*j)/M.det
def charge (t j:ℂ):ℂ:=(M.tA*j-M.jA*t)/M.det

theorem inverse_correct (ne:M.det≠0) (t j:ℂ):
    M.temp (M.seed t j) (M.charge t j)=t∧M.source (M.seed t j) (M.charge t j)=j:=by
  constructor <;> simp only [temp,source,seed,charge] <;> field_simp [ne] <;> unfold det <;> ring

theorem inverse_unique (ne:M.det≠0) {a J t j:ℂ}
    (T:M.temp a J=t) (S:M.source a J=j):
    a=M.seed t j∧J=M.charge t j:=by
  unfold temp at T
  unfold source at S
  constructor
  · apply (eq_div_iff ne).mpr
    unfold det
    linear_combination M.jJ*T-M.tJ*S
  · apply (eq_div_iff ne).mpr
    unfold det
    linear_combination M.tA*S-M.jA*T

theorem inverse_alpha_readout (ne:M.det≠0) (t j:ℂ):
    M.alpha (M.seed t j) (M.charge t j)=
      ((M.αA*M.jJ-M.αJ*M.jA)*t+(M.αJ*M.tA-M.αA*M.tJ)*j)/M.det:=by
  unfold alpha seed charge
  field_simp [ne] <;> ring

def alphaTemperatureAtFixedSource:ℂ:=(M.αA*M.jJ-M.αJ*M.jA)/M.det
def alphaSourceAtFixedTemperature:ℂ:=(M.αJ*M.tA-M.αA*M.tJ)/M.det
def chargeTemperatureAtFixedSource:ℂ:= -M.jA/M.det
def chargeSourceAtFixedTemperature:ℂ:=M.tA/M.det

theorem inverse_alpha_unit_temperature (ne:M.det≠0):
    M.alpha (M.seed 1 0) (M.charge 1 0)=M.alphaTemperatureAtFixedSource:=by
  rw [M.inverse_alpha_readout ne]
  unfold alphaTemperatureAtFixedSource
  ring

theorem inverse_alpha_unit_source (ne:M.det≠0):
    M.alpha (M.seed 0 1) (M.charge 0 1)=M.alphaSourceAtFixedTemperature:=by
  rw [M.inverse_alpha_readout ne]
  unfold alphaSourceAtFixedTemperature
  ring

theorem inverse_charge_unit_source:M.charge 0 1=M.chargeSourceAtFixedTemperature:=by
  unfold charge chargeSourceAtFixedTemperature
  simp

theorem inverse_charge_unit_temperature:M.charge 1 0=M.chargeTemperatureAtFixedSource:=by
  unfold charge chargeTemperatureAtFixedSource
  simp

theorem fixed_temperature_not_fixed_radius (ne:M.det≠0) (tAn:M.tA≠0) {j:ℂ} (jn:j≠0):
    M.charge 0 j≠0:=by
  unfold charge
  simpa only [mul_zero,sub_zero] using div_ne_zero (mul_ne_zero tAn jn) ne

theorem thermal_source_zero_kernel_exists (zero:M.det=0):
    ∃a J:ℂ,(a≠0∨J≠0)∧M.temp a J=0∧M.source a J=0:=by
  by_cases h:M.tA=0∧M.tJ=0
  · by_cases q:M.jA=0∧M.jJ=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [temp,h.1,h.2],by simp [source,q.1,q.2]⟩
    · refine ⟨-M.jJ,M.jA,?_,by simp [temp,h.1,h.2],?_⟩
      · by_contra not
        push_neg at not
        exact q ⟨not.2,by simpa using not.1⟩
      · unfold source
        ring
  · refine ⟨-M.tJ,M.tA,?_,?_,?_⟩
    · by_contra not
      push_neg at not
      exact h ⟨not.2,by simpa using not.1⟩
    · unfold temp
      ring
    · unfold source
      unfold det at zero
      linear_combination zero

theorem thermal_source_nonzero_kernel_iff_singular:
    (∃a J:ℂ,(a≠0∨J≠0)∧M.temp a J=0∧M.source a J=0)↔M.det=0:=by
  constructor
  · rintro ⟨a,J,N,T,S⟩
    by_contra ne
    obtain ⟨ha,hJ⟩:=M.inverse_unique ne T S
    simp [seed,charge] at ha hJ
    exact N.elim (fun h=>h ha) (fun h=>h hJ)
  · exact M.thermal_source_zero_kernel_exists

theorem maxwell_mixed_response {k γ vol G:ℝ}
    (kp:k≠0) (gn:G≠0)
    (R:M.tA=(γ:ℂ)*(k:ℂ)/(4*(Real.pi:ℂ))*(M.αA*M.jJ-M.αJ*M.jA)):
    ((vol/(G*k):ℝ):ℂ)*M.chargeSourceAtFixedTemperature=
      ((γ*vol/(4*Real.pi*G):ℝ):ℂ)*M.alphaTemperatureAtFixedSource:=by
  unfold chargeSourceAtFixedTemperature alphaTemperatureAtFixedSource
  rw [R]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr kp,Complex.ofReal_ne_zero.mpr gn,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero] <;> ring

end ThermalSourceMatrix

#print axioms ThermalSourceMatrix.inverse_correct
#print axioms ThermalSourceMatrix.thermal_source_nonzero_kernel_iff_singular
#print axioms ThermalSourceMatrix.maxwell_mixed_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
