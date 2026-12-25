import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

/-!
# Thermodynamic linear state Hessian from a real two-control response

The genuine homogeneous static response naturally
uses (a,J) at the horizon. With physical entropy
variation δS=σ J and α=a α_a+J α_J, the state
map (δS,δα) is invertible when α_a≠0. The physical
energy work covector is (δT,N δj), where σ and N
are the thermodynamic normalization factors. The
actual radial reciprocity gives
    σ t_a=N(α_a j_J−α_J j_a).
This exactly symmetrizes the local state response
matrix, and gives its determinant in terms of the
canonical source determinant. No thermodynamic
stability assertion is made without the actual
signs of this Hessian and nonlinear-family context.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

structure RealStaticStateResponse where
  ta : ℝ
  tJ : ℝ
  ja : ℝ
  jJ : ℝ
  αa : ℝ
  αJ : ℝ
  σ : ℝ
  N : ℝ

namespace RealStaticStateResponse
variable (M:RealStaticStateResponse)
def det : ℝ:=M.ta*M.jJ-M.tJ*M.ja
def entropy (J:ℝ):ℝ:=M.σ*J
def alpha (a J:ℝ):ℝ:=M.αa*a+M.αJ*J
def temp (a J:ℝ):ℝ:=M.ta*a+M.tJ*J
def source (a J:ℝ):ℝ:=M.ja*a+M.jJ*J
def Jstate (S:ℝ):ℝ:=S/M.σ
def astate (S α:ℝ):ℝ:=(α-M.αJ*M.Jstate S)/M.αa
def hSS : ℝ:=(M.tJ-M.ta*M.αJ/M.αa)/M.σ
def hSα : ℝ:=M.ta/M.αa
def hαS : ℝ:=M.N*(M.jJ-M.ja*M.αJ/M.αa)/M.σ
def hαα : ℝ:=M.N*M.ja/M.αa

theorem state_inverse_correct (sn:M.σ≠0) (an:M.αa≠0) (S α:ℝ):
    M.entropy (M.Jstate S)=S∧M.alpha (M.astate S α) (M.Jstate S)=α:=by
  constructor
  · unfold entropy Jstate
    field_simp [sn]
  · unfold alpha astate Jstate
    field_simp [sn,an]
    ring

theorem state_temperature_response (sn:M.σ≠0) (an:M.αa≠0) (S α:ℝ):
    M.temp (M.astate S α) (M.Jstate S)=M.hSS*S+M.hSα*α:=by
  unfold temp astate Jstate hSS hSα
  field_simp [sn,an]
  ring

theorem state_source_response (sn:M.σ≠0) (an:M.αa≠0) (S α:ℝ):
    M.N*M.source (M.astate S α) (M.Jstate S)=M.hαS*S+M.hαα*α:=by
  unfold source astate Jstate hαS hαα
  field_simp [sn,an]
  ring

theorem state_hessian_symmetric (sn:M.σ≠0) (an:M.αa≠0)
    (R:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja)):
    M.hSα=M.hαS:=by
  unfold hSα hαS
  field_simp [sn,an]
  linear_combination R

theorem state_hessian_det (sn:M.σ≠0) (an:M.αa≠0):
    M.hSS*M.hαα-M.hSα*M.hαS= -M.N*M.det/(M.σ*M.αa):=by
  unfold hSS hSα hαS hαα det
  field_simp [sn,an]
  ring

def quadratic (S α:ℝ):ℝ:=M.hSS*S^2+(M.hSα+M.hαS)*S*α+M.hαα*α^2

theorem quadratic_completed_square (sym:M.hSα=M.hαS) (an:M.hαα≠0) (S α:ℝ):
    M.quadratic S α=M.hαα*(α+M.hSα/M.hαα*S)^2+
      (M.hSS*M.hαα-M.hSα*M.hαS)/M.hαα*S^2:=by
  unfold quadratic
  rw [←sym]
  field_simp [an]
  ring

theorem positive_quadratic_iff (sym:M.hSα=M.hαS):
    (∀S α:ℝ,S≠0∨α≠0→0<M.quadratic S α)↔
      0<M.hαα∧0<M.hSS*M.hαα-M.hSα*M.hαS:=by
  constructor
  · intro P
    have ap:0<M.hαα:=by simpa [quadratic] using P 0 1 (Or.inr one_ne_zero)
    have ep:=P 1 (-M.hSα/M.hαα) (Or.inl one_ne_zero)
    rw [M.quadratic_completed_square sym ap.ne'] at ep
    have Z: -M.hSα/M.hαα+M.hSα/M.hαα*(1:ℝ)=0:=by ring
    rw [Z] at ep
    simp only [zero_pow (by norm_num:2≠0),mul_zero,one_pow,mul_one,zero_add] at ep
    exact ⟨ap,by simpa only [zero_mul] using (lt_div_iff₀ ap).mp ep⟩
  · rintro ⟨ap,dp⟩ S α nz
    rw [M.quadratic_completed_square sym ap.ne']
    by_cases h:S=0
    · have an:α≠0:=nz.resolve_left (by simp [h])
      simpa [h] using mul_pos ap (sq_pos_of_ne_zero an)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ap.le (sq_nonneg _))
        (mul_pos (div_pos dp ap) (sq_pos_of_ne_zero h))

theorem actual_state_positive_iff_signs (sn:M.σ≠0) (an:M.αa≠0)
    (R:M.σ*M.ta=M.N*(M.αa*M.jJ-M.αJ*M.ja)):
    (∀S α:ℝ,S≠0∨α≠0→0<M.quadratic S α)↔
      0<M.N*M.ja/M.αa∧0< -M.N*M.det/(M.σ*M.αa):=by
  rw [M.positive_quadratic_iff (M.state_hessian_symmetric sn an R),M.state_hessian_det sn an]
  rfl

end RealStaticStateResponse

#print axioms RealStaticStateResponse.state_hessian_symmetric
#print axioms RealStaticStateResponse.actual_state_positive_iff_signs
end AdS4CFT3.Scalar.Thermal.Homogeneous
