import AdS4CFT3.ThermalHairHomogeneousStaticThermalResponseAlgebra

/-!
# Complex two-control Robin critical algebra with exact thermal reciprocity

The true physical BF response columns and independent
temperature columns determine a family of real-Robin
source matrices. The canonical determinant is affine
in κ. The fixed-radius and canonical critical values
are generically distinct; an exact reciprocity
coefficient fixes their separation in terms of the
square of the scalar/charge BF determinant. Degenerate
denominators are deliberately excluded from the
corresponding critical-value statements.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous

structure ThermalRobinControls where
  ta : ℂ
  tJ : ℂ
  αa : ℂ
  βa : ℂ
  αJ : ℂ
  βJ : ℂ

namespace ThermalRobinControls
variable (M:ThermalRobinControls)
def sourceScalar (κ:ℂ):ℂ:=κ*M.αa-M.βa
def sourceCharge (κ:ℂ):ℂ:=κ*M.αJ-M.βJ
def matrix (κ:ℂ):ThermalSourceMatrix:=⟨M.ta,M.tJ,M.sourceScalar κ,M.sourceCharge κ,M.αa,M.αJ⟩
def dirDet:ℂ:=M.ta*M.αJ-M.tJ*M.αa
def responseDet:ℂ:=M.ta*M.βJ-M.tJ*M.βa
def W:ℂ:=M.βa*M.αJ-M.αa*M.βJ
def canonicalCritical:ℂ:=M.responseDet/M.dirDet
def constrainedCritical:ℂ:=M.βa/M.αa

theorem det_affine (κ:ℂ):(M.matrix κ).det=κ*M.dirDet-M.responseDet:=by
  unfold matrix ThermalSourceMatrix.det sourceScalar sourceCharge dirDet responseDet
  ring

theorem constrained_zero_iff (an:M.αa≠0) (κ:ℂ):
    M.sourceScalar κ=0↔κ=M.constrainedCritical:=by
  unfold sourceScalar constrainedCritical
  rw [sub_eq_zero]
  exact (eq_div_iff an).symm

theorem canonical_zero_iff (dn:M.dirDet≠0) (κ:ℂ):
    (M.matrix κ).det=0↔κ=M.canonicalCritical:=by
  rw [M.det_affine,sub_eq_zero]
  exact (eq_div_iff dn).symm

theorem reciprocity_source_pair (κ:ℂ):
    M.αa*M.sourceCharge κ-M.αJ*M.sourceScalar κ=M.W:=by
  unfold sourceCharge sourceScalar W
  ring

theorem critical_difference (an:M.αa≠0) (dn:M.dirDet≠0) {c:ℂ} (R:M.ta=c*M.W):
    M.canonicalCritical-M.constrainedCritical= -c*M.W^2/(M.αa*M.dirDet):=by
  unfold canonicalCritical constrainedCritical
  field_simp [an,dn]
  unfold responseDet dirDet W
  unfold W at R
  rw [R]
  ring

theorem critical_equal_iff (an:M.αa≠0) (dn:M.dirDet≠0) {c:ℂ} (cn:c≠0) (R:M.ta=c*M.W):
    M.canonicalCritical=M.constrainedCritical↔M.W=0:=by
  rw [←sub_eq_zero,M.critical_difference an dn R,div_eq_zero_iff]
  constructor
  · rintro h
    have e:=h.resolve_right (mul_ne_zero an dn)
    by_contra wn
    exact pow_ne_zero 2 wn ((mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr cn))
  · intro z
    left
    rw [z,zero_pow (by norm_num:2≠0),mul_zero]

theorem canonical_det_on_constrained_zero {κ c:ℂ} (R:M.ta=c*M.W) (Z:M.sourceScalar κ=0):
    (M.matrix κ).det=c*M.αa*(M.sourceCharge κ)^2:=by
  have E:=M.reciprocity_source_pair κ
  rw [Z,mul_zero,sub_zero] at E
  unfold matrix ThermalSourceMatrix.det
  rw [Z,mul_zero,sub_zero,R,←E]
  ring

theorem canonical_all_couplings_iff_coefficient_zero (dn:M.dirDet=0):
    (∀κ:ℂ,(M.matrix κ).det=0)↔M.responseDet=0:=by
  constructor
  · intro h
    have e:=h 0
    rw [M.det_affine,zero_mul,zero_sub,neg_eq_zero] at e
    exact e
  · intro z κ
    rw [M.det_affine,dn,z,mul_zero,sub_self]

theorem canonical_no_coupling_when_dirichlet_degenerate (dn:M.dirDet=0)
    (rn:M.responseDet≠0) (κ:ℂ):
    (M.matrix κ).det≠0:=by
  rw [M.det_affine,dn,mul_zero,zero_sub,neg_ne_zero]
  exact rn

end ThermalRobinControls

#print axioms ThermalRobinControls.critical_equal_iff
#print axioms ThermalRobinControls.canonical_det_on_constrained_zero
end AdS4CFT3.Scalar.Thermal.Homogeneous
