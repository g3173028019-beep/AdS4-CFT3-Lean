import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Uniform coercivity from a positive definite real two-state energy Hessian

The physical state variables use the ordinary real product norm,
rather than an artificially introduced Hilbert metric. The bilinear
coordinate pairing is continuous with a uniform dual bound. Strict
positive definiteness therefore implies a uniform quadratic lower
bound, by the compact normalized state direction sphere. This is
the analytic input needed for a true local nonlinear free-energy
minimum, rather than just positivity along each fixed direction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

def statePairing (a b:ℝ×ℝ):ℝ:=a.1*b.1+a.2*b.2

theorem state_pairing_sub_left (a b v:ℝ×ℝ):
    statePairing (a-b) v=statePairing a v-statePairing b v:=by
  simp [statePairing];ring

theorem state_pairing_smul_left (a b:ℝ×ℝ) (c:ℝ):
    statePairing (c • a) b=c*statePairing a b:=by
  simp [statePairing,smul_eq_mul];ring

theorem state_pairing_smul_right (a b:ℝ×ℝ) (c:ℝ):
    statePairing a (c • b)=c*statePairing a b:=by
  simp [statePairing,smul_eq_mul];ring

theorem state_pairing_abs_bound (a b:ℝ×ℝ):
    |statePairing a b|≤2*‖a‖*‖b‖:=by
  have a1:|a.1|≤‖a‖:=by simp only [Prod.norm_def,Real.norm_eq_abs,le_max_iff];exact Or.inl le_rfl
  have a2:|a.2|≤‖a‖:=by simp only [Prod.norm_def,Real.norm_eq_abs,le_max_iff];exact Or.inr le_rfl
  have b1:|b.1|≤‖b‖:=by simp only [Prod.norm_def,Real.norm_eq_abs,le_max_iff];exact Or.inl le_rfl
  have b2:|b.2|≤‖b‖:=by simp only [Prod.norm_def,Real.norm_eq_abs,le_max_iff];exact Or.inr le_rfl
  unfold statePairing
  calc
    |a.1*b.1+a.2*b.2|≤|a.1*b.1|+|a.2*b.2|:=abs_add_le _ _
    _=|a.1| * |b.1| + |a.2| * |b.2|:=by rw [abs_mul,abs_mul]
    _≤‖a‖*‖b‖+‖a‖*‖b‖:=add_le_add
      (mul_le_mul a1 b1 (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul a2 b2 (abs_nonneg _) (norm_nonneg _))
    _=2*‖a‖*‖b‖:=by ring

theorem actual_positive_quadratic_coercivity
    (H:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (pos:∀v:ℝ×ℝ,v≠0→0<statePairing (H v) v):
    ∃c:ℝ,0<c∧∀v:ℝ×ℝ,c*‖v‖^2≤statePairing (H v) v:=by
  let K:=Metric.sphere (0:ℝ×ℝ) 1
  let q:=fun v:ℝ×ℝ=>statePairing (H v) v
  have K0:((1,0):ℝ×ℝ)∈K:=by simp [K,Metric.mem_sphere,dist_eq_norm,Prod.norm_def]
  have Kc:IsCompact K:=isCompact_sphere _ _
  have qc:Continuous q:=by unfold q statePairing;fun_prop
  obtain ⟨w,hw,hm⟩:=Kc.exists_isMinOn ⟨_,K0⟩ qc.continuousOn
  have wn:‖w‖=1:=by simpa [K,Metric.mem_sphere,dist_eq_norm] using hw
  have wz:w≠0:=by intro e;rw [e,norm_zero] at wn;norm_num at wn
  refine ⟨q w,pos w wz,?_⟩
  intro v
  by_cases hz:v=0
  · simp [hz,q,statePairing]
  let u:=(‖v‖⁻¹:ℝ) • v
  have vp:0<‖v‖:=norm_pos_iff.mpr hz
  have un:‖u‖=1:=by
    change ‖(‖v‖⁻¹:ℝ) • v‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr vp.le),inv_mul_cancel₀ vp.ne']
  have hu:u∈K:=by simpa [K,Metric.mem_sphere,dist_eq_norm] using un
  have m: q w≤q u:=hm hu
  have eq:q u=(‖v‖⁻¹)^2*q v:=by
    unfold q u
    rw [map_smul,state_pairing_smul_left,state_pairing_smul_right]
    ring
  rw [eq] at m
  have E:=mul_le_mul_of_nonneg_right m (sq_nonneg ‖v‖)
  change q w*‖v‖^2≤q v
  have e:(‖v‖⁻¹)^2*q v*‖v‖^2=q v:=by field_simp [vp.ne']
  rwa [e] at E

#print axioms actual_positive_quadratic_coercivity
end AdS4CFT3.Scalar.Thermal.Homogeneous
