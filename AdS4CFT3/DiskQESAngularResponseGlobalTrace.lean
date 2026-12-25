import AdS4CFT3.DiskQESAngularSmoothResponseRim
import AdS4CFT3.DiskQESNonradialPhysicalCutoff

/-!
# Global uniform physical rim trace for finite harmonic QES combinations

The actual normalized Green response is continuous on the closed
depth interval with both anchors and has a genuine cubic UV
bound. Compactness controls the remainder of the hemisphere.
This gives a uniform O(t³) bound on every finite harmonic sum,
irrespective of its angle. Exponentiating the log-radius yields
the uniform positive O(t²) inverse-radius trace in the actual
physical level-set regulator theorem.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open RoughCutoff

theorem response_continuous_closed {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    ContinuousOn (response n j) (Icc (0:ℝ) 1) := by
  obtain ⟨A,B⟩:=physical_anchors N S
  obtain ⟨E,F⟩:=response_endpoints N j
  intro t T
  rcases T.1.lt_or_eq with T0|rfl
  · rcases T.2.lt_or_eq with T1|rfl
    · exact (response_deriv n S ⟨T0,T1⟩).continuousAt.continuousWithinAt
    · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Iic 1 from fun _ X=>X.2)
      apply continuousWithinAt_Iio_iff_Iic.mp
      change Tendsto _ _ (𝓝 (response n j 1))
      rwa [F]
  · apply ContinuousWithinAt.mono _ (show Icc (0:ℝ) 1⊆Ici 0 from fun _ X=>X.1)
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto _ _ (𝓝 (response n j 0));rwa [E]

theorem response_uniform_cubic_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,|response n j t|≤K*t^3 := by
  obtain ⟨b,B,C,C0,L⟩:=response_small_rim_bound N S
  obtain ⟨D,Db⟩:=isCompact_Icc.exists_bound_of_continuousOn (response_continuous_closed N S)
  let K := max C (|D|/b^3)
  have K0 : 0≤K:=C0.trans (le_max_left _ _)
  refine ⟨K,K0,?_⟩
  intro t T
  rcases T.1.lt_or_eq with P|rfl
  · by_cases E:t<b
    · exact (L t ⟨P,E⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg T.1 _))
    · have A: b≤t:=le_of_not_gt E
      have V:0<b^3:=pow_pos B _
      have X:b^3≤t^3:=pow_le_pow_left₀ B.le A _
      calc
        |response n j t|≤D:=by simpa only [Real.norm_eq_abs] using Db t T
        _≤|D|:=le_abs_self _
        _=(|D|/b^3)*b^3:=by field_simp [V.ne']
        _≤(|D|/b^3)*t^3:=mul_le_mul_of_nonneg_left X (by positivity)
        _≤K*t^3:=mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg T.1 _)
  · simp [(response_endpoints N j).1]

def responseCombination (c : ℝ) (n : ℝ) (j : ℝ→ℝ) (t φ : ℝ) :=
  c*response n j t*cos (n*φ)

theorem scaled_harmonic_uniform_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : InteriorSource j)
    (c : ℝ):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,∀φ,|responseCombination c n j t φ|≤K*t^3 := by
  obtain ⟨A,A0,HA⟩:=response_uniform_cubic_bound N S
  refine ⟨|c| * A,by positivity,?_⟩
  intro t T φ
  unfold responseCombination;rw [abs_mul,abs_mul]
  calc
    _≤|c| *|response n j t| *1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
    _≤|c| *(A*t^3):=by rw [mul_one];exact mul_le_mul_of_nonneg_left (HA t T) (abs_nonneg _)
    _=_:=by ring

theorem two_bound_add {f g : ℝ→ℝ→ℝ} {a b : ℝ} (A : 0≤a) (B : 0≤b)
    (F : ∀t∈Icc (0:ℝ) 1,∀φ,|f t φ|≤a*t^3) (G : ∀t∈Icc (0:ℝ) 1,∀φ,|g t φ|≤b*t^3):
    ∀t∈Icc (0:ℝ) 1,∀φ,|f t φ+g t φ|≤(a+b)*t^3 := by
  intro t T φ;have H:=(abs_add_le (f t φ) (g t φ)).trans (add_le_add (F t T φ) (G t T φ))
  linarith only [H]

theorem corrected_response_uniform_bound {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (L : InteriorSource l) (eps : ℝ):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,
      |responseCombination eps n j t φ+responseCombination (-eps^3) n k t φ+
        responseCombination (-eps^3) (3*n) l t φ|≤C*t^3 := by
  have N3:1<3*n:=by linarith
  obtain ⟨A,A0,HA⟩:=scaled_harmonic_uniform_bound N J eps
  obtain ⟨B,B0,HB⟩:=scaled_harmonic_uniform_bound N K (-eps^3)
  obtain ⟨D,D0,HD⟩:=scaled_harmonic_uniform_bound N3 L (-eps^3)
  exact ⟨A+B+D,by positivity,two_bound_add (add_nonneg A0 B0) D0 (two_bound_add A0 B0 HA HB) HD⟩

theorem uniform_log_radius_trace {h : ℝ×ℝ→ℝ} {C : ℝ} (C0 : 0≤C)
    (B : ∀t∈Icc (0:ℝ) 1,∀φ,|h (t,φ)|≤C*t^3):
    ∀φ,Trace (Harmonic.inverseRadiusRay h φ) 1 (exp (-C)) (exp C) (exp C*C) := by
  intro φ
  constructor
  · exact exp_pos _
  · exact ⟨by rw [←exp_zero];exact exp_le_exp.mpr (neg_nonpos.mpr C0),
      by rw [←exp_zero];exact exp_le_exp.mpr C0⟩
  · positivity
  · intro t T
    have A:= B t (Ioc_subset_Icc_self T) φ
    have V : t^3≤1:=pow_le_one₀ T.1.le T.2
    have E:|h (t,φ)|≤C:=(A.trans (by nlinarith only [mul_le_mul_of_nonneg_left V C0]))
    obtain ⟨L,U⟩:=abs_le.mp E
    unfold Harmonic.inverseRadiusRay
    exact ⟨exp_le_exp.mpr (by linarith),exp_le_exp.mpr (by linarith)⟩
  · intro t T
    have H:=B t (Ioc_subset_Icc_self T) φ
    have V: t^3≤t^2:=by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr T.2)]
    have W: t^3≤1:=pow_le_one₀ T.1.le T.2
    have E:|h (t,φ)|≤C:=H.trans (by nlinarith only [mul_le_mul_of_nonneg_left W C0])
    have A : |exp (-h (t,φ))-1|≤exp C*|h (t,φ)| := by
      have Xn : -h (t,φ)∈Icc (-C) C := by
        have B:=abs_le.mp E;exact ⟨by linarith only [B.2],by linarith only [B.1]⟩
      have Z : (0:ℝ)∈Icc (-C) C:=⟨neg_nonpos.mpr C0,C0⟩
      have R:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=exp)
        (fun t _=>(hasDerivAt_exp t).differentiableAt)
        (fun t T=>by rw [(hasDerivAt_exp t).deriv,Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr T.2)
        (convex_Icc (-C) C) Z Xn
      simpa only [Real.norm_eq_abs,exp_zero,sub_zero,abs_neg] using R
    unfold Harmonic.inverseRadiusRay
    calc
      _≤exp C*|h (t,φ)|:=A
      _≤exp C*(C*t^3):=mul_le_mul_of_nonneg_left H (exp_nonneg _)
      _≤(exp C*C)*t^2:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_left V (by positivity)

#print axioms response_uniform_cubic_bound
#print axioms uniform_log_radius_trace
end AdS4CFT3.DiskQES.Angular
