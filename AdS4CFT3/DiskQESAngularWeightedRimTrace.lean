import AdS4CFT3.DiskQESAngularWeightedEnergyEndpoints

/-!
# Uniform physical log-radius trace for the actual noncompact correction

The weighted response's actual cubic rim asymptotic and closed
chart continuity imply a uniform height bound |u(t)|≤C t³.
Finite n/3n combinations therefore have the positive, uniform
physical inverse-radius trace required for the true z cutoff.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular

theorem weighted_small_rim_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    ∃b>0,∃C≥0,∀t∈Ioo (0:ℝ) b,|response n j t|≤C*t^3 := by
  have H:=(weighted_rim_cubic_height N S).norm
  have V:=H.eventually_lt_const (show ‖-toAxis n j 0/3‖<‖-toAxis n j 0/3‖+1 by linarith)
  obtain ⟨b,B,J⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp V
  refine ⟨b,B,‖-toAxis n j 0/3‖+1,by positivity,?_⟩
  intro t T
  have E:=J T
  change ‖response n j t/t^3‖<‖-toAxis n j 0/3‖+1 at E
  rw [norm_div,Real.norm_of_nonneg (pow_nonneg T.1.le _),Real.norm_eq_abs] at E
  exact ((div_lt_iff₀ (pow_pos T.1 _)).mp E).le

theorem weighted_uniform_cubic_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,|response n j t|≤K*t^3 := by
  obtain ⟨b,B,C,C0,L⟩:=weighted_small_rim_bound N S
  obtain ⟨D,Db⟩:=isCompact_Icc.exists_bound_of_continuousOn (weighted_response_closed_cont N S)
  let K:=max C (|D|/b^3)
  have K0:0≤K:=C0.trans (le_max_left _ _)
  refine ⟨K,K0,?_⟩
  intro t T
  rcases T.1.lt_or_eq with P|rfl
  · by_cases E:t<b
    · exact (L t ⟨P,E⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg T.1 _))
    · have A:b≤t:=le_of_not_gt E
      have V:0<b^3:=pow_pos B _
      have X:b^3≤t^3:=pow_le_pow_left₀ B.le A _
      calc
        |response n j t|≤D:=by simpa only [Real.norm_eq_abs] using Db t T
        _≤|D|:=le_abs_self _
        _=(|D|/b^3)*b^3:=by field_simp [V.ne']
        _≤(|D|/b^3)*t^3:=mul_le_mul_of_nonneg_left X (by positivity)
        _≤K*t^3:=mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg T.1 _)
  · simp [(response_endpoints N j).1]

theorem scaled_weighted_harmonic_bound {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (S : EndpointWeightedSource n j)
    (c : ℝ):
    ∃K≥0,∀t∈Icc (0:ℝ) 1,∀φ,|responseCombination c n j t φ|≤K*t^3 := by
  obtain ⟨A,A0,HA⟩:=weighted_uniform_cubic_bound N S
  refine ⟨|c| * A,by positivity,?_⟩
  intro t T φ
  unfold responseCombination;rw [abs_mul,abs_mul]
  calc
    _≤|c| * |response n j t| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
    _≤|c| * (A*t^3):=by rw [mul_one];exact mul_le_mul_of_nonneg_left (HA t T) (abs_nonneg _)
    _=_:=by ring

theorem weighted_corrected_uniform_bound {n : ℝ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (L : EndpointWeightedSource (3*n) l) (eps : ℝ):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,
      |responseCombination eps n j t φ+responseCombination (-eps^3) n k t φ+
        responseCombination (-eps^3) (3*n) l t φ|≤C*t^3 := by
  have N3:1<3*n:=by linarith
  obtain ⟨A,A0,HA⟩:=scaled_harmonic_uniform_bound N J eps
  obtain ⟨B,B0,HB⟩:=scaled_weighted_harmonic_bound N K (-eps^3)
  obtain ⟨D,D0,HD⟩:=scaled_weighted_harmonic_bound N3 L (-eps^3)
  exact ⟨A+B+D,by positivity,two_bound_add (add_nonneg A0 B0) D0 (two_bound_add A0 B0 HA HB) HD⟩

#print axioms weighted_corrected_uniform_bound
end AdS4CFT3.DiskQES.Angular
