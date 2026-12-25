import AdS4CFT3.MellinMixedKKDetectorTomography
/-!
# Finite-twist error budget for continuum tomography

A convergence theorem at each fixed jet order need not justify using an
increasing jet order at the same time as the twist grows. Here the finite
reconstruction is stable with cost at most 3^N times the maximum input
jet error. Thus a quantitative diagonal condition is sufficient. With
only fixed-order limits, the iterated (twist first) limit is still valid.
These statements make the missing CFT input explicit rather than identifying
two independently variable limits by fiat.
-/
namespace AdS4CFT3.MellinMixedKKTomographyStability
open Real Finset Filter
open scoped Topology unitInterval
open MellinMixedKKOpticalPositivity (upper)
open MellinMixedKKDetectorTomography
open MellinMixedKKInwardJets (jet)
noncomputable section

/-- One upper difference uses two moments, so errors can grow by a
factor of two per difference. This allows nonpositive measured inputs. -/
theorem upper_error {c d:ℕ→ℝ} (r k:ℕ) {ε:ℝ}
    (H:∀j,j≤k+r→|c j-d j|≤ε) :
    |upper c r k-upper d r k|≤2^r*ε := by
  induction r generalizing k with
  | zero => simpa [upper] using H k (by omega)
  | succ r ih =>
    rw [upper,upper]
    have L:=ih k (fun j hj=>H j (by omega))
    have R:=ih (k+1) (fun j hj=>H j (by omega))
    have v:=abs_sub_le (upper c r k-upper d r k) 0 (upper c r (k+1)-upper d r (k+1))
    simp only [sub_zero,zero_sub,abs_neg] at v
    rw [show (upper c r k - upper c r (k+1)) - (upper d r k - upper d r (k+1))=
       (upper c r k-upper d r k)-(upper c r (k+1)-upper d r (k+1)) by ring,pow_succ]
    linarith

theorem weight_error {c d:ℕ→ℝ} {N k:ℕ} (hk:k≤N) {ε:ℝ}
    (H:∀j,j≤N→|c j-d j|≤ε) :
    |mass c N k-mass d N k| ≤ (N.choose k:ℝ)*2^(N-k)*ε := by
  unfold mass;rw [←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (upper_error _ _ (fun j hj=>H j (by omega))) (by positivity)

theorem amplification (N:ℕ) :
    ∑k:Fin (N+1),(N.choose k:ℝ)*2^(N-k.val) = (3:ℝ)^N := by
  rw [Fin.sum_univ_eq_sum_range (fun k=>(N.choose k:ℝ)*2^(N-k))]
  have E:=add_pow (1:ℝ) 2 N
  rw [show (1:ℝ)+2=3 by norm_num] at E
  simp only [one_pow,one_mul] at E
  simpa only [mul_comm] using E.symm

/-- Explicit dependence on maximum jet error, resolution, and detector
norm. This is a sufficient error bound, not a claim of optimal conditioning. -/
theorem detector_error {c d:ℕ→ℝ} (N:ℕ) (F:C(I,ℝ)) {ε:ℝ}
    (H:∀j,j≤N→|c j-d j|≤ε) :
    |observe c N F-observe d N F|≤‖F‖*(3:ℝ)^N*ε := by
  unfold observe;rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑k:Fin (N+1),|mass c N k*F (bernstein.z k)-mass d N k*F (bernstein.z k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑k:Fin (N+1),((N.choose k:ℝ)*2^(N-k.val))*ε*‖F‖ := by
      apply sum_le_sum;intro k hk
      rw [←sub_mul,abs_mul]
      apply mul_le_mul (weight_error k.is_le H) (by exact F.norm_coe_le_norm _) (abs_nonneg _) _
      have ep : 0≤ε := (abs_nonneg _).trans (H 0 (Nat.zero_le _))
      positivity
    _ = _ := by rw [←sum_mul,←sum_mul,amplification];ring

/-- A sufficient simultaneous large-twist/large-resolution condition.
The input is a numerical or exact sequence of *separately extracted* finite
CFT jets. The condition is not proved for the full CFT in this module. -/
theorem diagonal {data:ℕ→ℕ→ℝ} {N:ℕ→ℕ} {ε:ℕ→ℝ} (F:C(I,ℝ))
    (hN:Tendsto N atTop atTop)
    (budget:∀ᶠ m in atTop,∀j,j≤N m→|data m j-jet j|≤ε m)
    (rate:Tendsto (fun m=>(3:ℝ)^(N m)*ε m) atTop (𝓝 0)) :
    Tendsto (fun m=>observe (data m) (N m) F) atTop (𝓝 (physical F)) := by
  have top:Tendsto (fun m=>‖F‖*(3:ℝ)^(N m)*ε m) atTop (𝓝 0):=by
    simpa only [mul_assoc,mul_zero] using rate.const_mul ‖F‖
  have small:Tendsto (fun m=>observe (data m) (N m) F-observe jet (N m) F) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    · exact .of_forall fun _=>abs_nonneg _
    · exact budget.mono fun m hm=>detector_error (N m) F hm
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using small.add ((tomography F).comp hN)

theorem upper_at_fixed {data:ℕ→ℕ→ℝ} {c:ℕ→ℝ} (k r:ℕ)
    (H:∀j,j≤k+r→Tendsto (fun m=>data m j) atTop (𝓝 (c j))) :
    Tendsto (fun m=>upper (data m) r k) atTop (𝓝 (upper c r k)) := by
  induction r generalizing k with
  | zero =>exact H k (by omega)
  | succ r ih =>
    exact (ih k (fun j hj=>H j (by omega))).sub (ih (k+1) (fun j hj=>H j (by omega)))

/-- The fixed-resolution measurement requires no bound uniform in r.
This order of quantifiers is the one licensed by fixed-row CFT limits. -/
theorem twist_first {data:ℕ→ℕ→ℝ} {c:ℕ→ℝ} (N:ℕ) (F:C(I,ℝ))
    (H:∀j,j≤N→Tendsto (fun m=>data m j) atTop (𝓝 (c j))) :
    Tendsto (fun m=>observe (data m) N F) atTop (𝓝 (observe c N F)) := by
  unfold observe mass
  apply tendsto_finsetSum;intro k hk
  exact ((upper_at_fixed k (N-k) (fun j hj=>H j (by have:=k.isLt;omega))).const_mul (N.choose k:ℝ)).mul_const _

theorem two_stage {data:ℕ→ℕ→ℝ} (F:C(I,ℝ))
    (allRows:∀j,Tendsto (fun m=>data m j) atTop (𝓝 (jet j))) :
    (∀N,Tendsto (fun m=>observe (data m) N F) atTop (𝓝 (observe jet N F))) ∧
      Tendsto (fun N=>observe jet N F) atTop (𝓝 (physical F)) :=
  ⟨fun N=>twist_first N F (fun j _=>allRows j),tomography F⟩

#print axioms diagonal
#print axioms two_stage
end
end AdS4CFT3.MellinMixedKKTomographyStability
