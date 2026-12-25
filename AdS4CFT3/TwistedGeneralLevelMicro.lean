import AdS4CFT3.TwistedGeneralLevelSampling
import AdS4CFT3.TwistedVacuumMicroCells
/-! Physical microscopic bins are still of width at most one after the
general-level rescaling. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Set
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def levelMicroTag {N:ℕ}(K:ℕ)(R:ℝ)(w:Point N)(i:Fin N):Option (Fin (microCount N)):=
  if |levelRadialX K w i|≤R then chartBin (micro_pos N) (levelRadialX K w i) else none
theorem level_micro_all {N K:ℕ}{w:Point N}{R:ℝ}(rr:R<Λ)(i:Fin N):
    (levelMicroTag K R w i).isSome=true ↔ |levelRadialX K w i|≤R:=by
  unfold levelMicroTag;split_ifs with h
  · have ix:levelRadialX K w i∈Set.Ico (-Λ) Λ:=by have e:=abs_le.mp h;exact ⟨by linarith [e.1],by linarith [e.2]⟩
    simp [chartBin,ix,h]
  · simp [h]
theorem level_micro_cell {N K:ℕ}{w:Point N}{R:ℝ}{k:Fin (microCount N)}{i:Fin N}(hi:i∈binFiber (levelMicroTag K R w) (some k)):
    |levelRadialX K w i|≤R ∧ levelRadialX K w i∈Set.Icc (binBase k) (binBase k+binWidth (microCount N)):=by
  have h:levelMicroTag K R w i=some k:=(mem_filter.mp hi).2
  unfold levelMicroTag at h;split_ifs at h with e
  · exact ⟨e,chart_inside (micro_pos N) h⟩
theorem level_micro_physical_dist {N K:ℕ}(kp:0<K){w:Point N}(hN:0<N){R:ℝ}{k:Fin (microCount N)}{i j:Fin N}
    (hi:i∈binFiber (levelMicroTag K R w) (some k))(hj:j∈binFiber (levelMicroTag K R w) (some k)):|rpart w i-rpart w j|≤1:=by
  have a:=(level_micro_cell hi).2;have b:=(level_micro_cell hj).2
  have kr:0<(K:ℝ):=by exact_mod_cast kp
  have p:0<levelWidth K N:=by unfold levelWidth;positivity
  have sk:1≤sqrt (K:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast kp)
  have width:levelWidth K N≤sqrt (N:ℝ):=by unfold levelWidth;exact div_le_self (sqrt_nonneg _) sk
  have mp:0<(microCount N:ℝ):=by exact_mod_cast micro_pos N
  have q:|levelRadialX K w i-levelRadialX K w j|≤binWidth (microCount N):=by apply abs_le.mpr;constructor <;>linarith [a.1,a.2,b.1,b.2]
  unfold levelRadialX at q;rw [←sub_div,abs_div,abs_of_pos p,div_le_iff₀ p] at q
  apply q.trans;unfold binWidth;rw [div_mul_eq_mul_div,div_le_iff₀ mp,one_mul];exact (mul_le_mul_of_nonneg_left width (by positivity [L_pos])).trans (micro_bounds N).1
theorem level_micro_sum {N K:ℕ}{w:Point N}{R:ℝ}(rr:R<Λ)(f:Fin N→ℝ):
    (∑k:Fin (microCount N),∑i∈binFiber (levelMicroTag K R w) (some k),f i)=∑i,if |levelRadialX K w i|≤R then f i else 0:=by
  let q:=levelMicroTag K R w
  let g:=fun i=>if |levelRadialX K w i|≤R then f i else 0
  have E:=split_bins q g
  have zo(i:Fin N)(hi:i∈binFiber q none):g i=0:=by
    have h:q i=none:=(mem_filter.mp hi).2
    have n:¬ |levelRadialX K w i|≤R:=fun z=>by have I:=(level_micro_all rr i).mpr z;change (q i).isSome=true at I;simp [h] at I
    simp [g,n]
  have zi(k:Fin (microCount N))(i:Fin N)(hi:i∈binFiber q (some k)):g i=f i:=by simp [g,(level_micro_cell hi).1]
  have rep(k:Fin (microCount N)):(∑i∈binFiber q (some k),g i)=∑i∈binFiber q (some k),f i:=sum_congr rfl (fun i hi=>zi k i hi)
  rw [sum_eq_zero (fun i hi=>zo i hi),zero_add] at E;simp_rw [rep] at E;exact E

#print axioms level_micro_physical_dist
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
