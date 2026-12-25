import AdS4CFT3.D4FluxBareCasimirMatching

/-! # Casimir index selection at common total GNO charge

The supersymmetric index tests more than the diagonal U(1) Gauss
constraint. At equal total flux the first possible nonmatching bare
power is two, not one; the bound is sharp at rank two. More generally
the absolute net charge difference lower bounds the shift, and its
parity equals the parity of the shift. These statements concern the
regulated prefactor only; charged letters can raise the first surviving
integrated-index coefficient. -/
namespace AdS4CFT3.D4FluxBareCasimirChargeGap
open Finset
open D4FluxBareCasimirCuts D4FluxBareCasimirMatching
def charge {N:ℕ} (a:Flux N):ℤ:=∑i,a i
theorem moment {N:ℕ} (a:Flux N) {L H:ℤ} (w:inWindow a L H):
    (∑t∈Finset.Ico L H,above a t)=charge a-(N:ℤ)*L := by
  unfold above;rw [Finset.sum_comm]
  have layer (i:Fin N):(∑t∈Finset.Ico L H,step t (a i))=a i-L:=by
    have qi:=resolve_abs (x:=L) (y:=a i) (L:=L) (H:=H) ⟨le_rfl,le_trans (w i).1 (w i).2⟩ (w i)
    rw [abs_of_nonpos (sub_nonpos.mpr (w i).1)] at qi
    have S: (∑ t∈Finset.Ico L H,(step t L-step t (a i))^2)=∑t∈Finset.Ico L H,step t (a i):=by
      apply Finset.sum_congr rfl;intro t ht
      have no:¬t<L:=not_lt.mpr (Finset.mem_Ico.mp ht).1
      by_cases e:t<a i <;>simp [step,no,e]
    omega
  simp [layer,Finset.sum_sub_distrib,charge]
theorem chargeCuts {N:ℕ} (a b:Flux N) {L H:ℤ} (u:inWindow a L H) (v:inWindow b L H):
    charge a-charge b=∑t∈Finset.Ico L H,(above a t-above b t):=by
  rw [Finset.sum_sub_distrib,moment a u,moment b v];ring
private theorem int_linear (z:ℤ): -z^2≤z ∧ z≤z^2:=by
  rcases le_or_gt 0 z with h|h
  · rcases eq_or_lt_of_le h with rfl|p
    · simp
    · have ge:1≤z:=by omega
      constructor <;>nlinarith [sq_nonneg z,mul_nonneg h (sub_nonneg.mpr ge)]
  · have le:z≤ -1:=by omega
    constructor <;>nlinarith [sq_nonneg z,mul_nonneg (neg_nonneg.mpr (le_of_lt h)) (sub_nonneg.mpr le)]
theorem bound {N:ℕ} (a b:Flux N):|charge a-charge b|≤epsilon a b := by
  obtain ⟨L,H,u,v⟩:=window a b
  rw [chargeCuts a b u v,identity a b u v,abs_le];unfold cuts
  constructor
  · rw [←Finset.sum_neg_distrib];exact Finset.sum_le_sum fun t _=>(int_linear (above a t-above b t)).1
  · exact Finset.sum_le_sum fun t _=>(int_linear (above a t-above b t)).2
private theorem square_parity (z:ℤ):2∣z^2-z := by
  by_cases h:2∣z
  · obtain ⟨c,rfl⟩:=h;exact ⟨2*c^2-c,by ring⟩
  · have h':2∣(z-1):=by omega
    obtain ⟨c,hc⟩:=h';exact ⟨z*c,by linear_combination z*hc⟩
theorem parity {N:ℕ} (a b:Flux N):2∣epsilon a b-(charge a-charge b) := by
  obtain ⟨L,H,u,v⟩:=window a b
  rw [chargeCuts a b u v,identity a b u v];unfold cuts
  rw [←Finset.sum_sub_distrib];exact Finset.dvd_sum fun _ _=>square_parity _
theorem trace_matched_gap {N:ℕ} {a b:Flux N} (total:charge a=charge b) (neq:¬matched a b):
    2≤epsilon a b := by
  have p:=parity a b
  have pos:=(positive_iff a b).2 neq
  rw [total,sub_self,sub_zero] at p;omega
theorem sharp_rank_two:charge (![2,0]:Flux 2)=charge (![1,1]:Flux 2) ∧
    epsilon (![2,0]:Flux 2) (![1,1]:Flux 2)=2 := by
  decide
end AdS4CFT3.D4FluxBareCasimirChargeGap
#print axioms AdS4CFT3.D4FluxBareCasimirChargeGap.trace_matched_gap
