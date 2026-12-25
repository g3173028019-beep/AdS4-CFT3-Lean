import AdS4CFT3.D4FluxHalfBPSFermiSea
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Actual finite-rank protected half-BPS Fermi-sea trace

This trace sums over the half-BPS radial occupation configurations, not
all color-labeled assignments of monopole flux. Removing the minimum
GNO entry strips a rectangle of full height N. The remaining diagram
has at most N−1 rows and is independent of the removed multiplicity.
This bijection derives each geometric factor, summability and the
finite-rank answer ∏_{j=1}^N (1−t^{kj})⁻¹ for 0≤t<1. The trace uses
electric R-charge, which equals 2Δ in this restricted protected sector.
There is no assertion about signed cancellations in the full index. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSFiniteRankTrace
open D4FluxHalfBPSFermiSea (GNO Occupation boxes fill RCharge)
/-- Simultaneously add c units to every flux and insert the new minimum c. -/
def insert {N:ℕ} (c:ℕ) (m:GNO N):GNO (N+1):=by
  refine ⟨Fin.cons c (fun j=>c+m.val j),?_⟩
  intro i j h
  cases i using Fin.cases with
  | zero=>cases j using Fin.cases <;>simp
  | succ i=>cases j using Fin.cases with
    | zero=>simp at h
    | succ j=>simpa using Nat.add_le_add_left (m.property (Fin.succ_le_succ_iff.mp h)) c
def tail {N:ℕ} (u:GNO (N+1)):GNO N:=
  ⟨fun j=>u.val j.succ-u.val 0,fun _ _ h=>Nat.sub_le_sub_right (u.property (Fin.succ_le_succ_iff.mpr h)) _⟩
theorem tail_insert {N:ℕ} (c:ℕ) (m:GNO N):tail (insert c m)=m:=by
  apply Subtype.ext;funext j;simp [tail,insert]
theorem restore {N:ℕ} (u:GNO (N+1)):insert (u.val 0) (tail u)=u:=by
  apply Subtype.ext;funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>simp only [insert,tail,Fin.cons_succ];have H:=u.property (Fin.zero_le j.succ);omega
def strip (N:ℕ):ℕ×GNO N≃GNO (N+1) where
  toFun p:=insert p.1 p.2
  invFun u:=(u.val 0,tail u)
  left_inv p:=by rcases p with ⟨c,m⟩;apply Prod.ext; rfl; exact tail_insert c m
  right_inv:=restore
theorem rectangle {N:ℕ} (c:ℕ) (m:GNO N):boxes (insert c m)=(N+1)*c+boxes m := by
  simp [boxes,insert,Fin.sum_univ_succ,Finset.sum_add_distrib,Nat.add_mul];omega
/-- Filling the Fermi sea is a bijection, so the charge-sensitive trace can
be evaluated without constructing any Hilbert-space completion. -/
def fugacity (k:ℕ) (t:ℝ) {N:ℕ} (m:GNO N):ℝ:=t^(RCharge k m)
def product (k:ℕ) (t:ℝ) (N:ℕ):ℝ:=∏j∈Finset.range N,(1-t^(k*(j+1)))⁻¹
theorem split_weight (k:ℕ) (t:ℝ) {N:ℕ} (c:ℕ) (m:GNO N):
    fugacity k t (insert c m)=(t^(k*(N+1)))^c*fugacity k t m := by
  rw [fugacity,fugacity,RCharge,RCharge,rectangle,Nat.mul_add,←Nat.mul_assoc,pow_add,pow_mul]
theorem sum (k:ℕ) (K:0<k) (t:ℝ) (T:0≤t) (S:t<1) (N:ℕ):
    HasSum (fugacity k t (N:=N)) (product k t N) := by
  classical
  induction N with
  | zero=>
    let z:GNO 0:=⟨Fin.elim0,fun i=>Fin.elim0 i⟩
    have only (m:GNO 0):m=z:=Subtype.ext (funext fun i=>Fin.elim0 i)
    have A:HasSum (fugacity k t (N:=0)) (fugacity k t z):=hasSum_single z (fun m h=>(h (only m)).elim)
    simpa [fugacity,RCharge,boxes,product] using A
  | succ N IH=>
    let d:=k*(N+1)
    have D:0<d:=Nat.mul_pos K (Nat.succ_pos _)
    have G:=hasSum_geometric_of_lt_one (pow_nonneg T d) (pow_lt_one₀ T S D.ne')
    have B:=G.mul IH (G.summable.mul_of_nonneg IH.summable (fun c=>pow_nonneg (pow_nonneg T d) c)
      (fun m=>pow_nonneg T _))
    rw [←(strip N).hasSum_iff]
    simpa only [Function.comp_def,strip,Equiv.coe_fn_mk,split_weight,product,Finset.prod_range_succ,d,mul_comm] using B
/-- The radial oscillator trace, normalized by the *filled N-fermion sea*,
not by N independent unfixed oscillator vacua. -/
theorem oscillator (k:ℕ) (K:0<k) (t:ℝ) (T:0≤t) (S:t<1) (N:ℕ):
    (∑'u:Occupation N,t^(k*boxes (D4FluxHalfBPSFermiSea.unfill u)))=product k t N := by
  rw [←(D4FluxHalfBPSFermiSea.states N).tsum_eq]
  simpa [D4FluxHalfBPSFermiSea.states,D4FluxHalfBPSFermiSea.unfill_fill,fugacity,RCharge] using
    (sum k K t T S N).tsum_eq
end AdS4CFT3.D4FluxHalfBPSFiniteRankTrace
#print axioms AdS4CFT3.D4FluxHalfBPSFiniteRankTrace.oscillator
