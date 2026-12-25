import AdS4CFT3.D4FluxActualSingleFlavorPhysicalSelection
import AdS4CFT3.D4FluxHalfBPSFiniteRankTrace
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Finite-rank physical one-flavor Hilbert series from the actual basis

The true dimension of each homogeneous invariant polynomial sector
was proved by an explicit complete global Schur basis. The generating
function of these actual dimensions is therefore the *same* trace as
the independently derived radial filled-sea occupation calculation.
The fibrewise grouping is justified by summability and a literal
equivalence of dependent sum types, rather than changing the order of
a conditionally convergent series. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualSingleFlavorHilbertSeries
open D4FluxActualSingleFlavorFixedSector (Labels Sector actual_rank)
open D4FluxHalfBPSFermiSea (GNO boxes RCharge)
open D4FluxHalfBPSFiniteRankTrace (fugacity product)
def count (N k J:ℕ) (a:Fin 4):ℕ:=Module.finrank ℂ (Sector N k J a)
def labelEquiv (N:ℕ):(Σ J:ℕ,Labels N J)≃GNO N where
  toFun x:=x.2.val
  invFun m:=⟨boxes m,⟨m,rfl⟩⟩
  left_inv x:=by
    rcases x with ⟨J,⟨m,h⟩⟩;subst J;rfl
  right_inv _:=rfl
theorem grouped_sum {k:ℕ} (K:0<k) (t:ℝ) (T:0≤t) (S:t<1) (N:ℕ):
    HasSum (fun x:(ΣJ:ℕ,Labels N J)=>t^(k*x.1)) (product k t N):=by
  have H:=D4FluxHalfBPSFiniteRankTrace.sum k K t T S N
  have E:(fun x:(ΣJ:ℕ,Labels N J)=>t^(k*x.1))=
      (fugacity k t (N:=N))∘labelEquiv N:=by
    funext x
    change t^(k*x.1)=t^(k*boxes x.2.val)
    rw [x.2.property]
  rw [E,(labelEquiv N).hasSum_iff]
  exact H
theorem slice_sum {N k J:ℕ} [NeZero k] (a:Fin 4) (t:ℝ):
    (∑'m:Labels N J,t^(k*J))=(count N k J a:ℝ)*t^(k*J):=by
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count,actual_rank (N:=N) (k:=k) (J:=J) a]
theorem actual_series_summable {k:ℕ} [NeZero k] (t:ℝ) (T:0≤t) (S:t<1)
    (N:ℕ) (a:Fin 4):Summable (fun J:ℕ=>(count N k J a:ℝ)*t^(k*J)):=by
  have H:=grouped_sum (Nat.pos_of_ne_zero (NeZero.ne k)) t T S N
  have R:Summable (fun J:ℕ=>∑'m:Labels N J,t^(k*J)):=
    ((summable_sigma_of_nonneg (fun x:(ΣJ:ℕ,Labels N J)=>pow_nonneg T (k*x.1))).mp H.summable).2
  simpa only [slice_sum a t] using R
theorem actual_hilbert_series {k:ℕ} [NeZero k] (t:ℝ) (T:0≤t) (S:t<1)
    (N:ℕ) (a:Fin 4):
    (∑'J:ℕ,(count N k J a:ℝ)*t^(k*J))=
      ∏j∈Finset.range N,(1-t^(k*(j+1)))⁻¹:=by
  have H:=grouped_sum (Nat.pos_of_ne_zero (NeZero.ne k)) t T S N
  have E:=H.summable.tsum_sigma' (fun J=>Summable.of_finite)
  rw [H.tsum_eq] at E
  simpa only [slice_sum a t,product] using E.symm
end AdS4CFT3.D4FluxActualSingleFlavorHilbertSeries
#print axioms AdS4CFT3.D4FluxActualSingleFlavorHilbertSeries.actual_hilbert_series
