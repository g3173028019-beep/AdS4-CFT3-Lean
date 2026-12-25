import AdS4CFT3.M2ActualProtectedSchurRank
import AdS4CFT3.D4FluxActualSingleFlavorHilbertSeries

/-! # Exact Hilbert series of the actual finite-N measured protected trace quotient

The newly verified measured Schur basis gives exactly the
ordinary level-one finite-rank polynomial sector rank.
Transport the already verified absolutely summable Hilbert
series from that sector to the actual localized radical
quotient. This is a genuine all-degree, all-rank result
for the specified opposite-null highest-weight sector.
The degree variable is the actual polynomial trace degree;
no equality of angular and localized inner products.
-/
noncomputable section
namespace AdS4CFT3.M2ActualProtectedTraceHilbertSeries
open M2AllRankTraceGram (RealizedProtected)
open M2ActualProtectedSchurRank (measuredFlavorEquiv)
open D4FluxActualSingleFlavorFixedSector (Sector)
open D4FluxActualSingleFlavorHilbertSeries (count actual_hilbert_series actual_series_summable)

theorem measured_rank_eq_classical_sector (N n:ℕ) (a:Fin 4):
    Module.finrank ℂ (RealizedProtected N n)=Module.finrank ℂ (Sector N 1 n a):=
  (measuredFlavorEquiv N n a).finrank_eq

theorem actual_measured_trace_series_summable (N:ℕ) (t:ℝ) (T:0≤t) (S:t<1):
    Summable (fun n:ℕ=>(Module.finrank ℂ (RealizedProtected N n):ℝ)*t^n):=by
  have H:=actual_series_summable (k:=1) t T S N 0
  simpa only [count,←measured_rank_eq_classical_sector N _ 0,one_mul] using H

theorem actual_measured_trace_hilbert_series (N:ℕ) (t:ℝ) (T:0≤t) (S:t<1):
    (∑'n:ℕ,(Module.finrank ℂ (RealizedProtected N n):ℝ)*t^n)=
      ∏j∈Finset.range N,(1-t^(j+1))⁻¹:=by
  have H:=actual_hilbert_series (k:=1) t T S N 0
  simpa only [count,←measured_rank_eq_classical_sector N _ 0,one_mul] using H

end M2ActualProtectedTraceHilbertSeries
#print axioms AdS4CFT3.M2ActualProtectedTraceHilbertSeries.actual_measured_trace_hilbert_series
