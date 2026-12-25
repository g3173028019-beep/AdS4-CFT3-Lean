import AdS4CFT3.D4FluxActualBargmannTraceGramLeadingDegree
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Actual all-rank Gaussian multitrace Wick limit

The checked rank polynomial of any actual finite multitrace
Gram matrix has degree bounded by the lesser word length.
Evaluation divided by the appropriate rank power converges
to its top coefficient, by a finite reversed polynomial
in the inverse rank (continuous at zero). At equal lengths
this gives the full label-compatible permutation contraction
factor times each row factorial. For different lengths the
larger word-length power gives zero. These statements concern
the specified diagonal Gaussian oscillator model, not the
full interacting ABJM CFT at strong coupling. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualBargmannTraceWickLimit
open Polynomial Filter
open scoped Topology
open D4FluxActualUniversalTraceCollisionRelations (Letter)
open D4FluxActualMultiflavorResidualRing (trace)
open D4FluxActualBargmannPolynomialGram (gram)
open D4FluxActualBargmannDistinctPacketGram (matchingCount)
open D4FluxActualBargmannTraceWordContractions (rowFact)
open D4FluxActualBargmannAllRankTraceGram (traceGramPoly all_rank_trace_gram)
open D4FluxActualBargmannTraceGramLeadingDegree (degree_bound leading_Wick_coefficient)
variable {k m n:ℕ}
def inversePolynomial (p:ℂ[X]) (b:ℕ) (z:ℂ):ℂ:=
  ∑j∈Finset.range (b+1),p.coeff j*z^(b-j)
theorem inverse_at_zero (p:ℂ[X]) (b:ℕ):inversePolynomial p b 0=p.coeff b:=by
  unfold inversePolynomial
  rw [Finset.sum_eq_single b]
  · simp
  · intro j hj hne
    have H:0<b-j:=by have E:=Finset.mem_range.mp hj;omega
    simp [zero_pow H.ne']
  · simp
theorem inverse_continuous (p:ℂ[X]) (b:ℕ):Continuous (inversePolynomial p b):=by
  unfold inversePolynomial
  exact continuous_finsetSum _ (fun j _=>continuous_const.mul (continuous_id.pow _))
theorem inverse_evaluation (p:ℂ[X]) (b:ℕ) (h:p.natDegree≤b) {z:ℂ} (hz:z≠0):
    p.eval z/z^b=inversePolynomial p b z⁻¹:=by
  rw [p.eval_eq_sum_range' (by omega: p.natDegree<b+1),inversePolynomial,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have H:j≤b:=by have E:=Finset.mem_range.mp hj;omega
  have E:z^b=z^j*z^(b-j):=by rw [←pow_add,Nat.add_sub_of_le H]
  rw [E,inv_pow]
  field_simp [hz]
theorem polynomial_rate (p:ℂ[X]) (b:ℕ) (h:p.natDegree≤b):
    Tendsto (fun N:ℕ=>p.eval (N:ℂ)/(N:ℂ)^b) atTop (𝓝 (p.coeff b)):=by
  have E: Tendsto (fun N:ℕ=>inversePolynomial p b ((N:ℂ)⁻¹)) atTop (𝓝 (inversePolynomial p b 0)):=
    (inverse_continuous p b).continuousAt.tendsto.comp tendsto_inv_atTop_nhds_zero_nat
  rw [inverse_at_zero] at E
  apply E.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  exact (inverse_evaluation p b h (by exact_mod_cast (show N≠0 by omega))).symm
def rate (b:ℕ) (v:Fin m→Letter k) (w:Fin n→Letter k) (N:ℕ):ℂ:=
  gram (N:=N) (∏j:Fin m,trace (v j).val) (∏j:Fin n,trace (w j).val)/(N:ℂ)^b
theorem actual_rate (b:ℕ) (v:Fin m→Letter k) (w:Fin n→Letter k) (h:min m n≤b):
    Tendsto (rate b v w) atTop (𝓝 ((traceGramPoly v w).coeff b)):=by
  have E:=polynomial_rate (traceGramPoly v w) b ((degree_bound v w).trans h)
  unfold rate
  simp_rw [all_rank_trace_gram] at E
  exact E
theorem actual_Wick_limit (v w:Fin m→Letter k):
    Tendsto (rate m v w) atTop
      (𝓝 ((matchingCount v w:ℂ)*(∏j:Fin m,(rowFact (v j).val:ℂ)))):=by
  have E:=actual_rate m v w (by simp)
  rwa [leading_Wick_coefficient] at E
theorem different_length_vanish (v:Fin m→Letter k) (w:Fin n→Letter k) (h:m≠n):
    Tendsto (rate (max m n) v w) atTop (𝓝 0):=by
  have E:=actual_rate (max m n) v w (by omega)
  have J:(traceGramPoly v w).natDegree<max m n:=(degree_bound v w).trans_lt (by omega)
  rwa [coeff_eq_zero_of_natDegree_lt J] at E
end AdS4CFT3.D4FluxActualBargmannTraceWickLimit
#print axioms AdS4CFT3.D4FluxActualBargmannTraceWickLimit.actual_Wick_limit
