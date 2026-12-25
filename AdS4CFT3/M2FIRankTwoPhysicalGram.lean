import AdS4CFT3.M2FIRankTwoTraceInventory
import AdS4CFT3.M2FIRankTwoLocalizedMultitrace
/-! # Positivity and the exact radical of the true real-FI two-point pairing
This is positivity for arbitrary complex linear combinations of closed
null-polarized rank-two traces, not just positivity of every entry.
The localization density itself is oscillatory away from zero FI; after
Wick contraction the finite inventory weights have a separate positive
spectral expression. Rank, radical and operator identities are thus
independent of the real FI source in this sector. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2FIRankTwo
open Finset M2FIRankTwoColorFlow
variable {n:ℕ}
abbrev TraceType (n:ℕ):=Equiv.Perm (Fin n)

def normWeight (u:Kind n)(ζ:ℝ):ℝ:=
  (wickFactor (wholeCounts u):ℝ)/(2:ℝ)^n*exactGap (crossings u) ζ

theorem normWeight_pos (u:Kind n)(ζ:ℝ):0<normWeight u ζ:=by
  have hf:0<wickFactor (wholeCounts u):=prod_pos (fun _ _=>Nat.factorial_pos _)
  unfold normWeight exactGap
  apply mul_pos (div_pos (by exact_mod_cast hf) (by positivity))
  exact prod_pos (fun j _=>factor_positive j ζ)

theorem no_colorings_past_support (s:TraceType n)(u:Kind n)(excess:n/2<crossings u):
    traceCoefficient s u=0:=by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro x _ iden
  have e:=key_crossings s x
  have bound:=crossing_bound s x
  rw [iden] at e;omega

theorem physical_inventory_gram (s t:TraceType n)(ζ:ℝ):
    pairedObservable s t ζ=∑u:Kind n,(normWeight u ζ:ℂ)*(traceCoefficient s u:ℂ)*(traceCoefficient t u:ℂ):=by
  rw [all_closed_trace_pairings]
  have h(m:ℕ): (multiplicity s t m:ℂ)/(2:ℂ)^n*(exactGap m ζ:ℂ)=
      ∑u:Kind n,if crossings u=m then
        (normWeight u ζ:ℂ)*(traceCoefficient s u:ℂ)*(traceCoefficient t u:ℂ) else 0:=by
    rw [occupation_factorization,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro u _
    by_cases hm:crossings u=m
    · simp only [hm,if_true,Nat.cast_mul];unfold normWeight;rw [hm];push_cast;ring
    · simp [hm]
  simp_rw [h];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  by_cases hm:crossings u<n/2+1
  · simp [hm]
  · have z:=no_colorings_past_support s u (by omega);simp [z]

def coefficientVector (a:TraceType n→ℂ)(u:Kind n):ℂ:=∑s:TraceType n,a s*(traceCoefficient s u:ℂ)
def pairing (a b:TraceType n→ℂ)(ζ:ℝ):ℂ:=
  ∑s:TraceType n,∑t:TraceType n,star (a s)*b t*pairedObservable s t ζ

theorem protected_gram_factor (a b:TraceType n→ℂ)(ζ:ℝ):
    pairing a b ζ=∑u:Kind n,(normWeight u ζ:ℂ)*star (coefficientVector a u)*coefficientVector b u:=by
  let f(s t:TraceType n)(u:Kind n):ℂ:=star (a s)*b t*
    ((normWeight u ζ:ℂ)*(traceCoefficient s u:ℂ)*(traceCoefficient t u:ℂ))
  calc
    _=∑s:TraceType n,∑t:TraceType n,∑u:Kind n,f s t u:=by
      unfold pairing;simp_rw [physical_inventory_gram,Finset.mul_sum];rfl
    _=∑s:TraceType n,∑u:Kind n,∑t:TraceType n,f s t u:=by
      apply Finset.sum_congr rfl;intro s _;exact Finset.sum_comm
    _=∑u:Kind n,∑s:TraceType n,∑t:TraceType n,f s t u:=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro u _
      rw [Finset.sum_comm (s:=univ (α:=TraceType n)) (t:=univ (α:=TraceType n))]
      simp only [coefficientVector,star_sum,star_mul',star_natCast,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl;intro t _;apply Finset.sum_congr rfl;intro s _;unfold f;ring

theorem true_diagonal_form (a:TraceType n→ℂ)(ζ:ℝ):
    pairing a a ζ=((∑u:Kind n,normWeight u ζ*Complex.normSq (coefficientVector a u):ℝ):ℂ):=by
  rw [protected_gram_factor,Complex.ofReal_sum];apply Finset.sum_congr rfl;intro u _
  rw [Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,starRingEnd_apply];ring

theorem exact_physical_radical (a:TraceType n→ℂ)(ζ:ℝ):
    pairing a a ζ=0 ↔ ∀u:Kind n,coefficientVector a u=0:=by
  rw [true_diagonal_form,Complex.ofReal_eq_zero]
  have h(u:Kind n):0≤normWeight u ζ*Complex.normSq (coefficientVector a u):=
    mul_nonneg (normWeight_pos _ _).le (Complex.normSq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun u _=>h u)]
  constructor
  · intro v u;have e:=v u (mem_univ u)
    exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (normWeight_pos u ζ).ne')
  · intro v u _;rw [v,Complex.normSq_zero,mul_zero]

theorem physical_gram_nonnegative (a:TraceType n→ℂ)(ζ:ℝ):0≤(pairing a a ζ).re:=by
  rw [true_diagonal_form,Complex.ofReal_re]
  exact sum_nonneg (fun u _=>mul_nonneg (normWeight_pos u ζ).le (Complex.normSq_nonneg _))

theorem nonzero_state_positive (a:TraceType n→ℂ)(ζ:ℝ)(nonzero:∃u:Kind n,coefficientVector a u≠0):
    0<(pairing a a ζ).re:=by
  rw [true_diagonal_form,Complex.ofReal_re]
  apply sum_pos' (fun u _=>mul_nonneg (normWeight_pos u ζ).le (Complex.normSq_nonneg _))
  obtain ⟨u,h⟩:=nonzero
  exact ⟨u,mem_univ u,mul_pos (normWeight_pos u ζ) (Complex.normSq_pos.mpr h)⟩

#print axioms protected_gram_factor
#print axioms exact_physical_radical
#print axioms nonzero_state_positive
end AdS4CFT3.M2FIRankTwo
