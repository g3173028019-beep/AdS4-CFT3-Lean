import AdS4CFT3.M2FIRankTwoMomentTower
import AdS4CFT3.M2FIRankTwoClosedColorFlow
import AdS4CFT3.M2FIRankTwoCubicWickWords
/-! # Exact two-polarization, finite-FI, rank-two protected multi-trace pairings
This combines the actual center-phase Cartan integral with the closed
color-path Wick expansion. Cycle types of the two permutations encode
arbitrary products of traces at the two opposite null polarizations.
All connected and disconnected color contractions are retained; this
is not a result for general real-time or unprotected observables. -/
noncomputable section
namespace AdS4CFT3.M2FIRankTwo
open AdS4CFT3.MassGas Oscillatory QuantumGas M2FIRankTwoColorFlow
open Real MeasureTheory Filter Set Finset
open scoped Topology
def realFactor (j:ℕ)(ζ:ℝ):ℝ:=
  ((2*(j:ℝ)+1)^2+4*ζ^2)/((2*(j:ℝ)+2)*(2*j+3))
def exactGap (m:ℕ)(ζ:ℝ):ℝ:=∏j∈range m,realFactor j ζ

theorem factor_positive (j:ℕ)(ζ:ℝ):0<realFactor j ζ:=by unfold realFactor;positivity

theorem all_normalized_moments (m:ℕ)(ζ:ℝ):normalizedGap m ζ=(exactGap m ζ:ℂ):=by
  induction m with
  | zero=>simpa [exactGap] using tower_base ζ
  | succ m ih=>
    have h:=physical_gap_tower m ζ
    rw [ih] at h;rw [exactGap,Finset.prod_range_succ,Complex.ofReal_mul,realFactor]
    have n₁:(2*(m:ℂ)+2)≠0:=by exact_mod_cast (show 2*(m:ℝ)+2≠0 by positivity)
    have n₂:(2*(m:ℂ)+3)≠0:=by exact_mod_cast (show 2*(m:ℝ)+3≠0 by positivity)
    push_cast;field_simp [n₁,n₂];unfold exactGap at h
    push_cast at h
    linear_combination h

theorem gap_moments_positive (m:ℕ)(ζ:ℝ):0<(normalizedGap m ζ).re:=by
  rw [all_normalized_moments,Complex.ofReal_re]
  exact prod_pos (fun j _=>factor_positive j ζ)

theorem physical_polynomial_average {I:Type*}(ζ:ℝ)(s:Finset I)(k:I→ℕ)(a:I→ℝ)(F:ℝ→ℝ)
    (key:∀t,F t=∑j∈s,a j*gapMoment (k j) t):
    insert ζ F/partition 1 2 (2*ζ)=∑j∈s,(a j:ℂ)*normalizedGap (k j) ζ:=by
  let entry(j:I)(x:Vec 2):ℂ:=twist (-ζ) x*(minor 1 x:ℂ)*(gapMoment (k j) (gap x):ℂ)
  have hi(j:I):Integrable (entry j):=integrable_bounded_probe ζ (gapMoment (k j))
    (gapMoment_cont _) (gapMoment_bounded _)
  have expand(x:Vec 2):twist (-ζ) x*(minor 1 x:ℂ)*(F (gap x):ℂ)=∑j∈s,(a j:ℂ)*entry j x:=by
    rw [key];push_cast;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;unfold entry;ring
  unfold insert; simp_rw [expand,integral_finsetSum s (fun j _=>(hi j).const_mul (a j:ℂ)),
    integral_const_mul,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro j _
  unfold normalizedGap physicalIntegral insert entry;ring

theorem gap_power_identity (m:ℕ)(t:ℝ):(1-tanh t^2)^m=gapMoment m t:=by
  have h:=hyperbolic_unit t
  rw [show 1-tanh t^2=(sech t)^2 by linarith,←pow_mul];rfl

def pairedObservable {n:ℕ}(s t:Equiv.Perm (Fin n))(ζ:ℝ):ℂ:=
  insert ζ (fun u=>pairedWords s t (tanh u)/(2:ℝ)^n)/partition 1 2 (2*ζ)

theorem all_closed_trace_pairings {n:ℕ}(s t:Equiv.Perm (Fin n))(ζ:ℝ):
    pairedObservable s t ζ=∑m∈range (n/2+1),
      ((multiplicity s t m:ℂ)/(2:ℂ)^n)*(exactGap m ζ:ℂ):=by
  let a(m:ℕ):ℝ:=(multiplicity s t m:ℝ)/(2:ℝ)^n
  have h(u:ℝ):pairedWords s t (tanh u)/(2:ℝ)^n=∑m∈range (n/2+1),a m*gapMoment m u:=by
    rw [grouped_gaussian_terms,Finset.sum_div]
    apply Finset.sum_congr rfl;intro m _;rw [gap_power_identity];unfold a;ring
  have result:=physical_polynomial_average ζ (range (n/2+1)) id a _ h
  unfold pairedObservable;rw [result];apply Finset.sum_congr rfl;intro m _
  simp [a,all_normalized_moments]

theorem positive_real_pairing {n:ℕ}(s t:Equiv.Perm (Fin n))(ζ:ℝ):
    ∃r:ℝ,0<r ∧ pairedObservable s t ζ=r:=by
  let w(m:ℕ):ℝ:=(multiplicity s t m:ℝ)/(2:ℝ)^n*exactGap m ζ
  refine ⟨∑m∈range (n/2+1),w m,?_,?_⟩
  · apply Finset.sum_pos'
    · intro m _;unfold w;apply mul_nonneg (by positivity)
      exact (prod_pos (fun j _=>factor_positive j ζ)).le
    · refine ⟨0,mem_range.mpr (by omega),?_⟩
      unfold w exactGap
      have h:0<(multiplicity s t 0:ℝ):=by exact_mod_cast has_constant_contractions s t
      simp only [Finset.range_zero,Finset.prod_empty,mul_one]
      exact div_pos h (by positivity)
  · rw [all_closed_trace_pairings];push_cast
    apply Finset.sum_congr rfl;intro m _;unfold w;push_cast;rfl

/-- Independent microscopic FI check of the CP48 twisted-trace prediction
for the *unsubtracted* rank-two cubic single trace. -/
theorem actual_cubic_two_point (ζ:ℝ):
    insert ζ M2FIRankTwoCubic.cubicInsertion/partition 1 2 (2*ζ)=
      15/8+(3/2:ℂ)*(ζ:ℂ)^2:=by
  let k:Fin 2→ℕ:=fun i=>i.val
  let a:Fin 2→ℝ:=![12/8,18/8]
  have key(t:ℝ):M2FIRankTwoCubic.cubicInsertion t=∑i:Fin 2,a i*gapMoment (k i) t:=by
    rw [M2FIRankTwoCubic.physical_cubic_kernel,Fin.sum_univ_two]
    norm_num [a,k,gapMoment,sech];ring
  have measured:=physical_polynomial_average ζ (univ:Finset (Fin 2)) k a _ key
  rw [measured,Fin.sum_univ_two]
  norm_num [a,k,tower_base,first_physical_gap];ring

#print axioms all_closed_trace_pairings
#print axioms actual_cubic_two_point
end AdS4CFT3.M2FIRankTwo
