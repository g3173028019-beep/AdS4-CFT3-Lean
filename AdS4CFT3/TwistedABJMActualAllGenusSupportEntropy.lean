import AdS4CFT3.TwistedABJMExplicitAllGenusOrbitCountBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # Explicit subleading all-genus active-support entropy

The actual 2N-dimensional symmetric quotient row count
has a polynomial degree budget 2N(k+2N)+1. For fixed k,
its logarithmic orbit count is O(N log N), subleading
against N sqrt N. This holds uniformly for arbitrary
rank-dependent nonzero balanced flavor parameters and
topological fugacities, since the degree estimate is
independent of their values.

For any balanced all-genus original weight assignment,
the exact absolute sum is between the largest orbital
modulus and the active count times that modulus.
Thus the gap between absolute pressure and maximal
orbital log modulus is subleading at the physical
N^{3/2} scale. This supplies no corresponding lower
bound for the complex signed index: its phase deficit
is an independent physical quantity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset Polynomial

def actualActiveOrbitCard(N k:ℕ)(τ:ℂ)(Y:Flavors):ℕ:=
  Nat.card (Quotient (activeWeylSetoid N k τ Y))

theorem actual_active_card_explicit_bound(N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    actualActiveOrbitCard N k τ Y≤(actualQuotientDegreeBudget N k)^(2*N):=by
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  unfold actualActiveOrbitCard
  rw [Nat.card_eq_fintype_card]
  exact actual_active_orbit_explicit_cardinality N k τ ny B

theorem actual_quotient_degree_budget_quadratic(N k:ℕ):
    (actualQuotientDegreeBudget N k:ℝ)≤(2*(k:ℝ)+5)*((N:ℝ)+1)^2:=by
  unfold actualQuotientDegreeBudget
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) N,Nat.cast_nonneg (α:=ℝ) k,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg (N:ℝ)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) N)]

theorem actual_degree_budget_log_bound(N k:ℕ):
    Real.log (actualQuotientDegreeBudget N k:ℝ)≤Real.log (2*(k:ℝ)+5)+2*Real.log ((N:ℝ)+1):=by
  have pos:0<(actualQuotientDegreeBudget N k:ℝ):=by unfold actualQuotientDegreeBudget;positivity
  have E:=Real.log_le_log pos (actual_quotient_degree_budget_quadratic N k)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at E
  exact E

theorem actual_active_entropy_log_bound(N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y):
    Real.log (↑(max 1 (actualActiveOrbitCard N k τ Y)):ℝ)≤2*(N:ℝ)*
      (Real.log (2*(k:ℝ)+5)+2*Real.log ((N:ℝ)+1)):=by
  have A:=actual_active_card_explicit_bound N k τ ny B
  have D:1≤actualQuotientDegreeBudget N k:=by unfold actualQuotientDegreeBudget;omega
  have F:max 1 (actualActiveOrbitCard N k τ Y)≤(actualQuotientDegreeBudget N k)^(2*N):=
    max_le (one_le_pow₀ D) A
  have F':(↑(max 1 (actualActiveOrbitCard N k τ Y)):ℝ)≤(actualQuotientDegreeBudget N k:ℝ)^(2*N):=by exact_mod_cast F
  have P:0<(↑(max 1 (actualActiveOrbitCard N k τ Y)):ℝ):=by positivity
  calc
    _≤Real.log ((actualQuotientDegreeBudget N k:ℝ)^(2*N)):=Real.log_le_log P F'
    _=2*(N:ℝ)*Real.log (actualQuotientDegreeBudget N k:ℝ):=by rw [Real.log_pow];push_cast;ring
    _≤_:=mul_le_mul_of_nonneg_left (actual_degree_budget_log_bound N k) (by positivity)

theorem actual_log_rank_plus_one_over_sqrt:
    Tendsto (fun N:ℕ=>Real.log ((N:ℝ)+1)/Real.sqrt N) atTop (𝓝 0):=by
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hz:Tendsto (fun N:ℕ=>Real.log (N:ℝ)/Real.sqrt N) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r:=1/(2:ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have e:=((tendsto_const_nhds (x:=Real.log 2)).div_atTop hs).add hz
  rw [add_zero] at e
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])) (Real.sqrt_nonneg _))) _ e
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  have hn:1≤(N:ℝ):=by exact_mod_cast H
  have hn0:0<(N:ℝ):=by exact_mod_cast H
  change Real.log ((N:ℝ)+1)/Real.sqrt N≤Real.log 2/Real.sqrt N+Real.log N/Real.sqrt N
  rw [←add_div,←Real.log_mul (by norm_num) hn0.ne']
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) (by positivity)

theorem actual_all_genus_active_entropy_subleading(k:ℕ)(τ:ℕ→ℂ)(Y:ℕ→Flavors)
    (ny:∀N a,Y N a≠0)(B:∀N,balanced (Y N)):
    Tendsto (fun N:ℕ=>Real.log (↑(max 1 (actualActiveOrbitCard N k (τ N) (Y N))):ℝ)/
      ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  have hs:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have E:=(((tendsto_const_nhds (x:=Real.log (2*(k:ℝ)+5))).div_atTop hs).add
      (actual_log_rank_plus_one_over_sqrt.const_mul 2)).const_mul 2
  simp only [mul_zero,add_zero] at E
  apply squeeze_zero' (.of_forall (fun N=>div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_left 1 (actualActiveOrbitCard N k (τ N) (Y N))))) (by positivity))) _ E
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N H
  have hn:0<(N:ℝ):=by exact_mod_cast H
  have hsN:0<Real.sqrt N:=Real.sqrt_pos_of_pos hn
  change Real.log (↑(max 1 (actualActiveOrbitCard N k (τ N) (Y N))):ℝ)/((N:ℝ)*Real.sqrt N)≤
    2*(Real.log (2*(k:ℝ)+5)/Real.sqrt N+2*(Real.log ((N:ℝ)+1)/Real.sqrt N))
  have A:=div_le_div_of_nonneg_right (actual_active_entropy_log_bound N k (τ N) (ny N) (B N)) (le_of_lt (mul_pos hn hsN))
  calc
    _≤_:=A
    _=_:=by field_simp [hn.ne',hsN.ne'] <;> ring

#print axioms actual_active_entropy_log_bound
#print axioms actual_all_genus_active_entropy_subleading
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
