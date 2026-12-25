import AdS4CFT3.TwistedABJMRegularQuotientRootOpennessCore
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-! # Regularity is open in the actual symmetric coefficient chart
Near a given monic coefficient tuple all characteristic roots
stay in a common bounded ball by Cauchy's estimate. If quotient
regularity nevertheless failed arbitrarily nearby, realize all
nearby characteristic polynomials by their full root tuples, take
a compact subsequence, and recover the base coefficient tuple in
the limit. Its root realization is necessarily distinct, nonzero
and matter-regular, contradicting the strict finite conditions.
This proof needs no choice of a continuous ordered labeling. -/
noncomputable section
open scoped Classical Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Polynomial
variable {N:ℕ}

theorem realization_bounded_near_coefficients(c₀ c z:CoeffPoint N)(E:coefficientMap z=c)
    (near:‖c-c₀‖<1):
    ‖z‖≤max 1 ((N:ℝ)*(‖c₀‖+1)):=by
  let M:=‖c₀‖+1
  have mp:0≤M:=by dsimp [M];positivity
  obtain ⟨L,U⟩:=coefficient_neighborhood_root_bound c₀ c near
  have P:monicCoefficientPoly (lowerTuple c)=characteristic (lowerTuple z):=by rw [←E,coefficientMap_lower_characteristic]
  have Q:monicCoefficientPoly (upperTuple c)=characteristic (upperTuple z):=by rw [←E,coefficientMap_upper_characteristic]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro (i|j)
  · exact monic_root_bound (lowerTuple c) mp L (by rw [P];exact characteristic_at_root _ _)
  · exact monic_root_bound (upperTuple c) mp U (by rw [Q];exact characteristic_at_root _ _)

theorem quotientRootRegular_neighborhood {Y₀:Flavors}{c₀:CoeffPoint N}
    (H:quotientRootRegular Y₀ c₀):
    ∃ε:ℝ,0<ε∧∀(Y:Flavors)(c:CoeffPoint N),‖Y-Y₀‖<ε→‖c-c₀‖<ε→quotientRootRegular Y c:=by
  by_contra! Bad
  have chooseSeq(n:ℕ):∃(Y:Flavors)(c:CoeffPoint N),‖Y-Y₀‖<min 1 (1/((n:ℝ)+1))∧
      ‖c-c₀‖<min 1 (1/((n:ℝ)+1))∧¬quotientRootRegular Y c:=
    Bad (min 1 (1/((n:ℝ)+1))) (lt_min (by norm_num) (by positivity))
  choose Y c nearY nearC failed using chooseSeq
  choose z E using fun n=>coefficientMap_surjective N (c n)
  have HY:Tendsto Y atTop (𝓝 Y₀):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>(nearY n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have HC:Tendsto c atTop (𝓝 c₀):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>(nearC n).le.trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  let M:=max 1 ((N:ℝ)*(‖c₀‖+1))
  have bound(n:ℕ):z n∈Metric.closedBall 0 M:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact realization_bounded_near_coefficients c₀ (c n) (z n) (E n)
      ((nearC n).trans_le (min_le_left _ _))
  obtain ⟨z₀,hz,φ,mono,HZ⟩:=(isCompact_closedBall (0:CoeffPoint N) M).tendsto_subseq bound
  have CE:Tendsto (fun n=>coefficientMap (z (φ n))) atTop (𝓝 (coefficientMap z₀)):=
    (coefficient_map_contDiff N).continuous.continuousAt.tendsto.comp HZ
  have actual:coefficientMap z₀=c₀:=by
    apply tendsto_nhds_unique CE
    exact (HC.comp mono.tendsto_atTop).congr' (.of_forall (fun n=>(E (φ n)).symm))
  obtain ⟨X,Z,R⟩:=any_realization_of_regular_quotient actual H
  have eventually:=actual_root_regularity_eventually (Y∘φ) (z∘φ)
    (HY.comp mono.tendsto_atTop) HZ X Z R
  have G:∀ᶠn in atTop,quotientRootRegular (Y (φ n)) (c (φ n)):=by
    filter_upwards [eventually] with n h
    have Q:=original_regular_root_quotientRegular h.1 h.2.1 h.2.2
    change quotientRootRegular (Y (φ n)) (coefficientMap (z (φ n))) at Q
    rw [E (φ n)] at Q
    exact Q
  obtain ⟨n,Rg⟩:=G.exists
  exact failed (φ n) Rg

#print axioms quotientRootRegular_neighborhood
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
