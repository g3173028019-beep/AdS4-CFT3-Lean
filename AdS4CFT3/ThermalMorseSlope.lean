import AdS4CFT3.ThermalMorseBackground

/-! Explicit positive tangent of the previously open sheets as the
coupling parameter δ=θ_N−κ increases across the Nth threshold. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def sheetTangent (s g κ:ℝ):ℝ:=let p:=sliceCut s g κ;-(plWeight p)/deriv (sliceSymbol s g) p
def thresholdTangent (s:ℝ)(N:ℕ):ℝ:=(∑n∈Finset.Ioo (-(N:ℤ)) (N:ℤ),sheetTangent s |(n:ℝ)| (matEdge s N))/4
lemma cut_deriv {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(H:κ<matEdge s g):
    HasDerivAt (sliceCut s g) (deriv (sliceSymbol s g) (sliceCut s g κ))⁻¹ κ:=by
  let p:=sliceCut s g κ;have P:0<p:=(sliceCut_spec S U G H).1;have E:sliceSymbol s g p=κ:=(sliceCut_spec S U G H).2
  have i:=(sliceCut_analytic S U G H).differentiableAt.hasDerivAt
  have d:=(sliceSymbol_analytic S U G p).differentiableAt.hasDerivAt
  have J:=i.comp_of_eq p d E.symm
  have Eq:id =ᶠ[𝓝 p] (sliceCut s g ∘ sliceSymbol s g):=by
    filter_upwards [Ioi_mem_nhds P] with q Q;exact (cut_left_inverse S U G Q).symm
  have T:=((J.congr_of_eventuallyEq Eq).unique (hasDerivAt_id p))
  apply i.congr_deriv;change deriv (sliceCut s g) κ=(deriv (sliceSymbol s g) p)⁻¹
  have Z:= (sliceSymbol_deriv_neg S U G P).ne
  rw[←one_div,eq_div_iff Z];exact T
lemma sheetTangent_pos {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(H:κ<matEdge s g):0<sheetTangent s g κ:=by
  have P:0<sliceCut s g κ:=(sliceCut_spec S U G H).1
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (plWeight_pos P)) (sliceSymbol_deriv_neg S U G P)
lemma old_sheet_deriv {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(H:κ<matEdge s g):
    HasDerivAt (fun δ:ℝ=>indexVol (sliceCut s g (κ-δ))) (sheetTangent s g κ) 0:=by
  have D:=((indexVol_d _).comp κ (cut_deriv S U G H)).comp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_sub κ) (sub_zero κ).symm
  apply D.congr_deriv;unfold sheetTangent;ring
theorem threshold_tangent {s:ℝ}(S:0<s)(U:s<1){N:ℕ}(N0:0<N):
    0<thresholdTangent s N ∧ HasDerivAt (onsetBase s N) (thresholdTangent s N) 0:=by
  let I:=Finset.Ioo (-(N:ℤ)) (N:ℤ)
  have P:0<(N:ℤ):=by exact_mod_cast N0
  have F:∀n∈I,0<sheetTangent s |(n:ℝ)| (matEdge s N):=fun n M=>sheetTangent_pos S U (abs_nonneg _) (older_open S U M)
  refine ⟨div_pos (Finset.sum_pos F ⟨0,Finset.mem_Ioo.mpr ⟨by linarith,P⟩⟩) (by norm_num),?_⟩
  exact (HasDerivAt.fun_sum (u:=I) (fun n M=>old_sheet_deriv S U (abs_nonneg (n:ℝ)) (older_open S U M))).div_const 4
lemma old_only {s ref κ:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref)(j:ℕ)
    (L:matEdge s (j+1)≤κ)(H:κ<matEdge s j):
    phaseTrace s κ ref=lowerSheets s (j+1) κ:=by
  rw[finite_phase S U R κ,matWindow S U j L H,lowerSheets]
  have I:Finset.Icc (-(j:ℤ)) (j:ℤ)=Finset.Ioo (-((j+1:ℕ):ℤ)) ((j+1:ℕ):ℤ):=by
    ext n;simp only[Finset.mem_Icc,Finset.mem_Ioo,Nat.cast_succ];omega
  rw[I]
lemma onset_equal_zero {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N):
    onsetPhase s ref N 0=onsetBase s N 0:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero N0.ne'
  unfold onsetPhase onsetBase;rw[sub_zero,Nat.cast_succ];exact old_only S U R j le_rfl (sub_pos.mp (matEdge_gap S U j))
lemma onset_left {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N):
    onsetPhase s ref N =ᶠ[𝓝[<]0] onsetBase s N:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero N0.ne'
  have D:=matEdge_gap S U j
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr D)] with δ V
  unfold onsetPhase onsetBase;rw[Nat.cast_succ];exact old_only S U R j (by linarith [V.2]) (by linarith [V.1])
#print axioms threshold_tangent
end
end AdS4CFT3.Scalar.Thermal
