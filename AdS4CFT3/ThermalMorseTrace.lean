import AdS4CFT3.ThermalMorseSlices

/-! Finite-area-density Gaussian phase at arbitrary Robin coupling.
Its two independently useful forms: the sum of H² Plancherel volumes
for each unstable Matsubara sheet, or the integral of the exact integer
staircase fixed by the Lorentzian pole. Units β=2π. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set MeasureTheory
noncomputable section

def sheetWeight (s κ:ℝ)(n:ℤ):ℝ→ℝ:=(Ioo (0:ℝ) (sliceCut s |(n:ℝ)| κ)).indicator plWeight
lemma sheet_integrable (s κ:ℝ)(n:ℤ):Integrable (sheetWeight s κ n):=
  (plWeight_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
lemma sheetWeight_index {s κ k:ℝ}(S:0<s)(U:s<1)(K:0<k)(n:ℤ):
    sheetWeight s κ n k=(if n∈morseModes s κ k then plWeight k else 0):=by
  have M: n∈morseModes s κ k ↔ k<sliceCut s |(n:ℝ)| κ:=
    ((morse_multiplicity S U K.le κ).1 n).trans (hess_slice S U K.le n)
  by_cases H:n∈morseModes s κ k
  · rw[ite_eq_left H,sheetWeight,Set.indicator_of_mem (show k∈Ioo 0 _ from ⟨K,M.mp H⟩)]
  · rw[ite_eq_right H,sheetWeight,Set.indicator_of_notMem (show k∉Ioo 0 (sliceCut s |(n:ℝ)| κ) from fun h=>H (M.mpr h.2))]
lemma sheet_phase {s ref κ k:ℝ}(S:0<s)(U:s<1)(K:0<k)(R:criticalRobin s<ref)(n:ℤ):
    plWeight k*modePhase s κ ref n k=Real.pi*sheetWeight s κ n k:=by
  rw[sheetWeight_index S U K n,modePhase,Complex.log_im]
  have Q:=reference_pos S U R n K.le
  by_cases M:n∈morseModes s κ k
  · rw[ite_eq_left M,Complex.arg_ofReal_of_neg (div_neg_of_neg_of_pos (((morse_multiplicity S U K.le κ).1 n).mp M) Q)];ring
  · rw[ite_eq_right M,Complex.arg_ofReal_of_nonneg (div_nonneg (not_lt.mp (mt ((morse_multiplicity S U K.le κ).1 n).mpr M)) Q.le)];ring
lemma sheet_volume {s:ℝ}(S:0<s)(U:s<1)(κ:ℝ)(n:ℤ):
    (∫k in Ioi (0:ℝ),sheetWeight s κ n k)=indexVol (sliceCut s |(n:ℝ)| κ):=by
  rw[sheetWeight,setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr Ioo_subset_Ioi_self,vol_Ioo (sliceCut_nonneg S U (abs_nonneg _) κ)]
lemma sheet_counted {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref)(κ:ℝ)(n:ℤ):
    (∫k in Ioi (0:ℝ),plWeight k*modePhase s κ ref n k)=Real.pi*indexVol (sliceCut s |(n:ℝ)| κ):=by
  calc _=∫k in Ioi (0:ℝ),Real.pi*sheetWeight s κ n k:=setIntegral_congr_fun measurableSet_Ioi (fun k K=>sheet_phase S U K R n)
       _=_:=by rw[integral_const_mul,sheet_volume S U]
lemma no_sheet {s κ:ℝ}(S:0<s)(U:s<1){n:ℤ}(N:n∉morseModes s κ 0):
    sliceCut s |(n:ℝ)| κ=0:=by
  apply sliceCut_closed S U (abs_nonneg _);apply not_lt.mp;intro H
  exact N ((mem_morseModes _ _ _ _).mpr ((rate_superlevel S U (le_refl (0:ℝ)) (abs_nonneg (n:ℝ))).mpr H))
lemma finite_phase {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref)(κ:ℝ):
    phaseTrace s κ ref=(∑n∈morseModes s κ 0,indexVol (sliceCut s |(n:ℝ)| κ))/4:=by
  unfold phaseTrace;rw[tsum_eq_sum (s:=morseModes s κ 0) (fun n N=>by rw[sheet_counted S U R κ n,no_sheet S U N];simp [indexVol])]
  simp_rw[sheet_counted S U R κ];rw[←Finset.mul_sum];field_simp[Real.pi_ne_zero] <;> ring
lemma morse_subset {s κ k:ℝ}(S:0<s)(U:s<1)(K:0≤k):morseModes s κ k⊆morseModes s κ 0:=by
  intro n N;exact (mem_morseModes _ _ _ _).mpr (((mem_morseModes _ _ _ _).mp N).trans_le (bandRate_anti S U κ K))
lemma sum_sheetWeight {s κ k:ℝ}(S:0<s)(U:s<1)(K:0<k):
    (∑n∈morseModes s κ 0,sheetWeight s κ n k)=plWeight k*((morseModes s κ k).card:ℝ):=by
  classical
  let A:=morseModes s κ 0;let C:=morseModes s κ k
  have E:A.filter (fun n=>n∈C)=C:=by ext n;simp only [Finset.mem_filter];exact and_iff_right_of_imp (fun h=>morse_subset S U K.le h)
  simp_rw[sheetWeight_index S U K]
  change (∑n∈A,if n∈C then plWeight k else 0)=_
  rw[←Finset.sum_filter,E,Finset.sum_const,nsmul_eq_mul];ring

/-- Complete thermal index at arbitrary coupling, not just the regime of
one unstable zero-frequency sheet. This counts quadratic Gaussian directions
per unit H² area, not negative eigenvalues with normalizable plane waves. -/
theorem all_coupling_phase {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref)(κ:ℝ):
    phaseTrace s κ ref=(∑n∈morseModes s κ 0,indexVol (sliceCut s |(n:ℝ)| κ))/4 ∧
    phaseTrace s κ ref=(∫k in Ioi (0:ℝ),plWeight k*((2*⌈bandRate s κ k⌉-1).toNat:ℝ))/4:=by
  have P:=finite_phase S U R κ;refine ⟨P,?_⟩;rw[P];congr 1
  simp_rw[←sheet_volume S U κ]
  rw[←integral_finsetSum _ (fun (n:ℤ) _=>(sheet_integrable s κ n).integrableOn)]
  apply setIntegral_congr_fun measurableSet_Ioi;intro k K;dsimp only
  rw[sum_sheetWeight S U (show 0<k from K),(morse_multiplicity S U (show 0<k from K).le κ).2]
#print axioms all_coupling_phase
end
end AdS4CFT3.Scalar.Thermal
