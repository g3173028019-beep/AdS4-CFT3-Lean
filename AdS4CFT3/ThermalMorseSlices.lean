import AdS4CFT3.ThermalIndexOnset
import Mathlib.Data.Int.Interval

/-! Relating the actual Lorentzian unstable pole to the complete negative
Euclidean Matsubara spectrum, including every secondary threshold. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def morseModes (s κ k:ℝ):Finset ℤ:=let g:=bandRate s κ k;Finset.Ioo (-⌈g⌉) ⌈g⌉
def matEdge (s g:ℝ):ℝ:=euclidRobin s 0 g
def sliceCut (s g κ:ℝ):ℝ:=open Classical in if H:∃q:ℝ,0<q ∧ euclidRobin s q g=κ then H.choose else 0
def sliceAmp (s g:ℝ):ℝ:=1/(24*(-edgeBend s g)^(3/2:ℝ))

theorem negative_mode_iff {s k:ℝ}(S:0<s)(U:s<1)(K:0≤k)(κ:ℝ)(n:ℤ):
    thermalHess s κ n k<0 ↔ |(n:ℝ)|<bandRate s κ k:=by
  rw[thermalHess,sub_neg];exact (rate_superlevel S U K (abs_nonneg _)).symm
lemma mem_morseModes (s κ k:ℝ)(n:ℤ):n∈morseModes s κ k ↔ |(n:ℝ)|<bandRate s κ k:=by
  unfold morseModes;simp only[Finset.mem_Ioo,abs_lt];constructor
  · rintro ⟨A,B⟩;exact ⟨by have H:=Int.lt_ceil.mp (show -n<⌈bandRate s κ k⌉ by omega);rw[Int.cast_neg] at H;linarith,Int.lt_ceil.mp B⟩
  · rintro ⟨A,B⟩;refine ⟨?_,Int.lt_ceil.mpr B⟩;have H: -n<⌈bandRate s κ k⌉:=Int.lt_ceil.mpr (by rw[Int.cast_neg];linarith);omega
/-- Exact multiplicity at fixed H² spectral momentum. The strict ceiling
excludes the zero eigenvalue at integer pole rate (logarithm branch point). -/
theorem morse_multiplicity {s k:ℝ}(S:0<s)(U:s<1)(K:0≤k)(κ:ℝ):
    (∀n:ℤ,n∈morseModes s κ k ↔ thermalHess s κ n k<0) ∧
    (morseModes s κ k).card=(2*⌈bandRate s κ k⌉-1).toNat:=by
  refine ⟨fun n=>(mem_morseModes _ _ _ _).trans (negative_mode_iff S U K κ n).symm,?_⟩
  rw[morseModes,Int.card_Ioo];congr 1;ring

lemma matEdge_two {s g:ℝ}(S:0<s)(U:s<1)(G:0≤g):
    matEdge s (g+2)=matEdge s g*((1+s+g)/(1-s+g))^2:=by
  let x:=abscissa s g;have X:0<x:=by unfold x abscissa;linarith
  have T:abscissa s (g+2)=x+1:=by unfold x abscissa;ring
  have R:ratioR s (x+1)=(x+s)/x*ratioR s x:=by
    rw[ratioR,ratioR,show x+1+s=x+s+1 by ring,Real.Gamma_add_one (add_pos X S).ne',Real.Gamma_add_one X.ne'];ring
  have Q:(x+s)/x=(1+s+g)/(1-s+g):=by unfold x abscissa;field_simp [show 1-s+g≠0 by linarith] <;> ring
  rw[matEdge,matEdge,euclid_edge,euclid_edge,T,R,Q];ring
lemma slice_cross {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(K:κ<matEdge s g):
    ∃!q:ℝ,0<q ∧ euclidRobin s q g=κ:=by
  obtain ⟨p,P,V⟩:=((eventually_gt_atTop (0:ℝ)).and ((momentum_top S U G).eventually_lt_atBot κ)).exists
  obtain ⟨q,H,E⟩:=intermediate_value_Icc' P.le (f:=fun k=>euclidRobin s k g) (fun k _=>(euclid_xi_cont S U k G).continuousWithinAt) (show κ∈Icc (euclidRobin s p g) (euclidRobin s 0 g) from ⟨V.le,K.le⟩)
  have Q:0<q:=lt_of_le_of_ne H.1 (by rintro rfl;exact K.ne' E)
  refine ⟨q,⟨Q,E⟩,?_⟩;rintro t ⟨T,J⟩;exact (momentum_strict S U G).injOn T.le Q.le (J.trans E.symm)
lemma sliceCut_spec {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(K:κ<matEdge s g):
    0<sliceCut s g κ ∧ euclidRobin s (sliceCut s g κ) g=κ:=by
  classical
  have H:∃q:ℝ,0<q ∧ euclidRobin s q g=κ:=(slice_cross S U G K).exists
  unfold sliceCut;rw[dif_pos H];exact H.choose_spec
lemma sliceCut_closed {s g κ:ℝ}(S:0<s)(U:s<1)(G:0≤g)(K:matEdge s g≤κ):sliceCut s g κ=0:=by
  classical
  apply dif_neg;rintro ⟨q,Q,E⟩;have H:euclidRobin s q g<matEdge s g:=(momentum_strict S U G) (show 0∈Ici (0:ℝ) from (le_refl (0:ℝ))) Q.le Q
  linarith only[K,H,E]
lemma sliceCut_nonneg {s g:ℝ}(S:0<s)(U:s<1)(G:0≤g)(κ:ℝ):0≤sliceCut s g κ:=by
  by_cases K:κ<matEdge s g
  · exact (sliceCut_spec S U G K).1.le
  · rw[sliceCut_closed S U G (not_lt.mp K)]
lemma hess_slice {s κ k:ℝ}(S:0<s)(U:s<1)(K:0≤k)(n:ℤ):
    thermalHess s κ n k<0 ↔ k<sliceCut s |(n:ℝ)| κ:=by
  let g:=|(n:ℝ)|;have G:0≤g:=abs_nonneg _
  rw[thermalHess,sub_neg];by_cases H:κ<matEdge s g
  · obtain ⟨P,V⟩:=sliceCut_spec S U G H
    change κ<euclidRobin s k g ↔ k<sliceCut s g κ;simpa only[V] using (momentum_strict S U G).lt_iff_gt P.le K
  · have T:=not_lt.mp H;rw[sliceCut_closed S U G T]
    exact iff_of_false (not_lt.mpr (((momentum_strict S U G).antitoneOn (show 0∈Ici (0:ℝ) from (le_refl (0:ℝ))) K K).trans T)) (not_lt.mpr K)
#print axioms morse_multiplicity
end
end AdS4CFT3.Scalar.Thermal
