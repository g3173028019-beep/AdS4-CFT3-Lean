import AdS4CFT3.DiskQESAngularActualMixedLowerWeights
import AdS4CFT3.DiskQESAngularCubicSourceRimAsymptotic

/-!
# True mixed generated profiles vanish at the physical UV rim

All true compact-interior leading angular responses have cubic
height, quadratic slope and linear second derivative in depth.
For any ordered mixed triple this controls the two pair contractions,
their actual differentiated jets, and the physical leading current
and its derivative. The four signed mixed Euler source profiles
therefore vanish at the UV rim, irrespective of the output mode.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT Renyi.Disk

theorem leading_actual_rim_zero_jets {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (response n j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (responseSlope n j) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (deriv (responseSlope n j)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have U:=exact_response_cubic_rim N J
  have V:=response_slope_rim_asymptotic N J
  have D:=actual_second_slope_rim N J
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=U.mul (X.pow 3);norm_num at A
  have B:=V.mul (X.pow 2);norm_num at B
  have C:=D.mul X;norm_num at C
  refine ⟨A.congr' ?_,B.congr' ?_,C.congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
    field_simp [T.ne']

theorem actual_mixed_leading_current_rim {n : ℝ} (N : 1<n) {j : ℝ→ℝ} (J : InteriorSource j):
    Tendsto (fun t=>radialWeight t*responseSlope n j t) (𝓝[>] (0:ℝ)) (𝓝 (-toAxis n j 0)) ∧
      Tendsto (fun t=>angularWeight t*response n j t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have U:=exact_response_cubic_rim N J
  have V:=response_slope_rim_asymptotic N J
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=rim_ang_limit.mul V;rw [one_mul] at A
  have B:=(U.mul X).div rim_ang_limit one_ne_zero;rw [mul_zero,zero_div] at B
  refine ⟨A.congr' ?_,B.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold radialWeight ang;field_simp [T.1.ne'] <;>ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change (response n j t/t^3*t)/ang t=angularWeight t*response n j t
    unfold angularWeight ang;field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring

def actualPairR (n m : ℝ) (j l : ℝ→ℝ) (t : ℝ) :=
  ang t*responseSlope n j t*responseSlope m l t
def actualPairA (n m : ℝ) (j l : ℝ→ℝ) (t : ℝ) :=
  n*m*response n j t*response m l t/ang t
def actualPairRJet (n m : ℝ) (j l : ℝ→ℝ) (t : ℝ) :=
  -2*t*responseSlope n j t*responseSlope m l t+
    ang t*(deriv (responseSlope n j) t*responseSlope m l t+responseSlope n j t*deriv (responseSlope m l) t)
def actualPairAJet (n m : ℝ) (j l : ℝ→ℝ) (t : ℝ) :=
  n*m*((responseSlope n j t*response m l t+response n j t*responseSlope m l t)*ang t+
      2*t*response n j t*response m l t)/(ang t)^2

theorem actual_pair_jets {n m : ℝ} (N : 1<n) (M : 1<m) {j l : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (actualPairR n m j l) (actualPairRJet n m j l t) t ∧
      HasDerivAt (actualPairA n m j l) (actualPairAJet n m j l t) t := by
  have D:HasDerivAt ang (-2*t) t:=by unfold ang;convert (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1 <;>ring
  have U:=(response_deriv n J T)
  have A:=(response_deriv m L T)
  have V:=(response_slope_actual_diff N J T).hasDerivAt
  have B:=(response_slope_actual_diff M L T).hasDerivAt
  constructor
  · unfold actualPairR actualPairRJet;apply ((D.fun_mul V).fun_mul B).congr_deriv;ring
  · unfold actualPairA actualPairAJet
    apply (((U.const_mul (n*m)).fun_mul A).fun_div D (ang_pos T).ne').congr_deriv
    field_simp [(ang_pos T).ne'] <;>ring

theorem actual_pair_rim_vanish {n m : ℝ} (N : 1<n) (M : 1<m) {j l : ℝ→ℝ}
    (J : InteriorSource j) (L : InteriorSource l):
    Tendsto (actualPairR n m j l) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (actualPairA n m j l) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (actualPairRJet n m j l) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (actualPairAJet n m j l) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨U,V,D⟩:=leading_actual_rim_zero_jets N J
  obtain ⟨A,B,E⟩:=leading_actual_rim_zero_jets M L
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have R:=(rim_ang_limit.mul V).mul B;norm_num at R
  have S:=((U.const_mul (n*m)).mul A).div rim_ang_limit one_ne_zero;norm_num at S
  have F:=(((X.const_mul (-2)).mul V).mul B).add (rim_ang_limit.mul ((D.mul B).add (V.mul E)))
  norm_num at F
  have G:=((( ((V.mul A).add (U.mul B)).mul rim_ang_limit).add (((X.const_mul 2).mul U).mul A)).const_mul (n*m)).div
    (rim_ang_limit.pow 2) (by norm_num)
  norm_num at G
  refine ⟨R,S.congr ?_,F.congr ?_,G.congr ?_⟩
  · intro t;unfold actualPairA;rfl
  · intro t;unfold actualPairRJet;ring
  · intro t;unfold actualPairAJet;rfl

theorem actual_mixed_generated_rim_zero {n m k : ℝ} (N : 1<n) (M : 1<m) (K : 1<k)
    {j l h : ℝ→ℝ} (J : InteriorSource j) (L : InteriorSource l) (H : InteriorSource h):
    Tendsto (actualMixedMax n m k j l h) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (actualMixedMinus n m k j l h) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (actualMixedAltPlus n m k j l h) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (actualMixedAltMinus n m k j l h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨R,A,Rd,Ad⟩:=actual_pair_rim_vanish N M J L
  obtain ⟨P,Q⟩:=actual_mixed_leading_current_rim K H
  have h0:h 0=0:=by
    by_contra E;exact (lt_irrefl (0:ℝ)) (H.support (subset_tsupport h E)).1
  have H0:=H.continuous.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  rw [h0] at H0
  have Pd:=(Q.const_mul (k^2)).add H0;norm_num at Pd
  have RS:=(((Pd.neg.mul (R.sub A)).add (P.neg.mul (Rd.sub Ad))).div_const 8);norm_num at RS
  have RA:=(((Pd.neg.mul (R.add A)).add (P.neg.mul (Rd.add Ad))).div_const 8);norm_num at RA
  have AS:=(((Q.const_mul k).mul (R.sub A)).div_const 8);norm_num at AS
  have AA:=(((Q.const_mul k).mul (R.add A)).div_const 8);norm_num at AA
  have D1:=RS.add (AS.const_mul (n+m+k));norm_num at D1
  have D2:=RS.sub (AS.const_mul (n+m-k));norm_num at D2
  have D3:=RA.add (AA.const_mul (n-m+k));norm_num at D3
  have D4:=RA.sub (AA.const_mul (n-m-k));norm_num at D4
  have E (t : ℝ) (T : t∈Ioo (0:ℝ) 1):
      HasDerivAt (fun x=>radialWeight x*responseSlope k h x) (k^2*angularWeight t*response k h t+h t) t:=by
    rw [(weights_agree t).2];exact actual_leading_current_d K H T
  have F (t : ℝ) (T : t∈Ioo (0:ℝ) 1):deriv (mixedMaxRadial n m k
      (response n j) (responseSlope n j) (response m l) (responseSlope m l) (response k h) (responseSlope k h)) t=
      (-(k^2*angularWeight t*response k h t+h t)*(actualPairR n m j l t-actualPairA n m j l t)-
        (radialWeight t*responseSlope k h t)*(actualPairRJet n m j l t-actualPairAJet n m j l t))/8:=by
    obtain ⟨A,B⟩:=actual_pair_jets N M J L T
    have W:=(E t T).neg.fun_mul (A.fun_sub B)
    have X:=W.div_const 8
    have E:mixedMaxRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
        (response k h) (responseSlope k h)=
        fun x=> -(radialWeight x*responseSlope k h x)*(actualPairR n m j l x-actualPairA n m j l x)/8:=by
      funext x;unfold mixedMaxRadial mixedPairSum actualPairR actualPairA;ring
    rw [E]
    simp only [Pi.neg_apply] at X;rw [X.deriv];ring
  have G (t : ℝ) (T : t∈Ioo (0:ℝ) 1):deriv (mixedAltRadial n m k
      (response n j) (responseSlope n j) (response m l) (responseSlope m l) (response k h) (responseSlope k h)) t=
      (-(k^2*angularWeight t*response k h t+h t)*(actualPairR n m j l t+actualPairA n m j l t)-
        (radialWeight t*responseSlope k h t)*(actualPairRJet n m j l t+actualPairAJet n m j l t))/8:=by
    obtain ⟨A,B⟩:=actual_pair_jets N M J L T
    have X:=((E t T).neg.fun_mul (A.fun_add B)).div_const 8
    have E:mixedAltRadial n m k (response n j) (responseSlope n j) (response m l) (responseSlope m l)
        (response k h) (responseSlope k h)=
        fun x=> -(radialWeight x*responseSlope k h x)*(actualPairR n m j l x+actualPairA n m j l x)/8:=by
      funext x;unfold mixedAltRadial mixedPairDifference actualPairR actualPairA;ring
    rw [E]
    simp only [Pi.neg_apply] at X;rw [X.deriv];ring
  refine ⟨D1.congr' ?_,D2.congr' ?_,D3.congr' ?_,D4.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold actualMixedMax mixedMaxSource;rw [F t T];unfold mixedMaxAngular mixedPairSum actualPairR actualPairA;ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold actualMixedMinus mixedMinusSource;rw [F t T];unfold mixedMaxAngular mixedPairSum actualPairR actualPairA;ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold actualMixedAltPlus mixedDifferencePlusSource;rw [G t T];unfold mixedAltAngular mixedPairDifference actualPairR actualPairA;ring
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold actualMixedAltMinus mixedDifferenceMinusSource;rw [G t T];unfold mixedAltAngular mixedPairDifference actualPairR actualPairA;ring

#print axioms actual_mixed_generated_rim_zero
end AdS4CFT3.DiskQES.Angular
