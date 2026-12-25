import AdS4CFT3.ThermalGammaUV
import AdS4CFT3.ThermalCuspDeterminant
import Mathlib.Analysis.PSeries

/-! Uniform majorant for removing both ultraviolet cutoffs from the stable
Gaussian cusp. Only the known static, low-momentum patch is excluded;
all remaining Matsubara and spatial modes are controlled jointly. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def extGap (s b:ℝ):ℝ:=min (criticalRobin s-euclidRobin s 0 1) (staticGap s b)
lemma extGap_pos {s b:ℝ}(S:0<s)(U:s<1)(B:0<b):0<extGap s b:=lt_min (excited_gap S U) (staticGap_pos S U B)
lemma extGap_le {s b k:ℝ}(S:0<s)(U:s<1)(B:0<b)(K:0≤k)(n:ℤ)(O:n≠0∨b≤k):
    extGap s b≤thermalHess s (criticalRobin s) n k:=by
  rcases O with N|H
  · exact (min_le_left _ _).trans (sub_le_sub_left (mat_excited S U N K) _)
  · exact (min_le_right _ _).trans ((sub_le_sub_left ((momentum_strict S U (le_refl 0)).antitoneOn B.le K H) _).trans (bare_gap_le S U n k))
theorem uniform_hessian {s b:ℝ}(S:0<s)(U:s<1)(B:0<b):
    ∃C:ℝ,0<C ∧ ∀(n:ℤ)(k:ℝ),0≤k→(n≠0∨b≤k)→(1+|(n:ℝ)|+k)^(2*s)≤C*thermalHess s (criticalRobin s) n k:=by
  let c:=thermalUVscale s;let h:=extGap s b;have CP:0<c:=thermalUVscale_pos S U;have HP:0<h:=extGap_pos S U B
  have P:0<2*s:=by linarith
  have V:Tendsto (fun q:ℝ=>c/2*q^(2*s)) atTop atTop:=(tendsto_rpow_atTop P).const_mul_atTop (half_pos CP)
  obtain ⟨r,Z⟩:=eventually_atTop.mp (V.eventually_ge_atTop (-criticalRobin s))
  let R:=max r 8;have R8:8≤R:=le_max_right _ _;have RP:0<R:=by linarith
  let C1:=(3:ℝ)^(2*s)*(2/c);let C2:=(1+2*R)^(2*s)/h;have P1:0<C1:=mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (div_pos two_pos CP)
  refine ⟨max C1 C2,P1.trans_le (le_max_left _ _),?_⟩;intro n k K O
  let g:=|(n:ℝ)|;let q:=max k g;let e:=thermalHess s (criticalRobin s) n k
  have G:0≤g:=abs_nonneg _;have E:h≤e:=extGap_le S U B K n O
  have E0:0<e:=HP.trans_le E;have T0:0≤1+g+k:=by linarith
  have QK:k≤q:=le_max_left _ _;have QG:g≤q:=le_max_right _ _
  by_cases L:R≤q
  · have UV:=thermal_UV_growth S U G K (R8.trans L)
    have H: -criticalRobin s≤c/2*q^(2*s):=Z q ((le_max_left _ _).trans L)
    have J:c/2*q^(2*s)≤e:=by change _≤criticalRobin s-euclidRobin s k g;change c*q^(2*s)≤ -euclidRobin s k g at UV;linarith
    have VQ:q^(2*s)≤2/c*e:=by rw[show 2/c*e=(2*e)/c by ring];apply (le_div_iff₀ CP).mpr;linarith only[J]
    have X:(1+g+k)^(2*s)≤(3*q)^(2*s):=Real.rpow_le_rpow T0 (by linarith) P.le
    rw[Real.mul_rpow (by norm_num : (0:ℝ)≤3) (K.trans QK)] at X
    exact (X.trans (mul_le_mul_of_nonneg_left VQ (Real.rpow_nonneg (by norm_num) _))).trans (by rw[←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_left C1 C2) E0.le)
  · have H:q≤R:=(lt_of_not_ge L).le
    have X:(1+g+k)^(2*s)≤(1+2*R)^(2*s):=Real.rpow_le_rpow T0 (by linarith) P.le
    have T:C2*h=(1+2*R)^(2*s):=by unfold C2;field_simp[HP.ne']
    change _≤max C1 C2*e;apply X.trans
    rw[←T];exact mul_le_mul (le_max_right _ _) E HP.le (P1.trans_le (le_max_left _ _)).le

def matDecay (p:ℝ)(n:ℤ):ℝ:=(1+|(n:ℝ)|)^(-p)
def spaceDecay (p k:ℝ):ℝ:=(1+k)^(1-2*p)
lemma matDecay_sum {p:ℝ}(P:1<p):Summable (matDecay p):=by
  have J:= (Real.summable_one_div_nat_add_rpow 1 p).mpr P
  apply summable_int_iff_summable_nat_and_neg.mpr;constructor
  · apply J.congr;intro n;unfold matDecay
    simp only[Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity),Real.rpow_neg (show 0≤1+(n:ℝ) by positivity),one_div];rw[add_comm]
  · apply J.congr;intro n;unfold matDecay
    simp only[Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity),Real.rpow_neg (show 0≤1+(n:ℝ) by positivity),one_div];rw[add_comm]
lemma spaceDecay_int {p:ℝ}(P:1<p):IntegrableOn (spaceDecay p) (Ioi (0:ℝ)):=by
  have E:1-2*p< -1:=by linarith
  have J:IntegrableOn (fun k:ℝ=>k^(1-2*p)) (Ioi (1:ℝ)):=integrableOn_Ioi_rpow_of_lt E zero_lt_one
  have A:Measurable (spaceDecay p):=by unfold spaceDecay;fun_prop
  have Z:IntegrableOn (spaceDecay p) (Ioi (1:ℝ)):=by
    apply J.mono' A.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k K;have K0:1<k:=K
    rw[spaceDecay,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have L:IntegrableOn (spaceDecay p) (Ioc (0:ℝ) 1):=by
    apply (integrableOn_const (C:=(1:ℝ)) (by simp)).mono' A.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k K;rw[spaceDecay,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith [K.1]) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [K.1]) (by linarith)
  apply (L.union Z).mono_set;intro k K;by_cases H:k≤1;exact Or.inl ⟨K,H⟩;exact Or.inr (lt_of_not_ge H)
#print axioms uniform_hessian
end
end AdS4CFT3.Scalar.Thermal
