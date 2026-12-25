import AdS4CFT3.ThermalIndex
import AdS4CFT3.ThermalPacketEdge
import Mathlib.Analysis.Calculus.LHopital

/-! A threshold exponent and normalization for the spectral phase of a
real scalar's mixed-boundary one-loop Hessian, per hyperbolic area.
This phase of the negative Gaussian directions is defined independently
of any subtraction of the real part of the determinant. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

lemma mat_Hessian_from_data {s:ℝ}(S:0<s)(U:s<1)(κ k:ℝ)(n:ℤ):
    let ω:=imaginaryMode |(n:ℝ)|
    (thermalHess s κ n k:ℂ)=(κ:ℂ)-responseDatum (aMode s k ω) (bMode s k ω) s/sourceDatum (aMode s k ω) (bMode s k ω) s:=by
  let g:=|(n:ℝ)|;have G:0≤g:=abs_nonneg _;let w:=imaginaryMode g
  have W:w.im=g:=imaginary_im _
  obtain ⟨A,B⟩:=upper_real_parts s k w
  have J:responseDatum (aMode s k w) (bMode s k w) s/sourceDatum (aMode s k w) (bMode s k w) s=green s k w:=
    beta_quotient (by rw[A,W];linarith) (by rw[B,W];linarith) S U
  change (↑(κ-euclidRobin s k g):ℂ)=(κ:ℂ)-responseDatum (aMode s k w) (bMode s k w) s/sourceDatum (aMode s k w) (bMode s k w) s
  rw[J,Complex.ofReal_sub,euclid_product]
lemma indexCut_zero {s:ℝ}(S:0<s)(U:s<1):Tendsto (indexCut s) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · apply tendsto_order.mpr;constructor
    · intro m M;filter_upwards [self_mem_nhdsWithin] with δ D using M.trans (indexCut_spec S U D).1
    · intro m M
      have L:euclidRobin s m 0<criticalRobin s:=((momentum_strict S U (le_refl 0)) (show (0:ℝ)≤0 from le_refl _) M.le M).trans_eq (euclid_edge _ _)
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr L)] with δ D;obtain ⟨Q,R⟩:=indexCut_spec S U D.1
      exact ((momentum_strict S U (le_refl 0)).lt_iff_gt M.le Q.le).mp (by rw[R];linarith [D.2])
  · filter_upwards [self_mem_nhdsWithin] with δ D using (indexCut_spec S U D).1
lemma indexCut_sqrt {s:ℝ}(S:0<s)(U:s<1):
    Tendsto (fun δ:ℝ=>indexCut s δ/Real.sqrt δ) (𝓝[>]0) (𝓝 ((Real.sqrt (-staticBend s))⁻¹)):=by
  have T:=parabolic_transfer S U 0;simp only[zero_mul,sub_zero] at T
  have V:=indexCut_zero S U
  have L:𝓝[>](0:ℝ)≤𝓝[≠](0:ℝ):=nhdsWithin_mono _ (fun z Z=>(show 0<z from Z).ne')
  have Q:Tendsto (fun δ:ℝ=>δ/(indexCut s δ)^2) (𝓝[>]0) (𝓝 (-staticBend s)):=by
    apply ((T.mono_left L).neg.comp V).congr';filter_upwards [self_mem_nhdsWithin] with δ D
    change -((euclidRobin s (indexCut s δ) 0-criticalRobin s)/(indexCut s δ)^2)=_
    rw[(indexCut_spec S U D).2];ring
  have J:=(Q.inv₀ (neg_ne_zero.mpr (staticBend_neg S U).ne)).sqrt
  rw[Real.sqrt_inv] at J
  apply J.congr';filter_upwards [self_mem_nhdsWithin] with δ P
  change Real.sqrt ((δ/(indexCut s δ)^2)⁻¹)=_;rw[inv_div,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (indexCut_spec S U P).1.le]
lemma indexVol_d (p:ℝ):HasDerivAt indexVol (plWeight p) p:=
  intervalIntegral.integral_hasDerivAt_right (plWeight_cont.intervalIntegrable 0 p) plWeight_cont.stronglyMeasurable.stronglyMeasurableAtFilter plWeight_cont.continuousAt
lemma indexVol_cubic:Tendsto (fun p:ℝ=>indexVol p/p^3) (𝓝[>]0) (𝓝 (1/6:ℝ)):=by
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) zero_lt_one (fun p _=>indexVol_d p) (g':=fun p=>3*p^2) (fun p _=>by simpa using (hasDerivAt_id' p).fun_pow 3)
  · intro p P;exact mul_ne_zero (by norm_num) (pow_ne_zero _ P.1.ne')
  · simpa only[indexVol,intervalIntegral.integral_same] using (indexVol_d 0).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  · have C:Continuous (fun p:ℝ=>p^3):=by fun_prop
    simpa only[zero_pow (by norm_num:3≠0)] using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=(0:ℝ))
  · have H:=plWeight_quadratic.div_const 3;rw[show (1/2:ℝ)/3=1/6 by norm_num] at H
    apply H.congr;intro p;change plWeight p/p^2/3=plWeight p/(3*p^2);ring
lemma sqrt_cube {v:ℝ}(V:0≤v):(Real.sqrt v)^3=v^(3/2:ℝ):=by rw[Real.sqrt_eq_rpow,←Real.rpow_mul_natCast V,show (1/2:ℝ)*(3:ℕ)=3/2 by norm_num]
def indexAmplitude (s:ℝ):ℝ:=1/(24*(-staticBend s)^(3/2:ℝ))
/-- For β=2π, the principal-branch Gaussian relative determinant phase
per unit H² area is +δ^{3/2}/(24(-B_s)^{3/2})+o(δ^{3/2}) as
δ=κc−κ↓0. All nonzero Matsubara terms vanish in an open coupling
interval at onset. The sign reverses with the other boundary value of
the logarithm. -/
theorem thermal_index_onset {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref):
    0 < indexAmplitude s ∧
    Tendsto (fun δ:ℝ=>phaseTrace s (criticalRobin s-δ) ref/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (indexAmplitude s)):=by
  have B:0< -staticBend s:=neg_pos.mpr (staticBend_neg S U)
  refine ⟨div_pos zero_lt_one (mul_pos (by norm_num) (Real.rpow_pos_of_pos B _)),?_⟩
  have Q:=((indexVol_cubic.comp (indexCut_zero S U)).mul ((indexCut_sqrt S U).pow 3)).div_const 4
  have I:(1/6:ℝ)*((Real.sqrt (-staticBend s))⁻¹)^3/4=indexAmplitude s:=by rw[inv_pow,sqrt_cube B.le,indexAmplitude];ring
  rw[I] at Q
  apply Q.congr';filter_upwards [Ioo_mem_nhdsGT (excited_gap S U)] with δ D
  change indexVol (indexCut s δ)/(indexCut s δ)^3*(indexCut s δ/Real.sqrt δ)^3/4=_
  rw[near_index_phase S U D.1 D.2.le R,←sqrt_cube D.1.le];field_simp[(indexCut_spec S U D.1).1.ne',(Real.sqrt_pos.mpr D.1).ne'] <;> ring
#print axioms thermal_index_onset
end
end AdS4CFT3.Scalar.Thermal
