import AdS4CFT3.ThermalPacketCurvature
import AdS4CFT3.ThermalPacketChart
import AdS4CFT3.ThermalPacketSampler

/-! The true unstable spectral selector has quadratic curvature at zero
momentum. The radial norm of its modes and the hyperbolic Plancherel
density are controlled there independently. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def spectralGap (s κ k:ℝ):ℝ:=(bandRate s κ 0-bandRate s κ k)/k^2
def spectralAmp (s κ k:ℝ):ℝ:=plWeight k/k^2*radialMass (growField s k (bandRate s κ k))
def edgeMass (s κ:ℝ):ℝ:=radialMass (growField s 0 (bandRate s κ 0))
lemma root_curvature {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    Tendsto (spectralGap s κ) (𝓝[>](0:ℝ)) (𝓝 (edgeD s (bandRate s κ 0))):=by
  let g:=bandRate s κ 0;let d:=edgeD s g;have G:0<g:=edge_positive S U K;have A:0<abscissa s g:=by unfold abscissa;linarith
  have E:euclidRobin s 0 g=κ:=(mode_root_iff S U G).mp ((bandRate_spec S U (le_refl 0) (by rwa[euclid_edge] : κ<euclidRobin s 0 0)).2)
  have V:=edgeSlope_neg S U G;have DV:edgeSlope s g*d=edgeBend s g:=by unfold d edgeD;field_simp[V.ne]
  have H(m:ℝ):Tendsto (fun k:ℝ=>(euclidRobin s k (g-m*k^2)-κ)/k^2) (𝓝[>]0) (𝓝 (edgeSlope s g*(d-m))):=by
    have L:𝓝[>](0:ℝ)≤𝓝[≠](0:ℝ):=nhdsWithin_mono _ (fun z Z=>(show 0<z from Z).ne')
    have Q:=(edge_parabola S A (-m)).mono_left L;rw[E] at Q
    rw[show edgeBend s g+ -m*edgeSlope s g=edgeSlope s g*(d-m) by rw[←DV];ring] at Q
    simpa only[neg_mul,sub_eq_add_neg] using Q
  have P(m:ℝ):∀ᶠ k:ℝ in 𝓝[>]0,0<g-m*k^2:=by
    have C:Continuous (fun k:ℝ=>g-m*k^2):=by fun_prop
    apply (C.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds |>.eventually_const_lt;simpa using G
  obtain ⟨b,W⟩:=packet_window S U K (half_pos G) (half_lt_self G)
  apply tendsto_order.mpr;constructor
  · intro m M;have Z:edgeSlope s g*(d-m)<0:=mul_neg_of_neg_of_pos V (sub_pos.mpr M)
    filter_upwards [(H m).eventually_lt_const Z,P m,Ioo_mem_nhdsGT W.2.1] with k R P0 KB
    have T:euclidRobin s k (g-m*k^2)<κ:=by rw[div_lt_iff₀ (sq_pos_of_pos KB.1),zero_mul] at R;exact sub_neg.mp R
    have RG:0<bandRate s κ k:=W.1.trans_le (W.2.2 k KB).1
    have B:= (mode_root_iff S U RG).mp (W.2.2 k KB).2
    have I:bandRate s κ k<g-m*k^2:=((mode_euclid_strict S U k).lt_iff_gt P0.le RG.le).mp (T.trans_eq B.symm)
    apply (lt_div_iff₀ (sq_pos_of_pos KB.1)).mpr;change m*k^2<g-bandRate s κ k;linarith
  · intro m M;have Z:0<edgeSlope s g*(d-m):=mul_pos_of_neg_of_neg V (sub_neg.mpr M)
    filter_upwards [(H m).eventually_const_lt Z,P m,self_mem_nhdsWithin] with k R P0 KB
    have KG:0<k:=KB;have T:κ<euclidRobin s k (g-m*k^2):=by rw[lt_div_iff₀ (sq_pos_of_pos KG),zero_mul] at R;exact sub_pos.mp R
    have I: g-m*k^2<bandRate s κ k:=(rate_superlevel S U KG.le P0.le).mpr T
    apply (div_lt_iff₀ (sq_pos_of_pos KG)).mpr;change g-bandRate s κ k<m*k^2;linarith
lemma mass_germ {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    Tendsto (fun k=>radialMass (growField s k (bandRate s κ k))) (𝓝[>]0) (𝓝 (edgeMass s κ)):=by
  let g:=bandRate s κ 0;have G:0<g:=edge_positive S U K;let a:=g/2;have A:0<a:=half_pos G
  obtain ⟨b,W⟩:=packet_window S U K A (half_lt_self G)
  apply tendsto_integral_filter_of_dominated_convergence (fun u=>rbWeight (1-s) a u*(fieldCap s)^2)
  · exact Eventually.of_forall fun k=>(growDensity_meas s measurable_const measurable_const measurable_id).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT W.2.1] with k KB;filter_upwards [ae_restrict_mem measurableSet_Ioo] with u V
    rw[Real.norm_eq_abs,abs_of_nonneg (radialDensity_nonneg _ V)];exact density_uniform S U k A (W.2.2 k KB).1 V
  · exact (rbWeight_int (by linarith : 0<1-s) A).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u V;let B:Set ModePoint:={p|0≤p.2}
    have C:= (bulk_jet_cont (V:=B) S U V.1 continuous_fst.continuousOn continuous_snd.continuousOn (continuousOn_const (c:=u)) (fun p P=>P) (fun _ _=>le_rfl) (fun _ _=>V.2)).1
    have L:Tendsto (label s κ) (𝓝[>]0) (𝓝[B] (0,g)):=tendsto_nhdsWithin_iff.mpr ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds (edge_rate_germ S U K),Eventually.of_forall fun k=>raw_nonneg s κ (max k 0)⟩
    have J:= (C (0,g) G.le).tendsto.comp L
    exact (Complex.continuous_normSq.continuousAt.tendsto.comp J).const_mul _
lemma plWeight_quadratic:Tendsto (fun k:ℝ=>plWeight k/k^2) (𝓝[>]0) (𝓝 (1/2:ℝ)):=by
  let f:=fun x:ℝ=>Real.tanh (Real.pi*x)
  have D:HasDerivAt Real.tanh 1 0:=by
    rw[show Real.tanh=Real.sinh/Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
    simpa only[Real.tanh_eq_sinh_div_cosh,Real.sinh_zero,Real.cosh_zero,mul_one,one_mul,zero_mul,sub_zero,one_pow,div_one] using (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (by simp)
  have J:HasDerivAt f Real.pi 0:=by
    have E:HasDerivAt (fun x:ℝ=>Real.pi*x) Real.pi 0:=by simpa only[id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul Real.pi
    simpa only[f,Function.comp_def,one_mul] using D.comp_of_eq 0 E (mul_zero Real.pi).symm
  have T:=J.tendsto_slope_zero_right.div_const (2*Real.pi)
  rw[show Real.pi/(2*Real.pi)=1/2 by field_simp[Real.pi_ne_zero] <;> ring] at T
  apply T.congr';filter_upwards [self_mem_nhdsWithin] with k KP;have KG:0<k:=KP
  simp only[f,zero_add,mul_zero,Real.tanh_zero,sub_zero,smul_eq_mul,plWeight]
  field_simp[KG.ne',Real.pi_ne_zero] <;> ring
lemma amplitude_germ {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):
    Tendsto (spectralAmp s κ) (𝓝[>]0) (𝓝 (edgeMass s κ/2)):=by
  convert plWeight_quadratic.mul (mass_germ S U K) using 2 <;> first |rfl|ring
#print axioms root_curvature
#print axioms amplitude_germ
end
end AdS4CFT3.Scalar.Thermal
