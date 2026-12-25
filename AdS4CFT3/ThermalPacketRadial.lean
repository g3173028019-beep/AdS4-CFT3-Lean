import AdS4CFT3.ThermalRobinQuadrant
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual normalizability of a growing mixed-KG radial fiber on 0<u<1,
for the separated canonical spatial norm u^(-3/2)/(1−u) du. The horizon
integrability requires γ>0; the slow asymptotic at the boundary requires
s<1. Neither condition here is a formal QFT postulate. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def growField (s k g:ℝ):ℝ→ℂ:=thermalField s k (imaginaryMode g)
def radialMass (F:ℝ→ℂ):ℝ:=∫u in Ioo (0:ℝ) 1,radialDensity F u
lemma param_growing_meas {α:Type*}[MeasurableSpace α](s:ℝ){k g u:α→ℝ}(K:Measurable k)(G:Measurable g)(V:Measurable u):
    Measurable (fun t=>growField s (k t) (g t) (u t)):=by
  let a:=fun t=>aMode s (k t) (imaginaryMode (g t));let b:=fun t=>bMode s (k t) (imaginaryMode (g t))
  have A:Measurable a:=by unfold a aMode gaussA imaginaryMode horizonExp;fun_prop
  have B:Measurable b:=by unfold b bMode gaussB imaginaryMode horizonExp;fun_prop
  have H:Measurable (fun p:α×ℝ=>thermalJet (a p.1) (b p.1) s 0 (u p.1) p.2):=by unfold thermalJet posPower;fun_prop
  have J:Measurable (fun t=>eulerMode (a t) (b t) s (u t)):=H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioi 0)) |>.measurable
  unfold growField thermalField radialWeight posPower horizonExp imaginaryMode
  apply Measurable.mul _ J;fun_prop
lemma growDensity_meas {α:Type*}[MeasurableSpace α](s:ℝ){k g u:α→ℝ}(K:Measurable k)(G:Measurable g)(V:Measurable u):
    Measurable (fun t=>radialDensity (growField s (k t) (g t)) (u t)):=by
  unfold radialDensity;apply Measurable.mul _ (Complex.continuous_normSq.measurable.comp (param_growing_meas s K G V));fun_prop
lemma growMass_meas {α:Type*}[MeasurableSpace α](s:ℝ){k g:α→ℝ}(K:Measurable k)(G:Measurable g):
    Measurable (fun t=>radialMass (growField s (k t) (g t))):=by
  have H:=growDensity_meas s (K.comp (measurable_fst (β:=ℝ))) (G.comp measurable_fst) measurable_snd
  exact H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioo 0 1)) |>.measurable
lemma grow_density_eq (s k g:ℝ){u:ℝ}(V:u∈Ioo 0 1):
    radialDensity (growField s k g) u=rbWeight (1-s) g u*‖eulerMode (aMode s k (imaginaryMode g)) (bMode s k (imaginaryMode g)) s u‖^2:=by
  have T:0<1-u:=sub_pos.mpr V.2
  have P:(horizonExp (imaginaryMode g)).re=g/2:=by unfold horizonExp imaginaryMode;simp [Complex.mul_re,Complex.mul_im,Complex.div_re]
  rw[radialDensity,growField,thermalField,Complex.normSq_eq_norm_sq,norm_mul,mul_pow,radialWeight,norm_mul,mul_pow,posPower_norm _ T,posPower_norm _ V.1,P,Complex.ofReal_re,←Real.rpow_mul_natCast T.le,←Real.rpow_mul_natCast V.1.le]
  norm_num only[Nat.cast_ofNat];rw[show g/2*2=g by ring,rbWeight,Real.rpow_sub_one V.1.ne',Real.rpow_sub_one T.ne']
  have R:u^(-1/2:ℝ)*u^(betaMinus s*2)=u^(1-s):=by rw[←Real.rpow_add V.1];congr 1;unfold betaMinus;ring
  rw[←R];simp only[div_eq_mul_inv,mul_inv];ring
lemma euler_norm_coarse {a b:ℂ}{s u:ℝ}(A:0≤a.re)(B:0<b.re)(S:0<s)(V:0≤u):
    ‖eulerMode a b s u‖≤∫w in Ioi (0:ℝ),‖betaRay (s:ℂ) b w‖:=by
  exact norm_integral_le_of_norm_le (betaRay_integrable (A:=(s:ℂ)) S B).norm (ae_restrict_mem measurableSet_Ioi |>.mono fun _ h=>jet_zero_bound A b s V h)
/-- Each separated mode has finite canonical spatial squared norm. -/
theorem grow_radial_integrable {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(Y:0<g):
    IntegrableOn (radialDensity (growField s k g)) (Ioo 0 1):=by
  have Z:0<(imaginaryMode g).im:=by rwa[imaginary_im]
  obtain ⟨X,T⟩:=upper_real_parts s k (imaginaryMode g)
  have A:0≤(aMode s k (imaginaryMode g)).re:=by linarith
  have B:0<(bMode s k (imaginaryMode g)).re:=by linarith
  let C:=∫w in Ioi (0:ℝ),‖betaRay (s:ℂ) (bMode s k (imaginaryMode g)) w‖
  have H:= (rbWeight_int (show 0<1-s by linarith) Y).mul_const (C^2)
  apply H.mono' (growDensity_meas s measurable_const measurable_const measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u V
  have G:=euler_norm_coarse A B S V.1.le
  change ‖radialDensity (growField s k g) u‖≤rbWeight (1-s) g u*C^2
  rw[Real.norm_eq_abs,abs_of_nonneg (radialDensity_nonneg _ V),grow_density_eq s k g V]
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans G)).mpr G) (mul_nonneg (Real.rpow_nonneg V.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr V.2.le) _))
theorem grow_radial_mass_pos {s g:ℝ}(S:0<s)(U:s<1)(k:ℝ)(Y:0<g):0<radialMass (growField s k g):=by
  have W:0<(imaginaryMode g).im:=by rwa[imaginary_im]
  obtain ⟨A,B⟩:=upper_real_parts s k (imaginaryMode g)
  have H:=incoming_horizon (a:=aMode s k (imaginaryMode g)) (b:=bMode s k (imaginaryMode g)) (by linarith) (by linarith) S (horizonExp (imaginaryMode g)) (betaMinus s)
  have E:∀ᶠ u:ℝ in 𝓝[<]1,growField s k g u≠0:=by
    filter_upwards [H.1.eventually_ne H.2] with u V
    intro Q;apply V;change growField s k g u/posPower (horizonExp (imaginaryMode g)) (1-u)=0;rw[Q,zero_div]
  obtain ⟨b,B0,B1⟩:=(mem_nhdsLT_iff_exists_Ioo_subset' (show (0:ℝ)<1 by norm_num)).mp E
  have J:0≤ᵐ[volume.restrict (Ioo 0 1)] (radialDensity (growField s k g)):=ae_restrict_mem measurableSet_Ioo |>.mono fun _ v=>radialDensity_nonneg _ v
  apply (setIntegral_pos_iff_support_of_nonneg_ae J (grow_radial_integrable S U k Y)).mpr
  have L:0<volume (Ioo (max b 0) 1):=by rw[Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt B0 zero_lt_one))
  apply lt_of_lt_of_le L (measure_mono ?_)
  intro u V;have Z:u∈Ioo (0:ℝ) 1:=⟨(le_max_right b 0).trans_lt V.1,V.2⟩
  exact ⟨(radialDensity_pos _ Z (B1 ⟨(le_max_left b 0).trans_lt V.1,V.2⟩)).ne',Z⟩

#print axioms grow_radial_mass_pos
end
end AdS4CFT3.Scalar.Thermal
