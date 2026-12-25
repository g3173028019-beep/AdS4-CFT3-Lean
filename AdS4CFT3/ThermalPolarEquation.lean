import AdS4CFT3.ThermalPolarTransform
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the literal circular mean of an H² horocyclic wave. Its
angle-integrated angular divergence vanishes; hence the spherical equation
is derived, not postulated as a Legendre-function identity. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def pWave (p:ℂ)(t θ:ℝ):ℂ:=posPower p (polarDen t θ)
def pT (p:ℂ)(t θ:ℝ):ℂ:=p*pWave (p-1) t θ*(polarDenT t θ:ℂ)
def pTT (p:ℂ)(t θ:ℝ):ℂ:=p*(p-1)*pWave (p-2) t θ*(polarDenT t θ:ℂ)^2+p*pWave (p-1) t θ*(polarDen t θ:ℂ)
def pA (p:ℂ)(t θ:ℝ):ℂ:=p*pWave (p-1) t θ*((Real.sinh t*Real.sin θ:ℝ):ℂ)
def pAA (p:ℂ)(t θ:ℝ):ℂ:=p*(p-1)*pWave (p-2) t θ*((Real.sinh t*Real.sin θ:ℝ):ℂ)^2+p*pWave (p-1) t θ*((Real.sinh t*Real.cos θ:ℝ):ℂ)
lemma polarDT (t θ:ℝ):HasDerivAt (fun r=>polarDen r θ) (polarDenT t θ) t:=(Real.hasDerivAt_cosh t).sub ((Real.hasDerivAt_sinh t).mul_const _)
lemma polarDTT (t θ:ℝ):HasDerivAt (fun r=>polarDenT r θ) (polarDen t θ) t:=(Real.hasDerivAt_sinh t).sub ((Real.hasDerivAt_cosh t).mul_const _)
lemma polarDA (t θ:ℝ):HasDerivAt (polarDen t) (Real.sinh t*Real.sin θ) θ:=by
  apply ((hasDerivAt_const θ (Real.cosh t)).sub ((Real.hasDerivAt_cos θ).const_mul (Real.sinh t))).congr_deriv;ring
lemma pWave_step (p:ℂ)(t θ:ℝ):pWave (p-1) t θ*(polarDen t θ:ℂ)=pWave p t θ:=by
  unfold pWave;rw[←posPower_one (polarDen_pos t θ),←posPower_add];simp
lemma pcompose {f:ℝ→ℝ}{x e:ℝ}(hf:HasDerivAt f e x)(P:0<f x)(p:ℂ):
    HasDerivAt (fun t=>posPower p (f t)) (p*posPower (p-1) (f x)*(e:ℂ)) x:=by
  apply ((posPower_deriv p P).scomp x hf).congr_deriv
  simp only[Complex.real_smul,sub_eq_add_neg,posPower_add,posPower_neg,posPower_one P];ring
lemma pWave_dt (p:ℂ)(t θ:ℝ):HasDerivAt (fun r=>pWave p r θ) (pT p t θ) t:=pcompose (polarDT t θ) (polarDen_pos t θ) p
lemma pWave_da (p:ℂ)(t θ:ℝ):HasDerivAt (pWave p t) (pA p t θ) θ:=pcompose (polarDA t θ) (polarDen_pos t θ) p
lemma pWave_dtt (p:ℂ)(t θ:ℝ):HasDerivAt (fun r=>pT p r θ) (pTT p t θ) t:=by
  apply (((pWave_dt (p-1) t θ).const_mul p).mul (polarDTT t θ).ofReal_comp).congr_deriv
  unfold pT pTT;rw[show p-1-1=p-2 by ring];ring
lemma pWave_daa (p:ℂ)(t θ:ℝ):HasDerivAt (pA p t) (pAA p t θ) θ:=by
  apply (((pWave_da (p-1) t θ).const_mul p).mul ((Real.hasDerivAt_sin θ).const_mul (Real.sinh t)).ofReal_comp).congr_deriv
  unfold pA pAA;rw[show p-1-1=p-2 by ring];ring
lemma polar_metric (t θ:ℝ): polarDenT t θ^2+Real.sin θ^2=polarDen t θ^2:=by
  unfold polarDenT polarDen
  linear_combination (Real.cos θ^2-1)*(Real.cosh_sq_sub_sinh_sq t)+(Real.sin_sq_add_cos_sq θ)
lemma polar_drift (t θ:ℝ):Real.sinh t*Real.cosh t*polarDenT t θ+Real.sinh t*Real.cos θ=Real.sinh t^2*polarDen t θ:=by
  unfold polarDenT polarDen;linear_combination -(Real.sinh t*Real.cos θ)*(Real.cosh_sq_sub_sinh_sq t)
lemma wave_equation (p:ℂ)(t θ:ℝ):
    (Real.sinh t:ℂ)^2*pTT p t θ+(Real.sinh t:ℂ)*(Real.cosh t:ℂ)*pT p t θ+pAA p t θ=p*(p+1)*(Real.sinh t:ℂ)^2*pWave p t θ:=by
  have A:=congrArg Complex.ofReal (polar_metric t θ);have B:=congrArg Complex.ofReal (polar_drift t θ);push_cast at A B
  have H:=pWave_step p t θ;have H' :=pWave_step (p-1) t θ;rw[show p-1-1=p-2 by ring] at H'
  unfold pTT pT pAA;push_cast;rw[←H,←H']
  linear_combination p*(p-1)*pWave (p-2) t θ*(Complex.sinh (t:ℂ))^2*A +p*pWave (p-2) t θ*(polarDen t θ:ℂ)*B

@[fun_prop] lemma pWave_con (p:ℂ):Continuous (fun k:ℝ×ℝ=>pWave p k.1 k.2):=by
  have F:Continuous (fun k:ℝ×ℝ=>polarDen k.1 k.2):=by unfold polarDen;fun_prop
  exact continuous_iff_continuousAt.mpr fun k=>(posPower_deriv p (polarDen_pos k.1 k.2)).continuousAt.comp (f:=fun k:ℝ×ℝ=>polarDen k.1 k.2) F.continuousAt
lemma pT_con (p:ℂ):Continuous (fun k:ℝ×ℝ=>pT p k.1 k.2):=by
  unfold pT polarDenT;fun_prop (disch:=exact pWave_con _)
lemma pTT_con (p:ℂ):Continuous (fun k:ℝ×ℝ=>pTT p k.1 k.2):=by
  unfold pTT polarDenT polarDen;fun_prop (disch:=exact pWave_con _)
lemma pAA_con (p:ℂ):Continuous (fun k:ℝ×ℝ=>pAA p k.1 k.2):=by
  unfold pAA;fun_prop (disch:=exact pWave_con _)

def angleMean (f:ℝ→ℂ):ℂ:=(Real.pi:ℂ)⁻¹*∫θ in Ioo (0:ℝ) Real.pi,f θ
lemma angleInt {f:ℝ→ℂ}(hf:Continuous f):IntegrableOn f (Ioo 0 Real.pi):=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
lemma fixed_angle {f:ℝ→ℝ→ℂ}(hf:Continuous (fun k:ℝ×ℝ=>f k.1 k.2))(t:ℝ):Continuous (f t):=hf.comp (continuous_const.prodMk continuous_id)
lemma angle_derivative {f g:ℝ→ℝ→ℂ}(F:Continuous (fun k:ℝ×ℝ=>f k.1 k.2))(G:Continuous (fun k:ℝ×ℝ=>g k.1 k.2))
    (D:∀t θ,HasDerivAt (fun s=>f s θ) (g t θ) t)(t:ℝ):
    HasDerivAt (fun s=>angleMean (f s)) (angleMean (g t)) t:=by
  obtain ⟨B,hB⟩:= (isCompact_Icc (a:=t-1) (b:=t+1) |>.prod (isCompact_Icc (a:=0) (b:=Real.pi))).exists_bound_of_continuousOn G.continuousOn
  have L:∀ᵐ θ∂volume.restrict (Ioo 0 Real.pi),∀ u∈Icc (t-1) (t+1),‖g u θ‖≤B:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ using fun u hu=>hB (u,θ) ⟨hu,hθ.1.le,hθ.2.le⟩
  have Q:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds (by linarith:t-1<t) (by linarith:t<t+1))
    (Eventually.of_forall fun u=>(fixed_angle F u).aestronglyMeasurable (μ:=volume.restrict (Ioo 0 Real.pi)))
    (angleInt (fixed_angle F t)) ((fixed_angle G t).aestronglyMeasurable (μ:=volume.restrict (Ioo 0 Real.pi))) L
    (integrableOn_const (C:=B) (s:=Ioo 0 Real.pi) (by simp)) (Eventually.of_forall fun θ u _=>D u θ)
  exact Q.2.const_mul _

def sphericalT (xi t:ℝ):ℂ:=angleMean (pT (-(horoExp xi)) t)
def sphericalTT (xi t:ℝ):ℂ:=angleMean (pTT (-(horoExp xi)) t)
theorem spherical_dt (xi t:ℝ):HasDerivAt (sphericalMode xi) (sphericalT xi t) t:=
  angle_derivative (pWave_con _) (pT_con _) (pWave_dt _) t
theorem spherical_dtt (xi t:ℝ):HasDerivAt (sphericalT xi) (sphericalTT xi t) t:=
  angle_derivative (pT_con _) (pTT_con _) (pWave_dtt _) t
lemma angular_flux_zero (p:ℂ)(t:ℝ):(∫θ in Ioo (0:ℝ) Real.pi,pAA p t θ)=0:=by
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=pA p t) (a:=0) (b:=Real.pi) (fun θ _=>pWave_daa p t θ) ((fixed_angle (pAA_con p) t).intervalIntegrable _ _)
  rw[intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo] at H
  simpa [pA] using H

theorem spherical_equation (xi t:ℝ):
    (Real.sinh t:ℂ)^2*sphericalTT xi t+(Real.sinh t:ℂ)*(Real.cosh t:ℂ)*sphericalT xi t+
    (angularSpec xi:ℂ)*(Real.sinh t:ℂ)^2*sphericalMode xi t=0:=by
  let p:= -(horoExp xi);have P:p*(p+1)= -(angularSpec xi:ℂ):=by unfold p horoExp angularSpec;push_cast;linear_combination ((xi:ℂ)^2)*Complex.I_sq
  have E:=setIntegral_congr_fun (μ:=volume) (s:=Ioo (0:ℝ) Real.pi) measurableSet_Ioo (fun θ _=>wave_equation p t θ)
  have IT:=angleInt (fixed_angle (pT_con p) t);have ITT:=angleInt (fixed_angle (pTT_con p) t);have IA:=angleInt (fixed_angle (pAA_con p) t)
  have U:IntegrableOn (fun θ=>(Real.sinh t:ℂ)^2*pTT p t θ) (Ioo 0 Real.pi):=ITT.const_mul _
  have V:IntegrableOn (fun θ=>(Real.sinh t:ℂ)*(Real.cosh t:ℂ)*pT p t θ) (Ioo 0 Real.pi):=IT.const_mul _
  have Z:IntegrableOn (fun θ=>(Real.sinh t:ℂ)^2*pTT p t θ+(Real.sinh t:ℂ)*(Real.cosh t:ℂ)*pT p t θ) (Ioo 0 Real.pi):=U.add V
  rw[integral_add Z IA,integral_add U V,angular_flux_zero,add_zero,integral_const_mul,integral_const_mul,integral_const_mul,P] at E
  change _*((Real.pi:ℂ)⁻¹*_)+_*((Real.pi:ℂ)⁻¹*_)+_*((Real.pi:ℂ)⁻¹*_)=0
  simp only[show polarWave xi t=pWave p t from rfl]
  linear_combination (Real.pi:ℂ)⁻¹*E

#print axioms spherical_equation
end
end AdS4CFT3.Scalar.Thermal
