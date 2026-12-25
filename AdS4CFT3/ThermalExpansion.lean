import AdS4CFT3.ThermalFluxTraces
import Mathlib.Analysis.Calculus.LHopital

/-! A true two-term boundary expansion, not merely a name for the conormal
coefficient. The integrable real exponent 0<ν<1 allows componentwise real
l'Hôpital applied to the two independent beta limits. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

private theorem project_expansion (L:ℂ→L[ℝ]ℝ) {f:ℝ→ℂ}{A B:ℂ}{s:ℝ}(hs:0<s)
    (hf:∀u∈Ioo 0 1,DifferentiableAt ℝ f u)(hA:Tendsto f (𝓝[>]0) (𝓝 A))
    (hB:Tendsto (fun u:ℝ=>((u^(1-s):ℝ):ℂ)*deriv f u) (𝓝[>]0) (𝓝 ((s:ℂ)*B))):
    Tendsto (fun u:ℝ=>L (f u-A)/u^s) (𝓝[>]0) (𝓝 (L B)):=by
  have C:(fun u:ℝ=>L (f u-A))=fun u=>L (f u)-L A:=by ext u;exact map_sub L _ _
  have F(v:ℝ)(hv:v∈Ioo 0 1):HasDerivAt (fun u:ℝ=>L (f u-A)) (L (deriv f v)) v:=by rw[C];exact (L.hasFDerivAt.comp_hasDerivAt v (hf v hv).hasDerivAt).sub_const _
  have P(v:ℝ)(hv:v∈Ioo 0 1):HasDerivAt (fun u:ℝ=>u^s) (v^(s-1)*s) v:=by simpa only[mul_comm s] using Real.hasDerivAt_rpow_const (p:=s) (Or.inl hv.1.ne')
  have Z:Tendsto (fun u:ℝ=>u^s) (𝓝[>]0) (𝓝 0):=by simpa only[Real.zero_rpow hs.ne'] using (Real.continuous_rpow_const hs.le).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=(0:ℝ))
  have T0:Tendsto (fun u:ℝ=>L (f u-A)) (𝓝[>]0) (𝓝 0):=by rw[C];simpa using (L.continuous.continuousAt.tendsto.comp hA).sub (tendsto_const_nhds (x:=L A))
  have O:=L.continuous.continuousAt.tendsto.comp hB
  have N:Tendsto (fun u:ℝ=>u^(1-s)*L (deriv f u)) (𝓝[>]0) (𝓝 (s*L B)):=by
    have X:∀(t:ℝ)(z:ℂ),L ((t:ℂ)*z)=t*L z:=by intro t z;rw[←Complex.real_smul,map_smul];rfl
    change Tendsto (fun u:ℝ=>L (((u^(1-s):ℝ):ℂ)*deriv f u)) _ _ at O
    simpa only[X] using O
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) zero_lt_one F P (fun v hv=>mul_ne_zero (Real.rpow_pos_of_pos hv.1 _).ne' hs.ne') T0 Z
  have V:=N.div_const s;rw[mul_comm s (L B),mul_div_cancel_right₀ _ hs.ne'] at V
  apply V.congr';filter_upwards[self_mem_nhdsWithin] with u hu;have U:0<u:=hu
  rw[show 1-s= -(s-1) by ring,Real.rpow_neg U.le];ring

/-- A complex one-sided Frobenius response coefficient from the ordinary
source and weighted normal derivative; valid before or after synthesis. -/
theorem conormal_expansion {f:ℝ→ℂ}{A B:ℂ}{s:ℝ}(hs:0<s)
    (F:∀u∈Ioo 0 1,DifferentiableAt ℝ f u)(HA:Tendsto f (𝓝[>]0) (𝓝 A))
    (HB:Tendsto (fun u:ℝ=>((u^(1-s):ℝ):ℂ)*deriv f u) (𝓝[>]0) (𝓝 ((s:ℂ)*B))):
    Tendsto (fun u:ℝ=>(f u-A)/((u^s:ℝ):ℂ)) (𝓝[>]0) (𝓝 B):=by
  let Q:=fun u:ℝ=>(f u-A)/((u^s:ℝ):ℂ)
  have R:Tendsto (fun u=>(Q u).re) (𝓝[>]0) (𝓝 B.re):=by simpa only[Q,Complex.div_ofReal_re,Complex.reCLM_apply] using project_expansion Complex.reCLM hs F HA HB
  have J:Tendsto (fun u=>(Q u).im) (𝓝[>]0) (𝓝 B.im):=by simpa only[Q,Complex.div_ofReal_im,Complex.imCLM_apply] using project_expansion Complex.imCLM hs F HA HB
  have Z:=(Complex.continuous_ofReal.continuousAt.tendsto.comp R).add ((Complex.continuous_ofReal.continuousAt.tendsto.comp J).mul_const I)
  change Tendsto (fun u=>(↑(Q u).re:ℂ)+(↑(Q u).im:ℂ)*I) _ _ at Z
  simpa only[Complex.re_add_im] using Z

/-- S(u)=A+B u^ν+o(u^ν) for the same incoming solution used in the KG
and absorption proofs. -/
theorem stripped_expansion (p:ℂ){a b:ℂ}{s:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hS:s<1):
    Tendsto (fun u:ℝ=>(stripped p a b s u-sourceDatum a b s)/((u^s:ℝ):ℂ)) (𝓝[>]0) (𝓝 (responseDatum a b s)):=by
  obtain ⟨HA,HB⟩:=stripped_traces p ha hb hs hS
  have F(v:ℝ)(hv:v∈Ioo 0 1):=strip_has p ha hb hs hv
  exact conormal_expansion hs F HA HB

#print axioms stripped_expansion
end
end AdS4CFT3.Scalar.Thermal
