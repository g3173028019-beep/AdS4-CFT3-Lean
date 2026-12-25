import AdS4CFT3.ScalarSobolevPrinciple
import Mathlib.MeasureTheory.Integral.Prod

/-! The direct-integral Fourier bulk energy space: measurable real fields
with a genuine locally AC radial representative and its a.e. radial weak
gradient. The normal derivative is supplied with a proof, not postulated. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

abbrev positiveRay : Measure ℝ:=volume.restrict (Ioi 0)
abbrev spectralHalfSpaceMeasure : Measure (E3×ℝ):=(volume:Measure E3).prod positiveRay

structure FourierEnergyField where
  val : E3→ℝ→ℝ
  grad : E3→ℝ→ℝ
  val_meas : Measurable (Function.uncurry val)
  grad_meas : Measurable (Function.uncurry grad)
  radialAC : ∀ᵐξ:E3,RadialLocallyAC (val ξ)
  gradient : ∀ᵐξ:E3,∀ᵐz∂positiveRay,HasDerivAt (val ξ) (grad ξ z) z

def FourierEnergyField.trace (u:FourierEnergyField)(ξ:E3):=u.val ξ 1-∫z in (0:ℝ)..1,u.grad ξ z
@[fun_prop] theorem FourierEnergyField.trace_meas (u:FourierEnergyField):Measurable u.trace := by
  have hA:Measurable (fun ξ:E3=>u.val ξ 1):=u.val_meas.comp (measurable_id.prodMk measurable_const)
  have hB:StronglyMeasurable (fun ξ:E3=>∫z in Ioc (0:ℝ) 1,u.grad ξ z):=u.grad_meas.stronglyMeasurable.integral_prod_right'
  unfold FourierEnergyField.trace;simp only[intervalIntegral.integral_of_le zero_le_one];exact hA.sub hB.measurable

theorem FourierEnergyField.trace_intrinsic (u:FourierEnergyField):∀ᵐξ:E3,u.trace ξ=radialUVTrace (u.val ξ) := by
  filter_upwards [u.gradient] with ξ hg
  unfold FourierEnergyField.trace radialUVTrace;congr 1;rw[intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (show Ioc (0:ℝ) 1⊆Ioi 0 from Ioc_subset_Ioi_self) hg] with z hz using hz.deriv.symm

def FourierEnergyField.density (s:ℝ)(u:FourierEnergyField)(p:E3×ℝ):=
  p.2^(1-2*s)*((u.grad p.1 p.2)^2+4*physicalFrequencySq p.1*(u.val p.1 p.2)^2)/2
@[fun_prop] theorem FourierEnergyField.density_meas (s:ℝ)(u:FourierEnergyField):Measurable (u.density s) := by
  have hU:Measurable (fun p:E3×ℝ=>u.val p.1 p.2):=u.val_meas
  have hG:Measurable (fun p:E3×ℝ=>u.grad p.1 p.2):=u.grad_meas
  unfold FourierEnergyField.density;fun_prop

def FourierEnergyField.Finite (s:ℝ)(u:FourierEnergyField):=Integrable (u.density s) spectralHalfSpaceMeasure
def FourierEnergyField.action (s:ℝ)(u:FourierEnergyField):=∫p:E3×ℝ,u.density s p ∂spectralHalfSpaceMeasure

theorem FourierEnergyField.density_intrinsic (s:ℝ)(u:FourierEnergyField):∀ᵐξ:E3,
    (fun z:ℝ=>u.density s (ξ,z))=ᵐ[positiveRay] weightedDirichletDensity s (physicalFrequencySq ξ) (u.val ξ) := by
  filter_upwards [u.gradient] with ξ hg
  filter_upwards [hg] with z hz;unfold FourierEnergyField.density weightedDirichletDensity;rw[hz.deriv]

theorem FourierEnergyField.action_Fubini (s:ℝ){u:FourierEnergyField}(hi:u.Finite s):
    u.action s=∫ξ:E3,radialEnergy s (physicalFrequencySq ξ) (u.val ξ) := by
  unfold FourierEnergyField.action;rw[integral_prod _ hi]
  apply integral_congr_ae;filter_upwards [u.density_intrinsic s] with ξ hξ using integral_congr_ae hξ

theorem FourierEnergyField.finite_iff (s:ℝ)(u:FourierEnergyField):
    u.Finite s ↔ (∀ᵐξ:E3,radialEnergyFinite s (physicalFrequencySq ξ) (u.val ξ)) ∧
      Integrable (fun ξ:E3=>radialEnergy s (physicalFrequencySq ξ) (u.val ξ)) := by
  unfold FourierEnergyField.Finite;rw[integrable_prod_iff (u.density_meas s).aestronglyMeasurable]
  have hnorm:(fun ξ:E3=>∫z:ℝ,‖u.density s (ξ,z)‖ ∂positiveRay)=ᵐ[volume] fun ξ=>radialEnergy s (physicalFrequencySq ξ) (u.val ξ) := by
    filter_upwards [u.density_intrinsic s] with ξ hξ;apply integral_congr_ae
    filter_upwards [hξ,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z he hz
    rw[he,Real.norm_of_nonneg (radialEnergyDensity_nonneg (frequency_nonneg ξ) hz (u.val ξ))]
  constructor
  · intro H;refine ⟨?_,H.2.congr hnorm⟩;filter_upwards [u.density_intrinsic s,H.1] with ξ he hh using hh.congr he
  · intro H;refine ⟨?_,H.2.congr hnorm.symm⟩;filter_upwards [u.density_intrinsic s,H.1] with ξ he hh using hh.congr he.symm

def FourierEnergyField.subField (u v:FourierEnergyField):FourierEnergyField where
  val ξ z:=u.val ξ z-v.val ξ z
  grad ξ z:=u.grad ξ z-v.grad ξ z
  val_meas:=u.val_meas.sub v.val_meas
  grad_meas:=u.grad_meas.sub v.grad_meas
  radialAC:=by filter_upwards [u.radialAC,v.radialAC] with ξ hu hv;exact fun a b ha hb=>(hu a b ha hb).sub (hv a b ha hb)
  gradient:=by filter_upwards [u.gradient,v.gradient] with ξ hu hv;filter_upwards [hu,hv] with z h1 h2 using h1.sub h2

private theorem scaled_mode_ac {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(J:ℝ):RadialLocallyAC (fun z:ℝ=>J*altProfile s w z) := by
  intro a b ha hb;have hm:0<max a b:=lt_of_lt_of_le ha (le_max_left _ _)
  apply ((regular_radial_ac hs ht hw hm).const_mul J).mono
  rw[uIcc_of_le hm.le];exact fun t ht=>⟨(lt_min ha hb).le.trans ht.1,ht.2⟩

/-- The regular extension at every Fourier frequency, with its actual
radial derivative. Negative z and ξ=0 do not enter the bulk measure. -/
def regularFourierExtension {s:ℝ}(hs:0<s)(ht:s<1)(J:E3→ℝ)(hJ:Measurable J):FourierEnergyField where
  val ξ z:=J ξ*altProfile s (physicalFrequencySq ξ) z
  grad ξ z:=J ξ*(-spectralWeight s ξ*z^(2*s-1)*altProfile (1-s) (physicalFrequencySq ξ) z)
  val_meas:=by
    apply (hJ.comp measurable_fst).mul;apply (modeProfile_measurable s).comp;exact (show Measurable (fun p:E3×ℝ=>physicalFrequencySq p.1*p.2^2) by fun_prop)
  grad_meas:=by
    have hP:Measurable (fun p:E3×ℝ=>altProfile (1-s) (physicalFrequencySq p.1) p.2):=(modeProfile_measurable _).comp (show Measurable (fun p:E3×ℝ=>physicalFrequencySq p.1*p.2^2) by fun_prop)
    apply (hJ.comp measurable_fst).mul;apply Measurable.mul _ hP
    exact (Measurable.neg ((spectralWeight_meas s).comp measurable_fst)).mul (show Measurable (fun p:E3×ℝ=>p.2^(2*s-1)) by fun_prop)
  radialAC:=by filter_upwards [volume.ae_ne (0:E3)] with ξ hξ using scaled_mode_ac hs ht (frequency_pos hξ) (J ξ)
  gradient:=by
    filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz using (altProfile_derivative hs ht (frequency_pos hξ) hz).const_mul (J ξ)

private theorem scaled_mode_energy {s w:ℝ}(hs:0<s)(ht:s<1)(hw:0<w)(J:ℝ):
    radialEnergyFinite s w (fun z=>J*altProfile s w z) ∧
    radialEnergy s w (fun z=>J*altProfile s w z)=J^2*dtnWeight s w/2 := by
  let u:=fun z:ℝ=>J*altProfile s w z
  have he:weightedDirichletDensity s w u=ᵐ[positiveRay] fun z=>J^2*weightedDirichletDensity s w (altProfile s w) z := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    have H:=((altProfile_derivative hs ht hw hz).differentiableAt.hasDerivAt).const_mul J
    change HasDerivAt u (J*deriv (altProfile s w) z) z at H;unfold weightedDirichletDensity;rw[H.deriv];dsimp[u];ring
  refine ⟨((regular_radial_energy hs ht hw).1.const_mul (J^2)).congr he.symm,?_⟩
  change radialEnergy s w u=_
  unfold radialEnergy;rw[integral_congr_ae he,integral_const_mul];change J^2*radialEnergy s w (altProfile s w)=_;rw[(regular_radial_energy hs ht hw).2];ring

theorem regularFourierExtension_trace {s:ℝ}(hs:0<s)(ht:s<1)(J:E3→ℝ)(hJ:Measurable J):
    (regularFourierExtension hs ht J hJ).trace=ᵐ[volume] J := by
  let U:=regularFourierExtension hs ht J hJ
  filter_upwards [U.trace_intrinsic,U.radialAC,volume.ae_ne (0:E3)] with ξ htr ha hξ
  have hw:=frequency_pos hξ
  have hz:=finiteEnergy_UV_trace hs hw.le ha (scaled_mode_energy hs ht hw (J ξ)).1
  have hlim:Tendsto (U.val ξ) (𝓝[>]0) (𝓝 (J ξ)):=by change Tendsto (fun z=>J ξ*altProfile s (physicalFrequencySq ξ) z) _ _;simpa only[mul_one] using (altProfile_UV hs hw).const_mul (J ξ)
  exact htr.trans (tendsto_nhds_unique hz hlim)

theorem regularFourierExtension_energy {s:ℝ}(hs:0<s)(ht:s<1)(J:E3→ℝ)(hJ:Measurable J)(hi:DirichletFormDomain s J):
    (regularFourierExtension hs ht J hJ).Finite s ∧ (regularFourierExtension hs ht J hJ).action s=DirichletFormAction s J := by
  let U:=regularFourierExtension hs ht J hJ
  have he:(fun ξ:E3=>radialEnergy s (physicalFrequencySq ξ) (U.val ξ))=ᵐ[volume] fun ξ=>spectralWeight s ξ*(J ξ)^2/2 := by
    filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    change radialEnergy s (physicalFrequencySq ξ) (fun z=>J ξ*altProfile s (physicalFrequencySq ξ) z)=_
    rw[(scaled_mode_energy hs ht (frequency_pos hξ) (J ξ)).2];unfold spectralWeight;ring
  have hU:U.Finite s:=(U.finite_iff s).2 ⟨(volume.ae_ne (0:E3)).mono (fun ξ hξ=>(scaled_mode_energy hs ht (frequency_pos hξ) (J ξ)).1),(hi.div_const 2).congr he.symm⟩
  refine ⟨hU,?_⟩;change U.action s=_
  rw[FourierEnergyField.action_Fubini s hU,integral_congr_ae he,integral_div];rfl

#print axioms regularFourierExtension_trace
#print axioms regularFourierExtension_energy
end
end AdS4CFT3.Scalar
