import AdS4CFT3.ScalarRobinCovariance
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! The boundary Minkowski Fourier transform as an honest endomorphism of
Schwartz space. In η=(+−−) convention an orthochronous Lorentz isometry acts
the same way on spacetime and on momentum. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real ComplexConjugate MeasureTheory Set Filter FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev ProductL2 := WithLp 2 Momentum
def ofL2 : ProductL2 ≃L[ℝ] Momentum:=WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Plane
def spaceParity : Momentum ≃L[ℝ]Momentum :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (LinearIsometryEquiv.neg ℝ (E:=Plane)).toContinuousLinearEquiv

local instance momHaar' : (volume (α:=Momentum)).IsAddHaarMeasure := by
  change ((volume (α:=ℝ)).prod (volume (α:=Plane))).IsAddHaarMeasure
  infer_instance

def minkFourierCLM : 𝓢(Momentum,ℂ)→L[ℂ]𝓢(Momentum,ℂ):=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (spaceParity.trans ofL2.symm)) ∘L
    (FourierTransform.fourierCLM ℂ 𝓢(ProductL2,ℂ)) ∘L (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ofL2)

def fourierCharM (k x:Momentum):ℂ:=Complex.exp ((-2*π*eta k x:ℝ)*Complex.I)
theorem fourierCharM_norm (k x:Momentum):‖fourierCharM k x‖=1:=by simp[fourierCharM,Complex.norm_exp]
private theorem fourierCharM_cont (k:Momentum):Continuous (fourierCharM k):=by
  unfold fourierCharM
  have H:Continuous (fun x:Momentum=>eta k x):=(eta k).continuous_of_finiteDimensional
  fun_prop

theorem minkFourier_formula (φ:𝓢(Momentum,ℂ))(k:Momentum):
    minkFourierCLM φ k=∫x:Momentum,fourierCharM k x*φ x := by
  let h:=SchwartzMap.compCLMOfContinuousLinearEquiv ℂ ofL2 φ
  let K:=ofL2.symm (spaceParity k)
  have hInt(x:Momentum):⟪WithLp.toLp 2 x,K⟫_ℝ=eta k x := by
    rw[WithLp.prod_inner_apply];change ⟪x.1,k.1⟫_ℝ+⟪x.2,-k.2⟫_ℝ=k.1*x.1-⟪k.2,x.2⟫_ℝ
    rw[inner_neg_right,real_inner_comm k.2 x.2,Real.inner_apply];ring
  change (𝓕 h) K=_
  rw[SchwartzMap.fourier_coe,Real.fourier_eq']
  have H:=(WithLp.volume_preserving_toLp ℝ Plane).integral_comp (MeasurableEquiv.toLp 2 Momentum).measurableEmbedding
    (fun x:ProductL2=>Complex.exp ((-2*π*⟪x,K⟫_ℝ:ℝ)*Complex.I) • h x)
  apply H.symm.trans;apply integral_congr_ae;filter_upwards with x
  rw[hInt];rfl

theorem minkFourier_covariance (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)
    (φ:𝓢(Momentum,ℂ))(k:Momentum):
    minkFourierCLM (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L φ) k=minkFourierCLM φ (L k) := by
  rw[minkFourier_formula,minkFourier_formula]
  have H:=(lorentz_volume L hL).integral_comp L.toHomeomorph.measurableEmbedding (fun x:Momentum=>fourierCharM (L k) x*φ x)
  apply Eq.trans _ H;apply integral_congr_ae;filter_upwards with x
  change fourierCharM k x*φ (L x)=fourierCharM (L k) (L x)*φ (L x)
  unfold fourierCharM;rw[lorentz_preserves_eta L hL]

def spatialTrace (φ:𝓢(Momentum,ℂ))(p:Plane)(t:ℝ):ℂ:=∫x:Plane,Complex.exp ((2*π*⟪p,x⟫_ℝ:ℝ)*Complex.I)*φ (t,x)
private theorem mod_integrable (φ:𝓢(Momentum,ℂ))(p:Plane):Integrable (fun z:Momentum=>Complex.exp ((2*π*⟪p,z.2⟫_ℝ:ℝ)*Complex.I)*φ z) := by
  apply φ.integrable.norm.mono' (by fun_prop);apply Eventually.of_forall;intro z
  simp[Complex.norm_exp]

theorem spatialTrace_integrable (φ:𝓢(Momentum,ℂ))(p:Plane):Integrable (spatialTrace φ p):=
  (mod_integrable φ p).integral_prod_left

theorem minkFourier_slices (φ:𝓢(Momentum,ℂ))(p:Plane)(ξ:ℝ):
    minkFourierCLM φ (ξ,p)=𝓕 (spatialTrace φ p) ξ := by
  rw[minkFourier_formula,Real.fourier_real_eq_integral_exp_smul]
  have hi:Integrable (fun x:Momentum=>fourierCharM (ξ,p) x*φ x) := by
    apply φ.integrable.norm.mono' (((fourierCharM_cont _).measurable.mul φ.continuous.measurable).aestronglyMeasurable)
    apply Eventually.of_forall;intro x;change ‖fourierCharM (ξ,p) x*φ x‖≤_;rw[norm_mul,fourierCharM_norm,one_mul]
  change (∫z:Momentum,fourierCharM (ξ,p) z*φ z ∂(volume.prod volume))=_
  rw[integral_prod _ hi]
  apply integral_congr_ae;filter_upwards with t
  change (∫y:Plane,fourierCharM (ξ,p) (t,y)*φ (t,y))=Complex.exp ((-2*π*t*ξ:ℝ)*Complex.I)*(∫y:Plane,Complex.exp ((2*π*⟪p,y⟫_ℝ:ℝ)*Complex.I)*φ (t,y))
  rw[←integral_const_mul];apply integral_congr_ae;filter_upwards with y
  unfold fourierCharM;rw[←mul_assoc,←Complex.exp_add];congr 2
  change (((-2*π*(ξ*t-⟪p,y⟫_ℝ):ℝ):ℂ)*Complex.I)=_;push_cast;ring

theorem inverse_time_slice {φ:𝓢(Momentum,ℂ)}(hφ:∀(t:ℝ)(x:Plane),0<t→φ (t,x)=0)(p:Plane)
    (hi:Integrable (fun ξ:ℝ=>minkFourierCLM φ (ξ,p))){τ:ℝ}(hτ:0<τ):
    𝓕⁻ (fun ξ:ℝ=>minkFourierCLM φ (ξ,p)) τ=0 := by
  have he:(fun ξ:ℝ=>minkFourierCLM φ (ξ,p))=𝓕 (spatialTrace φ p):=funext (minkFourier_slices φ p)
  have hz(t:ℝ)(ht:0<t):spatialTrace φ p t=0:=by simp only[spatialTrace,hφ t _ ht,mul_zero,integral_zero]
  have hc:ContinuousAt (spatialTrace φ p) τ:=(continuousAt_const (y:=(0:ℂ))).congr (by
    filter_upwards [lt_mem_nhds hτ] with t ht;exact (hz t ht).symm)
  rw[he,(spatialTrace_integrable φ p).fourierInv_fourier_eq (he ▸ hi) hc,hz τ hτ]

theorem spectral_trace_integrable (φ:𝓢(Momentum,ℂ)):
    Integrable (minkFourierCLM φ) ∧ Integrable (fun k:Momentum=>k.1 • (minkFourierCLM φ k)) := by
  let Q:=minkFourierCLM φ
  refine ⟨Q.integrable,(Q.integrable_pow_mul volume 1).mono' (by fun_prop) ?_⟩
  apply Eventually.of_forall;intro k;change ‖k.1 • Q k‖≤‖k‖^1*‖Q k‖
  rw[norm_smul,pow_one];exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

#print axioms inverse_time_slice
#print axioms minkFourier_covariance
end
end AdS4CFT3.Scalar.RobinSpectral
