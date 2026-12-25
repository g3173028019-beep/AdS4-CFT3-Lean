import AdS4CFT3.MassGasProbability
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Exact center/difference change of variables at rank two -/
noncomputable section
namespace AdS4CFT3.MassGas.Two
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Set Filter
open scoped Topology Matrix

def center : Vec 2 →ₗ[ℝ] Vec 2 := Matrix.toLin' !![1,1;1,-1]
def xy (s t:ℝ) : Vec 2 := ![s+t,s-t]
lemma center_det : LinearMap.det center= -2 := by
  rw [center,LinearMap.det_toLin',Matrix.det_fin_two];norm_num
lemma center_xy (p:ℝ×ℝ) : center (MeasurableEquiv.finTwoArrow.symm p)=xy p.1 p.2 := by
  rcases p with ⟨s,t⟩
  change center ![s,t]=_
  ext i;fin_cases i <;> simp [center,xy,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

/-- The determinant is −2: unlike a mere reparametrization of the
integrand this theorem certifies the Jacobian and Bochner integrability. -/
theorem center_integral (F:Vec 2→ℂ) (hF:Integrable F) (cF:Continuous F) :
    (∫x:Vec 2,F x)=2*(∫s:ℝ,∫t:ℝ,F (xy s t)) := by
  let μ : Measure (Vec 2) := volume.map center
  have hd : LinearMap.det center≠0 := by rw [center_det];norm_num
  have hmap : μ=ENNReal.ofReal (1/2:ℝ) • volume := by
    dsimp only [μ];rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hd,center_det];norm_num
  have hμ : Integrable F μ := by rw [hmap];exact hF.smul_measure ENNReal.ofReal_ne_top
  have cm := center.continuous_of_finiteDimensional.measurable.aemeasurable (μ:=volume)
  have hi : Integrable (F ∘ center) := (integrable_map_measure hμ.aestronglyMeasurable cm).mp hμ
  have hp:=MeasurePreserving.symm MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow ℝ)
  have hx : (F ∘ center) ∘ MeasurableEquiv.finTwoArrow.symm=(fun p:ℝ×ℝ=>F (xy p.1 p.2)) := by
    funext p;exact congrArg F (center_xy p)
  have hI := hp.integrable_comp_of_integrable hi
  rw [hx] at hI
  have h1 : (∫p:ℝ×ℝ,F (xy p.1 p.2))=∫x:Vec 2,F (center x) := by
    calc _ = ∫p:ℝ×ℝ,(F ∘ center) (MeasurableEquiv.finTwoArrow.symm p) := integral_congr_ae (.of_forall fun p=>(congrArg F (center_xy p)).symm)
         _ = _ := hp.integral_comp' (F ∘ center)
  have h2 : (∫x:Vec 2,F (center x))=((1/2:ℝ):ℂ)*(∫x:Vec 2,F x) := by
    rw [←integral_map cm (cF.aestronglyMeasurable)];change (∫x,F x ∂μ)=_
    rw [hmap,integral_smul_measure,ENNReal.toReal_ofReal (by norm_num),Complex.real_smul]
  have h3:=integral_prod (fun p:ℝ×ℝ=>F (xy p.1 p.2)) hI
  change (∫p:ℝ×ℝ,F (xy p.1 p.2))=(∫s:ℝ,∫t:ℝ,F (xy s t)) at h3
  rw [←h3,h1,h2];push_cast;ring

lemma bprod (s t:ℝ) : boltz (s+t)*boltz (s-t)=1/(2*(cosh s+cosh t)) := by
  let u:ℝ:=(s+t)/2;let v:ℝ:=(s-t)/2
  have he : cosh s+cosh t=2*cosh u*cosh v := by
    calc _ = cosh (u+v)+cosh (u-v) := by congr 2 <;> dsimp [u,v] <;> ring
         _ = _ := by rw [cosh_add,cosh_sub];ring
  change (2*cosh u)⁻¹*(2*cosh v)⁻¹=_
  rw [he];field_simp

def shape (k:ℕ) (s t:ℝ) := tanh (t/k)^2/(cosh s+cosh t)
def scale (k:ℕ) := (2*(4*π*k)^2)⁻¹
lemma minor_chart {k:ℕ} (hk:0<k) (s t:ℝ) : minor k (xy s t)=scale k*shape k s t := by
  rw [minor_eq_reduced hk]
  have hp (f:Fin 2→Fin 2→ℝ) : pairProd f=f 0 1 := by
    simp [pairProd,Finset.prod_filter,Fin.prod_univ_two]
  rw [reducedIntegrand,hp,Fin.prod_univ_two]
  change weight k (s+t)*weight k (s-t)*tanh (((s-t)-(s+t))/(2*(k:ℝ)))^2=_
  have he : ((s-t)-(s+t))/(2*(k:ℝ))= -(t/k) := by ring
  rw [he,tanh_neg,neg_sq,weight,weight,div_mul_div_comm,bprod,shape,scale]
  have hn : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  field_simp [hn,show cosh s+cosh t≠0 by positivity] <;> ring

theorem partition_shape {k:ℕ} (hk:0<k) (m:ℝ) :
    partition k 2 m=(scale k:ℂ)*(∫s:ℝ,char (-m) s*((∫t:ℝ,shape k s t:ℝ):ℂ)) := by
  let F (x:Vec 2) := twist (-m/2) x*(minor k x:ℂ)
  have cF : Continuous F := (twist_cont _).mul (Complex.continuous_ofReal.comp (continuous_minor hk))
  have hi : Integrable F := by
    apply (minor_integrable hk).mono' cF.aestronglyMeasurable;apply Eventually.of_forall;intro x
    simp [F,twist_norm,Real.norm_eq_abs,abs_of_nonneg (minor_bounds hk x).1]
  have hw (s t:ℝ) : F (xy s t)=(scale k:ℂ)*(char (-m) s*(shape k s t:ℂ)) := by
    have ht : twist (-m/2) (xy s t)=char (-m) s := by
      unfold twist char;congr 3;simp [total,Fin.sum_univ_two,xy];ring
    dsimp only [F];rw [ht,minor_chart hk];push_cast;ring
  unfold partition;change ((2:ℕ).factorial:ℂ)⁻¹*(∫x,F x)=_
  rw [center_integral F hi cF];simp_rw [hw,integral_const_mul]
  simp_rw [integral_complex_ofReal]
  norm_num [Nat.factorial];ring

end AdS4CFT3.MassGas.Two
