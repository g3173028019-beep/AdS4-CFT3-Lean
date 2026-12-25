import AdS4CFT3.HydroElectricRNViscousSoundFront
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exact entropy produced by a spatially resolved weak conformal sound front

The local source is η/T times the squared velocity gradient in two
spatial dimensions. All integrals here are ordinary laboratory-distance
integrals. Their value is independent of η once the damping rate is
η/(2w); η continues to determine the observable width of the layer.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous

def accumulated (d Γ x : ℝ) :=
  -(d^2)*waveRate d Γ*((direction d Γ x)^2/2-(direction d Γ x)^3/3)

theorem accumulated_gradient (d Γ x : ℝ) :
    HasDerivAt (accumulated d Γ) ((gradient d Γ x)^2) x := by
  have f:=shape_deriv d Γ x
  apply ((((f.pow 2).div_const 2).fun_sub ((f.pow 3).div_const 3)).const_mul (-(d^2)*waveRate d Γ)).congr_deriv
  unfold gradient; ring

theorem accumulated_limits {d Γ : ℝ} (dp : 0<d) (gp : 0<Γ) :
    Tendsto (accumulated d Γ) atBot (𝓝 (-(d^2)*waveRate d Γ/6)) ∧
    Tendsto (accumulated d Γ) atTop (𝓝 0) := by
  let M:=fun u:ℝ=> -(d^2)*waveRate d Γ*(u^2/2-u^3/3)
  have c:Continuous M := by unfold M; fun_prop
  have k:0<waveRate d Γ := by unfold waveRate; positivity
  have left:=(c.tendsto 1).comp (occupation_limits.2.comp (tendsto_id.const_mul_atBot k))
  have right:=(c.tendsto 0).comp (occupation_limits.1.comp (tendsto_id.const_mul_atTop k))
  constructor
  · have e:M 1= -(d^2)*waveRate d Γ/6 := by unfold M; ring
    rw [←e]; exact left
  · have e:M 0=0 := by simp [M]
    rw [←e]; exact right

theorem gradient_reflect (d Γ x : ℝ) : gradient d Γ (-x)=gradient d Γ x := by
  unfold gradient direction; rw [mul_neg,occupation_reflect]; ring

theorem integrated_gradient {d Γ : ℝ} (dp : 0<d) (gp : 0<Γ) :
    Integrable (fun x:ℝ=>(gradient d Γ x)^2) ∧ (∫x:ℝ,(gradient d Γ x)^2)=d^3/(24*Γ) := by
  let F:=fun x:ℝ=>(gradient d Γ x)^2
  have p:IntegrableOn F (Ioi (0:ℝ)) := integrableOn_Ioi_deriv_of_nonneg'
    (fun x _=>accumulated_gradient d Γ x) (fun _ _=>sq_nonneg _) (accumulated_limits dp gp).2
  have n:IntegrableOn F (Iio (0:ℝ)) := by
    have j:=(MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg (volume:Measure ℝ))
      (Homeomorph.neg ℝ).measurableEmbedding).2 p
    simpa [F,Function.comp_def,gradient_reflect] using j
  have f:Integrable F := by
    rw [← integrableOn_univ,← Iic_union_Ioi (a:=(0:ℝ)),integrableOn_union]
    exact ⟨(integrableOn_Iic_iff_integrableOn_Iio (f:=F)).mpr n,p⟩
  refine ⟨f,?_⟩
  rw [integral_of_hasDerivAt_of_tendsto (fun x=>accumulated_gradient d Γ x) f
    (accumulated_limits dp gp).1 (accumulated_limits dp gp).2]
  unfold waveRate; ring

def localEntropy (η T d Γ x : ℝ) := η/T*(gradient d Γ x)^2

/-- Retain the independent transport parameters in the first formula;
only subsequently impose the sound pole's hydrodynamic attenuation. -/
theorem resolved_entropy {d Γ : ℝ} (dp : 0<d) (gp : 0<Γ) (η T : ℝ) :
    Integrable (localEntropy η T d Γ) ∧
      (∫x:ℝ,localEntropy η T d Γ x)=η/T*(d^3/(24*Γ)) := by
  obtain ⟨I,J⟩:=integrated_gradient dp gp
  exact ⟨I.const_mul _,by unfold localEntropy; rw [integral_const_mul,J]⟩

/-- The cubic entropy normalization and the inverse-amplitude width
are physically distinct measurements. Both survive the charged EOS. -/
theorem conformal_front_budget {d η T P : ℝ} (dp : 0<d) (ep : 0<η) (tp : 0<T) (pp : 0<P) :
    let Γ:=η/(2*(3*P))
    (∫x:ℝ,localEntropy η T d Γ x)=P*d^3/(4*T) ∧ frontWidth d Γ=4*η/(3*P*d) := by
  let Γ:=η/(2*(3*P)); have gp:0<Γ := by unfold Γ; positivity
  dsimp only
  constructor
  · rw [(resolved_entropy dp gp η T).2]; unfold Γ; field_simp [tp.ne',ep.ne',pp.ne']; ring
  · unfold frontWidth; field_simp [pp.ne',dp.ne']; ring

/-- Half of the total weight is deposited on each side of the steepest
point; the midpoint is not a delta-function convention. -/
theorem symmetric_deposition {d Γ η T : ℝ} (dp : 0<d) (gp : 0<Γ) :
    (∫x in Ioi (0:ℝ),localEntropy η T d Γ x)=η/T*(d^3/(48*Γ)) := by
  let F:=localEntropy η T d Γ
  have I:Integrable F := (resolved_entropy dp gp η T).1
  have H:=integral_comp_neg_Ioi 0 F
  have even(x:ℝ):F (-x)=F x := by unfold F localEntropy; rw [gradient_reflect]
  simp only [even,neg_zero] at H
  have e:=integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi I
  rw [compl_Ioi,←H,(resolved_entropy dp gp η T).2] at e
  change (∫x in Ioi (0:ℝ),F x)=_; linarith only [e,show η/T*(d^3/(24*Γ))=2*(η/T*(d^3/(48*Γ))) by ring]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous
