import AdS4CFT3.ThermalHairJostPhysicalTraces
import AdS4CFT3.ThermalHairCoupledIngoing

/-!
# Project the constructed complex field into the original real Einstein–KG pencil

The phase rotation, both radial momenta and both real frequency
accelerations are matched explicitly. Projection commutes with radial
differentiation, including the regular one-sided EF horizon slope.
This bridges the new existence proof to the old no-kernel and
physical retarded-source definitions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

variable {R : ℝ} {D F U : ℝ→ℝ} {h ψ : ℝ→ℂ} {z a d : ℂ}

lemma qJost_component_momenta {x : ℝ} (J : DifferentiableAt ℝ ψ x) :
    (Jost.momentum (Jost.principal (qArealSpeed D F)) ψ x).re=qBFRadialMomentum D F (qJostX ψ) x ∧
    (Jost.momentum (Jost.principal (qArealSpeed D F)) ψ x).im=qBFRadialMomentum D F (qJostY ψ) x := by
  constructor <;> simp [pow_two,Jost.momentum,Jost.principal,qArealSpeed,qBFRadialMomentum,
    (qJostX_jet J.hasDerivAt).deriv,(qJostY_jet J.hasDerivAt).deriv,Complex.mul_re,Complex.mul_im] <;> ring <;> simp

lemma qJost_original_pencil (Q : Jost.StaticWave R (z^2) (qArealSpeed D F) U ψ) :
    QArealWavePair R z.re z.im D F U (qJostX ψ) (qJostY ψ) := by
  constructor
  · refine ⟨fun x e=>(qJostX_jet (Q.field x e).hasDerivAt).differentiableAt,?_⟩
    intro x e
    apply ((qJostX_jet (Q.kg x e)).congr_of_eventuallyEq ?_).congr_deriv
    · simp [Jost.density,qArealLoadX,qArealTimeWeight,qKGSecondX,qJostX,qJostY,pow_two,Complex.mul_re,Complex.mul_im]
      <;> ring
    · filter_upwards [Ioi_mem_nhds e] with y p using (qJost_component_momenta (D:=D) (F:=F) (Q.field y p)).1.symm
  · refine ⟨fun x e=>(qJostY_jet (Q.field x e).hasDerivAt).differentiableAt,?_⟩
    intro x e
    apply ((qJostY_jet (Q.kg x e)).congr_of_eventuallyEq ?_).congr_deriv
    · simp [Jost.density,qArealLoadY,qArealTimeWeight,qKGSecondY,qJostX,qJostY,pow_two,Complex.mul_re,Complex.mul_im]
      <;> ring
    · filter_upwards [Ioi_mem_nhds e] with y p using (qJost_component_momenta (D:=D) (F:=F) (Q.field y p)).2.symm

lemma qJost_ingoing_components (R : ℝ) (D F : ℝ→ℝ) (z : ℂ) (h : ℝ→ℂ) (x : ℝ) :
    qJostX (Jost.staticField z (qArealTortoise R D F) h) x=qOptX R z.re z.im D F (qJostX h) (qJostY h) x ∧
    qJostY (Jost.staticField z (qArealTortoise R D F) h) x=qOptY R z.re z.im D F (qJostX h) (qJostY h) x := by
  constructor <;> simp [qJostX,qJostY,Jost.staticField,Jost.clockFactor,qOptX,qOptY,qEFRotX,qEFRotY,qOptEnvelope,qOptPhase,
    Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im] <;> ring

lemma qJost_ingoing_pair (R : ℝ) (D F : ℝ→ℝ) (z : ℂ) {h : ℝ→ℂ}
    (H : ∀ x,R<x → DifferentiableAt ℝ h x)
    (T : Tendsto h (𝓝[>]R) (𝓝 a)) (P : Tendsto (deriv h) (𝓝[>]R) (𝓝 d)) :
    QArealIngoingPair R z.re z.im D F (qJostX (Jost.staticField z (qArealTortoise R D F) h))
      (qJostY (Jost.staticField z (qArealTortoise R D F) h)) a.re a.im := by
  have rx:Tendsto (qJostX h) (𝓝[>]R) (𝓝 a.re):=Complex.continuous_re.continuousAt.tendsto.comp T
  have ix:Tendsto (qJostY h) (𝓝[>]R) (𝓝 a.im):=Complex.continuous_im.continuousAt.tendsto.comp T
  have rd:Tendsto (deriv (qJostX h)) (𝓝[>]R) (𝓝 d.re):=by
    apply (Complex.continuous_re.continuousAt.tendsto.comp P).congr'
    filter_upwards [self_mem_nhdsWithin] with x e using (qJostX_jet (H x e).hasDerivAt).deriv.symm
  have id:Tendsto (deriv (qJostY h)) (𝓝[>]R) (𝓝 d.im):=by
    apply (Complex.continuous_im.continuousAt.tendsto.comp P).congr'
    filter_upwards [self_mem_nhdsWithin] with x e using (qJostY_jet (H x e).hasDerivAt).deriv.symm
  exact ⟨_,_,⟨fun x e=>(qJostX_jet (H x e).hasDerivAt).differentiableAt,_,_,rx,rd⟩,
    ⟨fun x e=>(qJostY_jet (H x e).hasDerivAt).differentiableAt,_,_,ix,id⟩,rx,ix,fun x _=>qJost_ingoing_components ..⟩

#print axioms qJost_original_pencil
#print axioms qJost_ingoing_pair
end AdS4CFT3.Scalar.Thermal
