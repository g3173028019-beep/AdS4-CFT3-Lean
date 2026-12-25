import AdS4CFT3.ThermalHairPolarRetainedCurrent
import AdS4CFT3.ThermalHairPolarMissingRows

/-!
# Reconstructing all polar Einstein–scalar rows from four constrained data

The five first-order equations are joined by just one *initial* Einstein
constraint; all other derivative, trace, and mixed rows in SliceEquations
follow along the open exterior. In contrast to reducing only a wave row,
this direction excludes additional solutions of the reduced system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Hamilton
open Set Filter
open scoped Topology

variable {g γ R lam : ℝ} {D S φ : ℝ→ℝ} {z : ℂ} {w : ℝ→Vec}

lemma scalar_momentum_state (A : QPolarBackData g γ R D S φ) {r : ℝ} (e : R<r)
    (W : HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    polarMomentum S (fun t=>w t 3) r=w r 4 := by
  unfold polarMomentum;rw [(hasDerivAt_pi.mp W 3).deriv]
  change (r:ℂ)^2*(S r:ℂ)*(w r 4/((r:ℂ)^2*(S r:ℂ)))=w r 4
  field_simp [Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne',Complex.ofReal_ne_zero.mpr (A.speed r e).ne']

lemma state_scalar_equation (A : QPolarBackData g γ R D S φ)
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) {r : ℝ} (e : R<r) :
    DifferentiableAt ℝ (polarMomentum S (fun t=>w t 3)) r ∧
    reducedKG D S (deriv φ) (fun t=>w t 0) (fun t=>w t 3) z γ lam (qPotentialD g (φ r)) (profileMass g (φ r)) r=0 := by
  have eq:polarMomentum S (fun t=>w t 3)=ᶠ[𝓝 r] (fun t=>w t 4):=by
    filter_upwards [Ioi_mem_nhds e] with t h using scalar_momentum_state A h (W t h)
  have j:=(hasDerivAt_pi.mp (W r e) 4).congr_of_eventuallyEq eq
  refine ⟨j.differentiableAt,?_⟩
  dsimp only [reducedKG,probeKG];rw [j.deriv,metric_coupling_simplifies A e]
  dsimp [dyn,vectorField];push_cast;ring

lemma state_momentum (A : QPolarBackData g γ R D S φ)
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r) :
    MomentumConstraints R γ D S (deriv φ) z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  constructor <;> intro r e
  · apply (density_amplitude_jet (A.lapseSmooth r e).hasDerivAt (A.speedSmooth r e).hasDerivAt
      (hasDerivAt_pi.mp (W r e) 1)).congr_deriv
    dsimp [densitySlope,dyn,vectorField,qOrbitSlope]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (A.speed r e).ne',Complex.ofReal_ne_zero.mpr (A.lapse r e).ne'];ring
  · apply (density_amplitude_jet (A.lapseSmooth r e).hasDerivAt (A.speedSmooth r e).hasDerivAt
      (hasDerivAt_pi.mp (W r e) 0)).congr_deriv
    rw [(hasDerivAt_pi.mp (W r e) 2).deriv]
    dsimp [densitySlope,dyn,vectorField,qOrbitSlope]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (A.speed r e).ne',Complex.ofReal_ne_zero.mpr (A.lapse r e).ne'];ring

theorem reconstructed_slice (A : QPolarBackData g γ R D S φ)
    (Z : ∀ r,R<r → 0<qOrbitSlope D S r) (P : ∀ r,R<r → DifferentiableAt ℝ φ r)
    (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (W : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r)
    {c : ℝ} (c0 : R<c) (h : einsteinCurrent g γ lam D S φ z w c=0) :
    SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3) := by
  have cc:=fun r (e : R<r)=>recovered_angular A Z P PP W c0 h e
  have ss:=fun r (e : R<r)=>state_scalar_equation A W e
  have dh (i : Fin 5) (r : ℝ) (e : R<r):=(hasDerivAt_pi.mp (W r e) i).differentiableAt
  refine ⟨dh 0,dh 1,dh 2,fun r e=>(cc r e).2,dh 3,fun r e=>(ss r e).1,
    state_momentum A W,fun r e=>(ss r e).2,fun r e=>(cc r e).1,?_,?_⟩
  · intro r e
    apply (actual_hamiltonian_elimination A e (Z r e) (cc r e).2 (cc r e).1).mpr
    rw [(hasDerivAt_pi.mp (W r e) 2).deriv,(hasDerivAt_pi.mp (W r e) 3).deriv]
    have m:=congrFun (actual_flow_matches (lam:=lam) A e (Z r e).ne' z (w r)) 2
    exact m.symm
  · intro r e
    have curr:=current_transport A Z P PP W c0 e
    rw [h,mul_zero] at curr
    have Q:=(actual_retained_constraint (lam:=lam) A e (Z r e).ne' z (w r)).mp curr
    rw [(hasDerivAt_pi.mp (W r e) 2).deriv]
    have m:=congrFun (actual_flow_matches (lam:=lam) A e (Z r e).ne' z (w r)) 2
    unfold retained at Q
    dsimp only [dyn];rw [←m];exact Q

#print axioms reconstructed_slice
end AdS4CFT3.Scalar.Thermal.Polar.Hamilton
