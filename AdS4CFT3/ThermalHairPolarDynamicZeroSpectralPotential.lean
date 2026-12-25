import AdS4CFT3.ThermalHairPolarDynamicRealPencilEnergy
import AdS4CFT3.ThermalHairPolarDynamicReducedPencilBlocks
import AdS4CFT3.ThermalHairPolarDynamicClosedReferenceEntries

/-!
# Reference-independent zero-spectral potential

The real reference at z=1 was chosen only to avoid the singular
stationary physical chart. Subtracting the exact positive spectral
weight produces a well-defined algebraic V₀. Its lower bound
V₀,deformed≥−c W controls the real growth exponent z² directly,
rather than an artificial reference-frequency offset.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

def zeroSpectralBlocks (A:RealBlocks) (W:SpectralWeight):RealBlocks:=addSpectralWeight A W (-1)

theorem spectral_weight_additive (A:RealBlocks) (W:SpectralWeight) (a b:ℝ):
    addSpectralWeight (addSpectralWeight A W a) W b=addSpectralWeight A W (a+b):=by
  dsimp [addSpectralWeight];congr 1 <;> ring

theorem spectral_weight_zero (A:RealBlocks) (W:SpectralWeight):
    addSpectralWeight A W 0=A:=by
  cases A;dsimp [addSpectralWeight];simp

theorem zero_reference_restore (A:RealBlocks) (W:SpectralWeight):
    addSpectralWeight (zeroSpectralBlocks A W) W 1=A:=by
  unfold zeroSpectralBlocks
  rw [spectral_weight_additive,neg_add_cancel,spectral_weight_zero]

theorem zero_reference_deformed_comparison (A:RealBlocks) (W:SpectralWeight) (S T:SymShift) (c:ℝ)
    (H:∀X Y,potentialEnergy (fullShiftBlocks (zeroSpectralBlocks A W) S T) X Y≥
      -c*weightEnergy W X Y):
    ∀X Y,potentialEnergy (fullShiftBlocks A S T) X Y≥-(c-1)*weightEnergy W X Y:=by
  intro X Y
  have e:fullShiftBlocks A S T=addSpectralWeight (fullShiftBlocks (zeroSpectralBlocks A W) S T) W 1:=by
    rw [←shift_commutes_spectral_weight,zero_reference_restore]
  rw [e,spectral_energy_affine]
  linarith [H X Y]

def physicalZeroSpectralBlocks (d s Z p b M:ℝ→ℝ) (γ lam:ℝ) (r:ℝ):RealBlocks:=
  zeroSpectralBlocks (referenceBlocks d s Z p b M γ lam r) (physicalSpectralWeight d s Z p γ lam r)

theorem actual_zero_spectral_potential_entries {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ}
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) {r:ℝ} (hr:R<r) (dn:d r≠0)
    (en:∀t>R,ell t (d t) (s t) (Z t) lam≠0):
    let A:=physicalZeroSpectralBlocks d s Z p b M γ lam r
    A.v11=(gravPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam).re ∧
    A.v12=(mixedPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam).re ∧
    A.v22=(scalarPotentialBase (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam r).re:=by
  obtain ⟨a,b',c,d',e,f,g⟩:=actual_reference_entries G B S gn ln l2 hr dn en
  dsimp only [physicalZeroSpectralBlocks,zeroSpectralBlocks,addSpectralWeight,physicalSpectralWeight]
  rw [e,f,g]
  refine ⟨?_,?_,?_⟩ <;> ring

#print axioms actual_zero_spectral_potential_entries
#print axioms zero_reference_deformed_comparison
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
