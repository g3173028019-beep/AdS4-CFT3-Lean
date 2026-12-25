import AdS4CFT3.ThermalHairPolarDynamicZeroSpectralPotential
import AdS4CFT3.ThermalHairPolarDynamicPhysicalBFShift

/-! # Explicit physical BF-deformed zero-spectral potential

The real-growth comparison uses these three concrete entries. The
frequency-independent symmetric potential is read out from the
actual original Einstein–KG master matrix, and the physical diagonal BF
shift adds exactly the Riccati terms displayed here. No sign
assumption or concealed frequency reference remains in the formulas.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ}

theorem physical_deformed_zero_entries
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) {r:ℝ} (hr:R<r) (dn:d r≠0)
    (en:∀t>R,ell t (d t) (s t) (Z t) lam≠0):
    let A:=physicalZeroSpectralBlocks d s Z p b M γ lam r
    let U:=physicalBFShift d s Z γ lam r
    let D:=shiftDerivative (physicalBFShift d s Z γ lam) r
    let V:=fullShiftBlocks A U D
    V.v11=(gravPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam).re+D.a+
        2*U.a*(gravDrift11 r (d r) (s r) (p r) γ lam).re-U.a^2*k11R r (d r) (s r) (Z r) lam ∧
    V.v12=(mixedPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam).re+
        U.a*(gravDrift12 r (d r) (s r) (Z r) (p r) (b r) γ lam).re+
        U.b*(scalarDrift21 r (d r) (s r) (Z r) (p r) γ lam).re-
        U.a*U.b*k12R r (d r) (s r) (Z r) (p r) lam ∧
    V.v22=(scalarPotentialBase (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam r).re+D.b+
        2*U.b*(scalarDrift22 r (d r) (s r) (Z r) (p r) (b r) γ lam).re-U.b^2*k22R r (s r) (p r) γ lam:=by
  obtain ⟨a,b',c⟩:=actual_zero_spectral_potential_entries G B S gn ln l2 hr dn en
  obtain ⟨d11,d12,d21,d22,v11,v12,v22⟩:=actual_reference_entries G B S gn ln l2 hr dn en
  have sn:s r≠0:=Complex.ofReal_ne_zero.mp (G.background.positiveSpeed r hr)
  obtain ⟨k11',k12',k22'⟩:=reference_kinetic_entries (b:=b) (M:=M) r
    (G.background.radius.trans hr).ne' dn sn gn ln l2 (G.chartTotal r hr)
  let A:=physicalZeroSpectralBlocks d s Z p b M γ lam r
  let U:=physicalBFShift d s Z γ lam r
  let D:=shiftDerivative (physicalBFShift d s Z γ lam) r
  let V:=fullShiftBlocks A U D
  have u:U.c=0:=rfl
  have e:D.c=0:=by
    change deriv (fun _:ℝ=>(0:ℝ)) r=0
    simp
  change V.v11=_ ∧ V.v12=_ ∧ V.v22=_
  dsimp only [V,fullShiftBlocks,A,physicalZeroSpectralBlocks,zeroSpectralBlocks,addSpectralWeight] at *
  rw [v11,v12,v22,d11,d12,d21,d22,k11',k12',k22',u,e]
  dsimp [physicalSpectralWeight]
  refine ⟨?_,?_,?_⟩ <;> ring

#print axioms physical_deformed_zero_entries
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
