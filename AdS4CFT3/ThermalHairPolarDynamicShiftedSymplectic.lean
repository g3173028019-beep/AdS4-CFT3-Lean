import AdS4CFT3.ThermalHairPolarDynamicFrequencyReducedChart
import AdS4CFT3.ThermalHairPolarDynamicLocalHamiltonian

/-!
# Symplecticity of the true frequency-removing chart

The z² shift is symmetric even at complex frequency, so its
bilinear canonical two-form is unchanged before taking any
conjugate or spectral reflection. This permits transport of the
actual Hamiltonian structure to the reduced spectral pencil.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

theorem frequency_shift_symplectic (r d s Z p γ lam z:ℂ) (u v:PhaseCell):
    standardForm (freqAdjustedPhase r d s Z p γ lam z u)
      (freqAdjustedPhase r d s Z p γ lam z v)=standardForm u v:=by
  unfold standardForm alt freqAdjustedPhase
  simp only [phasePack_zero,phasePack_one,phasePack_two,phasePack_three]
  ring

theorem frequency_shift_inverse (r d s Z p γ lam z:ℂ) (u:PhaseCell):
    phasePack
      (freqAdjustedPhase r d s Z p γ lam z u 0)
      (freqAdjustedPhase r d s Z p γ lam z u 1)
      (freqAdjustedPhase r d s Z p γ lam z u 2-
        z^2*(freqDiagonal r d s Z p γ lam*freqAdjustedPhase r d s Z p γ lam z u 0-
          freqCross r d s Z p γ lam*freqAdjustedPhase r d s Z p γ lam z u 1))
      (freqAdjustedPhase r d s Z p γ lam z u 3+
        z^2*freqCross r d s Z p γ lam*freqAdjustedPhase r d s Z p γ lam z u 0)=u:=by
  unfold freqAdjustedPhase
  simp only [phasePack_zero,phasePack_one,phasePack_two,phasePack_three,add_sub_cancel_right,sub_add_cancel]
  funext i
  fin_cases i <;> rfl

theorem reduced_quad_identity {r d s Z p b γ lam z:ℂ} (sn:s≠0) (zn:z≠0) (u:Quad):
    let w:=reducedPhysical r d s Z p b γ lam z u
    let v:=read r s p z w
    (⟨v.grav,v.scalar,v.area,v.normal-z^2*normalFreqShift r d s Z p lam*v.grav⟩:Quad)=u:=by
  dsimp only
  rw [reduced_read_inverse sn zn]
  dsimp [liftQuadFrequency]
  congr 1 <;> ring

theorem reduced_physical_constrained {r d s Z p b γ lam z:ℂ} (rn:r≠0) (sn:s≠0) (zn:z≠0)
    (Tn:total r d s Z p γ lam≠0) (u:Quad):
    diagonal r d s Z p b γ lam z (reducedPhysical r d s Z p b γ lam z u)=0:=
  restored_diagonal rn sn zn d Z p b γ lam Tn _

#print axioms frequency_shift_symplectic
#print axioms reduced_quad_identity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
