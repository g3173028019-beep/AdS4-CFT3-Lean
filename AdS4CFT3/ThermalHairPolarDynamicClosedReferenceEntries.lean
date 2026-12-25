import AdS4CFT3.ThermalHairPolarDynamicExplicitScalarPotential
import AdS4CFT3.ThermalHairPolarDynamicReducedPencilBlocks

/-!
# Exact entries of the remaining physical reference matrix

The actual real reduced Hamiltonian reference (z=1) now has all
drift and potential entries read out from explicit geometric
columns. Its frequency-independent V₀ is the reference lower
block minus the proven positive spectral weight. The scalar
V₀22 formula retains precisely the actual background Darboux
coefficient derivatives; no sign is assigned to these terms.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex

variable {R:ℝ} {d s Z p b M:ℝ→ℝ} {γ lam:ℝ}

theorem actual_reference_entries
    (G:PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ)
    (S:SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    (gn:γ≠0) (ln:lam≠0) (l2:lam+2≠0) {r:ℝ} (hr:R<r) (dn:d r≠0)
    (en:∀t>R,ell t (d t) (s t) (Z t) lam≠0):
    let A:=referenceBlocks d s Z p b M γ lam r
    A.d11=(gravDrift11 r (d r) (s r) (p r) γ lam).re ∧
    A.d12=(gravDrift12 r (d r) (s r) (Z r) (p r) (b r) γ lam).re ∧
    A.d21=(scalarDrift21 r (d r) (s r) (Z r) (p r) γ lam).re ∧
    A.d22=(scalarDrift22 r (d r) (s r) (Z r) (p r) (b r) γ lam).re ∧
    A.v11=(gravPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam).re+
      weight11R r (d r) (s r) (Z r) (p r) γ lam ∧
    A.v12=(mixedPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam).re+
      weight12R r (d r) (s r) (Z r) (p r) γ lam ∧
    A.v22=(scalarPotentialBase (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam r).re+
      weight22R r (s r) γ:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.background.radius.trans hr).ne'
  have d0:(d r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr dn
  have g0:(γ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr gn
  have l0:(lam:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ln
  have l02:(lam:ℂ)+2≠0:=by exact_mod_cast l2
  have sn:=G.background.positiveSpeed r hr
  have tn:=G.chartTotal r hr
  let F:=reducedOperator (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift M) γ lam 1 r
  have H:HamiltonianOperator F:=actual_reduced_hamiltonian_operator G B S g0 l0 l02 one_ne_zero hr d0 en
  have sx:entry F 2 1=entry F 3 0:=(hamiltonian_symmetric_blocks H).2
  have e:basisPhase 0=phasePack 1 0 0 0:=by funext i;fin_cases i <;> rfl
  have f:basisPhase 1=phasePack 0 1 0 0:=by funext i;fin_cases i <;> rfl
  have u:decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (basisPhase 0)=⟨1,0,0,0⟩:=by
    rw [e];dsimp [decode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three];simp
  have v:decode r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (basisPhase 1)=
      scalarColumnQuad r (d r) (s r) (Z r) (p r) (b r) γ lam:=by
    rw [f];rfl
  obtain ⟨X,Y⟩:=grav_drift_reduced_column (M:=(M r:ℂ)) (b:=(b r:ℂ)) (z:=1) rn sn one_ne_zero tn (en r hr)
  obtain ⟨P,Q⟩:=scalar_configuration_drift_frequency_shift (b:=(b r:ℂ)) (M:=(M r:ℂ)) (z:=1)
    rn d0 sn g0 l0 l02 one_ne_zero tn
  obtain ⟨V1,V2⟩:=explicit_grav_potential_column (mass:=realLift M) (d:=realLift d) (s:=realLift s)
    (Z:=realLift Z) (p:=realLift p) (b:=realLift b) (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) (z:=1)
    (G.background.radius.trans hr).ne' sn one_ne_zero tn (en r hr) 1
  have V3:=exact_scalar_reference_potential (M:=realLift M) (d:=realLift d) (s:=realLift s)
    (Z:=realLift Z) (p:=realLift p) (b:=realLift b) (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) (z:=1)
    (G.background.radius.trans hr).ne' sn one_ne_zero tn (en r hr)
  obtain ⟨a,c,k⟩:=weight_cast r (d r) (s r) (Z r) (p r) γ lam
  change (entry F 0 0).re=_ ∧ (entry F 0 1).re=_ ∧ (entry F 1 0).re=_ ∧ (entry F 1 1).re=_ ∧
      (entry F 2 0).re=_ ∧ (entry F 2 1).re=_ ∧ (entry F 3 1).re=_
  rw [sx]
  unfold entry F reducedOperator
  simp only [realLift,u,v]
  refine ⟨congrArg Complex.re X,congrArg Complex.re P,congrArg Complex.re Y,congrArg Complex.re Q,?_,?_,?_⟩
  · have h:=congrArg Complex.re V1
    simpa only [realLift,one_pow,one_mul,mul_one,a,Complex.add_re,Complex.ofReal_re] using h
  · have h:=congrArg Complex.re V2
    simpa only [realLift,one_pow,one_mul,mul_one,c,Complex.add_re,Complex.ofReal_re] using h
  · have h:=congrArg Complex.re V3
    simpa only [realLift,one_pow,one_mul,k,Complex.add_re,Complex.ofReal_re] using h

#print axioms actual_reference_entries
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
