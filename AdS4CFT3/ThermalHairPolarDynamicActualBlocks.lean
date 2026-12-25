import AdS4CFT3.ThermalHairPolarDynamicRealHamiltonian
import AdS4CFT3.ThermalHairPolarDynamicCoupledEnergyCriterion

/-!
# True real Hamiltonian blocks on the finite-hair physical solution

The phase map uses only the original five-cell perturbation. Its full
real matrix derives from the exact four-dimensional RHS; the
coefficient entries are real at real growth frequency. This establishes
the actual BlockPath in the S-deformation criterion without assigning an
unproved sign to the potential block.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate

def realBlocks (A : PhaseCell→PhaseCell):RealBlocks:=
  ⟨(entry A 0 2).re,(entry A 0 3).re,(entry A 1 3).re,
   (entry A 0 0).re,(entry A 0 1).re,(entry A 1 0).re,(entry A 1 1).re,
   (entry A 2 0).re,(entry A 2 1).re,(entry A 3 1).re⟩

def canonicalRead (u : PhaseCell):Canonical:=⟨u 0,u 1,u 2,u 3⟩

theorem real_block_readout {A : PhaseCell→PhaseCell} (H : HamiltonianOperator A)
    (E : ∀i j,conj (entry A i j)=entry A i j) (u : PhaseCell):
    canonicalRead (A u)=canonicalVelocity (realBlocks A) (canonicalRead u):=by
  have C (i j : Fin 4):((entry A i j).re:ℂ)=entry A i j:=Complex.conj_eq_iff_re.mp (E i j)
  obtain ⟨x,y,p,q⟩:=hamiltonian_coordinate_expansion H u
  obtain ⟨f,g⟩:=hamiltonian_symmetric_blocks H
  dsimp [canonicalRead,canonicalVelocity,realBlocks]
  simp only [C]
  rw [x,y,p,q,f,g]

variable {R : ℝ} {d s Z p b mass : ℝ→ℝ} {γ lam z : ℝ}

def actualOperator (d s Z p b mass : ℝ→ℝ) (γ lam z : ℝ) (r : ℝ):PhaseCell→PhaseCell:=
  physicalCanonicalRHS (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift mass) γ lam z r

def actualBlocks (d s Z p b mass : ℝ→ℝ) (γ lam z : ℝ) (r : ℝ):RealBlocks:=
  realBlocks (actualOperator d s Z p b mass γ lam z r)

def actualPhase (d s Z p b : ℝ→ℝ) (γ lam z : ℝ) (w : ℝ→Cell) (r : ℝ):Canonical:=
  canonicalRead (phaseCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r)

set_option maxHeartbeats 1800000 in
theorem actual_block_path
    (G : PhysicalJets (lam:=(lam:ℂ)) R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ)
    (B : ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift mass) γ)
    (S : SmoothBackground R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b))
    {w : ℝ→Cell}
    (W : OnShell R (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) (realLift mass) γ lam z w)
    (gn : γ≠0) (ln : lam≠0) (l2 : lam+2≠0) (zn : z≠0) (dn : ∀r>R,d r≠0):
    BlockPath R (actualBlocks d s Z p b mass γ lam z) (actualPhase d s Z p b γ lam z w):=by
  have g0:(γ:ℂ)≠0:=Complex.ofReal_ne_zero.mpr gn
  have l0:(lam:ℂ)≠0:=Complex.ofReal_ne_zero.mpr ln
  have l02:(lam:ℂ)+2≠0:=by exact_mod_cast l2
  have z0:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zn
  have J (r : ℝ) (hr : R<r):∀i,
      HasDerivAt (fun t=>phaseCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w t i)
      (actualOperator d s Z p b mass γ lam z r
        (phaseCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r) i) r:=
    hasDerivAt_pi.mp (actual_canonical_flow G S W g0 l0 l02 z0 hr (Complex.ofReal_ne_zero.mpr (dn r hr)))
  have E (r : ℝ) (hr : R<r) :
      canonicalRead (actualOperator d s Z p b mass γ lam z r
        (phaseCurve (realLift d) (realLift s) (realLift Z) (realLift p) (realLift b) γ lam z w r))=
      canonicalVelocity (actualBlocks d s Z p b mass γ lam z r) (actualPhase d s Z p b γ lam z w r):=
    real_block_readout (actual_local_hamiltonian_operator G B S g0 l0 l02 z0 hr (Complex.ofReal_ne_zero.mpr (dn r hr)))
      (actual_operator_real_basis G S hr) _
  constructor
  · intro r hr
    have eq:=congrArg Canonical.x (E r hr)
    dsimp only [canonicalRead] at eq
    rw [←eq]
    exact J r hr 0
  · intro r hr
    have eq:=congrArg Canonical.y (E r hr)
    dsimp only [canonicalRead] at eq
    rw [←eq]
    exact J r hr 1
  · intro r hr
    have eq:=congrArg Canonical.p (E r hr)
    dsimp only [canonicalRead] at eq
    rw [←eq]
    exact J r hr 2
  · intro r hr
    have eq:=congrArg Canonical.q (E r hr)
    dsimp only [canonicalRead] at eq
    rw [←eq]
    exact J r hr 3

#print axioms actual_block_path
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
