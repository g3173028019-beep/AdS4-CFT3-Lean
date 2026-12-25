import AdS4CFT3.ThermalHairPolarSpectralPoleResidue

/-!
# When a simple polar source zero must be visible in the full response

Boundary observability on the incoming two-plane suffices: no nonzero
linear combination can annihilate both sources and all physical outputs.
The two actual basis drives are tested rather than permitting an
unphysical frequency-dependent source. At a hypothetical simple zero,
one of these two fixed drives has no finite output limit. The full
residue has exactly rank one (a nonzero column and all minors zero);
an individual projected component can still have no pole.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter
open scoped Topology

def SpectralMatrix.observable (M : SpectralMatrix) (U V : ℂ→Cell) (z : ℂ) : Prop :=
  ∀c v : ℂ,c*M.m₀ z+v*M.m₁ z=0 → c*M.j₀ z+v*M.j₁ z=0 →
    c • U z+v • V z=0 → c=0 ∧ v=0

theorem SpectralMatrix.visible_residue {M : SpectralMatrix} {U V : ℂ→Cell} {z d : ℂ}
    (A : M.IsAnalyticAt z) (simple : HasDerivAt M.det d z) (nz : d≠0) (zero : M.det z=0)
    (obs : M.observable U V z) :
    M.poleVector U V 1 0 z d≠0 ∨ M.poleVector U V 0 1 z d≠0 := by
  by_contra! P
  have unit:=inv_ne_zero nz
  have p: M.numerator U V 1 0 z=0:=(smul_eq_zero.mp P.1).resolve_left unit
  have q: M.numerator U V 0 1 z=0:=(smul_eq_zero.mp P.2).resolve_left unit
  unfold SpectralMatrix.numerator at p q
  simp only [one_mul,mul_zero,sub_zero,zero_sub,mul_one,zero_mul] at p q
  unfold SpectralMatrix.det at zero
  have a:=obs (M.j₁ z) (-M.j₀ z) (by linear_combination (norm:=ring) zero) (by ring) p
  have b:=obs (-M.m₁ z) (M.m₀ z) (by ring) (by linear_combination (norm:=ring) zero) q
  exact M.nonzero_adjugate A simple nz ⟨b.2,neg_eq_zero.mp b.1,neg_eq_zero.mp a.2,a.1⟩

theorem SpectralMatrix.full_response_pole {M : SpectralMatrix} {U V : ℂ→Cell} {z d : ℂ}
    (A : M.IsAnalyticAt z) (u : AnalyticAt ℂ U z) (v : AnalyticAt ℂ V z)
    (simple : HasDerivAt M.det d z) (nz : d≠0) (zero : M.det z=0) (obs : M.observable U V z) :
    ((¬∃L : Cell,Tendsto (M.tensor U V 1 0) (𝓝[≠]z) (𝓝 L)) ∨
     (¬∃L : Cell,Tendsto (M.tensor U V 0 1) (𝓝[≠]z) (𝓝 L))) ∧
    (∀i j : Fin 5,M.poleVector U V 1 0 z d i*M.poleVector U V 0 1 z d j-
      M.poleVector U V 1 0 z d j*M.poleVector U V 0 1 z d i=0) := by
  refine ⟨?_,M.residue_minors U V zero d⟩
  rcases M.visible_residue A simple nz zero obs with h|h
  · exact Or.inl (pole_cannot_be_continuous h (M.simple_response_residue A u v zero simple nz 1 0))
  · exact Or.inr (pole_cannot_be_continuous h (M.simple_response_residue A u v zero simple nz 0 1))

#print axioms SpectralMatrix.full_response_pole
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
