import AdS4CFT3.HydroElectricRNFiniteKPolarLocalMaxwell
/-!
# Actual local original component Maxwell fields for every causal source

The actual physical UV source-normalized ingoing solution yields
local original metric and Maxwell component curves at every
regular point of the exterior. They satisfy the physical
invariant reconstruction, radial Einstein constraints and all
Maxwell dynamical/constraint equations there. Their arbitrary
initial component vector is not claimed to solve the remaining
dynamical Einstein equations without additional compatibility.
-/
noncomputable section
open Complex Real Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

theorem PhysicalFamily.actual_local_maxwell_components (F:PhysicalFamily) {s:ℂ}
    (S:s∈closedRight) (M:MetricSources) (A:ElectricSources) {u:ℝ}
    (U:u∈Ioo 0 1) (p:ComponentVector):
    ∃ψ ψd v vd:ℝ→ℂ,
      InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd ∧
      CoupledUV F.a F.K F.μ s (F.h M s) (F.z A s) M (F.normal S M A) ψ ψd v vd ∧
      ∃g:ℝ→ComponentVector, g u=p ∧ ∃ε>0,
      let J:=Ioo (u-ε) (u+ε)
      let Φ:=fun t=>fieldSch F.a s ψ t/(F.K:ℂ)
      let V:=fun t=>fieldSch F.a s v t/((F.K:ℂ)*(F.μ:ℂ))
      let Vd:=fun t=>slopeSch F.a s v vd t/((F.K:ℂ)*(F.μ:ℂ))
      let D:=fun x=>transportVector F.a F.K F.μ F.q (F.w s) Φ V Vd x (g x)
      J⊆Ioo (0:ℝ) 1 ∧ (∀x∈J,HasDerivAt g (D x) x) ∧
      MaxwellOn F.a F.μ F.q (F.w s) (vecCurves g) (vecCurves D) J ∧
      ∀x∈J,ReconstructionRows F.a F.μ F.q (F.w s) x (f F.a x) (fp F.a x)
        (invariantDen F.a F.K x) (Φ x) (V x) (Vd x) ((vecCurves g).point x)
        ((vecCurves D).slope x):=by
  obtain ⟨ψ,ψd,v,vd,L,T,g,g0,ε,E,Y,H⟩:=F.actual_local_component S M A U p
  have wave:=coupled_schwarz_physical F.apos.le F.hot F.Kpos L
  let Φ:=fun t=>fieldSch F.a s ψ t/(F.K:ℂ)
  let V:=fun t=>fieldSch F.a s v t/((F.K:ℂ)*(F.μ:ℂ))
  let Vd:=fun t=>slopeSch F.a s v vd t/((F.K:ℂ)*(F.μ:ℂ))
  have ad:∀x∈Ioo (u-ε) (u+ε),HasDerivAt V (Vd x) x:=
    fun x X=>(wave.electricDeriv x (Y X)).div_const _
  have R:=physical_local_transport_rows F.μpos F.hot F.q0 isOpen_Ioo Y ad H
  exact ⟨ψ,ψd,v,vd,L,T,g,g0,ε,E,Y,H,R.1,R.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

