import AdS4CFT3.ThermalHairPolarDynamicPhaseSymplecticPlane

/-! Every phase tending to zero at the true incoming end belongs pointwise to the two-column Lagrangian plane. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

theorem incoming_column_span_at_radius {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q:ℂ}
    {u v₀ v₁:ℝ→Canonical} (U:PencilPath R A K q u) (V₀:PencilPath R A K q v₀) (V₁:PencilPath R A K q v₁)
    (IU:CanonicalIncoming R u) (I₀:CanonicalIncoming R v₀) (I₁:CanonicalIncoming R v₁)
    {r:ℝ} (hr:R<r) (ind:LinearIndependent ℂ ![stateCell (v₀ r),stateCell (v₁ r)]):
    ∃a b:ℂ,a•stateCell (v₀ r)+b•stateCell (v₁ r)=stateCell (u r):=by
  let basis:Fin 2→PhaseCell:=![stateCell (v₀ r),stateCell (v₁ r)]
  have iso:∀i j,phaseForm (basis i) (basis j)=0:=by
    intro i j
    fin_cases i <;> fin_cases j
    · exact phaseForm_alternating _
    · exact incoming_pencil_isotropic V₀ V₁ I₀ I₁ r hr
    · exact incoming_pencil_isotropic V₁ V₀ I₁ I₀ r hr
    · exact phaseForm_alternating _
  have orth:∀i,phaseForm (basis i) (stateCell (u r))=0:=by
    intro i
    fin_cases i
    · exact incoming_pencil_isotropic V₀ U I₀ IU r hr
    · exact incoming_pencil_isotropic V₁ U I₁ IU r hr
  have mem:=phaseForm_orthogonal_of_generators orth
  rw [←phaseForm_lagrangian_plane ind iso] at mem
  obtain ⟨c,e⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp mem
  refine ⟨c 0,c 1,?_⟩
  simpa [Fin.sum_univ_two,basis] using e

#print axioms incoming_column_span_at_radius

end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
