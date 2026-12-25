import AdS4CFT3.DiskQESAngularRadialGeneralStateQES
import AdS4CFT3.DiskQESAngularRadialAffineExactPhysicalEntropy

/-!
# Direct physical-z cutoff for general supplied radially represented state entropy
The actual constructed surface is the original nonlinear
radial graph, with finite gradient energy and the actual
cubic vacuum-rim trace. For a supplied arbitrary state
entropy (of the canonical physical disk height), its true
regulated generalized entropy at this graph has the
physical-z finite limit. At a self-consistent fixed point
with convex supplied state entropy and the actual radial
state force representative, this limit minimizes against
the entire weak complete periodic competitor class with
actual measured height and physical UV trace.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def radialGeneralExactPhysicalRegulatedEntropy {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Q : DiskGradientL2→ℝ) (v : RadialHeightBall) (p : ℝ):ℝ :=
  let T:=radial_general_feedback_affine_source S v
  let h:=radialAffinePhysicalGraph eps (F v.1)
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (F v.1)
  fullPhysicalArea p (measuredGraphHeight h) (measuredGraphR h) (measuredGraphA h)/eps-
    2*π/(p*eps)+Q (periodicHeightOperator H P (radialAffineExactWeakQES T))

theorem actual_radial_general_exact_physical_entropy_limit {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Q : DiskGradientL2→ℝ) (v : RadialHeightBall):
    let T:=radial_general_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (F v.1)
    let u:=radialAffineExactWeakQES T
    Tendsto (radialGeneralExactPhysicalRegulatedEntropy S Q v) (𝓝[>] (0:ℝ))
      (𝓝 (-2*π/eps+actualExactWeakGeneralizedEntropy H P Q u eps)) := by
  dsimp only
  let T:=radial_general_feedback_affine_source S v
  let h:=radialAffinePhysicalGraph eps (F v.1)
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (F v.1)
  let u:=radialAffineExactWeakQES T
  have C:0≤16*radialAffineSlopeEnergyScale eps (F v.1):=
    mul_nonneg (by norm_num) (radial_affine_slope_energy_scale_nonneg T)
  have L:=actual_nonradial_three_halves_physical_finite_part H.measuredHeight
    (actual_uniform_half_log_radius_trace C (fun t T0 φ=>radial_affine_graph_uniform_half_trace T T0 φ)) H.finiteQuad
  rw [←weak_physical_area_agrees_actual H] at L
  have E:=(L.div_const eps).add_const (Q (periodicHeightOperator H P u))
  have Z:(-2*π+weakPhysicalAreaDefect (diskEnergyVector H))/eps+Q (periodicHeightOperator H P u)=
      -2*π/eps+actualExactWeakGeneralizedEntropy H P Q u eps:=by
    unfold actualExactWeakGeneralizedEntropy
    change _= -2*π/eps+ (weakPhysicalAreaDefect (diskEnergyVector H)/eps+Q (periodicHeightOperator H P u))
    ring
  rw [Z] at E
  apply E.congr
  intro p
  unfold radialGeneralExactPhysicalRegulatedEntropy
  ring

theorem actual_radial_general_convex_state_direct_cutoff_minimum {eps K : ℝ} {F : RadialClosedHeight→ℝ→ℝ}
    (S : SmallRadialStateResponse eps K F) (Q : DiskGradientL2→ℝ)
    (Ψ : DiskGradientL2→DiskGradientL2) (R : ActualRadialStateRepresentative S Ψ)
    (D : ∀z,StateDirectionalForceAt Q z (Ψ z)) (C : ConvexOn ℝ univ Q)
    (v : RadialHeightBall)
    (V : ∀t∈Icc (0:ℝ) 1,radialAffinePrimitive eps (F v.1) t=radialClosedHeightExtension v.1 t)
    (w : periodicPhysicalClosure (radial_affine_graph_physical (radial_general_feedback_affine_source S v))
      (radial_affine_graph_periodic eps (F v.1)))
    {g : ℝ×ℝ→ℝ} (M : Measurable g)
    (G : g=ᵐ[diskMeasure] (periodicHeightOperator
      (radial_affine_graph_physical (radial_general_feedback_affine_source S v))
      (radial_affine_graph_periodic eps (F v.1)) w:DiskGradientL2))
    {B : ℝ} (B0 : 0≤B) (UV : ∀t∈Icc (0:ℝ) 1,∀φ,|g (t,φ)|≤B*t*sqrt t):
    let T:=radial_general_feedback_affine_source S v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (F v.1)
    let u:=radialAffineExactWeakQES T
    let a:=-2*π/eps+actualExactWeakGeneralizedEntropy H P Q u eps
    let b:=-2*π/eps+actualExactWeakGeneralizedEntropy H P Q w eps
    Tendsto (radialGeneralExactPhysicalRegulatedEntropy S Q v) (𝓝[>] (0:ℝ)) (𝓝 a) ∧
      Tendsto (fun p=>exactStateDirectRegulatedEntropy H P Q w g eps p) (𝓝[>] (0:ℝ)) (𝓝 b) ∧ a≤b := by
  dsimp only
  let T:=radial_general_feedback_affine_source S v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (F v.1)
  let u:=radialAffineExactWeakQES T
  refine ⟨actual_radial_general_exact_physical_entropy_limit S Q v,
    actual_exact_weak_state_direct_cutoff_limit H P Q w M B0 UV eps,?_⟩
  apply add_le_add (le_refl _)
  exact actual_convex_state_exact_qes_global_minimum H P Q C Ψ D S.epsPos u
    (actual_radial_general_state_exact_residual S Ψ R v V) w

#print axioms actual_radial_general_exact_physical_entropy_limit
#print axioms actual_radial_general_convex_state_direct_cutoff_minimum
end AdS4CFT3.DiskQES.Angular
