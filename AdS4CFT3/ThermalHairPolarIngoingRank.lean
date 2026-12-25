import AdS4CFT3.ThermalHairPolarOrderedIngoingModes

/-!
# The two incoming compact-harmonic polarizations are independent everywhere

Exterior uniqueness propagates a proposed linear relation back from any
finite radius. The independently prescribed scalar and size traces then
force both coefficients to vanish. In particular the two normalized modes
do not become dependent even at an interior caustic of the algebraic
near-horizon chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Hamilton Set Filter
open scoped Topology

theorem modes_unique_traces {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z C V C' V' : ℂ} {w q : ℝ→Vec}
    (U : GlobalSeed g γ R lam D S φ τ z C V w) (T : GlobalSeed g γ R lam D S φ τ z C' V' q)
    (same : w=ᶠ[𝓝[>]R] q) : C=C' ∧ V=V' := by
  have eq (i : Fin 4) : (fun r=>projectActual S τ z w r i)=ᶠ[𝓝[>]R] (fun r=>projectActual S τ z q r i):=by
    filter_upwards [same] with r h;change project _ _ _ _ (w r) i=project _ _ _ _ (q r) i;rw [h]
  exact ⟨tendsto_nhds_unique (U.traces.1.congr' (eq 0)) T.traces.1,
    tendsto_nhds_unique (U.traces.2.congr' (eq 1)) T.traces.2⟩

theorem trace_detects_exterior_relation {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ} {w v : ℝ→Vec}
    (W : GlobalSeed g γ R lam D S φ τ z 1 0 w) (V : GlobalSeed g γ R lam D S φ τ z 0 1 v)
    {a b : ℂ} (zero : ∀ r,R<r → a • w r+b • v r=0) : a=0 ∧ b=0 := by
  have relation (j : Fin 5) :
      (fun r=>a*(w r j/Jost.clockFactor z τ r)+b*(v r j/Jost.clockFactor z τ r))=ᶠ[𝓝[>]R] (fun _=>0):=by
    filter_upwards [self_mem_nhdsWithin] with r h
    have c:a*w r j+b*v r j=0:=congrFun (zero r h) j
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,c,zero_div]
  have t:=((W.traces.1.const_mul a).add (V.traces.1.const_mul b)).congr' (relation 2)
  have s:=((W.traces.2.const_mul a).add (V.traces.2.const_mul b)).congr' (relation 3)
  exact ⟨by simpa using tendsto_nhds_unique t (tendsto_const_nhds (x:=(0:ℂ))),
    by simpa using tendsto_nhds_unique s (tendsto_const_nhds (x:=(0:ℂ)))⟩

theorem independent_at_every_radius {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ} {w v : ℝ→Vec}
    (A : QPolarBackData g γ R D S φ) (Z : ∀ r,R<r → 0<qOrbitSlope D S r)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (PP : ∀ r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (W : GlobalSeed g γ R lam D S φ τ z 1 0 w) (V : GlobalSeed g γ R lam D S φ τ z 0 1 v)
    {c : ℝ} (hc : R<c) {a b : ℂ} (zero : a • w c+b • v c=0) : a=0 ∧ b=0 := by
  have op:=operator_continuous_radius (lam:=lam) A Z P PP z
  apply trace_detects_exterior_relation W V
  intro r hr
  rw [physical_unique A Z P PP hc W.radial (rfl : w c=w c) hr,
    physical_unique A Z P PP hc V.radial (rfl : v c=v c) hr]
  change a • Series.evolution _ c (w c) r+b • Series.evolution _ c (v c) r=0
  let T:=Series.transfer op hc hr
  change a • T (w c)+b • T (v c)=0
  rw [←map_smul,←map_smul,←map_add,zero,map_zero]

end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
namespace AdS4CFT3.Scalar.Thermal
open Polar Polar.Hamilton Polar.Ingoing Set Filter
open scoped Topology

theorem actual_ordered_two_ingoing_polarizations (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let R:=qTR g γ a;let D:=qThermalHessianD g γ a;let F:=qThermalHessianF g γ a;let S:=qArealSpeed D F
    let Φ:=qThermalHessianPhi g γ a;let τ:=qArealTortoise R D F
    ∀ (lam : ℝ) (z : ℂ),0<lam → 0≤z.re →
      ∃ w v : ℝ→Vec,GlobalSeed g γ R lam D S Φ τ z 1 0 w ∧ GlobalSeed g γ R lam D S Φ τ z 0 1 v ∧
        ∀ c,R<c → ∀ α β : ℂ, α • w c+β • v c=0 → α=0 ∧ β=0 := by
  filter_upwards [actual_ordered_longitudinal_ingoing g γ,actual_ordered_positive_redshift g γ,
    actual_ordered_polar_background g γ,qThermal_path g γ] with a S B A path
  dsimp only;intro lam z lp hp
  obtain ⟨w,W,_⟩:=S lam z lp hp 1 0
  obtain ⟨v,V,_⟩:=S lam z lp hp 0 1
  exact ⟨w,v,W,V,fun c e α β h=>independent_at_every_radius A (fun r t=>(B r t).2)
    (fun r t=>path.2.self_of_nhds.scalar r t) (fun r t=>path.2.self_of_nhds.scalar₂ r t) W V e h⟩

#print axioms actual_ordered_two_ingoing_polarizations
end AdS4CFT3.Scalar.Thermal
