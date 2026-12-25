import AdS4CFT3.ThermalHairPolarDynamicClosedAdvancedTracePair
import AdS4CFT3.ThermalHairPolarDynamicTrueHorizonKGFromCompactTip
import AdS4CFT3.ThermalHairPolarFluxSuperposition
import AdS4CFT3.ThermalHairPolarDynamicActualMixedWeight

/-!
# Nonzero real-frequency incoming pair belongs to the original absorptive physical problem

The regular advanced full trace pair is constructed without
requiring optical decay on the imaginary Laplace axis. Its
six actual advanced tip values, original off-diagonal slope,
complete stationary equations, full metric trace and strong
BF normal are exactly the inputs of the original named
TracedMode. The actual KG horizon relation is inherited
from the true compactified geometry. Hence the previously
checked physical ingestion and absorption theorem applies
to these same normalized columns, not to an assumed
independent scattering family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Frequency
open scoped Topology

theorem FullRegularAdvancedColumn.toTracedMode {P:PhysicalWeylProblem} {τ:ℝ→ℝ}
    {z m α β h j:ℂ} {w:ℝ→Cell} {a:ℝ→Advanced} {A:Advanced}
    (H:FullRegularAdvancedColumn P z m α β h j w (fun r=>Complex.exp (z*(τ r:ℂ))) a A)
    (mp:0<P.mu):
    TracedMode P.R P.g P.lam P.d P.s P.Z P.p P.b P.M
      (fun r=>Real.log (r/P.mu)) (fun r=>r*Real.sqrt r)
      (fun r=>Complex.exp (z*(τ r:ℂ))) z m h j α β w a A:=by
  have logEq:reField (fun r=>Real.log (r/P.mu))=dynBFLog P.mu:=rfl
  have weightEq:reField (fun r=>r*Real.sqrt r)=dynBFWeight:=by
    funext r
    simp [reField,dynBFWeight,Complex.ofReal_mul]
  refine ⟨H.physical.onShell,?_,H.metricTrace,?_,
    (mixed_BF_raw_scalar_decay (actual_mixed_boundary_weight mp) H.physical.BF).1⟩
  · refine ⟨?_,Eventually.of_forall (fun r=>Complex.exp_ne_zero _),
      H.physical.related,H.slope⟩
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact H.physical.tip.size
    · exact H.physical.tip.matter
    · exact H.physical.tip.shift
    · exact H.physical.tip.normal
    · exact H.physical.tip.lapse
    · exact H.volumeNormal
  · have speedEq:reField P.s=realLift P.s:=by funext r;rfl
    rw [logEq,weightEq,speedEq]
    exact H.physical.BF

theorem actual_real_axis_background {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P):
    RealBackground P.R d₀ k p₀ B₀ P.d P.s P.Z P.p P.b
      (fun r=>Real.log (r/P.mu)) (fun r=>r*Real.sqrt r):=by
  have logEq:reField (fun r=>Real.log (r/P.mu))=dynBFLog P.mu:=rfl
  have weightEq:reField (fun r=>r*Real.sqrt r)=dynBFWeight:=by
    funext r
    simp [reField,dynBFWeight,Complex.ofReal_mul]
  refine ⟨B.jets.background,?_,B.metricInfinity,?_,T.lapseTipPos⟩
  · have kg:=StaticFrequency.actual_real_horizon_KG_from_compact_tip T B
    refine ⟨?_,by exact_mod_cast kg⟩
    obtain ⟨sl,zl⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
    have rd:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact (Complex.continuous_ofReal.tendsto P.R).comp rd
    · exact (Complex.continuous_ofReal.tendsto d₀).comp T.lapseTip
    · change Tendsto (fun r:ℝ=>(P.s r:ℂ)) (𝓝[>]P.R) (𝓝 0)
      simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp sl
    · exact (Complex.continuous_ofReal.tendsto k).comp zl
    · exact (Complex.continuous_ofReal.tendsto p₀).comp T.scalarTip
    · exact (Complex.continuous_ofReal.tendsto B₀).comp T.potentialTip
  · simpa only [logEq,weightEq] using (actual_BF_boundary_weight B.mupos).toScale

def FullRegularAdvancedPair.axisSources {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z:ℂ}
    (H:FullRegularAdvancedPair P τ z):Sources:=
  ⟨H.m 0,H.m 1,H.α 0,H.α 1,H.β 0,H.β 1⟩

theorem FullRegularAdvancedPair.realized_original_axis {P:PhysicalWeylProblem}
    {τ:ℝ→ℝ} {z:ℂ} (H:FullRegularAdvancedPair P τ z) (mp:0<P.mu):
    Realized P.R P.g P.lam P.d P.s P.Z P.p P.b P.M
      (fun r=>Real.log (r/P.mu)) (fun r=>r*Real.sqrt r) τ z H.axisSources:=
  realize_columns ((H.columns 0).toTracedMode mp) ((H.columns 1).toTracedMode mp)
    H.firstSize H.firstMatter H.secondSize H.secondMatter

theorem actual_closed_pair_no_nonzero_real_axis_det_zeros {P:PhysicalWeylProblem}
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P) {τ:ℝ→ℝ} {z:ℂ} (iz:z.re=0) (zn:z≠0)
    (H:FullRegularAdvancedPair P τ z):
    H.axisSources.dirichletDet≠0 ∧ ∀κ:ℝ,H.axisSources.robinDet κ≠0:=by
  have Gb:=actual_real_axis_background T B
  have R:=H.realized_original_axis B.mupos
  exact ⟨R.Dirichlet_det Gb B.gpos B.lampos iz zn,
    fun κ=>R.all_real_Robin_det Gb B.gpos B.lampos iz zn κ⟩

#print axioms actual_real_axis_background
#print axioms FullRegularAdvancedPair.realized_original_axis
#print axioms actual_closed_pair_no_nonzero_real_axis_det_zeros
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
