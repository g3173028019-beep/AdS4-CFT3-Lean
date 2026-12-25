import AdS4CFT3.ThermalHairPolarIngoingSeedDynamics
import AdS4CFT3.ThermalHairPolarIngoingChartUniqueness
import AdS4CFT3.ThermalHairPolarPhysicalCauchy

/-!
# Extending actual two-trace ingoing longitudinal modes through the exterior

At an interior matching radius the regular four-field seed is lifted into
the transported Einstein constraint hyperplane. Global exterior Cauchy
evolution provides the metric and scalar. Uniqueness on every compact
subinterval of the ingoing chart proves its restriction is the very same
seed, not an unrelated interior solution whose horizon limit was assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter Hamilton
open scoped Topology

def liftedSeed (g γ lam : ℝ) (D S φ τ : ℝ→ℝ) (z : ℂ) (r : ℝ) (q : Quad) :=
  let P:=actualPoint g D S φ r
  unproject r (S r) z (Jost.clockFactor z τ r) (metricAmp γ lam z P (q 0) (q 1) (q 2) (q 3)) q

theorem origin_in_kernel {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (Z : 0<qOrbitSlope D S r) {z : ℂ} (det : chartDet γ lam D S φ z r≠0) (q : Quad) :
    liftedSeed g γ lam D S φ τ z r q∈admissible g γ lam D S φ z r :=
  lift_admissible (Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne')
    (Complex.ofReal_ne_zero.mpr (A.speed r e).ne') (Complex.ofReal_ne_zero.mpr Z.ne')
    (D r) (deriv φ r:ℝ) (qPotentialD g (φ r)) γ lam z (Jost.clockFactor z τ r) det q

theorem origin_projection {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    {r : ℝ} (e : R<r) (z : ℂ) (q : Quad) :
    project r (S r) z (Jost.clockFactor z τ r) (liftedSeed g γ lam D S φ τ z r q)=q :=
  (chart_left_inverse (Complex.ofReal_ne_zero.mpr (A.radius.trans e).ne')
    (Complex.ofReal_ne_zero.mpr (A.speed r e).ne') (Complex.exp_ne_zero _) z _ q).1

structure GlobalSeed (g γ R lam : ℝ) (D S φ τ : ℝ→ℝ) (z C V : ℂ) (w : ℝ→Vec) : Prop where
  full : SliceEquations g γ R lam D S φ z (fun t=>w t 0) (fun t=>w t 1) (fun t=>w t 2) (fun t=>w t 3)
  radial : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r
  kernel : ∀ r,R<r → einsteinCurrent g γ lam D S φ z w r=0
  matched : ∃ b>R,∃ h : Fin 2→ℝ→ℂ,∃ a : Fin 3→ℝ→ℂ,
    SeedRows g γ R b lam D S φ τ z C V h a ∧ EqOn (projectActual S τ z w) (seedQuad h a) (Ioo R b)

theorem global_two_input {g γ R k d v p lam : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ}
    (M : Mother g γ R k d v p lam D S φ τ z) (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d) (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (Z : ∀ t,R<t → 0<qOrbitSlope D S t) (P : ∀ t,R<t → DifferentiableAt ℝ φ t)
    (PP : ∀ t,R<t → DifferentiableAt ℝ (deriv φ) t) (hz : 0≤z.re) (C V : ℂ) :
    ∃ w : ℝ→Vec,GlobalSeed g γ R lam D S φ τ z C V w := by
  obtain ⟨b,rb,cut,fixed⟩:=exists_short_fixed M.scalar M.gauge M.nonneg M.speedBound M.slow M.fast
  obtain ⟨q,fq,_⟩:=fixed C V
  let h:=slowPaths rb.le C V q;let a:=fastPaths rb.le q
  have F:=fixed_seed M rb cut C V q fq
  let y:=seedQuad h a
  obtain ⟨c,rc,cb⟩:=exists_between rb
  let w0:=liftedSeed g γ lam D S φ τ z c (y c)
  let w:=physicalEvolution g γ lam D S φ z c w0
  have dc (t : ℝ) (et : t∈Ioo R b) : chartDet γ lam D S φ z t≠0:=M.regular t ⟨et.1,et.2.le.trans cut⟩
  have hc:w0∈admissible g γ lam D S φ z c:=origin_in_kernel A rc (Z c rc) (dc c ⟨rc,cb⟩) _
  obtain ⟨ini,J,rows,_⟩:=physical_cauchy A Z P PP rc hc
  have wr : ∀ r,R<r → HasDerivAt w (dyn g γ lam D S φ z r (w r)) r:=J
  have kern (t : ℝ) (et : R<t) : einsteinCurrent g γ lam D S φ z w t=0:=
    preserved A Z P PP rc et hc
  have j1 (t : ℝ) (et : t∈Ioo R b):=true_projected_ode A G et.1 (Z t et.1) (PP t et.1) (dc t et) (wr t et.1) (kern t et.1)
  have j2 (t : ℝ) (et : t∈Ioo R b):=constructed_ode A G dp ph Z hz F et
  have initial:projectActual S τ z w c=y c:=by
    change project c (S c) z (Jost.clockFactor z τ c) (w c)=_
    rw [show w c=w0 from ini];exact origin_projection A rc z (y c)
  exact ⟨w,rows,wr,kern,b,rb,h,a,F,chart_unique M A P PP cut ⟨rc,cb⟩ j1 j2 initial⟩

theorem GlobalSeed.traces {g γ R lam : ℝ} {D S φ τ : ℝ→ℝ} {z C V : ℂ} {w : ℝ→Vec}
    (G : GlobalSeed g γ R lam D S φ τ z C V w) :
    Tendsto (fun t=>projectActual S τ z w t 0) (𝓝[>]R) (𝓝 C) ∧
    Tendsto (fun t=>projectActual S τ z w t 1) (𝓝[>]R) (𝓝 V) := by
  obtain ⟨b,rb,h,a,F,E⟩:=G.matched
  have one (i : Fin 4) : (fun t=>projectActual S τ z w t i)=ᶠ[𝓝[>]R] (fun t=>seedQuad h a t i):=by
    filter_upwards [Ioo_mem_nhdsGT rb] with t et using congrFun (E et) i
  obtain ⟨c,v⟩:=F.atTip
  constructor
  · rw [←c]
    exact (show Tendsto (h 0) (𝓝[>]R) (𝓝 (h 0 R)) from F.sizeContinuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (one 0).symm
  · rw [←v]
    exact (show Tendsto (h 1) (𝓝[>]R) (𝓝 (h 1 R)) from F.scalarContinuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (one 1).symm

#print axioms global_two_input
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
