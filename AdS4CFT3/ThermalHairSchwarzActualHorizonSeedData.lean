import AdS4CFT3.ThermalHairSchwarzPolarAnalyticChart
import AdS4CFT3.ThermalHairSchwarzPolarOpticalBoundary
import AdS4CFT3.ThermalHairPolarMellinBackreaction
import AdS4CFT3.ThermalHairPolarFluxGeometricInputs

/-!
# The exact hyperbolic Schwarzschild black hole supplies every horizon seed datum

For f=r²−1−μ/r, μ=R(R²−1), the regular indicial speed equals
(3R²−1)/R. Fill the nineteen geometric coefficients directly from
the explicit equilibrium (including near-extremal negative mass).
The areal enthalpy is r+3μ/2, not merely asymptotically r. These facts
anchor a genuine upper-half-plane response theorem; abstract shooting
data or pre-existing physical ingoing solutions are not assumptions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window Frequency
open scoped Topology

theorem bald_density_from_horizon {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) (γ : ℝ) :
    ArealDensity R γ (fun _=>1) (f R) (drift R) (fun _=>0) :=by
  have G:=physical_profile (lam:=0) rp hot le_rfl
  refine ⟨fun _ _=>zero_lt_one,fun r e=>G.speed r e,fun _ _=>differentiableAt_const _,fun r e=>(G.metricJet r e).differentiableAt,?_,?_⟩
  · intro r e;rw [(G.metricJet r e).deriv];simp
  · intro r e;simp

theorem bald_horizon_limits {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) :
    HorizonLimits R (drift R R) 1 0 0 0 0 (-(9/4)) (fun _=>1) (f R) (fun _=>0) (fun _=>0) (fun _=> -(9/4)) :=by
  have G:=physical_profile (lam:=0) rp hot le_rfl
  have cont(r : ℝ)(rr : 0<r):ContinuousAt (drift R) r:=by
    unfold drift;exact (continuousAt_const.mul continuousAt_id).add (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 rr.ne'))
  have eq:EqOn (deriv (f R)) (drift R) (Ioi R):=fun r h=>(G.metricJet r h).deriv
  have d₀:Tendsto (deriv (f R)) (𝓝[>]R) (𝓝 (drift R R)):=
    ((cont R rp).tendsto.mono_left nhdsWithin_le_nhds).congr' (by filter_upwards [self_mem_nhdsWithin] with r h using (eq h).symm)
  have q:Tendsto (fun r=>f R r/(r-R)) (𝓝[>]R) (𝓝 (drift R R)):=by
    have id':Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
    have E:=(((id'.pow 2).add (id'.mul_const R)).add_const (R^2-1)).div id' rp.ne'
    have cp:(R^2+R*R+(R^2-1))/R=drift R R:=by dsimp [drift,mass];field_simp [rp.ne'] <;> ring
    rw [cp] at E
    apply E.congr';filter_upwards [self_mem_nhdsWithin] with r (e : R<r)
    change (r^2+r*R+(R^2-1))/r=f R r/(r-R)
    rw [factor (rp.trans e).ne'];field_simp [(rp.trans e).ne',sub_ne_zero.mpr e.ne'] <;> ring
  refine ⟨rp,drift_positive rp hot le_rfl,zero_lt_one,G.speed,fun _ _=>zero_lt_one,
    fun r h=>(G.metricJet r h).continuousAt,?_,fun _ _=>continuousAt_const,?_,fun _ _=>continuousAt_const,?_,
    fun _ _=>continuousAt_const,fun _ _=>continuousAt_const,q,d₀,?_,tendsto_const_nhds,
    tendsto_const_nhds,?_,tendsto_const_nhds,tendsto_const_nhds⟩
  · intro r h;apply (cont r (rp.trans h)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with x e using eq e
  · simp only [deriv_const'];exact fun _ _=>continuousAt_const
  · simp only [deriv_const'];exact fun _ _=>continuousAt_const
  · simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=𝓝[>]R))
  · simpa using (tendsto_const_nhds (x:=(0:ℝ)) (f:=𝓝[>]R))

theorem bald_radial_background {R : ℝ} (rp : 0<R) (hot : 1<3*R^2) :
    Background R (reField (fun _=>1)) (reField (f R)) (reField (drift R)) (reField (fun _=>0)) (reField (fun _=>0)) :=by
  have G:=physical_profile (lam:=0) rp hot le_rfl
  apply background_of_real_jets rp G.speed
  · intro r er
    apply ((hasDerivAt_id' r).add_const (3*mass R/2)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds er] with t et;dsimp [drift,f];field_simp [(rp.trans et).ne'] <;> ring
  · intro r h;simpa using (hasDerivAt_const r (0:ℝ))
  · intro r h;simpa using G.metricJet r h

#print axioms bald_horizon_limits
#print axioms bald_radial_background
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
