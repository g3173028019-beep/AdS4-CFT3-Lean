import AdS4CFT3.ThermalHairPolarSpectralPhysicalMatching
import AdS4CFT3.ThermalHairPolarSpectralEndTransfers
import AdS4CFT3.ThermalHairPolarFluxSuperposition

/-!
# The incoming center wave carries the actual analytic counterterm traces

Match at a *single* interior radius. No UV coefficients, determinant,
holomorphy for an on-shell solution, or linear realization hypothesis
enters this transfer. It provides all five stress/scalar coefficients in
the traces required by the genuine ADM flux proof, with the strong
log-weighted BF normal derived from the on-shell KG velocity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer UniformBoundary
open scoped Topology

theorem RealExterior.boundaries_at_center {a R g : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (ra : R<a) {γ lam : ℝ} (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {z : ℂ} {w : ℝ→Cell} {v : ℂ→Cell} (j : AnalyticAt ℂ v z) (matchAt : w a=v z)
    (E : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
      (reField (fun r=>quarticHessian g (φ r))) γ lam z w)
    {μ : ℝ} (mp : 0<μ) :
    let Y:=H.propagated γ lam v;let U:=channels d s Y
    MetricTrace z w (U.m z) (U.h z) (U.j z) ∧
    BFPacket (fun r : ℝ=>(Real.log (r/μ):ℂ)) (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ)) (reField s) w (U.alpha z) (U.betaAt μ z) ∧
    Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0) := by
  let Y:=H.propagated γ lam v;let U:=channels d s Y
  have eq (r : ℝ) (e : a≤r) : Y z r=physicalState r (w r):=H.same_actual_wave ra E matchAt r e
  obtain ⟨ε,ep,c,M,L,ac,W,_⟩:=H.construct_window F γ lam j
  let Ω:=Metric.ball z ε;have hz:z∈Ω:=Metric.mem_ball_self ep
  let T:=ε+‖z‖
  have bounded (q : ℂ) (e : q∈Ω):‖q‖≤T:=by
    have d:‖q-z‖<ε:=by simpa [Ω,Metric.mem_ball,dist_eq_norm] using e
    calc ‖q‖=‖q-z+z‖:=by rw [sub_add_cancel]
    _≤‖q-z‖+‖z‖:=norm_add_le ..
    _≤T:=add_le_add d.le le_rfl
  obtain ⟨b,K,cb,N⟩:=W.metric_window (F.normalized_decay g).1 (Eventually.of_forall fun _=>rfl) T bounded
  obtain ⟨b',K',bb,_,J⟩:=true_momentum_normal D F W T bounded cb N
  have us:=N.shear.has_limit hz;have ua:=N.area_gain hz;have uj:=actual_coordinate_momentum D F N J hz
  have shoot : ∀ᶠ r in atTop,Y z r=physicalState r (w r):=(eventually_ge_atTop a).mono (fun r h=>eq r h)
  have sh:Tendsto (fun r : ℝ=>(r:ℂ)*w r 0) atTop (𝓝 (U.h z)):=by
    apply us.congr';filter_upwards [shoot] with r k;change (r:ℂ)*Y z r 0=_;rw [k];rfl
  have ar:Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2+w r 0/2-U.m z)) atTop (𝓝 0):=by
    apply ua.congr';filter_upwards [shoot] with r k;change (r:ℂ)*(Y z r 2-U.m z)=_;rw [k];rfl
  have mom:Tendsto (fun r : ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*U.m z) atTop (𝓝 (U.j z)):=by
    apply uj.congr';filter_upwards [shoot] with r k;change (r:ℂ)^2*Y z r 1-_= _;rw [k];rfl
  have weighted:=W.actual_weighted_limits hz mp
  have val:Tendsto (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ)*w r 3-(Real.log (r/μ):ℂ)*U.alpha z) atTop (𝓝 (U.betaAt μ z)):=by
    apply weighted.1.congr';filter_upwards [shoot] with r k
    have k3:H.propagated γ lam v z r 3=w r 3:=by change Y z r 3=_;rw [k];rfl
    rw [k3];rfl
  refine ⟨physical_metric_trace sh ar mom,⟨val,?_⟩,scalar_unscaled_decay mp val⟩
  apply weighted.2.congr'
  filter_upwards [eventually_gt_atTop a] with r er
  have g:(fun t=>Y z t 3)=ᶠ[𝓝 r] fun t=>w t 3:=by
    filter_upwards [lt_mem_nhds er] with t h;rw [eq t h.le];rfl
  have je:HasDerivAt (fun t=>Y z t 3) (w r 4/((r:ℂ)^2*(s r:ℂ))) r:=by
    apply (E.wave r (ra.trans er) 3).congr_of_eventuallyEq g
  have rn:=Complex.ofReal_ne_zero.mpr (H.chart.positive.trans er).ne';have sn:=Complex.ofReal_ne_zero.mpr (D.speed r er).ne'
  have k3:H.propagated γ lam v z r 3=w r 3:=by change Y z r 3=_;rw [eq r er.le];rfl
  dsimp only [trueNormal,reField];rw [je.deriv,k3]
  change _*((_:ℂ)*((3/2:ℂ)*w r 3+(r:ℂ)*(w r 4/((r:ℂ)^2*(s r:ℂ))))-U.alpha z)=_
  field_simp [rn,sn] <;> ring

theorem RealExterior.traced_at_center {a R g : ℝ} {d s Z φ p τ : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (ra : R<a) {γ lam : ℝ} (D : ArealDensity a γ d s Z p) (F : GeometricRates d s Z φ p)
    {z : ℂ} {w : ℝ→Cell} {v : ℂ→Cell} (j : AnalyticAt ℂ v z) (matchAt : w a=v z)
    (E : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
      (reField (fun r=>quarticHessian g (φ r))) γ lam z w)
    {adv : ℝ→Advanced} {tip : Advanced}
    (I : Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam z w
      (fun r=>Complex.exp (z*(τ r:ℂ))) adv tip) {μ : ℝ} (mp : 0<μ) :
    let Y:=H.propagated γ lam v;let U:=channels d s Y
    TracedMode R γ lam d s Z p (fun r=>quarticPrime g (φ r)) (fun r=>quarticHessian g (φ r))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (fun r=>Complex.exp (z*(τ r:ℂ))) z
      (U.m z) (U.h z) (U.j z) (U.alpha z) (U.betaAt μ z) w adv tip := by
  obtain ⟨T,B,Q⟩:=H.boundaries_at_center ra D F j matchAt E mp
  exact ⟨E,I,T,B,Q⟩

#print axioms RealExterior.boundaries_at_center
#print axioms RealExterior.traced_at_center
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
