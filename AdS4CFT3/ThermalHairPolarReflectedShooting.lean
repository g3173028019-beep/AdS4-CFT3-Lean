import AdS4CFT3.ThermalHairPolarConjugateModes
import AdS4CFT3.ThermalHairPolarSpectralTwoEinsteinColumns

/-!
# Schwarz reflection of the five *actual* renormalized shooting coefficients

Only one physical solution is supplied, at z. Its conjugate itself is a
solution at the reflected center. The conjugate analytic seed is built
explicitly, not postulated. Two local Cauchy constructions then identify
all five asymptotic data, including the logarithmic scalar subtraction
and the mass-dependent current subtraction. This is a fixed-center
shooting statement, also valid for complex hair perturbation frequencies
whenever the background fields and couplings are real.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer
open scoped Topology ComplexConjugate

def mirrorSeed (v : ℂ→Cell) (z : ℂ) :=cc (v (conj z))

theorem mirror_analytic {v : ℂ→Cell} {z : ℂ} (j : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (mirrorSeed v) (conj z) :=by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have c:Tendsto (fun q : ℂ=>conj q) (𝓝 (conj z)) (𝓝 z):=by
    simpa only [Complex.conj_conj] using Complex.continuous_conj.tendsto (conj z)
  filter_upwards [c.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp j)] with q h
  have k:=h.star_conj
  rw [Complex.conj_conj] at k
  exact k

theorem metric_trace_unique {z m h j m' h' j' : ℂ} {w : ℝ→Cell}
    (A : MetricTrace z w m h j) (B : MetricTrace z w m' h' j') : m=m' ∧ h=h' ∧ j=j' :=by
  have a:=tendsto_nhds_unique A.angular B.angular
  subst m'
  exact ⟨rfl,tendsto_nhds_unique A.lapse B.lapse,tendsto_nhds_unique A.current B.current⟩

theorem positive_log_scale {μ : ℝ} (mp : 0<μ) :
    Scale (reField (fun r=>Real.log (r/μ))) (reField (fun r=>r^(3/2:ℝ))) :=by
  let l:=fun r : ℝ=>Real.log (r/μ)
  have k:Tendsto l atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  refine ⟨k.eventually (eventually_ne_atTop (0:ℝ)) |>.mono (fun _ er=>Complex.ofReal_ne_zero.mpr er),?_,?_⟩
  · simpa [reField,l,Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp k)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r er
    have h:(r^(3/2:ℝ))^2=r^3:=by
      rw [←Real.rpow_natCast (r^(3/2:ℝ)) 2,←Real.rpow_mul er.le];norm_num
    change ((r^(3/2:ℝ):ℝ):ℂ)^2=(r:ℂ)^3
    exact_mod_cast h

theorem scalar_trace_unique {L W s : ℝ→ℂ} {w : ℝ→Cell} {α β α' β' : ℂ} (K : Scale L W)
    (A : BFPacket L W s w α β) (B : BFPacket L W s w α' β') : α=α' ∧ β=β' :=by
  have e:=tendsto_nhds_unique (A.scaled K) (B.scaled K)
  subst α';exact ⟨rfl,tendsto_nhds_unique A.response B.response⟩

structure ReflectedAt (U V : BoundaryChannels) (z : ℂ) : Prop where
  metric : V.m (conj z)=conj (U.m z)
  shear : V.h (conj z)=conj (U.h z)
  current : V.j (conj z)=conj (U.j z)
  normal : V.alpha (conj z)=conj (U.alpha z)
  finitePart : V.beta (conj z)=conj (U.beta z)

theorem RealExterior.actual_reflected_coefficients {R a g γ lam : ℝ} {d s Z φ p : ℝ→ℝ}
    (H : RealExterior a d s Z φ p g) (ra : R<a) (D : ArealDensity a γ d s Z p)
    (F : GeometricRates d s Z φ p) {z : ℂ} {w : ℝ→Cell} {v : ℂ→Cell} (j : AnalyticAt ℂ v z)
    (matched : w a=v z) (E : OnShell R (reField d) (reField s) (reField Z) (reField p)
      (reField (fun r=>quarticPrime g (φ r))) (reField (fun r=>quarticHessian g (φ r))) γ lam z w) :
    ReflectedAt (H.seedChannels γ lam v) (H.seedChannels γ lam (mirrorSeed v)) z :=by
  let U:=H.seedChannels γ lam v
  let V:=H.seedChannels γ lam (mirrorSeed v)
  have m:conjugateWave w a=mirrorSeed v (conj z):=by simp [mirrorSeed,conjugateWave,matched]
  obtain ⟨X,A,_⟩:=H.boundaries_at_center ra D F j matched E (μ:=1) zero_lt_one
  obtain ⟨Y,B,_⟩:=H.boundaries_at_center ra D F (mirror_analytic j) m E.conjugate_at_frequency (μ:=1) zero_lt_one
  obtain ⟨m₀,h₀,j₀⟩:=metric_trace_unique Y X.conjugate_at_frequency
  have s:BFPacket (reField (fun r=>Real.log (r/1))) (reField (fun r=>r^(3/2:ℝ))) (reField s) w
    (U.alpha z) (U.betaAt 1 z):=A
  obtain ⟨α₀,β₀⟩:=scalar_trace_unique (positive_log_scale (μ:=1) zero_lt_one) B s.reflected
  refine ⟨m₀,h₀,j₀,α₀,?_⟩
  change V.beta (conj z)=conj (U.beta z)
  change V.betaAt 1 (conj z)=conj (U.betaAt 1 z) at β₀
  simpa [BoundaryChannels.betaAt] using β₀

theorem ReflectedAt.outputs {U V : BoundaryChannels} {z : ℂ} (H : ReflectedAt U V z)
    (γ lam A B κ μ : ℝ) :
    V.dirFields γ lam A B μ (conj z)=cc (U.dirFields γ lam A B μ z) ∧
    V.mixFields γ lam A B κ μ (conj z)=cc (U.mixFields γ lam A B κ μ z) ∧
    V.source κ μ (conj z)=conj (U.source κ μ z) :=by
  have two:conj (2:ℂ)=2:=by exact map_ofNat _ 2
  have three:conj (3:ℂ)=3:=by exact map_ofNat _ 3
  have J:V.betaAt μ (conj z)=conj (U.betaAt μ z):=by simp [BoundaryChannels.betaAt,H.finitePart,H.normal]
  have K:V.source κ μ (conj z)=conj (U.source κ μ z):=by simp [BoundaryChannels.source,J,H.normal]
  have h:V.sigma (conj z)=conj (U.sigma z):=by simp [BoundaryChannels.sigma,H.shear,two]
  have j:V.current (conj z)=conj (U.current z):=by simp [BoundaryChannels.current,H.shear,H.current,two]
  refine ⟨?_,?_,K⟩ <;> funext i <;> fin_cases i <;>
    simp [BoundaryChannels.dirFields,BoundaryChannels.mixFields,BoundContact,metricPressure,dirichletPressure,scalarDensity,
      cc,pack,H.metric,H.shear,H.current,H.normal,J,K,h,j,two,three]

#print axioms RealExterior.actual_reflected_coefficients
#print axioms ReflectedAt.outputs
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
