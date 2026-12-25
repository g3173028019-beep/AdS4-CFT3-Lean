import AdS4CFT3.ThermalHairPolarFluxArchivedStencil
import AdS4CFT3.ThermalHairPolarFluxPhysicalCharts
import AdS4CFT3.ThermalHairPolarFluxHorizonGeometry
import AdS4CFT3.ThermalHairPolarFluxSuperposition
import AdS4CFT3.ThermalHairPolarOrderedMomentumStress
import AdS4CFT3.ThermalHairPolarUVBackgroundEnthalpy

/-!
# Original CP48 ordered family: two source matrices at oscillatory frequency

Branch data come from the archived actual background, `GlobalSeed`,
and `JointPlane`. The point of separating this connector from the
flux proof is that it can be rebuilt in the historical project
without reconstructing or changing its equilibrium family.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Real Hamilton UV
open scoped Topology

def powerBF (r : ℝ) := r^(3/2:ℝ)
def forceAlong (g : ℝ) (φ : ℝ→ℝ) (r : ℝ) := qPotentialD g (φ r)
def massAlong (g : ℝ) (φ : ℝ→ℝ) (r : ℝ) := profileMass g (φ r)
def archivedSources (P : SourceMatrix) (b₀ b₁ : ℂ) : Sources :=
  ⟨P.metricFromSize,P.metricFromScalar,P.bfFromSize,P.bfFromScalar,b₀,b₁⟩

theorem family_background {g γ R d k p v μ : ℝ} {D S φ τ : ℝ→ℝ}
    (A : QPolarBackData g γ R D S φ) (G : Shear.ArealData R k d D S τ) (dp : 0<d)
    (F : Rates D S φ) (P : ∀r,R<r → DifferentiableAt ℝ φ r) (P2 : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r)
    (hv : Tendsto φ (𝓝[>]R) (𝓝 v)) (hp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p)) (mp : 0<μ) :
    RealBackground R d k p (qPotentialD g v) D S (qOrbitSlope D S) (deriv φ) (forceAlong g φ) (qCutScaleLog μ) powerBF := by
  have kg (r : ℝ) (e : R<r) : HasDerivAt (fun r : ℝ=>r^2*S r*deriv φ r) (r^2*D r*forceAlong g φ r) r:=by
    convert A.kg r e using 1 <;> first | rfl | (dsimp [forceAlong];ring)
  have ld (r : ℝ) (e : R<r) : HasDerivAt D (D r*γ*r*(deriv φ r)^2) r:=by
    apply (A.lapseSmooth r e).hasDerivAt.congr_deriv
    have h:=(div_eq_iff (A.lapse r e).ne').mp (A.logLapse r e);linear_combination (norm:=ring) h
  have ss (r : ℝ) (e : R<r) :
      HasDerivAt S (qOrbitSlope D S r-γ*r*(deriv φ r)^2*S r) r:=by
    exact (A.speedSmooth r e).hasDerivAt.congr_deriv (speed_slope A e)
  have rb:Background R (reField D) (reField S) (reField (qOrbitSlope D S)) (reField (deriv φ)) (reField (forceAlong g φ)):=by
    apply background_of_real_jets A.radius A.speed _ kg (fun r e=>product_from_lapse (ld r e) (ss r e))
    intro r e
    have j:=(enthalpy_jet A e (P r e) (P2 r e)).fun_add (hasDerivAt_id' r)
    convert j using 1 <;> first | (funext t;dsimp [enthalpyPrimitive];ring) | ring
  have hb:Tendsto (forceAlong g φ) (𝓝[>]R) (𝓝 (qPotentialD g v)):=(actual_potential_mass g v).continuousAt.tendsto.comp hv
  have hZ:Tendsto (qOrbitSlope D S) (𝓝[>]R) (𝓝 k):=by
    have h:=G.radialTip.add (((lapse_tip A G.optical.tip hp).div G.optical.tip dp.ne').mul G.tip_zero)
    simpa [qOrbitSlope] using h
  have E:=Complex.continuous_re.continuousAt.tendsto.comp (enthalpy_limit A F P P2).1
  exact ⟨rb,get_horizon_geometry A.radius G.optical.nonextreme A.speed A.speedSmooth kg G.tip_zero G.radialTip hZ G.optical.tip hp hb,
    infinity_of_enthalpy F.speed F.lapse F.normalFast (by simpa [Function.comp_def,enthalpyPrimitive] using E),
    scale_of_real (qBFLog_toTop mp) (fun _ e=>qBFPowerSquare e),dp⟩

theorem family_decay_weight {μ : ℝ} (mp : 0<μ) :
    Tendsto (fun r : ℝ=>(r:ℂ)*reField (qCutScaleLog μ) r/reField powerBF r) atTop (𝓝 0) := by
  have h:Tendsto (fun r : ℝ=>(qCutScaleLog μ r:ℂ)/((r^(1/2:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp (bf_log_over_sqrt mp)
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with r e
  have eq:r^(3/2:ℝ)=r*r^(1/2:ℝ):=by rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add e,Real.rpow_one]
  dsimp [reField,powerBF];rw [eq,Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr e.ne',Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos e _).ne']

theorem archived_traced_seed {g γ R d k p v lam : ℝ} {D S φ τ : ℝ→ℝ} {z C V m h j α β : ℂ} {w : ℝ→Cell}
    (A : QPolarBackData g γ R D S φ) (G : Shear.ArealData R k d D S τ) (dp : 0<d) (lp : 0<lam)
    (Z : ∀r,R<r → 0<qOrbitSlope D S r) (P : ∀r,R<r → DifferentiableAt ℝ φ r)
    (hv : Tendsto φ (𝓝[>]R) (𝓝 v)) (hp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (rb : RealBackground R d k p (qPotentialD g v) D S (qOrbitSlope D S) (deriv φ) (forceAlong g φ) (qCutScaleLog 1) powerBF)
    (zr : 0≤z.re) (nz : z≠0) (M : Polar.Ingoing.GlobalSeed g γ R lam D S φ τ z C V w)
    (J : JointResponse R lam D S φ z w m h j α β) :
    ∃ (a : ℝ→Advanced) (t : Advanced),t.size=C ∧ t.matter=V ∧ TracedMode R γ lam D S (qOrbitSlope D S) (deriv φ)
      (forceAlong g φ) (massAlong g φ) (qCutScaleLog 1) powerBF (Jost.clockFactor z τ) z m h j α β w a t := by
  have shell : OnShell R (reField D) (reField S) (reField (qOrbitSlope D S)) (reField (deriv φ))
      (reField (forceAlong g φ)) (reField (massAlong g φ)) γ lam z w :=
    archived_trajectory rb.radial nz (fun r e=>Complex.ofReal_ne_zero.mpr (Z r e).ne') M.radial M.kernel
  obtain ⟨Y,u,B,sy,su,sb,_⟩:=M.horizon_normals
  have L:=Polar.Ingoing.solved_metric_tip A G dp lp Z P hv hp zr M
  have tip:=from_actual_ingoing_chart rb.radial shell (phase:=Jost.clockFactor z τ) (fun r _=>Complex.exp_ne_zero _)
    (fun r e=>physical_clock_jet z (G.optical.clock r e)) M.traces.1 M.traces.2 sy su L sb
  have f:StrongBF 1 (fun r=>w r 3) α β:=by simpa using (J.cutoff.initialBF 1 zero_lt_one).scalar
  have bf:=from_strong_BF (log:=reField (qCutScaleLog 1)) (weight:=reField powerBF) rb.radial shell f.response f.slope
  exact ⟨advancedPath (reField S) (Jost.clockFactor z τ) z w,⟨C,V,Y,u,incomingX R d lam k z C,B⟩,rfl,rfl,shell,tip,⟨J.cutoff.metrics.angular,J.cutoff.metrics.time,J.cutoff.metrics.mixed,J.cutoff.metrics.spatial,J.normal⟩,
    bf,bf.unscaled_decay rb.scale (family_decay_weight zero_lt_one)⟩

theorem archived_joint_pencil {g γ R d k p v lam : ℝ} {D S φ τ : ℝ→ℝ} {z h₀ h₁ j₀ j₁ b₀ b₁ : ℂ}
    {u w : ℝ→Cell} {P : SourceMatrix} (A : QPolarBackData g γ R D S φ) (G : Shear.ArealData R k d D S τ) (dp : 0<d)
    (F : Rates D S φ) (Z : ∀r,R<r → 0<qOrbitSlope D S r) (der : ∀r,R<r → DifferentiableAt ℝ φ r)
    (der2 : ∀r,R<r → DifferentiableAt ℝ (deriv φ) r) (hv : Tendsto φ (𝓝[>]R) (𝓝 v)) (hp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (lp : 0<lam) (gp : 0<γ) (iz : z.re=0) (nz : z≠0) (J : JointPlane g γ R lam D S φ τ z u w P h₀ h₁ j₀ j₁ b₀ b₁) :
    P.det≠0 ∧ ∀κ : ℝ,(robinPencil P b₀ b₁ κ).det≠0 := by
  let Q:=archivedSources P b₀ b₁
  have B:=family_background A G dp F der der2 hv hp zero_lt_one
  have X:JointResponse R lam D S φ z u P.metricFromSize h₀ j₀ P.bfFromSize b₀:=by
    simpa [superpose,SourceMatrix.metric,SourceMatrix.scalar] using J.joint 1 0
  have Y:JointResponse R lam D S φ z w P.metricFromScalar h₁ j₁ P.bfFromScalar b₁:=by
    simpa [superpose,SourceMatrix.metric,SourceMatrix.scalar] using J.joint 0 1
  obtain ⟨a,t,xc,xv,X⟩:=archived_traced_seed A G dp lp Z der hv hp B iz.ge nz J.observed.dirichlet.sizeSeed X
  obtain ⟨e,l,yc,yv,Y⟩:=archived_traced_seed A G dp lp Z der hv hp B iz.ge nz J.observed.dirichlet.scalarSeed Y
  have RY:=realize_columns (S:=Q) X Y xc xv yc yv
  exact ⟨RY.Dirichlet_det B gp lp iz nz,fun κ=>RY.all_real_Robin_det B gp lp iz nz κ⟩

end AdS4CFT3.Scalar.Thermal.Polar.Flux
