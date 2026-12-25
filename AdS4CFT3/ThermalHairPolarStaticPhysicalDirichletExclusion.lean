import AdS4CFT3.ThermalHairPolarStaticRenormalizedUVZero
import AdS4CFT3.ThermalHairPolarStaticRealPhysicalEnergyPath

/-!
# Sufficient exclusion of static source-free modes on the finite-hair branch

The physical energy flux and the renormalized quadratic boundary pairing
are shown to be the same real quantity. A true regular advanced static
solution with fixed boundary metric and standard BF source has zero
flux at both ends. If the explicit deformed 2 by 2 physical potential
is strictly positive at every ordinary radius, its complete exterior
metric and scalar perturbation vanish. This is a sufficient, local-in-
background positivity criterion, not a proof of stability of every
stationary Einstein–KG branch or of nonstatic growing modes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Complex Set Filter
open scoped Topology ComplexConjugate

theorem physical_energy_pair_eq (r d s Z p b γ lam : ℝ) (u : State) :
    shiftedFlux (gravShift d s Z lam) (bfShift r s γ) (canonical r d s Z p b γ lam u)=
      (renPair r d s Z p b γ lam u).re:=by
  have a:((gravShift d s Z lam:ℝ):ℂ)= -areaCoeff d s Z lam/2:=by
    dsimp [gravShift,areaCoeff];push_cast;ring
  have b':((bfShift r s γ:ℝ):ℂ)=3*(γ:ℂ)*(r:ℂ)*(s:ℂ):=by
    unfold bfShift;push_cast;rfl
  have eq:(conj u.lapse*((areaCoeff d s Z lam)*u.area+metricMatterCoeff r d s Z p b γ*u.matter+
      metricNormalCoeff s Z p γ*u.normal)+conj u.matter*(2*(γ:ℂ)*u.normal)+
      (gravShift d s Z lam:ℂ)*(conj u.lapse*u.lapse)+(bfShift r s γ:ℂ)*(conj u.matter*u.matter))=
      renPair r d s Z p b γ lam u:=by
    rw [a,b'];dsimp [renPair];ring
  unfold shiftedFlux energyFlux canonical
  rw [←eq]
  have sq(x : ℂ):(conj x*x).re=normSq x:=by
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply];ring
  have re_mul(a : ℝ)(z : ℂ):((a:ℂ)*z).re=a*z.re:=by simp [Complex.mul_re]
  simp only [Complex.add_re,re_mul,sq]

theorem actual_real_energy_end {d s Z p b : ℝ→ℝ} {u : ℝ→State} {γ lam : ℝ}
    {F : Filter ℝ} (H : Tendsto (renCurve (lift d) (lift s) (lift Z) (lift p) (lift b) γ lam u) F (𝓝 0)) :
    Tendsto (fluxCurve (canonicalCurve (lift d) (lift s) (lift Z) (lift p) (lift b) γ lam u)
      (fun r=>gravShift (d r) (s r) (Z r) lam) (fun r=>bfShift r (s r) γ)) F (𝓝 0):=by
  have e:=Complex.continuous_re.continuousAt.tendsto.comp H
  apply (show Tendsto (fun r=>(renCurve (lift d) (lift s) (lift Z) (lift p) (lift b) γ lam u r).re)
    F (𝓝 0) by simpa [Function.comp_def] using e).congr'
  filter_upwards with r;exact (physical_energy_pair_eq r (d r) (s r) (Z r) (p r) (b r) γ lam (u r)).symm

theorem no_static_dirichlet_mode_of_positive_deformation {R : ℝ} {d s Z p b M : ℝ→ℝ} {γ lam : ℝ}
    (H : RealExterior R d s Z p b M γ) (lp : 0<lam) (dp : ∀r>R,0<d r)
    {u : ℝ→State} (U : Solution R (lift d) (lift s) (lift Z) (lift p) (lift b) (lift M) γ lam u)
    {D k P B : ℂ} (t : Horizon R (lift d) (lift s) (lift Z) (lift p) (lift b) D k P B)
    {C V : ℂ} (T : Tip R u C V)
    {L W : ℝ→ℂ} (S : LogScale L W) (wr : ∀ᶠ r in atTop,conj (W r)=W r)
    (G : Falloff (lift d) (lift s) (lift Z) (lift p) (lift b)) {h β : ℂ}
    (M₀ : MetricUV u 0 h) (A : BFTrace L W (lift s) u 0 β)
    (positive : ∀r>R,0<gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam)
    (mix : ∀r>R,(mixingR r (d r) (Z r) (p r) (b r) γ)^2/gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam<
      scalarDeformed r (d r) (s r) (Z r) (p r) (M r) γ lam):
    ∀r>R,(u r).lapse=0 ∧ (u r).area=0 ∧ (u r).matter=0 ∧ (u r).normal=0:=by
  have energy:=actual_physical_energy_path H U
  have sector:=real_physical_positive_sector H positive mix
  have tip:=actual_real_energy_end (γ:=γ) (lam:=lam) (ren_horizon_zero H.radius t T γ lam)
  have uv:=actual_real_energy_end (γ:=γ) (lam:=lam) (renormalized_dirichlet_zero G S wr A M₀ γ lam)
  have e:=equal_boundary_flux_excludes_static energy sector tip uv
  intro r hr
  obtain ⟨x,y,P,Q⟩:=e r hr
  dsimp [canonicalCurve,canonical,lift] at x y P Q
  have n:(u r).normal=0:=(mul_eq_zero.mp Q).resolve_left (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr H.coupling.ne'))
  have a:areaCoeff (d r) (s r) (Z r) lam≠0:=div_ne_zero
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr (dp r hr).ne') (ofReal_ne_zero.mpr (H.speed r hr).ne'))
      (by exact_mod_cast (show lam+2≠0 by linarith))) (ofReal_ne_zero.mpr (H.redshift r hr).ne')
  rw [y,n,mul_zero,add_zero,mul_zero,add_zero] at P
  exact ⟨x,(mul_eq_zero.mp P).resolve_left a,y,n⟩

#print axioms physical_energy_pair_eq
#print axioms no_static_dirichlet_mode_of_positive_deformation
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
