import AdS4CFT3.ThermalHairPolarDynamicLocalCanonicalStaticPencil
import AdS4CFT3.ThermalHairPolarDynamicPhysicalAngularFamily

/-!
# All positive compact harmonics on one actual finite-hair background

A scalar harmonic changes only the compact geometric chart's
ell coordinate, L=rZ−2s+λd. It does not change Einstein–KG
background equations, regularity or BF rates. The true exterior
enthalpy is positive because its tip value is R²k/2 and its
derivative is the positive lapse. Thus the chart and its total
gravity–matter kinetic normalization are nonzero for *every*
positive λ. The compactified horizon chart is likewise positive,
and the asymptotic BF and metric conditions transfer without
introducing any extra physical background assumptions per harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Frequency
open scoped Topology

def angularShift (a:ℝ) (x:Coordinates):Coordinates:=
  fun i=>if i=2 then x 2+a*x 0 else x i

theorem angular_shift_continuous (a:ℝ):Continuous (angularShift a):=by
  apply continuous_pi
  intro i
  by_cases hi:i=2
  · simp only [angularShift,hi,if_true]
    exact (continuous_apply (2:Fin 7)).add (continuous_const.mul (continuous_apply (0:Fin 7)))
  · simp only [angularShift,hi,if_false]
    exact continuous_apply i

theorem physical_angular_shift (d s Z p b M:ℝ→ℝ) (g l n r:ℝ):
    angularShift (n-l) (physicalCoordinates d s Z p b M g l r)=
      physicalCoordinates d s Z p b M g n r:=by
  funext i
  fin_cases i <;> simp [angularShift,physicalCoordinates,toCoordinates,physicalPath,physicalData,ellR] <;> ring

theorem angular_shift_uv_origin (l n:ℝ):angularShift (n-l) (uvOrigin l)=uvOrigin n:=by
  funext i
  fin_cases i <;> simp [angularShift,uvOrigin] <;> ring

theorem angular_shift_preserves_E (g l n:ℝ) (x:Coordinates):
    E (fromCoordinates g n (angularShift (n-l) x))=E (fromCoordinates g l x):=by
  simp [angularShift,E,fromCoordinates]
  ring

theorem angular_shift_preserves_tip_KG (g l n:ℝ) (x:Coordinates)
    (h:(fromCoordinates g l x).d*(fromCoordinates g l x).Q=
      (fromCoordinates g l x).P*E (fromCoordinates g l x)*(fromCoordinates g l x).rho):
    (fromCoordinates g n (angularShift (n-l) x)).d*(fromCoordinates g n (angularShift (n-l) x)).Q=
      (fromCoordinates g n (angularShift (n-l) x)).P*
        E (fromCoordinates g n (angularShift (n-l) x))*
        (fromCoordinates g n (angularShift (n-l) x)).rho:=by
  rw [angular_shift_preserves_E]
  simpa [angularShift,fromCoordinates] using h

theorem actual_weyl_background_all_positive_harmonics
    {R k d₀ p₀ p₁ l₀ B₀ U₀:ℝ} {P:PhysicalWeylProblem}
    (rEq:P.R=R)
    (tip:HorizonLimits R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P) {n:ℝ} (np:0<n):
    WeylBackground (P.withHarmonic n):=by
  subst R
  have pos:=StaticFrequency.true_exterior_enthalpy_redshift_positive tip B.geom
  let x:=physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam
  let y:=physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g n
  have shift:angularShift (n-P.lam) ∘ x=y:=by
    funext r
    exact physical_angular_shift P.d P.s P.Z P.p P.b P.M P.g P.lam n r
  have totalNonzero(r:ℝ)(hr:P.R<r):
      total r (realLift P.d r) (realLift P.s r) (realLift P.Z r)
        (realLift P.p r) P.g n≠0:=by
    have h:=pos.2.2 n np r hr
    have j:0≤2*P.g*r^2*(P.p r)^2*P.s r:=by
      have sp:=tip.speed r hr
      have gp:=B.gpos
      positivity
    have K:=Complex.ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg h j).ne'
    push_cast at K
    exact K
  have angularNonzero(r:ℝ)(hr:P.R<r):
      ell r (P.d r) (P.s r) (P.Z r) n≠0:=by
    have K:=Complex.ofReal_ne_zero.mpr (pos.2.2 n np r hr).ne'
    push_cast at K
    exact K
  have J:PhysicalJets (lam:=(n:ℂ)) P.R (realLift P.d) (realLift P.s) (realLift P.Z)
      (realLift P.p) (realLift P.b) P.g:=
    ⟨B.jets.background,B.jets.speed,B.jets.gradient,totalNonzero⟩
  have C:FiniteHairExterior P.R P.g n y:=by
    refine ⟨B.exterior.radius,?_,?_,B.exterior.speed,B.exterior.rho,?_,?_,
      B.exterior.cubicP,B.exterior.cubicPQ,B.exterior.transverse⟩
    · rw [←shift]
      exact (angular_shift_continuous _).comp_continuousOn B.exterior.continuous
    · intro r hr
      rw [physical_normalized_data]
      have lp:=pos.2.2 n np r hr
      have fp:0<P.s r/r^2:=div_pos (tip.speed r hr) (sq_pos_of_pos (tip.radius.trans hr))
      have tp:0<ellR r (P.d r) (P.s r) (P.Z r) n+
          2*P.g*(P.s r/r^2)*(r^2*P.p r)^2:=
        add_pos_of_pos_of_nonneg lp (by have gp:=B.gpos; positivity)
      exact ⟨(tip.lapse r hr).ne',fp.ne',lp.ne',B.gpos.ne',np.ne',
        (show 0<n+2 by linarith).ne',tp.ne'⟩
    · obtain ⟨x0,L0,regular,F0,KG⟩:=B.exterior.tip
      let y0:=angularShift (n-P.lam) x0
      have L:Tendsto y (𝓝[>]P.R) (𝓝 y0):=by
        rw [←shift]
        exact ((angular_shift_continuous _).tendsto x0).comp L0
      obtain ⟨speed0,Z0⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits tip B.geom
      have rd:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
      have dEq:y0 0=d₀:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 0) tip.lapseTip
      have ellLim:Tendsto (fun r=>r*P.Z r-2*P.s r+n*P.d r)
          (𝓝[>]P.R) (𝓝 (P.R*k+n*d₀)):=by
        simpa only [mul_zero,sub_zero] using
          ((rd.mul Z0).sub (speed0.const_mul 2)).add (tip.lapseTip.const_mul n)
      have leq:y0 2=P.R*k+n*d₀:=tendsto_nhds_unique (tendsto_pi_nhds.mp L 2) ellLim
      have fEq:y0 1=0:=by simpa [y0,angularShift,fromCoordinates] using F0
      have lpos:0<y0 2:=by rw [leq];exact add_pos (mul_pos tip.radius tip.gravity) (mul_pos np tip.lapseTipPos)
      have tpos:0<T (fromCoordinates P.g n y0):=by
        simpa only [T,fromCoordinates,fEq,mul_zero,zero_mul,add_zero] using lpos
      have dn:y0 0≠0:=by rw [dEq];exact tip.lapseTipPos.ne'
      refine ⟨y0,L,⟨dn,lpos.ne',B.gpos.ne',np.ne',
        (show 0<n+2 by linarith).ne',tpos.ne'⟩,fEq, angular_shift_preserves_tip_KG _ _ _ _ KG⟩
    · rw [←shift]
      simpa only [angular_shift_uv_origin] using ((angular_shift_continuous (n-P.lam)).tendsto
        (uvOrigin P.lam)).comp B.exterior.uv
  exact ⟨J,B.geom,B.smooth,B.gpos,np,B.mupos,C,B.lapse,angularNonzero,
    B.metricInfinity,B.gradientRate⟩

#print axioms actual_weyl_background_all_positive_harmonics
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
