import AdS4CFT3.ThermalHairPolarDynamicTipBackgroundLimits

/-!
# The finite-hair mixed frame derivative at the future horizon

The D-form derivative depends on p′, which is not assumed
bounded in stationary coordinates. Separating the sole p′ term
in its compact numerator proves s Dform′→0 using the actual tip
KG relation and the finite background jets. This is the needed
derivative boundary estimate for the exact scalar potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

def regularMixingJet (r d s Z p b M γ lam:ℂ):ℂ:=
  let L:=ell r d s Z lam
  let E:=ellJet r d s Z p γ lam
  let U:=r*Z+2*s
  let J:=Z+r*redshiftJet r d s p γ+2*speedJet r s Z p γ
  let A:=lapseJet r d p γ
  let V:=speedJet r s Z p γ
  p*E*U+p*L*J-(lam+2)*(A*p*s+d*p*V)-
    (M*p*d*r*L+b*A*r*L+b*d*L+b*d*r*E)

theorem mixing_jet_singular_split (r d s Z p b M γ lam:ℂ):
    mixingLoadJet r d s Z p b M γ lam=
      scalarGradientJet r d s Z p b γ*(ell r d s Z lam*(r*Z+2*s)-d*(lam+2)*s)+
      regularMixingJet r d s Z p b M γ lam:=by
  dsimp [mixingLoadJet,regularMixingJet];ring

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {D k p₀ b₀ m₀ γ lam:ℂ}

theorem tip_mixing_load_limit (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀):
    Tendsto (fun r:ℝ=>mixingLoad r (d r) (s r) (Z r) (p r) (b r) lam) (𝓝[>]R) (𝓝 0):=by
  have h:=tip_radius_limit R
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=0) (lam:=lam) H
  have A:=((H.gradient.mul L).mul ((h.mul H.redshift).add (H.speed.const_mul 2)))
  have B:=(((H.lapse.mul H.gradient).mul H.speed).const_mul (lam+2))
  have C:=(((H.force.mul H.lapse).mul h).mul L)
  have J:=(A.sub B).sub C
  have eq:p₀*ell R D 0 k lam*((R:ℂ)*k+2*0)-(lam+2)*(D*p₀*0)-b₀*D*R*ell R D 0 k lam=0:=by
    linear_combination (R:ℂ)*ell R D 0 k lam*H.kg
  unfold mixingLoad
  convert J using 1 <;> first | (funext r;ring) | linear_combination eq

theorem tip_regular_mixing_jet_limit (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀) (rp:0<R):
    Tendsto (fun r:ℝ=>regularMixingJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam)
      (𝓝[>]R) (𝓝 (regularMixingJet R D 0 k p₀ b₀ m₀ γ lam)):=by
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  obtain ⟨A,V,Z',F⟩:=tip_regular_background_jets (γ:=γ) H rp
  have E:=tip_ell_jet_limit (γ:=γ) (lam:=lam) H rp
  have r0:=tip_radius_limit R
  have U:=(r0.mul H.redshift).add (H.speed.const_mul 2)
  have J:=(H.redshift.add (r0.mul Z')).add (V.const_mul 2)
  have a:= (H.gradient.mul E).mul U
  have b':=(H.gradient.mul L).mul J
  have c:=(((A.mul H.gradient).mul H.speed).add ((H.lapse.mul H.gradient).mul V)).const_mul (lam+2)
  have e0:=((F.mul H.lapse).mul r0).mul L
  have e1:=((H.force.mul A).mul r0).mul L
  have e2:=(H.force.mul H.lapse).mul L
  have e3:=((H.force.mul H.lapse).mul r0).mul E
  have K:=((a.add b').sub c).sub (((e0.add e1).add e2).add e3)
  unfold regularMixingJet
  convert K using 1 <;> first | (funext r;ring) | (dsimp [speedJet];ring)

theorem tip_scaled_mixing_jet_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ):
    Tendsto (fun r:ℝ=>s r*mixingLoadJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam)
      (𝓝[>]R) (𝓝 0):=by
  have q:=tip_weighted_gradient_jet_zero H B
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  have h:=tip_radius_limit R
  have A:=(L.mul ((h.mul H.redshift).add (H.speed.const_mul 2))).sub ((H.lapse.mul H.speed).const_mul (lam+2))
  have J:=(q.mul A).add (H.speed.mul (tip_regular_mixing_jet_limit (γ:=γ) (lam:=lam) H B.radius))
  apply (show Tendsto (fun r:ℝ=>s r*scalarGradientJet r (d r) (s r) (Z r) (p r) (b r) γ*
      (ell r (d r) (s r) (Z r) lam*((r:ℂ)*Z r+2*s r)-d r*(lam+2)*s r)+
      s r*regularMixingJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam)
      (𝓝[>]R) (𝓝 0) by
        convert J using 1 <;> first | (funext r;ring) | ring).congr'
  filter_upwards with r
  rw [mixing_jet_singular_split];ring

theorem tip_scaled_Dform_jet_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ) (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>s r*formDJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam)
      (𝓝[>]R) (𝓝 0):=by
  have h:=tip_radius_limit R
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  have N:=tip_mixing_load_limit (lam:=lam) H
  have N' :=tip_scaled_mixing_jet_zero (lam:=lam) H B
  have T' :=tip_total_jet_limit (lam:=lam) H B
  have a:=(((H.speed.mul h).mul N).const_mul 2).add ((h.pow 2).mul N')
  have b':=(((H.speed.mul (h.pow 2)).mul N).mul T')
  have J:=(((a.mul T).sub b').const_mul (-2*γ)).div (T.pow 2) (pow_ne_zero 2 ln)
  apply (show Tendsto (fun r:ℝ=> -2*γ*((2*s r*(r:ℂ)*mixingLoad r (d r) (s r) (Z r) (p r) (b r) lam+
      (r:ℂ)^2*(s r*mixingLoadJet r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam))*
      total r (d r) (s r) (Z r) (p r) γ lam-
      s r*(r:ℂ)^2*mixingLoad r (d r) (s r) (Z r) (p r) (b r) lam*
      totalJet r (d r) (s r) (Z r) (p r) (b r) γ lam)/(total r (d r) (s r) (Z r) (p r) γ lam)^2)
      (𝓝[>]R) (𝓝 0) by
        convert J using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring).congr'
  filter_upwards with r
  dsimp [formDJet];ring

theorem tip_scaled_Dform_deriv_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ)
    (Tn:∀r>R,total r (d r) (s r) (Z r) (p r) γ lam≠0) (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>s r*deriv (coeffD d s Z p b γ lam) r) (𝓝[>]R) (𝓝 0):=by
  apply (tip_scaled_Dform_jet_zero H B ln).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [physical_Dform_deriv B hr (Tn r hr)]

#print axioms tip_mixing_load_limit
#print axioms tip_scaled_mixing_jet_zero
#print axioms tip_scaled_Dform_deriv_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
