import AdS4CFT3.ThermalHairPolarDynamicTipPotentialLimits

/-!
# Vanishing scalar potential residue in the physical finite-hair frame

The scalar unit configuration column has a finite invariant scalar
and zero limiting area/normal correction. After multiplication by s,
all genuine lower-left scalar potential terms vanish, including both
frame derivatives. This is the rigorous remaining horizon residue
calculation for the coupled spectral positivity comparison.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {D k p₀ b₀ m₀ γ lam:ℂ}

def scaledHc (r d s Z p γ lam:ℂ):ℂ:=
  -(Z^2*r^2+Z*d*lam*r-2*Z*r*s-2*d*lam*s-4*d*s)/total r d s Z p γ lam

theorem scaled_hc_exact {r d s Z p γ lam:ℂ} (sn:s≠0):
    s*hc r d s Z p γ lam=scaledHc r d s Z p γ lam:=by
  dsimp [hc,scaledHc]
  rw [←mul_div_assoc,mul_div_mul_left _ _ sn]

theorem tip_lapse_column_coeff_limits (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>scaledHc r (d r) (s r) (Z r) (p r) γ lam)
      (𝓝[>]R) (𝓝 (scaledHc R D 0 k p₀ γ lam)) ∧
    Tendsto (fun r:ℝ=>hv r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 (hv R D 0 k p₀ b₀ γ lam)) ∧
    Tendsto (fun r:ℝ=>hp r (d r) (s r) (Z r) (p r) γ lam)
      (𝓝[>]R) (𝓝 (hp R D 0 k p₀ γ lam)):=by
  have r0:=tip_radius_limit R
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  have tn:total R D 0 k p₀ γ lam=ell R D 0 k lam:=by simp [total]
  constructor
  · have a:=(H.redshift.pow 2).mul (r0.pow 2)
    have b':=((H.redshift.mul H.lapse).mul r0).const_mul lam
    have c:=((H.redshift.mul r0).mul H.speed).const_mul 2
    have d':=(H.lapse.mul H.speed).const_mul (2*lam)
    have e:=(H.lapse.mul H.speed).const_mul 4
    have J:=((((a.add b').sub c).sub d').sub e).neg.div T ln
    unfold scaledHc
    rw [tn]
    convert J using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  constructor
  · have a:=((H.redshift.mul H.gradient).mul r0)
    have b':=((H.force.mul H.lapse).mul r0).const_mul 2
    have c:=(H.gradient.mul H.speed).const_mul 4
    have J:=((r0.const_mul (2*γ)).mul ((a.sub b').add c)).div T ln
    unfold hv
    rw [tn]
    convert J using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring
  · unfold hp
    rw [tn]
    exact ((H.gradient.const_mul (4*γ)).div T ln)

theorem tip_scaled_scalar_lapse_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ)
    (ln:ell R D 0 k lam≠0) (dn:D≠0) (gn:γ≠0) (l0:lam≠0) (l2:lam+2≠0):
    Tendsto (fun r:ℝ=>s r*lapseRead r (d r) (s r) (Z r) (p r) (b r) γ lam 0
      (scalarTipColumn d s Z p b γ lam r)) (𝓝[>]R) (𝓝 0):=by
  let u:=scalarTipColumn d s Z p b γ lam
  obtain ⟨C,P⟩:=scalar_tip_column_limits (γ:=γ) (lam:=lam) H ln dn gn l0 l2
  obtain ⟨HC,HV,HP⟩:=tip_lapse_column_coeff_limits (γ:=γ) (lam:=lam) H ln
  have r0:=tip_radius_limit R
  have V:Tendsto (fun r:ℝ=>(u r).scalar+(r:ℂ)*p r*(u r).area) (𝓝[>]R) (𝓝 1):=by
    have j:=(((r0.mul H.gradient).mul C).const_add (1:ℂ))
    simpa only [u,(scalar_tip_column_configs d s Z p b γ lam _).2,mul_zero,add_zero] using j
  have J:=((HC.mul C).add ((H.speed.mul HV).mul V)).add ((H.speed.mul HP).mul P)
  apply (show Tendsto (fun r:ℝ=>scaledHc r (d r) (s r) (Z r) (p r) γ lam*(u r).area+
      s r*hv r (d r) (s r) (Z r) (p r) (b r) γ lam*((u r).scalar+(r:ℂ)*p r*(u r).area)+
      s r*hp r (d r) (s r) (Z r) (p r) γ lam*(u r).normal) (𝓝[>]R) (𝓝 0) by
        simpa [u] using J).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have x:(u r).grav=0:=(scalar_tip_column_configs d s Z p b γ lam r).1
  change _=s r*lapseRead r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (u r)
  rw [←scaled_hc_exact (B.nonzeroSpeed r hr)]
  dsimp only [lapseRead]
  rw [x];ring

theorem tip_scaled_scalar_velocities_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ)
    (ln:ell R D 0 k lam≠0) (dn:D≠0) (gn:γ≠0) (l0:lam≠0) (l2:lam+2≠0):
    Tendsto (fun r:ℝ=>s r*scalarAreaBase r (d r) (s r) (Z r) (p r) (b r) γ lam
      (scalarTipColumn d s Z p b γ lam r)) (𝓝[>]R) (𝓝 0) ∧
    Tendsto (fun r:ℝ=>s r*scalarNormalBase r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam
      (scalarTipColumn d s Z p b γ lam r)) (𝓝[>]R) (𝓝 0):=by
  let u:=scalarTipColumn d s Z p b γ lam
  let H0:=fun r:ℝ=>lapseRead r (d r) (s r) (Z r) (p r) (b r) γ lam 0 (u r)
  obtain ⟨C,P⟩:=scalar_tip_column_limits (γ:=γ) (lam:=lam) H ln dn gn l0 l2
  have H0z:Tendsto (fun r=>s r*H0 r) (𝓝[>]R) (𝓝 0):=
    tip_scaled_scalar_lapse_zero H B ln dn gn l0 l2
  have r0:=tip_radius_limit R
  have rp:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.radius.ne'
  have V:Tendsto (fun r:ℝ=>(u r).scalar+(r:ℂ)*p r*(u r).area) (𝓝[>]R) (𝓝 1):=by
    have j:=(((r0.mul H.gradient).mul C).const_add (1:ℂ))
    simpa only [u,(scalar_tip_column_configs d s Z p b γ lam _).2,mul_zero,add_zero] using j
  have X:Tendsto (fun r:ℝ=>(u r).scalar) (𝓝[>]R) (𝓝 1):=by
    simpa only [u,(scalar_tip_column_configs d s Z p b γ lam _).2] using (tendsto_const_nhds:Tendsto (fun _:ℝ=>(1:ℂ)) _ _)
  constructor
  · have t:=H0z.div (r0.const_mul 2) (mul_ne_zero (by norm_num) rp)
    have a:=(H.lapse.const_mul lam).div (r0.const_mul 2) (mul_ne_zero (by norm_num) rp)
    have b':=H.redshift.div_const 2
    have c:=H.speed.div r0 rp
    have e:=(((r0.mul (H.gradient.pow 2)).mul H.speed).const_mul γ)
    have j:=(t.add ((((a.add b').sub c).sub e).mul C)).sub (((H.speed.mul H.gradient).mul X).const_mul γ)
    apply (show Tendsto (fun r:ℝ=>s r*H0 r/(2*(r:ℂ))+
      (lam*d r/(2*(r:ℂ))+Z r/2-s r/(r:ℂ)-γ*(r:ℂ)*p r^2*s r)*(u r).area-
      γ*s r*p r*(u r).scalar) (𝓝[>]R) (𝓝 0) by
        convert j using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (B.radius.trans hr).ne'
    dsimp only [H0,scalarAreaBase,u]
    field_simp [rn,B.nonzeroSpeed r hr] <;> ring
  · have a:=(H.lapse.mul (((r0.pow 2).mul H.mass).const_add lam))
    have c:=((((r0.pow 2).mul H.speed).mul (H.gradient.pow 2)).const_mul (4*γ))
    have e:=(r0.pow 2).mul ((H.gradient.mul H.redshift).sub (H.lapse.mul H.force))
    have j:=((H.speed.mul (a.add c)).mul V).sub (e.mul H0z)
    apply (show Tendsto (fun r:ℝ=>s r*(d r*(lam+(r:ℂ)^2*M r)+4*γ*(r:ℂ)^2*s r*p r^2)*
        ((u r).scalar+(r:ℂ)*p r*(u r).area)-
        (r:ℂ)^2*(p r*Z r-d r*b r)*(s r*H0 r)) (𝓝[>]R) (𝓝 0) by
      convert j using 1 <;> first | (funext r;ring) | ring).congr'
    filter_upwards with r
    dsimp only [scalarNormalBase,H0,u];ring

theorem tip_scaled_scalar_potential_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ)
    (Tn:∀r>R,total r (d r) (s r) (Z r) (p r) γ lam≠0)
    (ln:ell R D 0 k lam≠0) (dn:D≠0) (gn:γ≠0) (l0:lam≠0) (l2:lam+2≠0):
    Tendsto (fun r:ℝ=>s r*scalarPotentialBase d s Z p b M γ lam r) (𝓝[>]R) (𝓝 0):=by
  let u:=scalarTipColumn d s Z p b γ lam
  obtain ⟨C,P⟩:=scalar_tip_column_limits (γ:=γ) (lam:=lam) H ln dn gn l0 l2
  obtain ⟨A,B0,C0,D0,K⟩:=tip_Darboux_frame_limits (γ:=γ) (lam:=lam) H ln
  obtain ⟨CA,PN⟩:=tip_scaled_scalar_velocities_zero H B ln dn gn l0 l2
  have K':=tip_scaled_Kform_deriv_zero H B Tn ln
  have D':=tip_scaled_Dform_deriv_zero H B Tn ln
  have J:=((K'.mul P).add (K.mul PN)).sub ((D'.mul C).add (D0.mul CA))
  apply (show Tendsto (fun r:ℝ=>(s r*deriv (coeffK d s Z p γ lam) r)*(u r).normal+
      coeffK d s Z p γ lam r*(s r*scalarNormalBase r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam (u r))-
      ((s r*deriv (coeffD d s Z p b γ lam) r)*(u r).area+
      coeffD d s Z p b γ lam r*(s r*scalarAreaBase r (d r) (s r) (Z r) (p r) (b r) γ lam (u r))))
        (𝓝[>]R) (𝓝 0) by simpa [u] using J).congr'
  filter_upwards with r
  dsimp [u,scalarPotentialBase,scalarTipColumn];ring

#print axioms tip_scaled_scalar_lapse_zero
#print axioms tip_scaled_scalar_potential_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
