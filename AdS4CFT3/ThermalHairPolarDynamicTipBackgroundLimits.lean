import AdS4CFT3.ThermalHairPolarDynamicPhysicalMixingJet

/-!
# Weighted Einstein–KG frame jets at a finite-hair nonextremal tip

The potential itself is singular in the stationary coordinate s.
Its product with s is the natural horizon object, because the
positive spectral weight is of the same order. The actual background
KG relation k p₀=D b₀ cancels the only potentially divergent gradient
jet after multiplication by s. In particular no finite limit of p′
or separate smooth extension of the stationary field equations is
assumed here.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

structure TipBackgroundLimits (R:ℝ) (d s Z p b M:ℝ→ℂ) (D k p₀ b₀ m₀:ℂ):Prop where
  lapse:Tendsto d (𝓝[>]R) (𝓝 D)
  speed:Tendsto s (𝓝[>]R) (𝓝 0)
  redshift:Tendsto Z (𝓝[>]R) (𝓝 k)
  gradient:Tendsto p (𝓝[>]R) (𝓝 p₀)
  force:Tendsto b (𝓝[>]R) (𝓝 b₀)
  mass:Tendsto M (𝓝[>]R) (𝓝 m₀)
  kg:k*p₀=D*b₀

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {D k p₀ b₀ m₀ γ lam:ℂ}

theorem tip_radius_limit (R:ℝ):Tendsto (fun r:ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=
  (Complex.continuous_ofReal.tendsto R).mono_left nhdsWithin_le_nhds

theorem tip_ell_total_limits (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀):
    Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam) (𝓝[>]R) (𝓝 (ell R D 0 k lam)) ∧
    Tendsto (fun r:ℝ=>total r (d r) (s r) (Z r) (p r) γ lam) (𝓝[>]R) (𝓝 (ell R D 0 k lam)):=by
  have h:=tip_radius_limit R
  have E:Tendsto (fun r:ℝ=>ell r (d r) (s r) (Z r) lam) (𝓝[>]R) (𝓝 (ell R D 0 k lam)):=by
    unfold ell;exact ((h.mul H.redshift).sub (H.speed.const_mul 2)).add (H.lapse.const_mul lam)
  refine ⟨E,?_⟩
  have J:= E.add ((((h.pow 2).mul (H.gradient.pow 2)).mul H.speed).const_mul (2*γ))
  convert J using 1 <;> first | (funext r;dsimp [total];ring) | ring

theorem weighted_gradient_jet_exact {r s:ℂ} (rn:r≠0) (sn:s≠0) (d Z p b γ:ℂ):
    s*scalarGradientJet r d s Z p b γ=d*b-2*s*p/r-Z*p+γ*r*p^3*s:=by
  dsimp [scalarGradientJet]
  field_simp [rn,sn] <;> ring

theorem tip_weighted_gradient_jet_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ):
    Tendsto (fun r:ℝ=>s r*scalarGradientJet r (d r) (s r) (Z r) (p r) (b r) γ)
      (𝓝[>]R) (𝓝 0):=by
  have hp:=tip_radius_limit R
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.radius.ne'
  have A:=H.lapse.mul H.force
  have E:=(((H.speed.mul H.gradient).const_mul 2).div hp rn)
  have C:=H.redshift.mul H.gradient
  have F:=(((hp.mul (H.gradient.pow 3)).mul H.speed).const_mul γ)
  have Q: Tendsto (fun r:ℝ=>d r*b r-2*(s r*p r)/(r:ℂ)-Z r*p r+γ*((r:ℂ)*p r^3*s r))
      (𝓝[>]R) (𝓝 0):=by
    have h:=((A.sub E).sub C).add F
    simpa only [Pi.div_def,zero_mul,mul_zero,zero_div,sub_zero,add_zero,H.kg,sub_self] using h
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have rn':(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (B.radius.trans hr).ne'
  rw [weighted_gradient_jet_exact rn' (B.nonzeroSpeed r hr)];ring

theorem tip_regular_background_jets (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (rp:0<R):
    Tendsto (fun r:ℝ=>lapseJet r (d r) (p r) γ) (𝓝[>]R) (𝓝 (lapseJet R D p₀ γ)) ∧
    Tendsto (fun r:ℝ=>speedJet r (s r) (Z r) (p r) γ) (𝓝[>]R) (𝓝 k) ∧
    Tendsto (fun r:ℝ=>redshiftJet r (d r) (s r) (p r) γ) (𝓝[>]R) (𝓝 (redshiftJet R D 0 p₀ γ)) ∧
    Tendsto (fun r:ℝ=>M r*p r) (𝓝[>]R) (𝓝 (m₀*p₀)):=by
  have h:=tip_radius_limit R
  refine ⟨?_,?_,?_,H.mass.mul H.gradient⟩
  · unfold lapseJet
    convert (((H.lapse.mul h).mul (H.gradient.pow 2)).const_mul γ) using 1 <;>
      first | (funext r;ring) | ring
  · unfold speedJet
    have j:=H.redshift.sub ((((h.mul (H.gradient.pow 2)).mul H.speed).const_mul γ))
    simpa [mul_assoc] using j
  · unfold redshiftJet
    have j:=((H.lapse.add H.speed).const_mul 2).div (h.pow 2) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr rp.ne'))
    have F:= ((H.gradient.pow 2).mul H.speed).const_mul (2*γ)
    simpa [Pi.div_def,mul_assoc] using j.sub F

theorem tip_ell_jet_limit (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (rp:0<R):
    Tendsto (fun r:ℝ=>ellJet r (d r) (s r) (Z r) (p r) γ lam)
      (𝓝[>]R) (𝓝 (ellJet R D 0 k p₀ γ lam)):=by
  obtain ⟨A,S,Z,F⟩:=tip_regular_background_jets (γ:=γ) H rp
  have h:=tip_radius_limit R
  have J:=((H.redshift.add (h.mul Z)).sub (S.const_mul 2)).add (A.const_mul lam)
  unfold ellJet
  simpa [speedJet] using J

def limitingTotalJet (R D k p₀ γ lam:ℂ):ℂ:=
  ellJet R D 0 k p₀ γ lam+2*γ*R^2*p₀^2*k

theorem tip_total_jet_limit (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ):
    Tendsto (fun r:ℝ=>totalJet r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 (limitingTotalJet R D k p₀ γ lam)):=by
  have h:=tip_radius_limit R
  have q:=tip_weighted_gradient_jet_zero H B
  have E:=tip_ell_jet_limit (γ:=γ) (lam:=lam) H B.radius
  obtain ⟨A,S,Z,F⟩:=tip_regular_background_jets (γ:=γ) H B.radius
  have U:=(((h.mul (H.gradient.pow 2)).mul H.speed).const_mul 2)
  have V:= (h.pow 2).mul (((H.gradient.mul q).const_mul 2).add ((H.gradient.pow 2).mul S))
  have J:=E.add ((U.add V).const_mul (2*γ))
  unfold limitingTotalJet
  convert J using 1 <;> first | (funext r;dsimp [totalJet];ring) | ring

theorem tip_Kform_jet_limit (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ) (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>formKJet r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 (2*γ*(ellJet R D 0 k p₀ γ lam*ell R D 0 k lam-
        ell R D 0 k lam*limitingTotalJet R D k p₀ γ lam)/(ell R D 0 k lam)^2)):=by
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  have J:=tip_ell_jet_limit (γ:=γ) (lam:=lam) H B.radius
  have D' := tip_total_jet_limit (lam:=lam) H B
  exact ((((J.mul T).sub (L.mul D')).const_mul (2*γ)).div (T.pow 2) (pow_ne_zero 2 ln))

theorem tip_scaled_Kform_deriv_zero (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ)
    (Tn:∀r>R,total r (d r) (s r) (Z r) (p r) γ lam≠0) (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>s r*deriv (coeffK d s Z p γ lam) r) (𝓝[>]R) (𝓝 0):=by
  have J:=H.speed.mul (tip_Kform_jet_limit H B ln)
  apply (show Tendsto (fun r:ℝ=>s r*formKJet r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 0) by simpa using J).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [physical_Kform_deriv B hr (Tn r hr)]

#print axioms tip_weighted_gradient_jet_zero
#print axioms tip_total_jet_limit
#print axioms tip_scaled_Kform_deriv_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
