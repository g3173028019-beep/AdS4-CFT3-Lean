import AdS4CFT3.ThermalHairPolarDynamicTipFrameLimits

/-!
# Actual normalized zero-spectral potential at the horizon

At a nonextremal finite-hair horizon the zero-spectral potential has
only one nonzero leading stationary pole. Its residue is the geometric
negative term −D⁴ λ³(λ+2)/(2R²L₀²) in the pure grav column. The scalar
and mixed residues vanish, including the exact physical Darboux-frame
derivative terms. This supplies the horizon sign comparison without
requiring separate boundedness of the original p′.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℂ} {D k p₀ b₀ m₀ γ lam:ℂ}

def scaledGravArea (r d s Z p γ lam:ℂ):ℂ:=
  lam*d*(2*s-lam*d-2*γ*r^2*p^2*s)/(2*r^2*total r d s Z p γ lam)

def scaledGravNormal (r d s Z p b γ lam:ℂ):ℂ:=
  -r^2*(p*Z-d*b)*Z*d*lam/total r d s Z p γ lam

theorem scaled_grav_area_exact {r d s Z p γ lam:ℂ} (sn:s≠0):
    s*gravAreaBase r d s Z p γ lam=scaledGravArea r d s Z p γ lam:=by
  dsimp [gravAreaBase,scaledGravArea]
  rw [show 2*r^2*s*total r d s Z p γ lam=s*(2*r^2*total r d s Z p γ lam) by ring]
  rw [←mul_div_assoc]
  change s*(lam*d*(2*s-lam*d-2*γ*r^2*p^2*s))/(s*(2*r^2*total r d s Z p γ lam))=_
  rw [mul_div_mul_left _ _ sn]

theorem scaled_grav_normal_exact {r d s Z p b γ lam:ℂ} (sn:s≠0):
    s*gravNormalBase r d s Z p b γ lam=scaledGravNormal r d s Z p b γ lam:=by
  dsimp [gravNormalBase,scaledGravNormal]
  rw [←mul_div_assoc,mul_div_mul_left _ _ sn]

theorem tip_scaled_grav_raw_limits (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ) (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>s r*gravAreaBase r (d r) (s r) (Z r) (p r) γ lam)
      (𝓝[>]R) (𝓝 (-(lam^2*D^2)/(2*(R:ℂ)^2*ell R D 0 k lam))) ∧
    Tendsto (fun r:ℝ=>s r*gravNormalBase r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 0):=by
  have h:=tip_radius_limit R
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  have rp:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.radius.ne'
  have A0:= (H.speed.const_mul 2).sub (H.lapse.const_mul lam)
  have A1:= (((h.pow 2).mul (H.gradient.pow 2)).mul H.speed).const_mul (2*γ)
  have A:=((H.lapse.const_mul lam).mul (A0.sub A1)).div
    (((h.pow 2).const_mul 2).mul T) (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 rp)) ln)
  have N0: Tendsto (fun r=>p r*Z r-d r*b r) (𝓝[>]R) (𝓝 0):=by
    have j:= (H.gradient.mul H.redshift).sub (H.lapse.mul H.force)
    have e:p₀*k-D*b₀=0:=by linear_combination H.kg
    rwa [e] at j
  have N:= (((((h.pow 2).neg).mul N0).mul H.redshift).mul H.lapse).const_mul lam
  have N':= N.div T ln
  refine ⟨?_,?_⟩
  · apply (show Tendsto (fun r:ℝ=>scaledGravArea r (d r) (s r) (Z r) (p r) γ lam)
        (𝓝[>]R) (𝓝 (-(lam^2*D^2)/(2*(R:ℂ)^2*ell R D 0 k lam))) by
      unfold scaledGravArea;convert A using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [scaled_grav_area_exact (B.nonzeroSpeed r hr)]
  · apply (show Tendsto (fun r:ℝ=>scaledGravNormal r (d r) (s r) (Z r) (p r) (b r) γ lam)
        (𝓝[>]R) (𝓝 0) by
      unfold scaledGravNormal;convert N' using 1 <;> first | (funext r;dsimp only [Pi.div_def];ring) | ring).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [scaled_grav_normal_exact (B.nonzeroSpeed r hr)]

def tipGravResidue (R D k lam:ℂ):ℂ:=
  -D^4*lam^3*(lam+2)/(2*R^2*(ell R D 0 k lam)^2)

theorem tip_scaled_grav_potential_limits (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (B:ConstraintGeometry R d s Z p b M γ) (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>s r*gravPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 (tipGravResidue R D k lam)) ∧
    Tendsto (fun r:ℝ=>s r*mixedPotentialBase r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 0):=by
  obtain ⟨a,n⟩:=tip_scaled_grav_raw_limits (lam:=lam) H B ln
  obtain ⟨A,B0,C,D0,K⟩:=tip_Darboux_frame_limits (γ:=γ) (lam:=lam) H ln
  obtain ⟨L,T⟩:=tip_ell_total_limits (γ:=γ) (lam:=lam) H
  have J:=((H.lapse.pow 2).const_mul (lam*(lam+2))).div T ln
  have Q:=(J.mul a).add (C.mul n)
  have E:=(K.mul n).sub (D0.mul a)
  constructor
  · apply (show Tendsto (fun r:ℝ=>(d r)^2*lam*(lam+2)/total r (d r) (s r) (Z r) (p r) γ lam*
        (s r*gravAreaBase r (d r) (s r) (Z r) (p r) γ lam)+
        formC r (d r) (s r) (Z r) (p r) γ lam*(s r*gravNormalBase r (d r) (s r) (Z r) (p r) (b r) γ lam))
        (𝓝[>]R) (𝓝 (tipGravResidue R D k lam)) by
      convert Q using 1
      · funext r;dsimp [coeffC,Pi.div_def];ring
      · dsimp [tipGravResidue];field_simp [ln,Complex.ofReal_ne_zero.mpr B.radius.ne'] <;> ring).congr'
    filter_upwards with r
    dsimp [gravPotentialBase];ring
  · apply (show Tendsto (fun r:ℝ=>formK r (d r) (s r) (Z r) (p r) γ lam*
        (s r*gravNormalBase r (d r) (s r) (Z r) (p r) (b r) γ lam)-
        formD r (d r) (s r) (Z r) (p r) (b r) γ lam*(s r*gravAreaBase r (d r) (s r) (Z r) (p r) γ lam))
        (𝓝[>]R) (𝓝 0) by simpa [coeffK,coeffD] using E).congr'
    filter_upwards with r
    dsimp [mixedPotentialBase];ring

#print axioms tip_scaled_grav_potential_limits
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
