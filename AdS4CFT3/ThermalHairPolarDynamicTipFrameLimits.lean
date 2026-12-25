import AdS4CFT3.ThermalHairPolarDynamicTipMixingJet
import AdS4CFT3.ThermalHairPolarDynamicIngoingEnergy

/-!
# Actual Darboux-frame and scalar inverse column at a regular tip

The horizon KG relation removes B(0) and the Dform mixing
coefficient at the horizon. Hence the algebraic zero-spectral
scalar configuration column, with zero canonical momenta,
has C,P̃→0. This is not true for a general unshifted finite
frequency inverse chart, so the frequency-reduced frame is essential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Filter Set Complex
open scoped Topology

variable {R:ℝ} {d s Z p b M:ℝ→ℂ}
variable {D k p₀ b₀ m₀ γ lam:ℂ}

theorem tip_frame_values (D k p₀ b₀ γ lam:ℂ) (R:ℝ) (h:k*p₀=D*b₀)
    (ln:ell R D 0 k lam≠0):
    formB R D 0 k p₀ b₀ γ lam 0=0 ∧
    formD R D 0 k p₀ b₀ γ lam=0 ∧
    formA R D 0 k p₀ b₀ γ lam=D^2*lam*(lam+2)/ell R D 0 k lam ∧
    formK R D 0 k p₀ γ lam=2*γ:=by
  have tn:total R D 0 k p₀ γ lam≠0:=by simpa [total] using ln
  have b0:formB R D 0 k p₀ b₀ γ lam 0=0:=by
    dsimp [formB];field_simp [tn]
    linear_combination 2*γ*(R:ℂ)^2*D*lam*h
  have d0:formD R D 0 k p₀ b₀ γ lam=0:=by
    rw [formD_reorganized]
    field_simp [tn]
    linear_combination -2*γ*(R:ℂ)^3*ell R D 0 k lam*h
  have a:=grav_form_cancellation R D 0 k p₀ b₀ γ lam
  rw [b0,mul_zero,sub_zero] at a
  have K:formK R D 0 k p₀ γ lam=2*γ:=by
    dsimp [formK,total]
    simp only [mul_zero,add_zero]
    field_simp [ln]
  exact ⟨b0,d0,by simpa [total] using a,K⟩

theorem tip_Darboux_frame_limits (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (ln:ell R D 0 k lam≠0):
    Tendsto (fun r:ℝ=>coeffA d s Z p b γ lam r) (𝓝[>]R) (𝓝 (D^2*lam*(lam+2)/ell R D 0 k lam)) ∧
    Tendsto (fun r:ℝ=>coeffB d s Z p b γ lam 0 r) (𝓝[>]R) (𝓝 0) ∧
    Tendsto (fun r:ℝ=>coeffC d s Z p γ lam r) (𝓝[>]R) (𝓝 (formC R D 0 k p₀ γ lam)) ∧
    Tendsto (fun r:ℝ=>coeffD d s Z p b γ lam r) (𝓝[>]R) (𝓝 0) ∧
    Tendsto (fun r:ℝ=>coeffK d s Z p γ lam r) (𝓝[>]R) (𝓝 (2*γ)):=by
  have tn:total R D 0 k p₀ γ lam≠0:=by simpa [total] using ln
  obtain ⟨a,b',c,d',k'⟩:=horizon_frame_coeff_limits (z:=0) H.lapse H.speed H.redshift H.gradient H.force tn
  obtain ⟨b0,d0,a0,k0⟩:=tip_frame_values D k p₀ b₀ γ lam R H.kg ln
  rw [a0] at a;rw [b0] at b';rw [d0] at d';rw [k0] at k'
  exact ⟨a,b',c,d',k'⟩

def scalarTipColumn (d s Z p b:ℝ→ℂ) (γ lam:ℂ) (r:ℝ):Quad:=
  scalarColumnQuad r (d r) (s r) (Z r) (p r) (b r) γ lam

theorem scalar_tip_column_limits (H:TipBackgroundLimits R d s Z p b M D k p₀ b₀ m₀)
    (ln:ell R D 0 k lam≠0) (dn:D≠0) (gn:γ≠0) (l0:lam≠0) (l2:lam+2≠0):
    Tendsto (fun r=>(scalarTipColumn d s Z p b γ lam r).area) (𝓝[>]R) (𝓝 0) ∧
    Tendsto (fun r=>(scalarTipColumn d s Z p b γ lam r).normal) (𝓝[>]R) (𝓝 0):=by
  obtain ⟨A,B,C,D',K⟩:=tip_Darboux_frame_limits (γ:=γ) (lam:=lam) H ln
  have delta:2*γ*(D^2*lam*(lam+2)/ell R D 0 k lam)≠0:=by
    exact mul_ne_zero (mul_ne_zero (by norm_num) gn)
      (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 dn) l0) l2) ln)
  have Q:Tendsto (fun r:ℝ=>determinant r (d r) (s r) (Z r) (p r) (b r) γ lam)
      (𝓝[>]R) (𝓝 (2*γ*(D^2*lam*(lam+2)/ell R D 0 k lam))) :=by
    have j:=(A.mul K).add (C.mul D')
    convert j using 1 <;> first | (funext r;dsimp [determinant,coeffA,coeffC,coeffD,coeffK];ring) | ring
  have a0:∀r:ℝ,(scalarTipColumn d s Z p b γ lam r).area=
      -(coeffK d s Z p γ lam r*coeffB d s Z p b γ lam 0 r)/
      determinant r (d r) (s r) (Z r) (p r) (b r) γ lam:=by
    intro r;dsimp [scalarTipColumn,scalarColumnQuad,decode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three,coeffK,coeffB];ring
  have n0:∀r:ℝ,(scalarTipColumn d s Z p b γ lam r).normal=
      -(coeffD d s Z p b γ lam r*coeffB d s Z p b γ lam 0 r)/
      determinant r (d r) (s r) (Z r) (p r) (b r) γ lam:=by
    intro r;dsimp [scalarTipColumn,scalarColumnQuad,decode,phasePack_zero,phasePack_one,phasePack_two,phasePack_three,coeffD,coeffB];ring
  refine ⟨?_,?_⟩
  · simpa only [a0,Pi.div_def,mul_zero,neg_zero,zero_div] using ((K.mul B).neg.div Q delta)
  · simpa only [n0,Pi.div_def,mul_zero,neg_zero,zero_div] using ((D'.mul B).neg.div Q delta)

theorem scalar_tip_column_configs (d s Z p b:ℝ→ℂ) (γ lam:ℂ) (r:ℝ):
    (scalarTipColumn d s Z p b γ lam r).grav=0 ∧
    (scalarTipColumn d s Z p b γ lam r).scalar=1:=⟨rfl,rfl⟩

#print axioms tip_frame_values
#print axioms scalar_tip_column_limits
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
