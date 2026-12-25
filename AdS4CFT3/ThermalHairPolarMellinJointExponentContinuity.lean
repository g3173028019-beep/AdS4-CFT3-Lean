import AdS4CFT3.ThermalHairPolarMellinRows

/-! # Exact Mellin indicial inverse continuity in the joint physical exponent

In a common moving-distance slab the Euler normal inverse
depends on the indicial exponent a. The genuine regular
row uniqueness proves its resolvent identity, including
the true endpoint row, without differentiating a singular
kernel. The operator-norm estimate makes the physical
normal inverse continuous as both frequency and the
actual nonextremal horizon rate vary, while Re a stays
strictly positive.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

theorem euler_row_change_indicial {R b:ℝ} (rb:R<b) {a c:ℂ}
    {f u:SlabPath R b} (H:RegularRow (eulerRow rb c) 0 f u):
    RegularRow (eulerRow rb a) 0 (f+(a-c) • u) u:=by
  constructor
  · have e:=H.endpoint
    simp only [eulerRow,zero_mul,add_zero] at e ⊢
    change c*u _=f _ at e
    change a*u _=f _+(a-c)*u _
    linear_combination e
  · intro r hr
    obtain ⟨j,J,E⟩:=H.exterior r hr
    refine ⟨j,J,?_⟩
    simp only [eulerRow,zero_mul,add_zero] at E ⊢
    change (((r-R:ℝ):ℂ)*j+c*u _)=f _ at E
    change (((r-R:ℝ):ℂ)*j+a*u _)=f _+(a-c)*u _
    linear_combination E

theorem mellin_inverse_resolvent {R b:ℝ} (rb:R<b) {a c:ℂ}
    (ap:0<a.re) (cp:0<c.re):
    mellinInverse rb.le c cp-mellinInverse rb.le a ap=
      (a-c) • ((mellinInverse rb.le a ap).comp (mellinInverse rb.le c cp)):=by
  ext f x
  let A:=mellinInverse rb.le a ap
  let C:=mellinInverse rb.le c cp
  have h:RegularRow (eulerRow rb c) 0 f (C f):=(euler_inverse_represents rb c cp f (C f)).mpr rfl
  have e:C f=A (f+(a-c) • C f):=(euler_inverse_represents rb a ap _ _).mp (euler_row_change_indicial rb h)
  rw [map_add,map_smul] at e
  have z:=congrArg (fun p:SlabPath R b=>p x) e
  change C f x-A f x=(a-c)*A (C f) x
  change C f x=A f x+(a-c)*A (C f) x at z
  linear_combination z

theorem mellin_inverse_parameter_norm_bound {R b:ℝ} (rb:R<b) {a c:ℂ}
    (ap:0<a.re) (cp:0<c.re):
    ‖mellinInverse rb.le c cp-mellinInverse rb.le a ap‖≤
      ‖a-c‖*((a.re)⁻¹*(c.re)⁻¹):=by
  rw [mellin_inverse_resolvent rb ap cp,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_mul (mellinInverse_norm rb.le a ap) (mellinInverse_norm rb.le c cp)
    (norm_nonneg _) (inv_nonneg.mpr ap.le)

theorem mellin_inverse_joint_exponent_tendsto {X:Type*} {F:Filter X} {R b:ℝ} (rb:R<b)
    {a:X→ℂ} {a0:ℂ} (ap:∀x,0<(a x).re) (a0p:0<a0.re)
    (H:Tendsto a F (𝓝 a0)):
    Tendsto (fun x=>mellinInverse rb.le (a x) (ap x)) F (𝓝 (mellinInverse rb.le a0 a0p)):=by
  have re:Tendsto (fun x=>(a x).re) F (𝓝 a0.re):=continuous_re.continuousAt.tendsto.comp H
  have rel:Tendsto (fun x=>(a x).re⁻¹) F (𝓝 ((a0.re)⁻¹)):=re.inv₀ a0p.ne'
  have dif:Tendsto (fun x=>‖a0-a x‖) F (𝓝 0):=by simpa using (H.const_sub a0).norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
    (show Tendsto (fun x=>‖a0-a x‖*((a0.re)⁻¹*((a x).re)⁻¹)) F (𝓝 0) by simpa using dif.mul (rel.const_mul ((a0.re)⁻¹)))
  exact Eventually.of_forall fun x=>mellin_inverse_parameter_norm_bound rb a0p (ap x)

#print axioms mellin_inverse_joint_exponent_tendsto
end AdS4CFT3.Scalar.Thermal.Polar.Frequency

