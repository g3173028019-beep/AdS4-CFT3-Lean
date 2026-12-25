import AdS4CFT3.BulkScalarPacketRadiusFlow

/-!
# Eliminating the spurious kinetic-gradient term in the disk derivative

A derivative of the kinetic density appears when the disk is moved. Its
integral is *not* dropped: the exact zero-flux half-ball virial identity
removes it and fixes both the velocity and volume coefficients. This is
why a negative pointwise mass squared need not violate data processing.
-/
noncomputable section
open Real MeasureTheory Set Filter
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def weightedKinetic (q : Three→ℝ) (s a b vx vy t : ℝ) (p : Three) :=
  (p 2)^s*q (orbit a b vx vy t p)

theorem weighted_kinetic_smooth {q : Three→ℝ} (Q : ContDiff ℝ 1 q) {s : ℝ} (sp : 1≤s)
    (a b vx vy t : ℝ) : ContDiff ℝ 1 (weightedKinetic q s a b vx vy t) := by
  have power : ContDiff ℝ 1 (fun p:Three=>(p 2)^s) :=
    (contDiff_rpow_const_of_le (n:=1) (by simpa using sp)).comp (ContinuousLinearMap.proj 2 : Three→L[ℝ]ℝ).contDiff
  have X : ContDiff ℝ 1 (orbit a b vx vy t) := by unfold orbit; fun_prop
  exact power.mul (Q.comp X)

theorem weighted_kinetic_derivative {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (s a b vx vy t : ℝ)
    {p : Three} (zp : 0<p 2) :
    fderiv ℝ (weightedKinetic q s a b vx vy t) p (p+translate vx vy)=
      (p 2)^s*(s*q (orbit a b vx vy t p)+along q a b vx vy t p) := by
  have Z : HasFDerivAt (fun y:Three=>y 2) (ContinuousLinearMap.proj 2) p :=
    (ContinuousLinearMap.proj 2 : Three→L[ℝ]ℝ).hasFDerivAt
  have W:=Z.rpow_const (p:=s) (Or.inl zp.ne')
  have T:=(((hasFDerivAt_id (𝕜:=ℝ) p).add_const (translate vx vy)).const_smul (exp t)).const_add (center a b)
  have X:=((Q.differentiable one_ne_zero (orbit a b vx vy t p)).hasFDerivAt).comp p T
  have H:=W.fun_mul X
  have J : fderiv ℝ (weightedKinetic q s a b vx vy t) p=_ := H.fderiv
  rw [J]
  have c : (p+translate vx vy) 2=p 2 := by change p 2+0=p 2; ring
  change (p 2)^s*along q a b vx vy t p+q (orbit a b vx vy t p)*(s*(p 2)^(s-1)*(p+translate vx vy) 2)=_
  rw [c,rpow_sub_one zp.ne']; field_simp [zp.ne'] <;> ring

def virialDensity (g : Three→ℝ) (vx vy : ℝ) (p : Three) :=
  (1-originSq 0 0 p)*fderiv ℝ g p (p+translate vx vy)+
    (3-5*originSq 0 0 p-2*(p 0*vx+p 1*vy))*g p

def correctedRate (q f : Three→ℝ) (s d a b vx vy t : ℝ) (p : Three) :=
  (p 2)^s*(pref (s+4) t*shapeWeight 1 vx vy (p 0) (p 1) (p 2)*q (orbit a b vx vy t p)+
    2*d*pref (s+2) t*((s+2)*(f (orbit a b vx vy t p))^2+
        2*f (orbit a b vx vy t p)*along f a b vx vy t p))

theorem virial_replacement {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (f : Three→ℝ) (s d a b vx vy t : ℝ)
    {p : Three} (zp : 0<p 2) :
    flowRate q f s d a b vx vy t p-
      pref (s+4) t*virialDensity (weightedKinetic q s a b vx vy t) vx vy p=
    correctedRate q f s d a b vx vy t p := by
  unfold virialDensity; rw [weighted_kinetic_derivative Q s a b vx vy t zp]
  unfold flowRate correctedRate weightedKinetic originSq shapeWeight; ring

theorem virial_cont {g : Three→ℝ} (C : ContDiff ℝ 1 g) (vx vy : ℝ) :
    Continuous (virialDensity g vx vy) := by
  have G:=C.continuous
  have K : Continuous (fun p:Three=>fderiv ℝ g p (p+translate vx vy)) :=
    (C.continuous_fderiv (by norm_num)).clm_apply (continuous_id.add continuous_const)
  unfold virialDensity originSq; fun_prop

theorem local_integrability {f : Three→ℝ} (C : Continuous f) : IntegrableOn f (capRegion 0 0 1) :=
  (C.continuousOn.integrableOn_compact (show IsCompact enclosing from isCompact_Icc)).mono_set unit_enclosed

theorem corrected_shape_derivative {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    {s : ℝ} (sp : 1≤s) (d a b vx vy t : ℝ) :
    HasDerivAt (flowEnergy q f s d a b vx vy)
      (∫p in capRegion 0 0 1,correctedRate q f s d a b vx vy t p) t := by
  have sn : 0≤s := by linarith only [sp]
  let g:=weightedKinetic q s a b vx vy t
  have C : ContDiff ℝ 1 g := weighted_kinetic_smooth Q sp a b vx vy t
  have Z : (∫p in capRegion 0 0 1,virialDensity g vx vy p)=0 := integrated_virial C vx vy
  have I:=local_integrability ((flow_continuous Q F sn d a b vx vy).2.uncurry_left t)
  have J:=local_integrability ((virial_cont C vx vy).const_mul (pref (s+4) t))
  apply (true_shape_derivative Q F sn d a b vx vy t).congr_deriv
  calc (∫p in capRegion 0 0 1,flowRate q f s d a b vx vy t p)=
        (∫p in capRegion 0 0 1,flowRate q f s d a b vx vy t p-pref (s+4) t*virialDensity g vx vy p) := by
          rw [integral_sub I J,integral_const_mul,Z,mul_zero,sub_zero]
       _=_ := setIntegral_congr_fun (capRegion_meas 0 0 1)
         (fun p hp=>virial_replacement Q f s d a b vx vy t hp.1)

#print axioms corrected_shape_derivative
end AdS4CFT3.ScalarPacket.Shape
