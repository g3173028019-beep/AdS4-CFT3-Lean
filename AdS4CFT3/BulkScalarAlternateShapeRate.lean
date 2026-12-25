import AdS4CFT3.BulkScalarFractionalVirial

/-!
# Moving-disk response with an integrable but singular scalar boundary weight

An interior product rule and the regulated zero-flux identity convert
the genuine shape derivative of the alternate-quantized disk into
the same manifestly physical rate as the ordinary branch. No extension
of the singular weight through the UV boundary is assumed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

def orbitField (q : Three→ℝ) (a b vx vy t : ℝ) (p : Three) := q (orbit a b vx vy t p)

theorem orbit_field_smooth {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (a b vx vy t : ℝ) :
    ContDiff ℝ 1 (orbitField q a b vx vy t) := by
  have X : ContDiff ℝ 1 (orbit a b vx vy t) := by unfold orbit; fun_prop
  exact Q.comp X

theorem origin_direction {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (a b vx vy t : ℝ) (p : Three) :
    fderiv ℝ (orbitField q a b vx vy t) p (p+translate vx vy)=along q a b vx vy t p := by
  have T:=(((hasFDerivAt_id (𝕜:=ℝ) p).add_const (translate vx vy)).const_smul (exp t)).const_add (center a b)
  have H:=((Q.differentiable one_ne_zero (orbit a b vx vy t p)).hasFDerivAt).comp p T
  have J : fderiv ℝ (orbitField q a b vx vy t) p=_ := H.fderiv
  rw [J]; rfl

def regularVirial (q : Three→ℝ) (s a b vx vy t : ℝ) (p : Three) :=
  virialDensity (orbitField q a b vx vy t) vx vy p+s*capFactor (orbitField q a b vx vy t) p

theorem regular_virial_cont {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (s a b vx vy t : ℝ) :
    Continuous (regularVirial q s a b vx vy t) := by
  have C:=orbit_field_smooth Q a b vx vy t
  exact (virial_cont C vx vy).add ((cap_factor_cont C.continuous).const_mul s)

theorem interior_virial {q : Three→ℝ} (Q : ContDiff ℝ 1 q) (s a b vx vy t : ℝ)
    {p : Three} (zp : 0<p 2) :
    virialDensity (weightedKinetic q s a b vx vy t) vx vy p=(p 2)^s*regularVirial q s a b vx vy t p := by
  unfold regularVirial virialDensity
  rw [weighted_kinetic_derivative Q s a b vx vy t zp,origin_direction Q a b vx vy t p]
  unfold orbitField weightedKinetic capFactor; ring

theorem fractional_corrected_rate {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    {s : ℝ} (sp : -1<s) (s1 : s≤1) (d a b vx vy t : ℝ) :
    HasDerivAt (flowEnergy q f s d a b vx vy)
      (∫p in capRegion 0 0 1,correctedRate q f s d a b vx vy t p) t := by
  let reg:=regularVirial q s a b vx vy t
  let term:=fun p:Three=>(p 2)^s*reg p
  have Z : (∫p in capRegion 0 0 1,term p)=0 := fractional_virial (orbit_field_smooth Q a b vx vy t) sp s1 vx vy
  have I : IntegrableOn (flowRate q f s d a b vx vy t) (capRegion 0 0 1) :=
    integrable_weight_times _ _ (cap_power_integrable sp) ((cores_continuous Q F s d a b vx vy).2.uncurry_left t)
  have J : IntegrableOn term (capRegion 0 0 1) :=
    integrable_weight_times _ reg (cap_power_integrable sp) (regular_virial_cont Q s a b vx vy t)
  apply (fractional_shape_derivative Q F sp d a b vx vy t).congr_deriv
  calc (∫p in capRegion 0 0 1,flowRate q f s d a b vx vy t p)=
      (∫p in capRegion 0 0 1,flowRate q f s d a b vx vy t p-pref (s+4) t*term p) := by
        rw [integral_sub I (J.const_mul _),integral_const_mul,Z,mul_zero,sub_zero]
    _=_ := by
      apply setIntegral_congr_fun (capRegion_meas 0 0 1); intro p hp
      change flowRate q f s d a b vx vy t p-pref (s+4) t*((p 2)^s*regularVirial q s a b vx vy t p)=_
      rw [←interior_virial Q s a b vx vy t hp.1]
      exact virial_replacement Q f s d a b vx vy t hp.1

theorem monotone_normalizable_flow (U : CauchyData) (Q : ContDiff ℝ 1 (kinetic3 U)) {d vx vy : ℝ}
    (D : 1/2<d) (causal : vx^2+vy^2≤1) (a b : ℝ) :
    Monotone (flowEnergy (kinetic3 U) (amp3 U) (2*d-2) d a b vx vy) := by
  by_cases bf : 3/2≤d
  · exact monotone_flow U Q bf causal a b
  · have s1 : 2*d-2≤1 := by linarith only [bf]
    have H:=fractional_corrected_rate Q (amp_regular U) (by linarith only [D] : -1<2*d-2) s1 d a b vx vy
    apply monotone_of_deriv_nonneg (fun t=>(H t).differentiableAt); intro t; rw [(H t).deriv]
    apply setIntegral_nonneg (capRegion_meas 0 0 1); intro p hp
    exact positive_corrected U causal d a b t hp.1

#print axioms fractional_corrected_rate
#print axioms monotone_normalizable_flow
end AdS4CFT3.ScalarPacket.Shape
