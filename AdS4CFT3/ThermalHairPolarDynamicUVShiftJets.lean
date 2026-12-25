import AdS4CFT3.ThermalHairPolarDynamicUVPhysicalJets
import AdS4CFT3.ThermalHairPolarDynamicSymmetricEnergyShift

/-!
# Differentiating the compactified Darboux frame and nonlinear S-shift

The normalized radial jets derived from Einstein–KG determine
the derivatives of the form coefficients and the three physical
S-shifts. In particular the nonlinear scalar counterterm has its
actual radial derivative, not a separate freely chosen function.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
variable {q:ℝ→Data} {r:ℝ}

structure FixedCouplings (q:ℝ→Data) (r:ℝ):Prop where
  gamma : ∀t,(q t).gamma=(q r).gamma
  lam : ∀t,(q t).lam=(q r).lam

theorem physical_fixed_couplings (d s Z p b M:ℝ→ℝ) (g l r:ℝ):
    FixedCouplings (physicalPath d s Z p b M g l) r:=by constructor <;> intro t <;> rfl

theorem compact_total_jet (J:CompactJets q r) (G:FixedCouplings q r):
    HasDerivAt (fun t=>T (q t)) (TDot (q r)/r) r:=by
  have e:=J.ell.fun_add ((J.speed.fun_mul (J.gradient.fun_pow 2)).const_mul (2*(q r).gamma))
  convert e using 1
  · funext t; unfold T;rw [G.gamma t];ring
  · unfold TDot;ring

theorem compact_ell_excess_jet (J:CompactJets q r) (G:FixedCouplings q r):
    HasDerivAt (fun t=>E (q t)) ((LDot (q r)-dDot (q r)*(q r).lam)/r) r:=by
  convert J.ell.fun_sub (J.lapse.const_mul (q r).lam) using 1
  · funext t;unfold E;rw [G.lam t];ring
  · ring

theorem compact_Kform_jet (J:CompactJets q r) (G:FixedCouplings q r) (tn:T (q r)≠0):
    HasDerivAt (fun t=>Kform (q t)) (KformDot (q r)/r) r:=by
  have H:=(J.ell.const_mul (2*(q r).gamma)).fun_div (compact_total_jet J G) tn
  convert H using 1
  · funext t;unfold Kform;rw [G.gamma t]
  · unfold KformDot;ring

theorem compact_Dload_jet (J:CompactJets q r) (G:FixedCouplings q r):
    HasDerivAt (fun t=>Dload (q t)) (DloadDot (q r)/r) r:=by
  have e:=compact_ell_excess_jet J G
  have w:=(J.speed.const_mul 4).fun_add (e.fun_mul J.rho)
  have A:=(J.gradient.fun_mul J.ell).fun_mul w
  have B:=((J.lapse.fun_mul J.gradient).fun_mul J.speed).const_mul ((q r).lam+2)
  have C:=(J.force.fun_mul J.lapse).fun_mul J.ell
  convert (A.fun_sub B).fun_sub C using 1
  · funext t;unfold Dload;rw [G.lam t];ring
  · unfold DloadDot;ring

theorem compact_Dhat_jet (J:CompactJets q r) (G:FixedCouplings q r) (tn:T (q r)≠0):
    HasDerivAt (fun t=>Dhat (q t)) (DhatDot (q r)/r) r:=by
  have H:=((compact_Dload_jet J G).const_mul (-2*(q r).gamma)).fun_div (compact_total_jet J G) tn
  convert H using 1
  · funext t;unfold Dhat Dload;rw [G.gamma t]
  · unfold DhatDot;ring

theorem compact_aHat_jet (J:CompactJets q r) (G:FixedCouplings q r) (ln:(q r).L≠0):
    HasDerivAt (fun t=>aHat (q t)) (aHatDot (q r)/r) r:=by
  have H:=((J.lapse.fun_pow 3).const_mul (-((q r).lam)^2*((q r).lam+2))).fun_div
    (J.ell.fun_pow 2) (pow_ne_zero 2 ln)
  convert H using 1
  · funext t;unfold aHat;rw [G.lam t];ring
  · unfold aHatDot
    field_simp [ln] <;> ring

theorem compact_cHat_jet (J:CompactJets q r) (G:FixedCouplings q r) (ln:(q r).L≠0):
    HasDerivAt (fun t=>cHat (q t)) (cHatDot (q r)/r) r:=by
  have A:=(J.lapse.fun_mul J.gradient).fun_mul J.speed
  have H:=(A.const_mul (-2*(q r).gamma*(q r).lam)).fun_div J.ell ln
  convert H using 1
  · funext t;unfold cHat;rw [G.gamma t,G.lam t];ring
  · unfold cHatDot;ring

theorem compact_extraBload_jet (J:CompactJets q r) (G:FixedCouplings q r):
    HasDerivAt (fun t=>extraBload (q t)) (extraBloadDot (q r)/r) r:=by
  have A:=(J.lapse.fun_mul J.speed).fun_mul J.gradient
  have B:=J.force.fun_sub (J.gradient.const_mul 3)
  convert (A.fun_mul B).const_mul (4*(q r).gamma^2) using 1
  · funext t;unfold extraBload;rw [G.gamma t];ring
  · unfold extraBloadDot;ring

theorem compact_extraBhat_jet (J:CompactJets q r) (G:FixedCouplings q r) (tn:T (q r)≠0):
    HasDerivAt (fun t=>extraBhat (q t)) (extraBhatDot (q r)/r) r:=by
  convert (compact_extraBload_jet J G).fun_div (compact_total_jet J G) tn using 1
  · rfl
  · unfold extraBhatDot;ring

theorem compact_correctedBhat_jet (J:CompactJets q r) (G:FixedCouplings q r) (tn:T (q r)≠0):
    HasDerivAt (fun t=>correctedBhat (q t)) (correctedBhatDot (q r)/r) r:=by
  have A:=J.speed.const_mul (3*(q r).gamma)
  convert A.fun_add (compact_extraBhat_jet J G tn) using 1
  · funext t;unfold correctedBhat bHat;rw [G.gamma t]
  · unfold correctedBhatDot bHatDot;ring

def correctedShift (q:ℝ→Data) (r:ℝ):SymShift:=
  ⟨aHat (q r)/r,r*cHat (q r),r^3*correctedBhat (q r)⟩

theorem corrected_shift_derivative (J:CompactJets q r) (G:FixedCouplings q r)
    (rn:r≠0) (ln:(q r).L≠0) (tn:T (q r)≠0):
    shiftDerivative (correctedShift q) r=
      ⟨(aHatDot (q r)-aHat (q r))/r^2,
        cHatDot (q r)+cHat (q r),
        r^2*(correctedBhatDot (q r)+3*correctedBhat (q r))⟩:=by
  have A:HasDerivAt (fun t=>(correctedShift q t).a)
      ((aHatDot (q r)-aHat (q r))/r^2) r:=by
    apply ((compact_aHat_jet J G ln).fun_div (hasDerivAt_id' r) rn).congr_deriv
    field_simp [rn] <;> ring
  have C:HasDerivAt (fun t=>(correctedShift q t).c)
      (cHatDot (q r)+cHat (q r)) r:=by
    apply ((hasDerivAt_id' r).fun_mul (compact_cHat_jet J G ln)).congr_deriv
    field_simp [rn] <;> ring
  have B:HasDerivAt (fun t=>(correctedShift q t).b)
      (r^2*(correctedBhatDot (q r)+3*correctedBhat (q r))) r:=by
    apply (((hasDerivAt_id' r).fun_pow 3).fun_mul (compact_correctedBhat_jet J G tn)).congr_deriv
    field_simp [rn] <;> ring
  unfold shiftDerivative
  rw [A.deriv,C.deriv,B.deriv]

#print axioms compact_Kform_jet
#print axioms compact_Dhat_jet
#print axioms corrected_shift_derivative
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
