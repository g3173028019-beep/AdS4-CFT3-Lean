import AdS4CFT3.ThermalQuotientRadiusRobin

/-! The varying-radius fixed point solves the actual BF Klein–Gordon
equation. The coefficient of the divergence-form radial flux is the
Schwarzschild–AdS coefficient, not an effective boundary ansatz. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qRadiusP (t z:ℝ):ℝ:=(qP (z^2)+t*qShapeWeight (z^2))/(2*z)
def qRadiusBase (z:ℝ):ℝ:=qStatic (z^2)
def qRadiusQ (z:ℝ):ℝ:=2*z*(9/16)*(z^2)^(-(5/2):ℝ)
def qRadiusBaseFlux (t z:ℝ):ℝ:=(qP (z^2)+t*qShapeWeight (z^2))*deriv qStatic (z^2)
def qRadiusW (t z:ℝ):ℝ:= -(t/2)*qTail (qRadiusLoad t) z
lemma qRadiusBase_jet {z:ℝ}(Z:0<z):HasDerivAt qRadiusBase (2*z*deriv qStatic (z^2)) z:=by
  apply (((qStatic_diff (sq_pos_of_pos Z)).hasDerivAt).comp z ((hasDerivAt_id z).pow 2)).congr_deriv;simp;ring
lemma qRadiusRel_jet {t z:ℝ}(T:qRadiusSmall t)(Z:z∈Ioc (0:ℝ) 1):HasDerivAt (qRadiusRel t) (-t*qWS (qRadiusWeight t) (qRadiusLoad t) z) z:=by
  apply ((hasDerivAt_const z (1:ℝ)).sub ((qWG_jet (qRadiusWeight_cont T.1) (qRadiusLoad_cont t) Z).const_mul t)).congr_deriv;ring
lemma qRadiusBaseFlux_eq (t:ℝ){z:ℝ}(Z:0<z):qRadiusBaseFlux t z=qRadiusP t z*deriv qRadiusBase z:=by rw[qRadiusP,(qRadiusBase_jet Z).deriv,qRadiusBaseFlux];field_simp[Z.ne']
lemma qRadius_flux_kernel (t z:ℝ)(T:qRadiusSmall t)(Z:z∈Ioc (0:ℝ) 1)(d:ℝ→ℝ):
    qRadiusP t z*qRadiusBase z^2*qWS (qRadiusWeight t) d z=qTail d z/2:=by
  have P:=sq_pos_of_pos Z.1;have N:1+z+t*z^2≠0:=(lt_of_lt_of_le (by norm_num) (qRadiusDen T.1 (Ioc_subset_Icc_self Z))).ne'
  have A:qRadiusP t z*qRadiusBase z^2=(1+t*qShapeB (z^2))*((1-z^2)*(z^2)*qRed (z^2)^2)/(2*z):=by
    rw[qRadiusP,qRadiusBase,←qShapeB_flux P]
    calc _=(1+t*qShapeB (z^2))*(qP (z^2)*qStatic (z^2)^2)/(2*z):=by ring
         _=_:=by rw[qP_mass P]
  rw[A,qWS,qLoad,qClamp_eq (Ioc_subset_Icc_self Z),qRadiusWeight,qDoubleRatio,if_neg Z.1.ne',qShapeB,Real.sqrt_sq Z.1.le,qGreenSlope,←qTailAvg_eq d z]
  field_simp[N,Z.1.ne',(qRed_positive P).ne',(qRed_positive Z.1).ne',show 1+z≠0 by linarith[Z.1] ] <;> ring
lemma qRadius_conjugated_flux {t z:ℝ}(T:qRadiusSmall t)(Z:z∈Ioc (0:ℝ) 1):
    qRadiusP t z*qRadiusBase z^2*deriv (qRadiusRel t) z=qRadiusW t z:=by
  rw[(qRadiusRel_jet T Z).deriv,qRadiusW];linear_combination (-t)*(qRadius_flux_kernel t z T Z (qRadiusLoad t))
lemma qRadiusField_flux {t z:ℝ}(T:qRadiusSmall t)(Z:z∈Ioc (0:ℝ) 1):
    qRadiusP t z*deriv (qRadiusField t) z=qRadiusBaseFlux t z*qRadiusRel t z+qRadiusW t z/qRadiusBase z:=by
  have P:0<qRadiusBase z:=qStatic_pos (sq_pos_of_pos Z.1)
  have Q:=((qRadiusBase_jet Z.1).differentiableAt.hasDerivAt.fun_mul (qRadiusRel_jet T Z).differentiableAt.hasDerivAt).deriv
  change deriv (qRadiusField t) z=_ at Q
  rw[Q,qRadiusBaseFlux_eq t Z.1];field_simp[P.ne'];linear_combination qRadius_conjugated_flux T Z
lemma qRadiusBaseFlux_jet (t:ℝ){z:ℝ}(Z:z∈Ioo (0:ℝ) 1):HasDerivAt (qRadiusBaseFlux t)
    (-qRadiusQ z*qRadiusBase z+2*z*t*deriv qBDerivFlux (z^2)) z:=by
  have U:z^2∈Ioo (0:ℝ) 1:=⟨sq_pos_of_pos Z.1,by nlinarith [mul_pos (sub_pos.mpr Z.2) (show 0<1+z by linarith[Z.1])]⟩
  have B:DifferentiableAt ℝ qBDerivFlux (z^2):=((Real.hasDerivAt_sqrt U.1.ne').differentiableAt.sub differentiableAt_id).mul (qStatic_diff2 U.1)
  have E:qRadiusBaseFlux t=(fun x:ℝ=>qP (x^2)*deriv qStatic (x^2)+t*qBDerivFlux (x^2)):=by funext x;unfold qRadiusBaseFlux qBDerivFlux;ring
  rw[E];apply (((qPdiv_static U).add (B.hasDerivAt.const_mul t)).comp z ((hasDerivAt_id z).pow 2)).congr_deriv
  unfold qRadiusQ qRadiusBase;simp;ring
lemma qRadiusW_jet (t:ℝ){z:ℝ}(T:qRadiusSmall t)(Z:z∈Ioo (0:ℝ) 1):HasDerivAt (qRadiusW t)
    (-(2*z*t)*qRadiusBase z*deriv qBDerivFlux (z^2)*qRadiusRel t z) z:=by
  have U:z^2∈Ioo (0:ℝ) 1:=⟨sq_pos_of_pos Z.1,by nlinarith [mul_pos (sub_pos.mpr Z.2) (show 0<1+z by linarith[Z.1])]⟩
  apply ((qTail_d (qRadiusLoad_cont t) z).const_mul (-(t/2))).congr_deriv
  rw[qLoad,qClamp_eq (Ioo_subset_Icc_self Z),qRadiusLoad,qRadiusDatum,←qRadiusRel_state T (Ioo_subset_Icc_self Z),qSquareLoad]
  unfold qRadiusBase;linear_combination (2*z*t*qRadiusRel t z)*(qShapeLoad_from_KG U)
theorem radius_field_geometric_KG {t z:ℝ}(T:qRadiusSmall t)(Z:z∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>qRadiusP t x*deriv (qRadiusField t) x) (-qRadiusQ z*qRadiusField t z) z:=by
  have X:z∈Ioc (0:ℝ) 1:=⟨Z.1,Z.2.le⟩;have B:qRadiusBase z≠0:=(qStatic_pos (sq_pos_of_pos Z.1)).ne'
  have E:(fun x=>qRadiusP t x*deriv (qRadiusField t) x)=ᶠ[𝓝 z] fun x=>qRadiusBaseFlux t x*qRadiusRel t x+qRadiusW t x/qRadiusBase x:=by
    filter_upwards[isOpen_Ioo.mem_nhds Z] with x Y using qRadiusField_flux T ⟨Y.1,Y.2.le⟩
  apply HasDerivAt.congr_of_eventuallyEq _ E
  apply (((qRadiusBaseFlux_jet t Z).fun_mul (qRadiusRel_jet T X).differentiableAt.hasDerivAt).add ((qRadiusW_jet t T Z).fun_div (qRadiusBase_jet Z.1).differentiableAt.hasDerivAt B)).congr_deriv
  rw[qRadiusBaseFlux_eq t Z.1,←qRadius_conjugated_flux T X];change _= -qRadiusQ z*(qRadiusBase z*qRadiusRel t z)
  field_simp[B] <;> ring
theorem radius_field_regular {t:ℝ}(T:qRadiusSmall t):DifferentiableAt ℝ (qRadiusField t) 1:=
  (qRadiusBase_jet zero_lt_one).differentiableAt.mul (qRadiusRel_jet T ⟨zero_lt_one,le_rfl⟩).differentiableAt
#print axioms radius_field_geometric_KG
#print axioms radius_field_regular
end
end AdS4CFT3.Scalar.Thermal
