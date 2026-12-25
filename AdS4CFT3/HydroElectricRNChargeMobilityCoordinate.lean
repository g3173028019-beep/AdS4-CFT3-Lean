import AdS4CFT3.HydroElectricRNNeutralChargeResponse
import AdS4CFT3.HydroElectricRNViscousLengthChart

/-!
# Exact nonlinear RN charge coordinate in the viscous front equation

The charge dependence of the Kubo conductivity, the shear viscosity
and the isobaric equation of state conspires to give a bounded slope:
after the correct change of coordinate, the local constitutive drift
has derivative 3/(3+Q²), not an arbitrary nonlinear mobility.
-/
noncomputable section
set_option maxHeartbeats 420000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

def normalizedNumber (q : ℝ) := 2*q*(1+q^2)^(-2/3:ℝ)
def numberSlope (q : ℝ) := 2*(3-q^2)/3*(1+q^2)^(-5/3:ℝ)
def mobilitySlope (q : ℝ) := numberSlope q*(1+q^2/3)
def mobilityCoordinate := lengthOf mobilitySlope
def correction (q : ℝ) := mobilityCoordinate q-normalizedNumber q
def regularOhm (q : ℝ) := DC.h (q^2)^2
def forceSlope (q : ℝ) := 8*Real.pi*(3+q^2)/(3-q^2)^2

theorem normalized_deriv (q : ℝ) : HasDerivAt normalizedNumber (numberSlope q) q := by
  have n:1+q^2≠0 := by positivity
  have h:HasDerivAt (fun x:ℝ=>1+x^2) (2*q) q := by simpa using ((hasDerivAt_id' q).fun_pow 2).const_add 1
  apply (((hasDerivAt_id' q).const_mul 2).fun_mul (h.rpow_const (p:=(-2/3:ℝ)) (Or.inl n))).congr_deriv
  have step:(1+q^2)^(-2/3:ℝ)=(1+q^2)^(-5/3:ℝ)*(1+q^2) := by
    rw [←Real.rpow_add_one n];norm_num
  unfold numberSlope;rw [step,show (-2/3:ℝ)-1= -5/3 by ring];ring

theorem force_deriv {q : ℝ} (hot : q^2<3) : HasDerivAt forceOfQ (forceSlope q) q := by
  apply (((hasDerivAt_id' q).const_mul (8*Real.pi)).fun_div (((hasDerivAt_id' q).fun_pow 2).const_sub 3)
    (sub_ne_zero.mpr hot.ne')).congr_deriv
  unfold forceSlope;field_simp [(sub_pos.mpr hot).ne'];ring

/-- Exact coefficient before changing the coordinate, using the
regular, pole-subtracted Kubo conductivity evaluated on the saddle. -/
theorem microscopic_mobility {q : ℝ} (hot : q^2<3) :
    regularOhm q*((3-q^2)/(4*Real.pi))*(1+q^2)^(1/3:ℝ)*forceSlope q=mobilitySlope q := by
  have n:1+q^2≠0 := by positivity
  have e:(1+q^2)^(1/3:ℝ)=(1+q^2)^(-5/3:ℝ)*(1+q^2)^2 := by
    rw [show (1+q^2)^2=(1+q^2)^(2:ℝ) by norm_num,←Real.rpow_add (by positivity)]
    norm_num
  unfold regularOhm DC.h forceSlope mobilitySlope numberSlope;rw [e]
  field_simp [n,(sub_pos.mpr hot).ne',Real.pi_ne_zero];ring

theorem continuous_mobility_slope : Continuous mobilitySlope := by
  have c:Continuous (fun q:ℝ=>1+q^2) := by fun_prop
  have pow:Continuous (fun q:ℝ=>(1+q^2)^(-5/3:ℝ)) := c.rpow_const (fun q=>Or.inl (show 1+q^2≠0 by positivity))
  unfold mobilitySlope numberSlope;exact ((show Continuous (fun q:ℝ=>2*(3-q^2)/3) by fun_prop).mul pow).mul (by fun_prop)

theorem mobility_derivative (q : ℝ) : HasDerivAt mobilityCoordinate (mobilitySlope q) q :=
  length_derivative continuous_mobility_slope q

theorem constitutive_slope {q : ℝ} (hot : q^2<3) :
    0<mobilitySlope q ∧ numberSlope q/mobilitySlope q=3/(3+q^2) ∧ 1/2<3/(3+q^2) ∧ 3/(3+q^2)≤1 := by
  have n:0<numberSlope q := by unfold numberSlope;positivity
  have p:0<1+q^2/3 := by positivity
  have d:0<3+q^2 := by positivity
  refine ⟨mul_pos n p,?_,(lt_div_iff₀ d).mpr (by linarith),(div_le_one d).mpr (by linarith [sq_nonneg q])⟩
  unfold mobilitySlope;field_simp [n.ne',p.ne',d.ne']

theorem correction_derivative (q : ℝ) : HasDerivAt correction (numberSlope q*(q^2/3)) q := by
  apply ((mobility_derivative q).fun_sub (normalized_deriv q)).congr_deriv;unfold mobilitySlope;ring

theorem half_gap_derivative (q : ℝ) :
    HasDerivAt (fun x=>mobilityCoordinate x/2-correction x) (numberSlope q*(3-q^2)/6) q := by
  apply (((mobility_derivative q).div_const 2).fun_sub (correction_derivative q)).congr_deriv;unfold mobilitySlope;ring

/-- A nonstrict 1/2 Lipschitz bound is uniform all the way to the
hot-side edge; no ad-hoc small-charge assumption enters the estimate. -/
theorem half_contraction_secant {a b : ℝ} (ap : 0≤a) (ab : a≤b) (hot : b^2<3) :
    0≤correction b-correction a ∧ correction b-correction a≤(mobilityCoordinate b-mobilityCoordinate a)/2 := by
  have pos (q:ℝ) (hq:q∈Icc a b):0≤numberSlope q := by
    have h:q^2≤b^2 := sq_le_sq' (by linarith only [hq.1,hq.2,ap]) hq.2
    unfold numberSlope;exact mul_nonneg (by linarith only [h,hot]) (Real.rpow_nonneg (by positivity) _)
  have inc:MonotoneOn correction (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun q _=>(correction_derivative q).continuousAt.continuousWithinAt)
      (fun q _=>(correction_derivative q).differentiableAt.differentiableWithinAt)
    intro q h;rw [(correction_derivative q).deriv];exact mul_nonneg (pos q (interior_subset h)) (by positivity)
  have lim:MonotoneOn (fun x=>mobilityCoordinate x/2-correction x) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (fun q _=>(half_gap_derivative q).continuousAt.continuousWithinAt)
      (fun q _=>(half_gap_derivative q).differentiableAt.differentiableWithinAt)
    intro q h;have hh:=interior_subset h
    have sq:q^2≤b^2 := sq_le_sq' (by linarith only [hh.1,hh.2,ap]) hh.2
    rw [(half_gap_derivative q).deriv];exact div_nonneg (mul_nonneg (pos q hh) (by linarith)) (by norm_num)
  have ha:a∈Icc a b := ⟨le_rfl,ab⟩;have hb:b∈Icc a b := ⟨ab,le_rfl⟩
  exact ⟨sub_nonneg.mpr (inc ha hb ab),by linarith only [lim ha hb ab]⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
