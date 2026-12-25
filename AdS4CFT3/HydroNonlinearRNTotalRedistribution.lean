import AdS4CFT3.HydroNonlinearRNPolarimeter
import AdS4CFT3.HydroNonlinearRNPolarizedKernel

/-!
# A lower bound on total, frequency-resolved polarization redistribution

The all-frequency signed response difference is integrable in every
component at fixed nonzero momentum. At each frequency its spread is
the difference between largest and smallest normalized source readings.
Its integral is bounded below by the optimally calibrated *fixed*
polarizer contrast. Equality is characterized pointwise, not merely
as equality of two thermodynamic moments.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

def signedSpread (β α b K : ℝ) (u : Source) (ω : ℝ) :=
  difference β α b K u u ω-difference β α b K (rotateDetector u) (rotateDetector u) ω
def opticalSpread (β α b K ω : ℝ) :=
  bandRadius (difference β α b K metric metric ω-difference β α b K electricSource electricSource ω)
    (2*difference β α b K metric electricSource ω)

theorem spread_resolved (β α b K ω : ℝ) (u : Source) :
    signedSpread β α b K u ω=
      (difference β α b K metric metric ω-difference β α b K electricSource electricSource ω)*(u.1^2-u.2^2)+
      (2*difference β α b K metric electricSource ω)*(2*u.1*u.2) := by
  unfold signedSpread
  rw [quadratic_difference _ _ _ _ _ u,quadratic_difference _ _ _ _ _ (rotateDetector u)]
  unfold rotateDetector; dsimp only; ring

theorem spread_upper (β α b K ω : ℝ) {u : Source} (U : unitDetector u) :
    |signedSpread β α b K u ω|≤opticalSpread β α b K ω := by
  rw [spread_resolved]; exact pure_span_bound _ _ U

theorem radius_triangle (x y : ℝ) : bandRadius x y≤|x|+|y| := by
  unfold bandRadius; apply (Real.sqrt_le_iff).mpr
  refine ⟨add_nonneg (abs_nonneg x) (abs_nonneg y),?_⟩
  nlinarith only [sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem spread_continuity {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Continuous (opticalSpread β α b K) := by
  have c:=continuous_difference bp ap (ap.trans lt) kn
  unfold opticalSpread bandRadius
  exact Real.continuous_sqrt.comp (((c metric metric).sub (c electricSource electricSource)).pow 2 |>.add
    ((continuous_const.mul (c metric electricSource)).pow 2))

theorem spread_integrable {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Integrable (opticalSpread β α b K) := by
  have I:=fun u v:Source=>(difference_sum bp ap (ap.trans lt) kn u v).1
  have base:=((I metric metric).sub (I electricSource electricSource)).abs.add ((I metric electricSource).const_mul 2).abs
  apply base.mono' (spread_continuity bp ap lt kn).aestronglyMeasurable
  filter_upwards [] with ω
  change ‖bandRadius _ _‖≤_
  have nonneg (a b:ℝ):0≤bandRadius a b := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (nonneg _ _)]
  exact radius_triangle _ _

theorem signed_spread_integral {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) (u : Source) :
    Integrable (signedSpread β α b K u) ∧ (∫ω:ℝ,signedSpread β α b K u ω)=sourceSpread β α b K u := by
  have I:=fun z:Source=>(difference_sum bp ap (ap.trans lt) kn z z).1
  exact ⟨(I u).sub (I _),integral_sub (I u) (I _)⟩

/-- An operational lower bound in terms of the changes of homogeneous
pressure and carrier density read independently from the same spectra. -/
theorem total_redistribution {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let x:=3*pressureShift β α b; let y:=2*densityShift β α b
    momentScale β K*bandRadius x y≤∫ω:ℝ,opticalSpread β α b K ω := by
  let u:=alignedDetector (3*pressureShift β α b) (2*densityShift β α b)
  have O:=optimal_integrated_pair bp ap lt kn
  have I:=signed_spread_integral bp ap lt kn u
  dsimp only
  rw [←O.2.2.1,←I.2]
  apply integral_mono I.1 (spread_integrable bp ap lt kn)
  exact fun _=>(le_abs_self _).trans (spread_upper _ _ _ _ _ O.1)

theorem equality_iff_fixed_alignment {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    let x:=3*pressureShift β α b; let y:=2*densityShift β α b; let u:=alignedDetector x y
    (∫ω:ℝ,opticalSpread β α b K ω)=momentScale β K*bandRadius x y ↔
      ∀ω:ℝ,signedSpread β α b K u ω=opticalSpread β α b K ω := by
  let u:=alignedDetector (3*pressureShift β α b) (2*densityShift β α b)
  have I:=spread_integrable bp ap lt kn
  have J:=signed_spread_integral bp ap lt kn u
  have O:=optimal_integrated_pair bp ap lt kn
  let G:=fun ω=>opticalSpread β α b K ω-signedSpread β α b K u ω
  have nonneg:∀ω,0≤G ω := fun ω=>sub_nonneg.mpr ((le_abs_self _).trans (spread_upper _ _ _ _ ω O.1))
  have cont:Continuous G := (spread_continuity bp ap lt kn).sub
    ((continuous_difference bp ap (ap.trans lt) kn u u).sub (continuous_difference bp ap (ap.trans lt) kn _ _))
  dsimp only
  rw [←O.2.2.1,←J.2]
  constructor
  · intro h; have mass:(∫ω:ℝ,G ω)=0 := by unfold G; rw [integral_sub I J.1,h,sub_self]
    have e:G=0 := (cont.ae_eq_iff_eq volume continuous_const).mp ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nonneg) (I.sub J.1)).mp mass)
    exact fun ω=>(sub_eq_zero.mp (congrFun e ω)).symm
  · intro all; exact integral_congr_ae (ae_of_all _ (fun ω=>(all ω).symm))

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
