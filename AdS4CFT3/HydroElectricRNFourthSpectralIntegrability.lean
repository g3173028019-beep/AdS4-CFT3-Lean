import AdS4CFT3.HydroElectricRNDimensionfulSeventh
import AdS4CFT3.HydroElectricRNSixthEuclideanProjection
import AdS4CFT3.HydroElectricRNSecondSignedMoment

/-!
# Ordinary fourth absorptive moment after the charge subtraction

For the finite-bias difference, ω⁴Δρ approaches a *constant*, so
its integral on the whole frequency line cannot be taken without a
subtraction. The genuine bounded seventh complex error gives a
quadratically integrable tail after removing exactly that constant.
-/
noncomputable section
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open GlobalRN Mixed Grand ElectricJet

def fourthSubtraction (β α b K : ℝ) (u v : Source) :=
  (((stateDensity β b)^2-(stateDensity β α)^2)/4)*physicalContinuum (1/β) K u v

def subtractedFourth (β α b K : ℝ) (u v : Source) (ω : ℝ) :=
  ω^4*difference β α b K u v ω-fourthSubtraction β α b K u v

theorem oscillatory_phase (U V k e W t : ℝ) :
    (Transfer.matrixJet U V k e (Transfer.edge t)+(W:ℂ)*(Transfer.edge t)^6).im=
    U*t+(k*U/2)*t^3+(e*U)*t^5 := by
  rw [Complex.add_im,Transfer.sixth_edge_absorption,Transfer.absorbed_jet,add_zero]

theorem scaled_bias_edge {ω : ℝ} (p : 0<ω) {U V V' k e e' W W' C D : ℝ} {y z : ℂ}
    (hy : ‖y-(Transfer.matrixJet U V k e (Transfer.edge ω⁻¹)+(W:ℂ)*(Transfer.edge ω⁻¹)^6)‖≤C*(ω⁻¹)^7)
    (hz : ‖z-(Transfer.matrixJet U V' k e' (Transfer.edge ω⁻¹)+(W':ℂ)*(Transfer.edge ω⁻¹)^6)‖≤D*(ω⁻¹)^7) :
    ω^2*|ω^4*(ω*(z.im-y.im))-(e'-e)*U|≤C+D := by
  have h:=Transfer.seventh_im_bound hy;have g:=Transfer.seventh_im_bound hz
  rw [oscillatory_phase] at h g
  let A:=y.im-(U*ω⁻¹+k*U/2*(ω⁻¹)^3+e*U*(ω⁻¹)^5)
  let B:=z.im-(U*ω⁻¹+k*U/2*(ω⁻¹)^3+e'*U*(ω⁻¹)^5)
  have eq:ω^4*(ω*(z.im-y.im))-(e'-e)*U=ω^5*(B-A) := by unfold B A;field_simp [p.ne'];ring
  rw [eq,abs_mul,abs_of_pos (pow_pos p 5),←mul_assoc,←pow_add]
  calc ω^(2+5)*|B-A|≤ω^(2+5)*(|B|+|A|) := mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg p.le _)
       _≤ω^(2+5)*(D*(ω⁻¹)^7+C*(ω⁻¹)^7) := mul_le_mul_of_nonneg_left (add_le_add g h) (pow_nonneg p.le _)
       _=C+D := by norm_num;field_simp [p.ne'];ring

theorem force_edge_bound {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    let P:=RN.pressure (chartCharge α) (chartRadius β α);let n:=stateDensity β α
    ∃C≥0,∀ᶠ ω:ℝ in atTop,‖forceSpectrum β α K u v ω-(dimensionfulMatrixJet (1/β) P n K u v (Transfer.edge ω⁻¹)+
      ((dimensionfulSixth (1/β) P n K u v:ℝ):ℂ)*(Transfer.edge ω⁻¹)^6)‖≤C*(ω⁻¹)^7 := by
  let Q:=chartCharge α;let r:=chartRadius β α;have qp:0<Q := charge_positive ap;have rp:0<r := div_pos (radius_positive α) bp
  have lg:Tendsto (fun ω:ℝ=>‖lap ω‖) atTop atTop := by
    simpa only [lap,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  obtain ⟨C,cp,h⟩:=dimensional_seventh_bound qp rp (admissible_chart α) kn u v realAxis lg
  refine ⟨C,cp,?_⟩;filter_upwards [h,eventually_gt_atTop (0:ℝ)] with ω H wp
  rw [physical_axis qp rp (admissible_chart α) kn u v ω,show RN.horizonTemp Q r=1/β from chart_temperature bp α] at H
  simp only [lap,Transfer.edge_inversion] at H
  simpa only [Q,r,forceSpectrum,stateDensity,Transfer.edge,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr wp.le)] using H

theorem fourth_integrable {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0) (u v : Source) :
    Integrable (subtractedFourth β α b K u v) := by
  obtain ⟨C,cp,h⟩:=force_edge_bound bp ap kn u v;obtain ⟨D,dp,j⟩:=force_edge_bound bp bt kn u v
  let F:=difference β α b K u v;let c:=fourthSubtraction β α b K u v
  have tail:∀ᶠ ω:ℝ in atTop,ω^2*|ω^4*F ω-c|≤C+D := by
    filter_upwards [h,j,eventually_gt_atTop (0:ℝ)] with ω hy hz wp
    have B:=scaled_bias_edge wp hy hz
    have eq:(3*K^4/8+(stateDensity β b)^2/4-(3*K^4/8+(stateDensity β α)^2/4))*physicalContinuum (1/β) K u v=c := by
      unfold c fourthSubtraction;ring
    rw [eq] at B;exact B
  obtain ⟨R,r⟩:=eventually_atTop.mp tail
  have fc:Continuous (subtractedFourth β α b K u v) := ((continuous_id.pow 4).mul (continuous_difference bp ap bt kn u v)).sub continuous_const
  apply integrable_by_quadratic_tail fc.aestronglyMeasurable (fun x=>fc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (C:=C+D) (R:=R) (add_nonneg cp dp)
  intro ω big
  have ev:F |ω|=F ω := by
    rcases le_total 0 ω with a|a
    · rw [abs_of_nonneg a]
    · rw [abs_of_nonpos a];exact difference_even ..
  have bound:=r |ω| big
  simpa only [subtractedFourth,F,c,sq_abs,show |ω|^4=ω^4 by rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul],ev,Real.norm_eq_abs] using bound

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
