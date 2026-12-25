import AdS4CFT3.HydroElectricRNFullCausalMatrix
import AdS4CFT3.HydroNonlinearRNOpticalNoCrossing

/-!
# Unconditional finite-momentum electric crossing at finite chemical bias

At the same inverse temperature the two clouds have identical first
and third UV absorption coefficients. Their fifth-order difference
is instead positive in every nonzero real source. It therefore cannot
have the locked spectral shape of the integrated indefinite matrix.
The earlier pure-current statement restricted to sufficiently small
momentum is replaced here by an assertion at each fixed K≠0.
-/
noncomputable section
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open GlobalRN Mixed Grand ElectricJet

def stateDensity (β α : ℝ) := RN.numberDensity (chartCharge α) (chartRadius β α)

theorem physical_axis {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0)
    (u v : Source) (ω : ℝ) : dimensionalCausal hot r K u v (lap ω)=dimensionalAxis hot r K u v ω := by
  have x:lap ω/(r:ℂ)=lap (ω/r) := by unfold lap; push_cast; ring
  unfold dimensionalCausal dimensionalAxis; rw [x,causal_axis (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne')]

theorem force_fifth {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    Tendsto (fun ω:ℝ=>(forceSpectrum β α K u v ω-dimensionfulMatrixJet (1/β)
      (RN.pressure (chartCharge α) (chartRadius β α)) (stateDensity β α) K u v (Transfer.edge ω⁻¹))/
      (Transfer.edge ω⁻¹)^5) atTop (𝓝 0) := by
  let Q:=chartCharge α; let r:=chartRadius β α
  have qp:0<Q := charge_positive ap; have rp:0<r := div_pos (radius_positive α) bp
  have lg:Tendsto (fun ω:ℝ=>‖lap ω‖) atTop atTop := by
    simpa only [lap,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      using tendsto_abs_atTop_atTop
  have E:=physical_expansion qp rp (admissible_chart α) kn u v realAxis lg
  simp_rw [physical_axis qp rp (admissible_chart α) kn u v] at E
  simp only [lap,Transfer.edge_inversion] at E
  rw [show RN.horizonTemp Q r=1/β from chart_temperature bp α] at E; exact E

/-- Dimensionful finite-bias fifth coefficient for *any* real source
pair. Stress/electric and pure diagonals are obtained by specialization. -/
theorem ultraviolet_bias_coefficient {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (bt : 0<b) (kn : K≠0)
    (u v : Source) : Tendsto (fun ω:ℝ=>ω^4*difference β α b K u v ω) atTop
      (𝓝 (((stateDensity β b)^2-(stateDensity β α)^2)/4*physicalContinuum (1/β) K u v)) := by
  have e:=Transfer.isothermal_contrast (force_fifth bp ap kn u v) (force_fifth bp bt kn u v)
  convert e using 2 <;> (try unfold difference) <;> ring

theorem positive_density_pair {β α b : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) :
    0<stateDensity β α ∧ stateDensity β α<stateDensity β b := by
  have e:=density_shift_positive bp lt
  have q:=force_density bp α; have p:=force_density bp b
  constructor
  · rw [stateDensity,q]; exact div_pos (mul_pos ap (radius_positive α)) (sq_pos_of_pos bp)
  · unfold stateDensity; rw [p,q]
    unfold densityShift charge1 at e
    apply (div_lt_div_iff_of_pos_right (sq_pos_of_pos bp)).mpr
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sq_pos_of_pos bp)).mp e)

theorem physical_continuum_positive {β K : ℝ} (bp : 0<β) (kn : K≠0) {u : Source} (un : u≠0) :
    0<physicalContinuum (1/β) K u u := by
  unfold physicalContinuum
  apply mul_pos (one_div_pos.mpr bp)
  rw [mul_assoc,←sq,mul_assoc,←sq]
  by_cases n:u.2=0
  · have p:u.1≠0 := fun z=>un (Prod.ext z n)
    have p4 : 0<K^4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul]; exact pow_pos (sq_pos_of_ne_zero kn) 2
    exact add_pos_of_pos_of_nonneg (mul_pos p4
      (sq_pos_of_ne_zero p)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_pos (sq_pos_of_ne_zero kn) (sq_pos_of_ne_zero n))

/-- Every nonzero normalized or unnormalized source gains absorption
at *all* sufficiently high real frequencies. -/
theorem high_frequency_gain {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0)
    {u : Source} (un : u≠0) : ∃Ω>0,∀ω:ℝ,Ω≤ω → 0<difference β α b K u u ω := by
  obtain ⟨p,l⟩:=positive_density_pair bp ap lt
  have sq: (stateDensity β α)^2<(stateDensity β b)^2 := sq_lt_sq' (by linarith) l
  exact Transfer.eventually_gain (mul_pos (div_pos (sub_pos.mpr sq) (by norm_num)) (physical_continuum_positive bp kn un))
    (ultraviolet_bias_coefficient bp ap (ap.trans lt) kn u u)

/-- All points in the nonpositive integrated cone have an actual
finite positive-frequency crossing. A strict bulk sign is detected
on both sides, so a tangency or the origin cannot satisfy the claim. -/
theorem nonpositive_area_crosses {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b)
    (kn : K≠0) {u : Source} (un : u≠0) (neg : measuredArea β α b K u u≤0) :
    Bipolar (difference β α b K u u) := by
  let f:=difference β α b K u u
  have fc:=continuous_difference bp ap (ap.trans lt) kn u u
  obtain ⟨ω,_,w⟩:=high_frequency_gain bp ap lt kn un
  have p:0<f ω := w ω le_rfl
  apply positive_axis_bipolar fc (difference_even β α b K u u) (by simp [difference]) ⟨ω,p⟩
  by_contra! nn
  have z:(∫x:ℝ,f x)=0 := le_antisymm neg (integral_nonneg nn)
  have a: f=ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ nn)
    (difference_sum bp ap (ap.trans lt) kn u u).1).mp z
  have eq:f=0 := (fc.ae_eq_iff_eq volume continuous_const).mp a
  exact (ne_of_gt p) (congrFun eq ω)

theorem pure_current_all_momenta {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Bipolar (difference β α b K electricSource electricSource) := by
  apply nonpositive_area_crosses bp ap lt kn
  · intro z; have h:=congrArg Prod.snd z; norm_num [electricSource] at h
  · exact (current_redistribution bp ap (ap.trans lt) kn).2.le

/-- The conditional no-crossing factorization is not realized by any
charged isothermal pair at any fixed nonzero physical K. -/
theorem no_locked_reservoirs {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    ¬LockedShape β α b K := fun shape=>locked_has_no_crossings shape electricSource (pure_current_all_momenta bp ap lt kn)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
