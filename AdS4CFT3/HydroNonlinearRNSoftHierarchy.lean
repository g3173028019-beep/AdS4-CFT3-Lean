import AdS4CFT3.HydroNonlinearRNIsothermalDifference
import AdS4CFT3.HydroNonlinearRNNeutralTower

/-!
# Reconstructing all thermal soft insertions at finite physical momentum

The measured pressure determines the Massieu generating function. On
the open physical force chart its derivative hierarchy is therefore
recoverable from actual UV-subtracted stress spectra at *any one*
nonzero spatial momentum. One absorbs a soft background insertion by
retuning the equilibrium and taking a derivative of the observed
integral, not by commuting it with an unproved under-integral derivative.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 460000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand

def measuredGenerator (K β α : ℝ) := β*pressureReading K (forceSpectrum β α K)
def measuredCumulant (K : ℝ) (m n : ℕ) (β α : ℝ) := (-1:ℝ)^m*
  iteratedDeriv m (fun b=>iteratedDeriv n (measuredGenerator K b) α) β

theorem finite_momentum_generator {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) :
    measuredGenerator K β α=potential β α := by
  have rp:0<chartRadius β α := div_pos (radius_positive α) bp
  unfold measuredGenerator forceSpectrum; rw [(one_point_readback (charge_positive ap) rp (admissible_chart α) kn).1,
    chart_pressure bp]
  unfold potential; field_simp [bp.ne']

theorem measured_charge_insertions {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (n : ℕ) :
    iteratedDeriv n (measuredGenerator K β) α=chargeJet n α/β^2 := by
  have e:measuredGenerator K β=ᶠ[𝓝 α] potential β := by
    filter_upwards [eventually_gt_nhds ap] with x p using finite_momentum_generator bp p kn
  exact (e.iteratedDeriv_eq n).trans (charge_insertions n β α)

theorem measured_soft_hierarchy {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (m n : ℕ) :
    measuredCumulant K m n β α=mixedCumulant m n β α := by
  unfold measuredCumulant mixedCumulant
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [eventually_gt_nhds bp] with b p
  rw [measured_charge_insertions p ap kn,charge_insertions]

theorem bias_quartic_spectroscopy {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) :
    measuredCumulant K 0 4 β α=3*scale^4/(2*β^2*disc α^5) := by
  rw [measured_soft_hierarchy bp ap kn,mixed_tower 0 _ bp,low_charge_jets.2.2.2.1]
  simp [charge4]; ring

theorem bias_sixth_flip {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) :
    (0<measuredCumulant K 0 6 β α ↔ scale^2<18*α^2) ∧
    (measuredCumulant K 0 6 β α=0 ↔ scale^2=18*α^2) ∧
    (measuredCumulant K 0 6 β α<0 ↔ 18*α^2<scale^2) := by
  rw [measured_soft_hierarchy bp ap kn,mixed_tower 0 _ bp,low_charge_jets.2.2.2.2.2]
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,one_mul]
  have sq:0<β^2 := sq_pos_of_pos bp
  obtain ⟨neg,zero,pos⟩:=sixth_sign α
  rw [div_pos_iff_of_pos_right sq,div_eq_zero_iff,div_neg_iff]
  simp [sq,sq.not_gt,sq.ne',pos,zero,neg,eq_comm]

/-- Equivalent soft data from an unsubtracted *mixed* moment: unlike
the stress auto-correlation, no leading continuum is present at all. -/
theorem mixed_moment_source {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) :
    Integrable (fun ω:ℝ=>ω*(forceSpectrum β α K metric electricSource ω).im) ∧
      (∫ω:ℝ,ω*(forceSpectrum β α K metric electricSource ω).im)=Real.pi*K^2*charge1 α/β^3 := by
  obtain ⟨I,S⟩:=force_sum bp ap kn metric electricSource
  simp only [physicalContinuum,physicalSubleading,metric,electricSource,mul_zero,mul_one,
    add_zero,zero_add,sub_zero] at I S
  exact ⟨I,S.trans (by ring)⟩

theorem all_soft_charge_moments {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (n : ℕ) :
    iteratedDeriv n (fun x=>∫ω:ℝ,ω*(forceSpectrum β x K metric electricSource ω).im) α=
      Real.pi*K^2*chargeJet (n+1) α/β^3 := by
  have e:(fun x=>∫ω:ℝ,ω*(forceSpectrum β x K metric electricSource ω).im)=ᶠ[𝓝 α]
      (fun x=>Real.pi*K^2*charge1 x/β^3) := by
    filter_upwards [eventually_gt_nhds ap] with x p using (mixed_moment_source bp p kn).2
  rw [e.iteratedDeriv_eq n,iteratedDeriv_div_const,iteratedDeriv_const_mul_field]
  have z:chargeJet (n+1)=iteratedDeriv n charge1 := by
    unfold chargeJet; rw [iteratedDeriv_succ',show deriv reducedMassieu=charge1 from funext (fun x=>(charge_gradient x).deriv)]
  rw [z]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
