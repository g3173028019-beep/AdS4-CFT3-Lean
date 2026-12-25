import AdS4CFT3.HydroNonlinearRNChargeLadder
import AdS4CFT3.HydroNonlinearRNMixedTower

/-!
# Exact neutral cumulant data of the charged RN family

Charge conjugation forces all odd zero-bias responses to vanish. The
bulk saddle fixes the complete nonzero even tower, including the
alternating signs starting at fourth order. Its recurrence uses no
information about QFT foundations beyond the force-derivative definition.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN

theorem low_charge_jets :
    chargeJet 1=charge1 ∧ chargeJet 2=charge2 ∧ chargeJet 3=charge3 ∧ chargeJet 4=charge4 ∧
    chargeJet 5=charge5 ∧ chargeJet 6=charge6 := by
  have f (n : ℕ) (u v : ℝ → ℝ) (h : chargeJet n=u) (r : ∀x,HasDerivAt u (v x) x) :
      chargeJet (n+1)=v := by
    change iteratedDeriv (n+1) reducedMassieu=_
    rw [iteratedDeriv_succ]; change deriv (chargeJet n)=v
    rw [h]; exact funext (fun x=>(r x).deriv)
  have h₁:=f 0 _ _ (by simp [chargeJet]) charge_gradient
  have h₂:=f 1 _ _ h₁ charge_second
  have h₃:=f 2 _ _ h₂ charge_third
  have h₄:=f 3 _ _ h₃ charge_fourth
  have h₅:=f 4 _ _ h₄ charge_fifth
  exact ⟨h₁,h₂,h₃,h₄,h₅,f 5 _ _ h₅ charge_sixth⟩

theorem high_charge_jet (n : ℕ) : chargeJet (n+4)=ladder n := by
  have h:=low_charge_jets.2.2.2.1
  unfold chargeJet at h ⊢; unfold ladder; rw [←h]
  simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]

theorem neutral_base : ladder 0 0=3/(2*scale) ∧ ladder 1 0=0 := by
  have e:disc 0=scale := by simp [disc,Real.sqrt_sq scale_pos.le]
  constructor
  · simp [ladder,charge4,e]; field_simp [scale_pos.ne']
  · rw [←high_charge_jet 1,show 1+4=5 by decide,low_charge_jets.2.2.2.2.1]
    simp [charge5]

theorem odd_ladder_vanishes (n : ℕ) : ladder (2*n+1) 0=0 := by
  induction n with
  | zero => simpa using neutral_base.2
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,neutral_recursion,ih,mul_zero]

theorem neutral_odd (n : ℕ) : chargeJet (2*n+1) 0=0 := by
  rcases n with _|n
  · rw [show 2*0+1=1 by decide,low_charge_jets.1]; simp [charge1]
  rcases n with _|n
  · rw [show 2*1+1=3 by decide,low_charge_jets.2.2.1]; simp [charge3]
  rw [show 2*(n+1+1)+1=(2*n+1)+4 by omega,high_charge_jet,odd_ladder_vanishes]

theorem even_ladder_strict (n : ℕ) : 0<(-1:ℝ)^n*ladder (2*n) 0 := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,pow_zero,one_mul,neutral_base.1]; have :=scale_pos; positivity
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,neutral_recursion,pow_succ]
    have p:0<3*((2*n:ℕ):ℝ)+3 := by positivity
    have h:0<3*(((2*n:ℕ):ℝ)+1)*(((2*n:ℕ):ℝ)+5)/scale^2 := by have :=scale_pos; positivity
    convert mul_pos h ih using 1 <;> ring

theorem nonvanishing_even_tower (n : ℕ) {β : ℝ} (bp : 0<β) :
    0<(-1:ℝ)^n*mixedCumulant 0 (2*n+4) β 0 := by
  rw [mixed_tower 0 _ bp,high_charge_jet]
  simp only [Nat.zero_add,Nat.factorial_one,Nat.cast_one,one_mul,←mul_div_assoc]
  exact div_pos (even_ladder_strict n) (sq_pos_of_pos bp)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
