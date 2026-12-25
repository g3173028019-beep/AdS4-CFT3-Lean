import AdS4CFT3.MellinOddKKGammaLatticeSigns
import AdS4CFT3.MellinOddKKConnectedVarianceJ0
import AdS4CFT3.MellinOddKKConnectedVarianceJ2
import AdS4CFT3.MellinOddKKConnectedVarianceJ4
import AdS4CFT3.MellinOddKKConnectedVarianceJ6
import AdS4CFT3.MellinOddKKConnectedVarianceJ8
/-!
# Odd-charge drift of the second connected, spin-resolved radial response

Throughout the available J=0,2,4,6,8 band the response exceeds the
leading charge p, yet never reaches p+c₂,J at finite physical charge.
Monotonicity is spin-dependent and breaks in two bounded windows. This
means a monotone high-charge extrapolation is wrong at J=6 and J=8
even though the limiting slopes and offset signs coincide. Only a
certified source cover turns this table property into a measurement.
-/
namespace AdS4CFT3.MellinOddKKSecondRadialChargeLaw
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKConnectedGammaObstruction (K P Covers)
open MellinOddKKFiniteGammaArithmetic (rawAt k2 cumul)
open MellinOddKKConnectedChargeLimit (offset)
noncomputable section
def drift (l b:ℕ):ℝ:=K l 2 b-P b
def tab (p:ℚ) (l:ℕ):ℚ:=k2 (rawAt p l)-p
def dip (l b:ℕ):Prop:=if l=3 then 1≤b ∧ b≤3 else if l=4 then 1≤b ∧ b≤6 else False

theorem realized {l:ℕ} (d:l≤4) (src:Covers 2 l) (b:ℕ) : drift l b=(tab (oddCharge b) l:ℝ) := by
  unfold drift tab P
  rw [MellinOddKKGammaLatticeSigns.at_charge (q:=2) (by decide) (by decide) (by omega) src]
  simp [cumul]

theorem bounds {p:ℚ} (hp:3≤p) {l:ℕ} (d:l≤4) : 0<tab p l ∧ tab p l<offset 2 l := by
  interval_cases l
  · exact ⟨MellinOddKKConnectedVarianceJ0.above_positive hp,sub_pos.mp (MellinOddKKConnectedVarianceJ0.below_positive hp)⟩
  · exact ⟨MellinOddKKConnectedVarianceJ2.above_positive hp,sub_pos.mp (MellinOddKKConnectedVarianceJ2.below_positive hp)⟩
  · exact ⟨MellinOddKKConnectedVarianceJ4.above_positive hp,sub_pos.mp (MellinOddKKConnectedVarianceJ4.below_positive hp)⟩
  · exact ⟨MellinOddKKConnectedVarianceJ6.above_positive hp,sub_pos.mp (MellinOddKKConnectedVarianceJ6.below_positive hp)⟩
  · exact ⟨MellinOddKKConnectedVarianceJ8.above_positive hp,sub_pos.mp (MellinOddKKConnectedVarianceJ8.below_positive hp)⟩

theorem model_step {l:ℕ} (d:l≤4) (b:ℕ):
    (dip l b→tab (oddCharge (b+1)) l<tab (oddCharge b) l) ∧
    (¬dip l b→tab (oddCharge b) l<tab (oddCharge (b+1)) l) := by
  have X:oddCharge (b+1)=2*(b:ℚ)+3+2 := by unfold oddCharge;push_cast;ring
  rw [X]
  interval_cases l
  · exact MellinOddKKConnectedVarianceJ0.sign b
  · exact MellinOddKKConnectedVarianceJ2.sign b
  · exact MellinOddKKConnectedVarianceJ4.sign b
  · exact MellinOddKKConnectedVarianceJ6.sign b
  · exact MellinOddKKConnectedVarianceJ8.sign b

theorem finite_bounds {l:ℕ} (d:l≤4) (src:Covers 2 l) (b:ℕ) :
    0<drift l b ∧ drift l b<(offset 2 l:ℝ) := by
  rw [realized d src]
  have hp:3≤oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  exact_mod_cast bounds hp d

theorem physical_step {l:ℕ} (d:l≤4) (src:Covers 2 l) (b:ℕ):
    (drift l (b+1)<drift l b ↔ dip l b) ∧ (drift l b<drift l (b+1) ↔ ¬dip l b) := by
  rw [realized d src,realized d src]
  have S:=model_step d b
  by_cases h:dip l b
  · have E:((tab (oddCharge (b+1)) l:ℚ):ℝ)<(tab (oddCharge b) l:ℚ):=by exact_mod_cast S.1 h
    simp [h,E,not_lt_of_ge E.le]
  · have E:((tab (oddCharge b) l:ℚ):ℝ)<(tab (oddCharge (b+1)) l:ℚ):=by exact_mod_cast S.2 h
    simp [h,E,not_lt_of_ge E.le]
#print axioms physical_step
end
end AdS4CFT3.MellinOddKKSecondRadialChargeLaw
