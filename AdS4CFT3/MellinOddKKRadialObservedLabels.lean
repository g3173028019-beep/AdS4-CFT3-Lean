import AdS4CFT3.MellinOddKKRadialLabelSeparation
import AdS4CFT3.MellinOddKKFirstRadialTransferTable
/-!
# Noise-stable odd-KK and spin readout from physical OPE weights

The inference uses a *single* first-radial/leading same-spin ratio.
Any nonzero common tensor/convention factor, including the alternating
Einstein phase, cancels. All measured spins through ten are separated
at finite charge. The threshold on absolute error is sharp even for
real readouts, not a feature of rational arithmetic.
-/
namespace AdS4CFT3.MellinOddKKRadialObservedLabels
open MellinOddKKChargeReadout (spectrum)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKRadialLabelSeparation (value)
open MellinOddKKSixthTriangle (table)
noncomputable section

def Covered : Prop := ∀(b l q:ℕ), l≤5→q≤1→
  spectrum (oddCharge b) q l=table (oddCharge b) q l
def detector (b l:ℕ) : ℝ :=
  ((spectrum (oddCharge b) 1 l/spectrum (oddCharge b) 0 l:ℚ):ℝ)
theorem calibrated (src:Covered) (b:ℕ) {l:ℕ} (d:l≤5):detector b l=(value b l:ℝ) := by
  unfold detector value
  rw [src b l 1 d (by decide),src b l 0 d (by decide),
    MellinOddKKFirstRadialTransferTable.same_spin_ratio (by linarith only [MellinOddKKRadialLabelSeparation.charge_lo b]) d]

theorem tensor (b l:ℕ) {A:ℚ} (nz:A≠0) :
    (((A*spectrum (oddCharge b) 1 l)/(A*spectrum (oddCharge b) 0 l):ℚ):ℝ)=detector b l :=by
  unfold detector;rw [mul_div_mul_left _ _ nz]

theorem minimal (src:Covered) {b c l k:ℕ} (s:l≤5) (t:k≤5) (diff:b≠c ∨ l≠k):
    2/437 < |detector b l-detector c k| :=by
  rw [calibrated src b s,calibrated src c t]
  have H:(((2:ℚ)/437:ℚ):ℝ)<((|value b l-value c k|:ℚ):ℝ):=
    (Rat.cast_lt (K:=ℝ)).2 (MellinOddKKRadialLabelSeparation.distinct_gap s t diff)
  push_cast at H
  exact H

theorem identifiable (src:Covered) {b c l k:ℕ} (s:l≤5) (t:k≤5) {z:ℝ}
    (one:|z-detector b l|≤1/437) (two:|z-detector c k|≤1/437) : b=c ∧ l=k := by
  by_contra H
  have G:=minimal src s t (not_and_or.mp H)
  rw [abs_le] at one two
  have U:|detector b l-detector c k|≤2/437 :=by
    rw [abs_le];constructor <;> linarith only [one.1,one.2,two.1,two.2]
  exact (not_lt_of_ge U) G

theorem sharp (src:Covered) {ε:ℝ} (large:1/437<ε) :
    ∃b:ℕ,∃z:ℝ, |z-detector b 4|<ε ∧ |z-detector b 5|<ε := by
  obtain ⟨e,EL,EU⟩:=exists_rat_btwn large
  have lo:(1:ℚ)/437<e:=by
    apply (Rat.cast_lt (K:=ℝ)).1
    push_cast
    exact EL
  obtain ⟨b,x,L,U⟩:=MellinOddKKRadialLabelSeparation.larger_noise_ambiguous lo
  refine ⟨b,(x:ℝ),?_⟩
  rw [calibrated src b (by decide : 4≤5),calibrated src b (by decide : 5≤5)]
  exact ⟨lt_trans (by exact_mod_cast L) EU,lt_trans (by exact_mod_cast U) EU⟩
#print axioms identifiable
#print axioms sharp
end
end AdS4CFT3.MellinOddKKRadialObservedLabels
