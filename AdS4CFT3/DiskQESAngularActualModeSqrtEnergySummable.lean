import AdS4CFT3.DiskQESAngularPhysicalModeEnergyEndpointTrace
import Mathlib.Analysis.PSeries

/-!
# Weighted angular mode energy implies summable actual height envelopes
A single angular H¹ energy weight suffices in the physical
one-dimensional boundary-angle series. Young's inequality
with q√E and q⁻¹ gives summability of √E when q²E is
summable, using the genuine convergent inverse-square
positive-frequency series. No additional pointwise
summability hypothesis on the corrected graph is needed.
-/
noncomputable section
open Real Set Filter
namespace AdS4CFT3.DiskQES.Angular

theorem positive_frequency_sqrt_energy_bound {e : ℝ} (E : 0≤e) (q : ℕ+):
    sqrt e≤((q.val:ℝ)^2*e+1/(q.val:ℝ)^2)/2 := by
  have Q:0<(q.val:ℝ):=Nat.cast_pos.mpr q.pos
  have K:=sq_nonneg ((q.val:ℝ)*sqrt e-(q.val:ℝ)⁻¹)
  have H:(q.val:ℝ)*sqrt e*(q.val:ℝ)⁻¹=sqrt e:=by field_simp [Q.ne']
  rw [sub_sq,mul_pow,sq_sqrt E] at K
  have D:((q.val:ℝ)⁻¹)^2=1/(q.val:ℝ)^2:=by field_simp [Q.ne']
  rw [D] at K
  nlinarith only [K,H]

theorem positive_frequency_sqrt_energy_summable (e : ℕ+→ℝ) (E : ∀q,0≤e q)
    (S : Summable (fun q:ℕ+=>(q.val:ℝ)^2*e q)):
    Summable (fun q=>sqrt (e q)) := by
  have B:Summable (fun q:ℕ+=>1/(q.val:ℝ)^2):=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).comp_injective Subtype.val_injective
  exact Summable.of_nonneg_of_le (fun _=>sqrt_nonneg _)
    (fun q=>positive_frequency_sqrt_energy_bound (E q) q) ((S.add B).div_const 2)

theorem positive_frequency_pair_sqrt_energy_summable (e f : ℕ+→ℝ) (E : ∀q,0≤e q) (F : ∀q,0≤f q)
    (S : Summable (fun q:ℕ+=>(q.val:ℝ)^2*(e q+f q))):
    Summable (fun q=>sqrt (e q)+sqrt (f q)) := by
  have A:Summable (fun q:ℕ+=>(q.val:ℝ)^2*e q):=Summable.of_nonneg_of_le
    (fun q=>mul_nonneg (sq_nonneg _) (E q))
    (fun q=>mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (F q)) (sq_nonneg _)) S
  have B:Summable (fun q:ℕ+=>(q.val:ℝ)^2*f q):=Summable.of_nonneg_of_le
    (fun q=>mul_nonneg (sq_nonneg _) (F q))
    (fun q=>mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (E q)) (sq_nonneg _)) S
  exact (positive_frequency_sqrt_energy_summable e E A).add (positive_frequency_sqrt_energy_summable f F B)

#print axioms positive_frequency_pair_sqrt_energy_summable
end AdS4CFT3.DiskQES.Angular
