import Mathlib.Analysis.SpecificLimits.Basic
import AdS4CFT3.DiskQESAngularGreen

/-!
# Angular-momentum resolution of the disk QES susceptibility

The exact ring kernel separates an algebraic 1/n susceptibility
from the radial transfer factor. The diagonal large-spin coefficient
is t²/2; at unequal depths an additional factor
[√(ratio(t)/ratio(s))]ⁿ suppresses the inverse Jacobi operator. These
limits are at fixed interior depths; they are not a uniform boundary
layer expansion in s,t.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def radialTransfer (s t : ℝ) := sqrt (ratio t/ratio s)
def scaledReply (n : ℕ) (s t : ℝ) := -2*(n:ℝ)*green n s t/(radialTransfer s t)^n
def stableCore (r s t x : ℝ) := (r*(x+s)*(x+t)-(x-s)*(x+t))/(1-x^2)

theorem ratio_unit {t : ℝ} (h : t∈Ioo (0:ℝ) 1) : 0<ratio t ∧ ratio t<1 := by
  refine ⟨pos h.1.le h.2,?_⟩; unfold ratio
  exact (div_lt_one (by linarith only [h.1])).mpr (by linarith only [h.1])

theorem ratio_strict {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (st : s<t) : ratio t<ratio s := by
  unfold ratio; rw [div_lt_div_iff₀ (by linarith only [ht.1]) (by linarith only [hs.1])]; linarith only [st]

theorem transfer_positive {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) : 0<radialTransfer s t :=
  sqrt_pos.mpr (div_pos (pos ht.1.le ht.2) (pos hs.1.le hs.2))

theorem transfer_strict {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (st : s<t) :
    radialTransfer s t<1 := by
  rw [radialTransfer,Real.sqrt_lt' zero_lt_one]; simpa using (div_lt_one (pos hs.1.le hs.2)).mpr (ratio_strict hs ht st)

theorem transfer_power (n : ℕ) {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) :
    (radialTransfer s t)^n=B n t/B n s := by
  unfold radialTransfer B; rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul (div_nonneg (pos ht.1.le ht.2).le (pos hs.1.le hs.2).le),
    div_rpow (pos ht.1.le ht.2).le (pos hs.1.le hs.2).le]
  congr 2 <;> ring

theorem square_factor (n : ℕ) {s : ℝ} (h : s∈Ioo (0:ℝ) 1) : (B n s)^2=(ratio s)^n := by
  unfold B; rw [←rpow_two,←rpow_mul (pos h.1.le h.2).le,show (n:ℝ)/2*2=n by ring,rpow_natCast]

theorem stable_identity {n : ℕ} (hn : 1<n) {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1)
    (st : s≤t) : scaledReply n s t=stableCore ((ratio s)^n) s t (1/n) := by
  have N : 1<(n:ℝ) := by exact_mod_cast hn
  have nz:=(zero_lt_one.trans N).ne'
  have d : (n:ℝ)^2-1≠0 := by nlinarith only [mul_pos (sub_pos.mpr N) (by linarith only [N] : 0<(n:ℝ)+1)]
  have q : 1-(1/(n:ℝ))^2≠0 := by
    rw [show 1-(1/(n:ℝ))^2=((n:ℝ)^2-1)/(n:ℝ)^2 by field_simp [nz] <;> ring]
    exact div_ne_zero d (pow_ne_zero 2 nz)
  have bs : 0<B n s := rpow_pos_of_pos (pos hs.1.le hs.2) _
  have bt : 0<B n t := rpow_pos_of_pos (pos ht.1.le ht.2) _
  unfold scaledReply stableCore; rw [above n st,transfer_power n hs ht,←square_factor n hs]
  unfold anchorMode U wr; rw [reciprocal_power n hs]
  field_simp [nz,d,bs.ne',bt.ne',q]; ring

theorem normalized_large_spin {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (st : s≤t) :
    Tendsto (fun n:ℕ=>scaledReply n s t) atTop (𝓝 (s*t)) := by
  have x : Tendsto (fun n:ℕ=>1/(n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have r:=tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_unit hs).1.le (ratio_unit hs).2
  have L:=(((r.mul (x.add_const s)).mul (x.add_const t)).sub ((x.sub_const s).mul (x.add_const t))).div
    ((x.pow 2).const_sub 1) (by norm_num : 1-(0:ℝ)^2≠0)
  simp only [zero_add,zero_mul,zero_sub,zero_pow two_ne_zero,sub_zero,neg_mul,sub_neg_eq_add,div_one] at L
  convert L.congr' (f₂:=fun n:ℕ=>scaledReply n s t) (by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn using (stable_identity hn hs ht st).symm) using 1 <;> ring

theorem diagonal_large_spin {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) :
    Tendsto (fun n:ℕ=> -(n:ℝ)*green n s s) atTop (𝓝 (s^2/2)) := by
  have E : radialTransfer s s=1 := by simp [radialTransfer,(ratio_unit hs).1.ne']
  have K:=(normalized_large_spin hs hs le_rfl).div_const 2
  convert K using 1
  · funext n; simp [scaledReply,E]; ring
  · ring

theorem separated_large_spin {s t : ℝ} (hs : s∈Ioo (0:ℝ) 1) (ht : t∈Ioo (0:ℝ) 1) (st : s<t) :
    Tendsto (fun n:ℕ=> -(n:ℝ)*green n s t) atTop (𝓝 0) := by
  have T:=tendsto_pow_atTop_nhds_zero_of_lt_one (transfer_positive hs ht).le (transfer_strict hs ht st)
  have K:=((normalized_large_spin hs ht st.le).mul T).div_const 2
  simp only [mul_zero,zero_div] at K
  apply K.congr; intro n; unfold scaledReply
  field_simp [(transfer_positive hs ht).ne']

#print axioms normalized_large_spin
#print axioms diagonal_large_spin
end AdS4CFT3.DiskQES.Angular
