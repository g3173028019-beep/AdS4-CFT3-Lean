import AdS4CFT3.DiskQESAngularSpectrum
import AdS4CFT3.DiskQESDipoleBranches
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A pointlike QES shape source has logarithmic, rather than finite, susceptibility

A single angular ring harmonic has a finite Green norm. A delta source
at a point of that ring has unit cosine coefficients in the physical
angular projection, with 1/π from inversion. We sum the actual AdS₄
Jacobi modes, including the exceptional n=1 branch, subtract the local
two-dimensional pole, and prove the remainder absolutely summable.
The zero harmonic just adds a finite constant and is omitted here.
This is a statement about a distributional external shape gradient;
no claim that an arbitrary bulk state produces one is made.
-/
noncomputable section
open Real Set Filter
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

def diagonalMode (s : ℝ) (n : ℕ) :=
  if n=0 then 0 else if n=1 then -Dipole.green s s else -green n s s
def residue (s : ℝ) (n : ℕ) := diagonalMode s n-s^2/(2*(n:ℝ))
def pointCut (s : ℝ) (N : ℕ) := (∑n∈Finset.range (N+1),diagonalMode s n)/π
def finitePoint (s : ℝ) := ((∑' n:ℕ,residue s n)+s^2/2*eulerMascheroniConstant)/π

theorem diagonal_closed {s : ℝ} (S : s∈Ioo (0:ℝ) 1) (n : ℕ) :
    -green n s s=((ratio s)^n*(1+(n:ℝ)*s)^2-1+((n:ℝ)*s)^2)/wr n := by
  have Bp : 0<B n s := rpow_pos_of_pos (pos S.1.le S.2) _
  have P : (U n s)^2=(ratio s)^n*(1+(n:ℝ)*s)^2 := by unfold U; rw [mul_pow,square_factor n S]
  have M : U n s*U (-(n:ℝ)) s=1-((n:ℝ)*s)^2 := by
    unfold U; rw [reciprocal_power n S]; field_simp [Bp.ne']; ring
  rw [above n (le_refl s)]; unfold anchorMode
  calc _=((U n s)^2-U n s*U (-(n:ℝ)) s)/wr n := by ring
       _=_ := by rw [P,M]; ring

theorem exact_residue {s : ℝ} (S : s∈Ioo (0:ℝ) 1) {n : ℕ} (N : 2≤n) :
    residue s n=((ratio s)^n*(1+(n:ℝ)*s)^2+(s^2-1))/(2*(n:ℝ)*((n:ℝ)^2-1)) := by
  have n2 : 2≤(n:ℝ) := by exact_mod_cast N
  have d : (n:ℝ)^2-1≠0 := by nlinarith only [n2,sq_nonneg ((n:ℝ)-2)]
  unfold residue diagonalMode; simp only [if_neg (show n≠0 by omega),if_neg (show n≠1 by omega)]
  rw [diagonal_closed S]; unfold wr; field_simp [(by linarith : (n:ℝ)≠0),d] <;> ring

theorem residue_bound {s : ℝ} (S : s∈Ioo (0:ℝ) 1) {n : ℕ} (N : 2≤n) :
    |residue s n|≤(ratio s)^n+1/(n:ℝ)^2 := by
  let k:ℝ:=n
  have K : 2≤k := by change (2:ℝ)≤(n:ℝ); exact_mod_cast N
  have kpos : 0<k := by linarith
  have k2 := sq_pos_of_pos kpos
  let d:=2*k*(k^2-1)
  have one : (1+k)^2≤d := by
    unfold d
    nlinarith only [mul_nonneg (show 0≤1+k by linarith) (show 0≤2*k^2-3*k-1 by
      nlinarith only [mul_nonneg (show 0≤2*k+1 by linarith) (sub_nonneg.mpr K)])]
  have dk : k^2≤d := by nlinarith only [one,kpos]
  have dp : 0<d := k2.trans_le dk
  have s2 : s^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr S.2.le) (show 0≤1+s by linarith only [S.1])]
  have q : 0≤(ratio s)^n := pow_nonneg (ratio_unit S).1.le _
  have u : (1+k*s)^2≤(1+k)^2 := by
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg kpos.le S.1.le)); nlinarith only [mul_le_mul_of_nonneg_left S.2.le kpos.le]
  have A : (ratio s)^n*(1+k*s)^2≤(ratio s)^n*d := mul_le_mul_of_nonneg_left (u.trans one) q
  rw [exact_residue S N,abs_div,abs_of_pos dp]
  change |(ratio s)^n*(1+k*s)^2+(s^2-1)|/d≤_
  calc _≤((ratio s)^n*(1+k*s)^2+1)/d := by
           apply div_le_div_of_nonneg_right _ dp.le
           have H:=abs_add_le ((ratio s)^n*(1+k*s)^2) (s^2-1)
           rw [abs_of_nonneg (mul_nonneg q (sq_nonneg _)),abs_of_nonpos (sub_nonpos.mpr s2)] at H
           linarith only [H,sq_nonneg s]
       _≤(ratio s)^n+1/k^2 := by
           rw [add_div]; apply add_le_add
           · exact (div_le_iff₀ dp).mpr A
           · exact one_div_le_one_div_of_le k2 dk

theorem summable_residue {s : ℝ} (S : s∈Ioo (0:ℝ) 1) : Summable (residue s) := by
  have G:=summable_geometric_of_lt_one (ratio_unit S).1.le (ratio_unit S).2
  have H : Summable (fun n:ℕ=>1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  apply (G.add H).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 2] with n N; rw [Real.norm_eq_abs]; exact residue_bound S N

theorem reciprocal_partial (N : ℕ) :
    (∑ n∈Finset.range (N+1),1/(n:ℝ))=((harmonic N:ℚ):ℝ) := by
  induction N with
  | zero => simp
  | succ N IH => rw [Finset.sum_range_succ,IH,harmonic_succ]; push_cast; ring

theorem point_finite_limit {s : ℝ} (S : s∈Ioo (0:ℝ) 1) :
    Tendsto (fun N:ℕ=>pointCut s N-s^2/(2*π)*log (N:ℝ)) atTop (𝓝 (finitePoint s)) := by
  have R:=((summable_residue S).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have H : Tendsto (fun N:ℕ=>((harmonic N:ℚ):ℝ)-log (N:ℝ)) atTop (𝓝 eulerMascheroniConstant) :=
    tendsto_harmonic_sub_log
  apply ((R.add (H.const_mul (s^2/2))).div_const π).congr
  intro N
  change ((∑ n∈Finset.range (N+1),residue s n)+s^2/2*(_-_))/π=_
  simp_rw [residue,show ∀n:ℕ,s^2/(2*(n:ℝ))=s^2/2*(1/(n:ℝ)) by intro n; ring]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,reciprocal_partial]; unfold pointCut; ring

theorem local_symbol {s : ℝ} (S : s∈Ioo (0:ℝ) 1) :
    1/(2*π*sqrt (radialWeight s*angularWeight s))=s^2/(2*π) := by
  have J : radialWeight s*angularWeight s=(1/s^2)^2 := by
    unfold radialWeight angularWeight; field_simp [S.1.ne',(AnnularRT.ang_pos S).ne']
  rw [J,sqrt_sq (one_div_nonneg.mpr (sq_nonneg _))]
  field_simp [S.1.ne',pi_pos.ne']

#print axioms point_finite_limit
#print axioms local_symbol
end AdS4CFT3.DiskQES.Angular
