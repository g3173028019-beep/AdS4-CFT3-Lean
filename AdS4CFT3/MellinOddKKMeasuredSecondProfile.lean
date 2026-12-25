import AdS4CFT3.MellinOddKKUniformNextProfile
import AdS4CFT3.MellinOddKKPrimaryExactProfile
/-!
# Second correction of the actual odd-tower normalized amplitude

The square-root conversion is done at finite labels, so no hypothesis
on how quickly the direction of a charge/spin ray stabilizes is needed.
The O(J⁻³) remainder applies to arbitrarily large charges, including
families whose charge-to-spin ratio tends to infinity. The exact
even-spin tree primary includes its original charge-dependent sign,
growth and tensor normalization before taking this relative ratio.
-/
namespace AdS4CFT3.MellinOddKKMeasuredSecondProfile
open Real Filter
open scoped Topology
open MellinOddKKWallisEnvelope (amp shape)
open MellinOddKKUniformNextProfile (target uniform domain)
open MellinOddKKPrimaryExactProfile (C normalization exact_ratio)
noncomputable section

def relative (j n:ℕ):ℝ:=amp j n/sqrt (shape j n)
def rootTarget (u w:ℝ):ℝ:=1+u*(1-w)/8+u^2*(1-w)^2/128

theorem square_relative {j:ℕ} (hj:0<j) (n:ℕ) : relative j n^2=amp j n^2/shape j n := by
  unfold relative;rw [div_pow,sq_sqrt (MellinOddKKWallisEnvelope.shape_pos hj n).le]

theorem above_one {j:ℕ} (hj:0<j) (n:ℕ):1≤relative j n := by
  have s:0<relative j n:=div_pos (MellinOddKKWallisEnvelope.amp_pos ..)
    (sqrt_pos.mpr (MellinOddKKWallisEnvelope.shape_pos hj n))
  have H:1≤amp j n^2/shape j n:=sub_nonneg.mp (MellinOddKKWallisEnvelope.uniform_error hj n).1
  rw [←square_relative hj n] at H
  nlinarith

theorem target_positive {u w:ℝ} (hu:0≤u) (hw:w≤1):1≤rootTarget u w := by
  have d:0≤1-w:=sub_nonneg.mpr hw
  unfold rootTarget
  linarith [mul_nonneg hu d,mul_nonneg (sq_nonneg u) (sq_nonneg (1-w))]

theorem target_square_error {u w:ℝ} (hu:u∈Set.Icc (0:ℝ) 1) (hw:w∈Set.Icc (0:ℝ) 1) :
    |rootTarget u w^2-target u w|≤u^3*(1/512+1/16384) := by
  let d:=u*(1-w)
  have d0:0≤d:=mul_nonneg hu.1 (sub_nonneg.mpr hw.2)
  have du:d≤u:=mul_le_of_le_one_right hu.1 (by linarith [hw.1])
  have d1:=du.trans hu.2
  have id:rootTarget u w^2-target u w=d^3/512+d^4/16384:=by unfold rootTarget target d;ring
  rw [id,abs_of_nonneg (by positivity)]
  have p:d^3≤u^3:=pow_le_pow_left₀ d0 du 3
  have q:d^4≤d^3:=by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg d0 _) d1
  linarith

theorem relative_uniform {j:ℕ} (hj:0<j) (n:ℕ) :
    |relative j n-rootTarget (1/(j:ℝ)) (shape j n)|≤(1/(j:ℝ))^3/30 := by
  let u:ℝ:=1/(j:ℝ)
  let w:=shape j n
  have d:=domain hj n
  have E:=uniform j n hj
  rw [←square_relative hj n] at E
  have H:=target_square_error d.1 d.2
  have D:=abs_sub_le (relative j n^2) (target u w) (rootTarget u w^2)
  rw [abs_sub_comm (target u w) (rootTarget u w^2)] at D
  have cap:|relative j n^2-rootTarget u w^2|≤u^3/15 := by
    have S:=D.trans (add_le_add E H);nlinarith [pow_nonneg d.1.1 3]
  have one:=target_positive d.1.1 d.2.2
  have two:2≤relative j n+rootTarget u w:=by linarith [above_one hj n]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith:0≤relative j n+rootTarget u w)] at cap
  change |relative j n-rootTarget u w|≤u^3/30
  nlinarith [mul_le_mul_of_nonneg_left two (abs_nonneg (relative j n-rootTarget u w))]

/-- Direct finite estimate for the closed, charge-dependent weighted primary. -/
theorem physical_uniform {j:ℕ} (hj:0<j) (b:ℕ) :
    |((C b j/normalization b:ℚ):ℝ)/sqrt (shape j (b+1))-rootTarget (1/(j:ℝ)) (shape j (b+1))|
      ≤(1/(j:ℝ))^3/30 := by rw [exact_ratio];exact relative_uniform hj _

theorem centered {j:ℕ} (hj:0<j) (n:ℕ) :
    |(j:ℝ)^2*(relative j n-1-(1/(j:ℝ))*(1-shape j n)/8)-(1-shape j n)^2/128|≤
      1/(30*(j:ℝ)) := by
  have jp:(0:ℝ)<j:=by exact_mod_cast hj
  have E:=mul_le_mul_of_nonneg_left (relative_uniform hj n) (sq_nonneg (j:ℝ))
  rw [←abs_of_nonneg (sq_nonneg (j:ℝ))] at E
  rw [←abs_mul] at E
  apply le_trans (le_of_eq ?_) (E.trans_eq ?_)
  · congr 1;unfold rootTarget;field_simp [jp.ne'];ring
  · rw [abs_of_nonneg (sq_nonneg (j:ℝ))];field_simp [jp.ne']

/-- Any asymptotic ray including an unbounded n/J ray (w=0).
The charge direction is retained at its actual value in the subtraction. -/
theorem second_limit {j n:ℕ→ℕ} {w:ℝ} (hj:Tendsto j atTop atTop)
    (hw:Tendsto (fun k=>shape (j k) (n k)) atTop (𝓝 w)) :
    Tendsto (fun k=>(j k:ℝ)^2*(relative (j k) (n k)-1-(1/(j k:ℝ))*(1-shape (j k) (n k))/8))
      atTop (𝓝 ((1-w)^2/128)) := by
  have I:Tendsto (fun k=>1/(30*(j k:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp hj).const_mul_atTop (by norm_num))
  have D:=(((tendsto_const_nhds (x:=(1:ℝ))).sub hw).pow 2).div_const 128
  have bound:=hj.eventually (eventually_gt_atTop 0)
  have L:=D.sub I
  have H:=D.add I
  rw [sub_zero] at L;rw [add_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L H
  · filter_upwards [bound] with k hk;linarith [(abs_le.mp (centered hk (n k))).1]
  · filter_upwards [bound] with k hk;linarith [(abs_le.mp (centered hk (n k))).2]

#print axioms physical_uniform
#print axioms second_limit
end
end AdS4CFT3.MellinOddKKMeasuredSecondProfile
