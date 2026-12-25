import AdS4CFT3.MellinOddKKSpinChargeLimits
/-!
# First subleading term in the joint spin/charge crossover

The denominator shift 1/4 is not just a useful lower estimate. For every
starting spin j, the *unique* shift making the first single-step bound
exact is (j+1)/(4j+3). Since the necessary shift decreases along the
product, that one comparator bounds the entire remaining charge range.
The relative error after the 1/4 shift is therefore at most O(j⁻²)
uniformly, including the strongly asymmetric tails of the double sum.

On a ray n/j→t this determines the first correction without an assumption
on the rate at which n/j approaches t. The reference value is always
taken at the actual finite labels, not replaced by its limit too early.
-/
namespace AdS4CFT3.MellinOddKKSubleadingProfile
open Real Filter
open MellinOddKKWallisEnvelope MellinOddKKSpinChargeLimits
open scoped Topology
noncomputable section

def sharpShift (x:ℝ) : ℝ := (x+1)/(4*x+3)

theorem shift_pos {x:ℝ} (hx:0≤x) : 0<sharpShift x := by
  unfold sharpShift; positivity

theorem shift_diff {x:ℝ} (hx:0≤x) :
    sharpShift x - 1/4 = 1/(16*x+12) := by
  unfold sharpShift; field_simp (disch:=positivity); ring

/-- The residual has a single linear factor in the shift.
This formula determines the exact one-step threshold. -/
theorem upper_step_iff {x s:ℝ} (hx:0≤x) (hs:0<s) :
    step x^2 ≤ (x+s)/(x+1+s) ↔ sharpShift x ≤ s := by
  unfold step sharpShift
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem shift_antitone {x y:ℝ} (hx:0≤x) (hxy:x≤y) :
    sharpShift y ≤ sharpShift x := by
  have hy:=hx.trans hxy
  unfold sharpShift
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

/-- Uniform sharpened bound. At the first nonempty product the upper
bound is attained; the lower shift is asymptotically sharp. -/
theorem envelope (j n:ℕ) :
    box (1/4) j n ≤ amp j n^2 ∧ amp j n^2 ≤ box (sharpShift j) j n := by
  refine ⟨(MellinOddKKWallisEnvelope.envelope j n).1,?_⟩
  have hs : 0<sharpShift j:=shift_pos (by positivity)
  induction n with
  | zero => rw [box_zero hs]; norm_num [amp]
  | succ n ih =>
    rw [amp,mul_pow,box_succ hs]
    apply mul_le_mul _ ih (sq_nonneg _) (by positivity)
    exact (upper_step_iff (by positivity) hs).2
      (shift_antitone (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem box_shift_ratio {r s:ℝ} (hr:0<r) (hs:0<s) (j n:ℕ) :
    box s j n / box r j n - 1 =
      n*(s-r)/(((j:ℝ)+r)*((j:ℝ)+n+s)) := by
  unfold box; field_simp (disch:=positivity); ring

/-- Relative error after using the refined 1/4 shifted finite-spin
profile. This bound is uniform in n, not merely bounded n/j. -/
theorem uniform_second_order (j n:ℕ) :
    0 ≤ amp j n^2/box (1/4) j n - 1 ∧
    amp j n^2/box (1/4) j n - 1 ≤
      1/(((j:ℝ)+1/4)*(16*j+12)) := by
  have e:=envelope j n
  have pos:=box_pos (by norm_num : (0:ℝ)<1/4) j n
  have hs:0<sharpShift (j:ℝ):=shift_pos (by positivity)
  constructor
  · exact sub_nonneg.mpr ((one_le_div pos).2 e.1)
  · calc
      _ ≤ box (sharpShift j) j n / box (1/4) j n - 1 :=
        sub_le_sub_right (div_le_div_of_nonneg_right e.2 pos.le) _
      _ = _ := box_shift_ratio (by norm_num) hs j n
      _ ≤ _ := by
        rw [shift_diff (by positivity)]
        have nle : (n:ℝ)≤j+n+sharpShift (j:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
        field_simp (disch:=positivity)
        nlinarith

/-- Exact first-order contribution of any constant telescoping shift,
as a rational, homogeneous function of the labels. -/
theorem box_correction {s:ℝ} (hs:0<s) {j:ℕ} (hj:0<j) (n:ℕ) :
    j*(box s j n / shape j n - 1) = s*(n:ℝ)/(j+n+s) := by
  have pos : 0<(j:ℝ):=by exact_mod_cast hj
  unfold box shape; field_simp (disch:=positivity); ring

/-- The exact error above the leading relative correction. Positivity
allows this single weighted estimate to work all the way down to n=0. -/
theorem corrected_error {j:ℕ} (hj:0<j) (n:ℕ) :
    let L:ℝ := (1/4)*n/(j+n+1/4)
    let S:ℝ := (j:ℝ)*(amp j n^2/shape j n - 1)
    0 ≤ S-L ∧ S-L ≤ 1/(16*(j:ℝ)+12) := by
  dsimp only
  have jpos : 0<(j:ℝ):=by exact_mod_cast hj
  have pos:=shape_pos hj n
  have e:=envelope j n
  have hs : 0<sharpShift (j:ℝ):=shift_pos (by positivity)
  have lower:=mul_le_mul_of_nonneg_left
    (sub_le_sub_right (div_le_div_of_nonneg_right e.1 pos.le) 1) jpos.le
  rw [box_correction (by norm_num) hj n] at lower
  have upper:=mul_le_mul_of_nonneg_left
    (sub_le_sub_right (div_le_div_of_nonneg_right e.2 pos.le) 1) jpos.le
  rw [box_correction hs hj n] at upper
  refine ⟨sub_nonneg.mpr lower,?_⟩
  apply (sub_le_sub_right upper _).trans
  rw [←shift_diff (by positivity : 0≤(j:ℝ))]
  have diff : 0 ≤ sharpShift (j:ℝ)-1/4 := by rw [shift_diff (by positivity)];positivity
  have t : ((j:ℝ)+n)*n ≤ ((j:ℝ)+n+sharpShift (j:ℝ))*((j:ℝ)+n+1/4) := by
    nlinarith [mul_nonneg hs.le (by positivity :(0:ℝ)≤j+n),mul_nonneg jpos.le (by positivity :(0:ℝ)≤j+n)]
  have t' := mul_le_mul_of_nonneg_left t diff
  field_simp (disch:=positivity)
  nlinarith

/-- Subleading coefficient on arbitrary finite-ratio rays. An oscillatory
or slowly convergent choice of integer charges does not change it. -/
theorem first_squared {j n:ℕ→ℕ} {t:ℝ} (ht:0≤t)
    (hj:Tendsto j atTop atTop)
    (h:Tendsto (fun k=>(n k:ℝ)/(j k:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k=>(j k:ℝ)*(amp (j k) (n k)^2/shape (j k) (n k)-1))
      atTop (𝓝 ((1/4)*t/(1+t))) := by
  have jm:Tendsto (fun k=>(j k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hj
  have inv:Tendsto (fun k=> (1/4:ℝ)/(j k)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop jm
  have lower:Tendsto (fun k=>(1/4:ℝ)*n k/(j k+n k+1/4))
      atTop (𝓝 ((1/4)*t/(1+t))) := by
    have q:=((tendsto_const_nhds (x:=(1/4:ℝ))).mul h).div
      (((tendsto_const_nhds (x:=(1:ℝ))).add h).add inv) (by positivity)
    rw [add_zero] at q
    apply q.congr'
    filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
    have jp : 0<(j k:ℝ):=by exact_mod_cast hk
    simp only [Pi.div_apply]
    field_simp (disch:=positivity)
  have z:Tendsto (fun k=>1/(16*(j k:ℝ)+12)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop ((jm.const_mul_atTop (show (0:ℝ)<16 by norm_num)).atTop_add
      (tendsto_const_nhds (x:=(12:ℝ))))
  have top:=lower.add z
  rw [add_zero] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower top
  · filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
    exact sub_nonneg.mp (corrected_error hk _).1
  · filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
    exact (sub_le_iff_le_add').mp (corrected_error hk _).2

/-- At the amplitude (rather than squared amplitude) level the same
coefficient is halved. -/
theorem first_amplitude {j n:ℕ→ℕ} {t:ℝ} (ht:0≤t)
    (hj:Tendsto j atTop atTop)
    (h:Tendsto (fun k=>(n k:ℝ)/(j k:ℝ)) atTop (𝓝 t)) :
    Tendsto (fun k=>(j k:ℝ)*(amp (j k) (n k)/sqrt (shape (j k) (n k))-1))
      atTop (𝓝 ((1/8)*t/(1+t))) := by
  let f:=fun k=>amp (j k) (n k)/sqrt (shape (j k) (n k))
  have F:Tendsto f atTop (𝓝 1) := by
    have root:=continuous_sqrt.continuousAt.tendsto.comp (shape_at_ratio ht hj h)
    have d:0<sqrt (1/(1+t)):=sqrt_pos.2 (by positivity)
    simpa only [f,Function.comp_def,Pi.div_def,div_self d.ne'] using (amp_at_ratio ht hj h).div root d.ne'
  have p:((1/4)*t/(1+t))/(1+1)=(1/8)*t/(1+t):=by ring
  rw [←p]
  apply ((first_squared ht hj h).div (F.add (tendsto_const_nhds (x:=(1:ℝ)))) (by norm_num)).congr'
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with k hk
  have sp:=shape_pos hk (n k)
  have sq : sqrt (shape (j k) (n k))^2 = shape (j k) (n k):=sq_sqrt sp.le
  have sg : 0<sqrt (shape (j k) (n k)):=sqrt_pos.2 sp
  have den : 0<f k+1:=by dsimp only [f];positivity [amp_pos (j k) (n k)]
  have sqf : f k^2=amp (j k) (n k)^2/shape (j k) (n k) := by
    dsimp only [f];rw [div_pow,sq]
  change ((j k:ℝ)*(_-1))/(f k+1)=(j k:ℝ)*(f k-1)
  rw [←sqf]
  apply (div_eq_iff den.ne').2
  ring

#print axioms first_amplitude
end
end AdS4CFT3.MellinOddKKSubleadingProfile
