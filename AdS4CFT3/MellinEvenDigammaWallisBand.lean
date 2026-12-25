import AdS4CFT3.MellinEvenDigammaFlatRate
import AdS4CFT3.MellinOddKKQuadraticWallis
/-!
# Absolute Wallis enclosure for the finite digamma channel

A bound on ratios on the odd leading trajectory need not determine its
absolute asymptotic scale. Pinning that scale with the Wallis integral
and propagating the signed one-step defects backwards bounds the actual
even-channel curvature factor from both sides. Their common first
two finite corrections are independent of a Stirling approximation.
-/
namespace AdS4CFT3.MellinEvenDigammaWallisBand
open Real Filter
open scoped Topology
open MellinEvenOddFiniteCurvature (shellWeight flat)
open MellinEvenDigammaFlatRate (u u_pos inverse)
open MellinOddKKChargeSpinHankelMeasure (h successive)
open MellinOddKKQuadraticWallis (model model_pos step_pair)
open MellinOddKKWallisEnvelope (step)
noncomputable section

def invariant (a:ℝ) (m:ℕ):ℝ:=model a m*(h m:ℝ)^2

theorem step_h (m:ℕ):(h (m+1):ℝ)=step m*(h m:ℝ) :=by
  rw [successive];unfold step;push_cast;field_simp (disch:=positivity) <;> ring

theorem directed (m:ℕ):invariant (1/2) m≤ invariant (1/2) (m+1) ∧
    invariant (1/4) (m+1)≤ invariant (1/4) m :=by
  have s:=step_pair (Nat.cast_nonneg (α:=ℝ) m)
  have L: model (1/2) m≤step m^2*model (1/2) ((m:ℝ)+1):=(div_le_iff₀ (model_pos (by norm_num) (by positivity))).1 s.1
  have U: step m^2*model (1/4) ((m:ℝ)+1)≤model (1/4) m:=(le_div_iff₀ (model_pos (by norm_num) (by positivity))).1 s.2
  unfold invariant;rw [step_h,Nat.cast_succ];simp only [mul_pow]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right L (sq_nonneg (h m:ℝ))]
  · linarith only [mul_le_mul_of_nonneg_right U (sq_nonneg (h m:ℝ))]

theorem scale (a:ℝ) (m:ℕ):model a m/((m:ℝ)+1/2) =
    1+(-1/4+1/(32*((m:ℝ)+a)))/((m:ℝ)+1/2) :=by
  unfold model;field_simp (disch:=positivity) <;> ring

theorem pin (a:ℝ):Tendsto (invariant a) atTop (𝓝 (1/π)) :=by
  have X:Tendsto (fun m:ℕ=>(m:ℝ)+a) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=a))
  have Y:Tendsto (fun m:ℕ=>(m:ℝ)+1/2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(1/2:ℝ)))
  have H:Tendsto (fun m:ℕ=>1/(32*((m:ℝ)+a))) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (X.const_mul_atTop (by norm_num : 0<(32:ℝ)))
  have T:=tendsto_const_nhds (x:=(1:ℝ)) |>.add (((tendsto_const_nhds (x:=(-1/4:ℝ))).add H).div_atTop Y)
  have E:Tendsto (fun m:ℕ=>model a m/((m:ℝ)+1/2)) atTop (𝓝 1):=by
    simpa only [scale,add_zero,Pi.add_apply] using T
  have V:=E.mul flat;rw [one_mul] at V
  exact V.congr' (.of_forall fun m=>by
    change (model a m/((m:ℝ)+1/2))*shellWeight m=invariant a m
    unfold invariant shellWeight;field_simp (disch:=positivity))

theorem absolute (m:ℕ):invariant (1/2) m≤1/π ∧ 1/π≤ invariant (1/4) m :=by
  have L:Monotone (invariant (1/2)):=monotone_nat_of_le_succ fun n=>(directed n).1
  have U:Antitone (invariant (1/4)):=antitone_nat_of_succ_le fun n=>(directed n).2
  exact ⟨ge_of_tendsto (pin _) ((eventually_ge_atTop m).mono fun _ h=>L h),
    le_of_tendsto (pin _) ((eventually_ge_atTop m).mono fun _ h=>U h)⟩

def D (a z:ℝ):ℝ:=(1-3*z/4)*(1+(a-1)*z)+z^2/32
def band (a z:ℝ):ℝ:=(1-z/2)*(1+(a-1)*z)/D a z
def second (a z:ℝ):ℝ:=(20+(24*a-25)*z)/(128*D a z)

theorem D_pos {a z:ℝ} (ha:0<a) (hz:0<z) (hu:z≤1):0<D a z :=by
  have n:0<1+(a-1)*z:=by nlinarith [mul_pos ha hz]
  unfold D;positivity [show 0<1-3*z/4 by linarith]

theorem u_le (m:ℕ):u m≤1 :=by unfold u;apply (div_le_one (by positivity)).2;linarith [Nat.cast_nonneg (α:=ℝ) m]

theorem chart {a:ℝ} (ha:0<a) (m:ℕ):((m:ℝ)+1/2)/model a m=band a (u m) :=by
  have x:0<D a (u m):=D_pos ha (u_pos _) (u_le _)
  have y:0<model a m:=model_pos ha (Nat.cast_nonneg _)
  apply (div_eq_div_iff y.ne' x.ne').2
  unfold D u model
  field_simp (disch:=positivity) <;> ring

theorem bracket (m:ℕ):band (1/4) (u m)≤π*shellWeight m ∧ π*shellWeight m≤band (1/2) (u m) :=by
  rw [←chart (by norm_num) m,←chart (by norm_num) m]
  have E:=absolute m;unfold invariant at E
  obtain ⟨lo,hi⟩:=E
  have L:π*(model (1/2) m*(h m:ℝ)^2)≤1:=by
    have v:=(le_div_iff₀ Real.pi_pos).1 lo;linarith only [v]
  have H:1≤π*(model (1/4) m*(h m:ℝ)^2):=by
    have v:=(div_le_iff₀ Real.pi_pos).1 hi;linarith only [v]
  unfold shellWeight;constructor
  · apply (div_le_iff₀ (model_pos (by norm_num) (Nat.cast_nonneg _))).2
    linarith only [mul_le_mul_of_nonneg_left H (show 0≤(m:ℝ)+1/2 by positivity)]
  · apply (le_div_iff₀ (model_pos (by norm_num) (Nat.cast_nonneg _))).2
    linarith only [mul_le_mul_of_nonneg_left L (show 0≤(m:ℝ)+1/2 by positivity)]

theorem expansion {a z:ℝ} (ha:0<a) (hz:0<z) (hu:z≤1):band a z=1+z/4+z^2*second a z :=by
  have d:=D_pos ha hz hu
  unfold band second
  field_simp [d.ne'];unfold D;ring

#print axioms bracket
end
end AdS4CFT3.MellinEvenDigammaWallisBand
