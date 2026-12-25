import AdS4CFT3.MellinMixedKKSixMomentHermite
/-!
# Distribution-independent optical envelope from six matched angle moments

Let the angular coordinate have any measurable law supported in
[1/2,1]. No density, smoothness, preferred scattering model, or seventh
moment is required. If its first six moments agree with the specified
mixed KK input, its full resolvent lies in the same rational enclosure
for every physical charge fraction. An atomic angular law is allowed.
-/
namespace AdS4CFT3.MellinMixedKKSixMomentAngularEnvelope
open Real Finset MeasureTheory Set
open MellinMixedKKSixMomentHermite (Side moments w cut response reverse lower upper signed_gauss
  gauss_positive lobatto_negative hermite lower_recovered upper_recovered gden_pos lden_pos)
noncomputable section
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]

def Supported (U:Ω→ℝ) (μ:Measure Ω):Prop:=∀ᵐω∂μ,U ω∈Icc (1/2:ℝ) 1
def Six (U:Ω→ℝ) (μ:Measure Ω):Prop:=∀j:ℕ,j≤5→(∫ω,U ω^j ∂μ)=moments j

def signal (U:Ω→ℝ) (μ:Measure Ω) (x:ℝ):ℝ:=∫ω,1/(1-(1-x)*U ω) ∂μ

theorem powers {U:Ω→ℝ} (meas:Measurable U) (S:Supported U μ) (j:ℕ):
    Integrable (fun a=>U a^j) μ :=by
  apply (integrable_const (1:ℝ)).mono' (meas.pow_const j).aestronglyMeasurable
  filter_upwards [S] with a ha
  have z:0≤U a:=le_trans (by norm_num) ha.1
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg z j)]
  exact pow_le_one₀ z ha.2

theorem denominator {u x:ℝ} (dom:u∈Icc (1/2:ℝ) 1) (xu:x≤1):
    x≤1-(1-x)*u := by nlinarith [mul_nonneg (sub_nonneg.mpr xu) (sub_nonneg.mpr dom.2)]

theorem kernel_int {U:Ω→ℝ} (meas:Measurable U) (S:Supported U μ) {x:ℝ} (xp:0<x) (xu:x≤1):
    Integrable (fun a=>1/(1-(1-x)*U a)) μ :=by
  apply (integrable_const (1/x:ℝ)).mono' (measurable_const.div
    (measurable_const.sub (measurable_const.mul meas))).aestronglyMeasurable
  filter_upwards [S] with a ha
  have d:=denominator ha xu
  change ‖1/(1-(1-x)*U a)‖≤1/x
  rw [Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr (xp.trans_le d))]
  exact one_div_le_one_div_of_le xp d

theorem polynomial_int {U:Ω→ℝ} (meas:Measurable U) (S:Supported U μ) (s:Side) (z:ℝ):
    Integrable (fun a=>cut s z (U a)) μ := by
  apply integrable_finsetSum
  intro k _;apply Integrable.const_mul
  apply integrable_finsetSum;intro j _;exact (powers meas S j).const_mul _

theorem evaluate {U:Ω→ℝ} (meas:Measurable U) (S:Supported U μ) (data:Six U μ) (s:Side) (z:ℝ):
    (∫a,cut s z (U a) ∂μ)=response s z :=by
  unfold cut response
  have term (k j:ℕ):Integrable (fun a=>z^j*U a^j) μ:=(powers meas S j).const_mul _
  have inner (k:ℕ):Integrable (fun a=>∑j∈range k,z^j*U a^j) μ:=integrable_finsetSum _ (fun j _=>term k j)
  rw [integral_finsetSum _ (fun k _=>(inner k).const_mul _)]
  apply sum_congr rfl;intro k hk
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>term k j)]
  congr 1;apply sum_congr rfl;intro j hj
  rw [integral_const_mul,data _ (by have:=mem_range.mp hk;have:=mem_range.mp hj;omega)]

theorem envelope {U:Ω→ℝ} (meas:Measurable U) (S:Supported U μ) (data:Six U μ)
    {x:ℝ} (xp:0<x) (xu:x≤1):lower x≤signal U μ x ∧ signal U μ x≤upper x :=by
  let z:=1-x
  have d0:0<reverse .gauss z:=by rw [MellinMixedKKSixMomentHermite.reverse_gauss];positivity [gden_pos xp.le]
  have d1:0<reverse .lobatto z:=by rw [MellinMixedKKSixMomentHermite.reverse_lobatto];positivity [lden_pos xp.le]
  have low:∀ᵐa∂μ,cut .gauss z (U a)≤reverse .gauss z*(1/(1-z*U a)):=by
    filter_upwards [S] with a ha
    have den:0<1-z*U a:=xp.trans_le (denominator ha xu)
    rw [mul_one_div];apply (le_div_iff₀ den).2
    rw [hermite];exact sub_le_self _ (mul_nonneg (by positivity) (gauss_positive _))
  have high:∀ᵐa∂μ,reverse .lobatto z*(1/(1-z*U a))≤cut .lobatto z (U a):=by
    filter_upwards [S] with a ha
    have den:0<1-z*U a:=xp.trans_le (denominator ha xu)
    rw [mul_one_div];apply (div_le_iff₀ den).2
    rw [hermite];have e:=mul_nonpos_of_nonneg_of_nonpos (show 0≤z^6 by positivity) (lobatto_negative ha.1 ha.2);linarith
  have K:=kernel_int meas S xp xu
  have L:=integral_mono_ae (polynomial_int meas S .gauss z) (K.const_mul (reverse .gauss z)) low
  have R:=integral_mono_ae (K.const_mul (reverse .lobatto z)) (polynomial_int meas S .lobatto z) high
  rw [evaluate meas S data,integral_const_mul] at L
  rw [evaluate meas S data,integral_const_mul] at R
  change response .gauss z≤reverse .gauss z*signal U μ x at L
  change reverse .lobatto z*signal U μ x≤response .lobatto z at R
  rw [←lower_recovered xp.le,←upper_recovered xp]
  exact ⟨(div_le_iff₀ d0).2 (by simpa only [mul_comm (reverse .gauss z) _] using L),(le_div_iff₀ d1).2
    (by simpa only [mul_comm (reverse .lobatto z) _] using R)⟩

#print axioms envelope
end
end AdS4CFT3.MellinMixedKKSixMomentAngularEnvelope
