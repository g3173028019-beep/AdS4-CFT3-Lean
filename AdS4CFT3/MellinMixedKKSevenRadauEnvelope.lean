import AdS4CFT3.MellinMixedKKSevenRadauResolvent
import AdS4CFT3.MellinMixedKKRadauSevenSharpness
/-!
# Sharp full-charge resolvent bounds from seven matched angular moments

Any angular law with the prescribed finite optical moments lies between
two rational signals on every physical charge fraction. The lower and
upper four-atom witnesses are fixed once, independently of the fraction;
thus the bounds are simultaneously attained, not pointwise bounds that
use mutually incompatible angular laws at different charges.
-/
namespace AdS4CFT3.MellinMixedKKSevenRadauEnvelope
open Finset Set MeasureTheory
open MellinMixedKKRadauSevenSupport (End edge cubic)
open MellinMixedKKRadauSevenWeights (d)
open MellinMixedKKSevenRadauResolvent (reverse cut response lower upper poly w factor exact_remainder)
open MellinMixedKKSevenMomentCone (seven data)
open MellinMixedKKSixMomentAngularEnvelope (Supported powers signal denominator kernel_int)
open MellinMixedKKRadauSevenSharpness (Extremal)
noncomputable section
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsFiniteMeasure μ]

theorem signed (s:End) {y:ℝ} (h:y∈Icc (1/2:ℝ) 1) :
    (s=.lower→0≤poly s y) ∧ (s=.upper→poly s y≤0) := by
  constructor
  · rintro rfl;rw [factor];exact mul_nonneg (sub_nonneg.mpr h.1) (sq_nonneg _)
  · rintro rfl;rw [factor];exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (sq_nonneg _)
theorem denominators {x:ℝ} (xp:0<x) (s:End):0<reverse s (1-x) := by
  cases s
  · rw [MellinMixedKKSevenRadauResolvent.reverse_lo];positivity [MellinMixedKKSevenRadauResolvent.a_pos xp.le]
  · rw [MellinMixedKKSevenRadauResolvent.reverse_hi];positivity [MellinMixedKKSevenRadauResolvent.b_pos xp.le]

theorem piece {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (s:End) (z:ℝ):
    Integrable (fun a=>cut s z (U a)) μ := by
  apply integrable_finsetSum;intro k _
  apply Integrable.const_mul
  apply integrable_finsetSum;intro j _;exact (powers M S j).const_mul _
theorem evaluate {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (H:seven U μ) (s:End) (z:ℝ):
    (∫a,cut s z (U a) ∂μ)=response s z := by
  have E (j:ℕ)(b:j≤6):(∫a,U a^j ∂μ)=d j := (H ⟨j,by omega⟩).trans (MellinMixedKKRadauSevenWeights.fits ⟨j,by omega⟩).symm
  unfold cut response
  have I (j:ℕ):Integrable (fun a=>z^j*U a^j) μ:=(powers M S j).const_mul _
  have T (k:ℕ):Integrable (fun a=>∑j∈range k,z^j*U a^j) μ:=integrable_finsetSum _ (fun j _=>I j)
  rw [integral_finsetSum _ (fun (k:Fin 8) _=>(T k.val).const_mul (w s k*z^(7-k.val)))]
  apply sum_congr rfl;intro k _
  rw [integral_const_mul,integral_finsetSum _ (fun j _=>I j)]
  congr 1;apply sum_congr rfl;intro j hj
  rw [integral_const_mul,E _ (by have:=mem_range.mp hj;have:=k.isLt;omega)]

theorem enclosure {U:Ω→ℝ} (M:Measurable U) (S:Supported U μ) (H:seven U μ) {x:ℝ} (xp:0<x) (xu:x≤1):
    lower x≤signal U μ x ∧ signal U μ x≤upper x := by
  let z:=1-x
  have pos:0≤z:=sub_nonneg.mpr xu
  have L:∀ᵐa∂μ,cut .lower z (U a)≤reverse .lower z*(1/(1-z*U a)):=by
    filter_upwards [S] with a ha
    have den:0<1-z*U a:=xp.trans_le (denominator ha xu)
    rw [mul_one_div];apply (le_div_iff₀ den).2
    rw [exact_remainder];exact sub_le_self _ (mul_nonneg (pow_nonneg pos _) ((signed .lower ha).1 rfl))
  have R:∀ᵐa∂μ,reverse .upper z*(1/(1-z*U a))≤cut .upper z (U a):=by
    filter_upwards [S] with a ha
    have den:0<1-z*U a:=xp.trans_le (denominator ha xu)
    rw [mul_one_div];apply (div_le_iff₀ den).2
    rw [exact_remainder];linarith only [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg pos 7) ((signed .upper ha).2 rfl)]
  have K:=kernel_int M S xp xu
  have a:=integral_mono_ae (piece M S .lower z) (K.const_mul (reverse .lower z)) L
  have b:=integral_mono_ae (K.const_mul (reverse .upper z)) (piece M S .upper z) R
  rw [evaluate M S H,integral_const_mul] at a
  rw [evaluate M S H,integral_const_mul] at b
  change response .lower z≤reverse .lower z*signal U μ x at a
  change reverse .upper z*signal U μ x≤response .upper z at b
  rw [←MellinMixedKKSevenRadauResolvent.lower_recovered xp.le,←MellinMixedKKSevenRadauResolvent.upper_recovered xp]
  exact ⟨(div_le_iff₀ (denominators xp _)).2 (by simpa only [mul_comm (reverse .lower z) _] using a),
    (le_div_iff₀ (denominators xp _)).2 (by simpa only [mul_comm (reverse .upper z) _] using b)⟩

theorem attained {s:End} (r:Extremal s) {x:ℝ} (xp:0<x) (xu:x≤1):
    signal r.rule.node r.rule.law x=response s (1-x)/reverse s (1-x) := by
  let z:=1-x
  have zero (i:Fin 4):poly s (r.rule.node i)=0 :=by
    have Z:=r.angularZeros i
    rw [MellinMixedKKRadauSevenSupport.split] at Z
    rw [factor,pow_two,←mul_assoc,Z,zero_mul]
  have H:seven r.rule.node r.rule.law:=by
    intro i;rw [r.rule.integrate];exact (r.seven i (by omega)).trans (MellinMixedKKRadauSevenWeights.fits i)
  have data:=evaluate (measurable_of_countable _) r.rule.supported H s z
  have point (i:Fin 4):cut s z (r.rule.node i)=reverse s z*(1/(1-z*r.rule.node i)):=by
    rw [mul_one_div];apply (eq_div_iff (xp.trans_le (denominator (r.rule.allowed i) xu)).ne').2
    rw [exact_remainder,zero,mul_zero,sub_zero]
  simp only [point,integral_const_mul] at data
  apply (eq_div_iff (denominators xp _).ne').2
  simpa only [signal,z,mul_comm (reverse s _) _] using data
#print axioms enclosure
#print axioms attained
end
end AdS4CFT3.MellinMixedKKSevenRadauEnvelope
