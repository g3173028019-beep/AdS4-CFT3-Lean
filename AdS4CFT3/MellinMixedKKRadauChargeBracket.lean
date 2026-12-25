import AdS4CFT3.MellinMixedKKEndpointQuadratures
/-!
# Rational bounds on the genuine mixed KK optical charge ratio

The measured physical charge is x∈(0,1), not the Stieltjes integration
coordinate. Both endpoint-constrained rules use just the optical edge
coefficients c₀…c₄. They bracket the actual logarithmic ratio throughout
the physical interval. Their gap is explicit, positive and has a zero
of order five at the charge threshold. Unlike a Taylor remainder, it
requires no separate sixth edge datum to give an upper bound.
-/
namespace AdS4CFT3.MellinMixedKKRadauChargeBracket
open Real Set MeasureTheory
open scoped Interval
open MellinMixedKKAllEdgeOrders (ratio)
open MellinMixedKKInwardJets (h)
open MellinMixedKKOpticalMoments (coord kernel stieltjes cont_kernel denominator)
open MellinMixedKKEndpointQuadratures (End integral weight c₀ c₁ num den A B m₀ m₁)
noncomputable section

def uDen (x:ℝ):ℝ:=9*x^2+10*x+2
def lDen (x:ℝ):ℝ:=37*x^2+24*x+2
def uNum (x:ℝ):ℝ:=212*x^2+101*x+2
def lNum (x:ℝ):ℝ:=872*x^2+881*x+137
def lower (x:ℝ):ℝ:=lNum x/(15*(1+x)*lDen x)
def upper (x:ℝ):ℝ:=uNum x/(15*x*uDen x)
def gap (x:ℝ):ℝ:=4*(1-x)^5/(15*(1+x)*x*uDen x*lDen x)

theorem lower_den_pos {x:ℝ} (hx:0≤x):0<lDen x := by unfold lDen;positivity
theorem upper_den_pos {x:ℝ} (hx:0≤x):0<uDen x := by unfold uDen;positivity
theorem lower_num_pos {x:ℝ} (hx:0≤x):0<lNum x := by unfold lNum;positivity
theorem upper_num_pos {x:ℝ} (hx:0≤x):0<uNum x := by unfold uNum;positivity

def shift:End→ℝ|.lower=>1/2|.upper=>1
def sign:End→ℝ|.lower=>1|.upper=> -1

/-- Exact change of weight, before any quadrature estimate. -/
theorem shifted (s:End) {x:ℝ} (hx:0<x) (xu:x<1):
    (1-h x*shift s)*(ratio x/(7/8))=1+sign s*h x*integral s x := by
  rw [stieltjes hx xu,←intervalIntegral.integral_const_mul]
  have W:=MellinMixedKKEndpointQuadratures.integral_ok s hx xu
  have one:(∫_t in (0:ℝ)..1,(1:ℝ))=1:=by simp
  unfold MellinMixedKKEndpointQuadratures.integral
  rw [←intervalIntegral.integral_const_mul]
  have add:1+(∫t in (0:ℝ)..1,sign s*h x*(weight s (coord t)*kernel x t))=
      ∫t in (0:ℝ)..1,1+sign s*h x*(weight s (coord t)*kernel x t):=by
    rw [intervalIntegral.integral_add intervalIntegrable_const (W.const_mul (sign s*h x)),one]
  rw [add]
  apply intervalIntegral.integral_congr;intro t ht
  have d:=(denominator hx xu (by rwa [Set.uIcc_of_le zero_le_one] at ht)).ne'
  unfold kernel
  cases s <;> simp only [shift,sign,weight,c₀,c₁] <;> field_simp [d] <;> ring

theorem lower_compact {x:ℝ} (hx:0≤x):
    (1-h x/2)*lower x=1+h x*(num .lower (h x)/den .lower (h x)) := by
  have E:den .lower (h x)=lDen x/63:=by unfold den h A B lDen;ring
  rw [E];unfold lower num m₀ m₁ A h lNum
  field_simp [(lower_den_pos hx).ne',show 1+x≠0 by positivity];unfold lDen;ring

theorem upper_compact {x:ℝ} (hx:0<x):
    (1-h x)*upper x=1-h x*(num .upper (h x)/den .upper (h x)) := by
  have E:den .upper (h x)=uDen x/21:=by unfold den h A B uDen;ring
  rw [E];unfold upper num m₀ m₁ A h uNum
  field_simp [(upper_den_pos hx.le).ne',hx.ne'];unfold uDen;ring

theorem bracket {x:ℝ} (hx:0<x) (xu:x<1):
    lower x≤ratio x/(7/8) ∧ ratio x/(7/8)≤upper x := by
  have l:=shifted .lower hx xu
  have u:=shifted .upper hx xu
  simp only [shift,sign,one_mul,neg_one_mul] at l u
  have hp:0≤h x:=by unfold h;linarith
  have hl:0<1-h x/2:=by unfold h;linarith
  have hu:0<1-h x:=by unfold h;linarith
  have L:=mul_le_mul_of_nonneg_left (MellinMixedKKEndpointQuadratures.gaussian_lower .lower hx xu) hp
  have U:=mul_le_mul_of_nonneg_left (MellinMixedKKEndpointQuadratures.gaussian_lower .upper hx xu) hp
  constructor
  · apply (mul_le_mul_iff_right₀ hl).mp
    rw [lower_compact hx.le];linarith [show h x*(1/2)=h x/2 by ring]
  · apply (mul_le_mul_iff_right₀ hu).mp
    rw [upper_compact hx];simp only [mul_one,neg_mul] at u;linarith

/-- Interval width computed without the target ratio. -/
theorem gap_exact {x:ℝ} (hx:0<x):upper x-lower x=gap x := by
  unfold upper lower gap
  field_simp [(lower_den_pos hx.le).ne',(upper_den_pos hx.le).ne',hx.ne',show 1+x≠0 by positivity]
  unfold uNum lNum uDen lDen;ring

/-- Global lower bounds on both denominators. Used only after restoring
the true angular phase-space factor x⁶√(1-x²). -/
theorem coercive (x:ℝ):18*x≤uDen x ∧ 41*x≤lDen x := by
  unfold uDen lDen
  constructor
  · nlinarith [sq_nonneg (9*x-4)]
  · nlinarith [sq_nonneg (74*x-17)]

#print axioms bracket
#print axioms gap_exact
end
end AdS4CFT3.MellinMixedKKRadauChargeBracket
