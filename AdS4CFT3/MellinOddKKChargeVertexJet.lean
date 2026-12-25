import AdS4CFT3.MellinOddKKChargeVertexProduct
import Mathlib.Analysis.Calculus.Deriv.Slope
/-!
# Universal finite-spacing bias of the inward Einstein/contact conversion

The exact charge step p→p+2 becomes t→t/(1+2t) at inverse charge
t=1/p. Its derivative at zero is one. Each successive vertex contributes
3/2−r to the first normalized correction, leaving r(4−r)/2 at depth r.
The bias therefore disappears at depth four and reverses sign after it.
This is the kinematic part of the physical OPE/optics comparison.
-/
namespace AdS4CFT3.MellinOddKKChargeVertexJet
open Filter
open scoped Topology
open MellinOddKKChargeVertexProduct (normalized multiplier normalize_step)
noncomputable section
def move (t:ℝ):ℝ:=t/(1+2*t)
def weight (r:ℕ) (t:ℝ):ℝ:=
  (1+t)*(1+((r:ℝ)+7/2)*t)/((1-t)*(1+2*t)^2)*((1+2*t)⁻¹)^r
def jet:ℕ→ℝ→ℝ
  | 0,_=>1
  | r+1,t=>weight r t*jet r (move t)
def bias (r:ℕ):ℝ:=(r:ℝ)*(4-(r:ℝ))/2

theorem origin (r:ℕ):jet r 0=1 :=by
  induction r with
  | zero=>rfl
  | succ r ih=>simp [jet,weight,move,ih]

theorem factor_chart (r:ℕ) {p:ℚ} (hz:3≤p): (multiplier r p:ℝ)=weight r (p:ℝ)⁻¹ :=by
  have pp:3≤(p:ℝ):=by exact_mod_cast hz
  have pos:0<(p:ℝ):=by linarith
  have A:1+2*(p:ℝ)⁻¹=((p:ℝ)+2)/p :=by field_simp <;> ring
  have B:1-(p:ℝ)⁻¹=((p:ℝ)-1)/p :=by field_simp <;> ring
  have C:(((p:ℝ)+2)/p)⁻¹=p/(p+2):=by rw [inv_div]
  unfold multiplier weight
  push_cast
  rw [A,B,C]
  congr 1
  field_simp (disch:=first | positivity | linarith) <;> ring

theorem shifted {p:ℝ} (h:0<p):move p⁻¹=(p+2)⁻¹ :=by
  unfold move
  have e:1+2*p⁻¹=(p+2)/p:=by field_simp <;> ring
  rw [e];field_simp <;> ring

theorem attached (r:ℕ) {p:ℚ} (hp:3≤p): (normalized r p:ℝ)=jet r (p:ℝ)⁻¹ :=by
  induction r generalizing p with
  | zero=>simp [normalized,MellinOddKKChargeVertexProduct.vertex,jet]
  | succ r ih=>
    rw [normalize_step r hp,Rat.cast_mul,factor_chart r hp,ih (by linarith),jet,
      shifted (by exact_mod_cast (show 0<p by linarith))]
    push_cast;rfl

private theorem affine (a:ℝ):HasDerivAt (fun t:ℝ=>1+a*t) a 0 :=by
  have H:=(hasDerivAt_const (0:ℝ) (1:ℝ)).add ((hasDerivAt_id (0:ℝ)).const_mul a)
  change HasDerivAt (fun t:ℝ=>1+a*t) (0+a*1) 0 at H
  simpa only [zero_add,mul_one] using H
theorem move_tangent : HasDerivAt move 1 0 := by
  have H:=(hasDerivAt_id (0:ℝ)).div (affine 2) (by norm_num)
  change HasDerivAt move ((1*(1+2*0)-0*2)/(1+2*0)^2) 0 at H
  norm_num only [mul_zero,zero_mul,add_zero,sub_zero,mul_one,one_pow,div_one] at H
  exact H
theorem weight_tangent (r:ℕ):HasDerivAt (weight r) (3/2-(r:ℝ)) 0 := by
  have P:= (affine 1).mul (affine ((r:ℝ)+7/2))
  have N:HasDerivAt (fun t:ℝ=>1-t) (-1) 0 :=by
    have H:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id (0:ℝ))
    change HasDerivAt (fun t:ℝ=>1-t) (0-1) 0 at H
    simpa only [zero_sub] using H
  have Q:=N.mul ((affine 2).pow 2)
  have D:=P.div Q (by norm_num)
  have E:=((affine 2).inv (by norm_num)).pow r
  convert! D.mul E using 1
  · ext t;simp [weight]
  · norm_num [Pi.mul_apply,Pi.div_apply,Pi.pow_apply,Pi.inv_apply] <;> ring

theorem tangent (r:ℕ):HasDerivAt (jet r) (bias r) 0 :=by
  induction r with
  | zero=>simpa [bias,jet] using (hasDerivAt_const (0:ℝ) (1:ℝ))
  | succ n ih=>
    have sub:HasDerivAt (fun t=>jet n (move t)) (bias n) 0 :=by
      have h:HasDerivAt (jet n) (bias n) (move 0):=by simpa [move] using ih
      simpa only [mul_one,Function.comp_def] using h.comp 0 move_tangent
    convert! (weight_tangent n).mul sub using 1
    simp [move,weight,origin,bias] <;> push_cast <;> ring

theorem slope (r:ℕ): Tendsto (fun t:ℝ=>t⁻¹*(jet r t-1)) (𝓝[>] 0) (𝓝 (bias r)) :=by
  simpa only [zero_add,origin,smul_eq_mul] using (tangent r).tendsto_slope_zero_right

theorem vanishing {r:ℕ} : bias r=0 ↔ r=0 ∨ r=4 :=by
  constructor
  · intro H
    have E:(r:ℝ)*(4-(r:ℝ))=0:=by unfold bias at H;linarith
    rcases mul_eq_zero.mp E with L|R
    · left;exact_mod_cast L
    · right;exact_mod_cast (show (r:ℝ)=4 by linarith)
  · rintro (rfl|rfl) <;> norm_num [bias]
#print axioms attached
#print axioms tangent
end
end AdS4CFT3.MellinOddKKChargeVertexJet
