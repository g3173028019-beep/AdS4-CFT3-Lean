import AdS4CFT3.TwistedFlavorDoubleCoverDetCost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! # One-sided large-rank estimate for zero or regular odd blocks
The excess rate is bounded with exp rather than log(0), so possible
singular covering roots are genuinely covered. The physical input
still visible here is the reduced off-site score cap, its diagonal
lower floor and the reduced pole-removed Jacobian rate. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Real Matrix Finset Filter Abelian Physical
open scoped Topology
def rankScale (n:ℕ):ℝ:=(n:ℝ)*Real.sqrt n
private theorem log_scale : Tendsto (fun n:ℕ=>Real.log n/Real.sqrt n) atTop (𝓝 0):=by
  have h:Tendsto (fun x:ℝ=>Real.log x/Real.sqrt x) atTop (𝓝 0):=by
    simpa only [Real.sqrt_eq_rpow] using (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop
private theorem constant_scale (C:ℝ):Tendsto (fun n:ℕ=>C/Real.sqrt n) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
theorem scale_positive {n:ℕ}(h:0<n):0<rankScale n:=by unfold rankScale;positivity

private theorem head_major {n:ℕ}(hn:1≤n)(K:ℂ){B L:ℝ}(bp:0≤B)(lp:0≤L):
    2*(n:ℝ)*headroom n K (2*L+B)≤
      (2*(1+‖K‖+6*(2+B)))*(n:ℝ)^2*(1+L):=by
  have np:1≤(n:ℝ):=by exact_mod_cast hn
  have n2:0≤(n:ℝ):=Nat.cast_nonneg _
  have first:headroom n K (2*L+B)≤(1+‖K‖+6*(2+B))*(n:ℝ)*(1+L):=by
    unfold headroom
    have big:(n:ℝ)+2≤3*n:=by linarith only [np]
    have cap:2*L+B≤(2+B)*(1+L):=by nlinarith only [mul_nonneg bp lp]
    have rest:1+‖K‖≤(1+‖K‖)*(n:ℝ)*(1+L):=by
      calc _≤(1+‖K‖)*n:=le_mul_of_one_le_right (by positivity) np
           _≤_:=le_mul_of_one_le_right (by positivity) (by linarith)
    have prod:((n:ℝ)+2)*(2*L+B)≤(3*n)*((2+B)*(1+L)):=mul_le_mul big cap (by positivity) (by positivity)
    nlinarith only [rest,prod]
  have e:=mul_le_mul_of_nonneg_left first (show 0≤2*(n:ℝ) by positivity)
  convert e using 1 <;>ring

/-- Uniform analytic conversion of the finite product estimate. A bound
on the logarithm of the reduced spare determinant is needed only from
below; an actual limit of zero is what CP44 establishes. -/
theorem product_cap_to_rate {Q D L:ℕ→ℝ}{A H:ℝ}(ap:0<A)(hp:0<H)
    (Qp:∀n,0≤Q n)(Dp:∀ᶠ n in atTop,0<D n)(Lp:∀n,0≤L n)
    (cap:∀ᶠ n:ℕ in atTop,Q n≤(((A*(n:ℝ)^2*(1+L n))^(2*n))*H^n)/D n)
    (lg:Tendsto (fun n:ℕ=>Real.log (1+L n)/Real.sqrt n) atTop (𝓝 0))
    (red:Tendsto (fun n:ℕ=>Real.log (D n)/rankScale n) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,Q n≤Real.exp (ε*rankScale n):=by
  let cost:=fun n:ℕ=>2*(Real.log A/Real.sqrt n+2*(Real.log n/Real.sqrt n)+Real.log (1+L n)/Real.sqrt n)+
    Real.log H/Real.sqrt n-Real.log (D n)/rankScale n
  have van:Tendsto cost atTop (𝓝 0):=by
    simpa [cost] using (((((constant_scale (Real.log A)).add (log_scale.const_mul 2)).add lg).const_mul 2).add
      (constant_scale (Real.log H))).sub red
  intro ε ep
  filter_upwards [eventually_gt_atTop 0,Dp,cap,van.eventually_lt_const ep] with n hn dp bound small
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have sq:0<Real.sqrt n:=Real.sqrt_pos.mpr np
  have op:0<1+L n:=by linarith only [Lp n]
  let E:=((A*(n:ℝ)^2*(1+L n))^(2*n)*H^n)/D n
  have Epos:0<E:=by dsimp [E];positivity
  have eq:Real.log E/rankScale n=cost n:=by
    dsimp [E,cost,rankScale]
    rw [Real.log_div (by positivity) dp.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_pow,Real.log_pow,Real.log_mul (by positivity) op.ne',Real.log_mul ap.ne' (by positivity),Real.log_pow]
    push_cast;field_simp [np.ne',sq.ne'] <;>ring
  have H1:Real.log E<ε*rankScale n:=(div_lt_iff₀ (scale_positive hn)).mp (eq ▸ small)
  exact bound.trans (((Real.log_le_iff_le_exp Epos).mp H1.le))

/-- This addresses a genuine family of competing roots, not all possible
roots: an at-most-subexponential odd/even quotient on the two-sheet lift. -/
theorem odd_ratio_subexponential {k:ℕ}{Y:Four}(z:(n:ℕ)→Point n)(h:PhysicalPhase Y)
    {δ c:ℝ}(dp:0<δ)(clear:PoleClear Y δ)(cp:0<c)
    (L:ℕ→ℝ)(lp:∀n,0≤L n)
    (R:∀n,regularFour (squareY Y) (squarePoint (z n)))
    (floor:∀n i,c≤‖pairScore (squareY Y) (squarePoint (z n)) i i‖)
    (off:∀n i j,i≠j→‖pairScore (squareY Y) (squarePoint (z n)) i j‖≤L n)
    (nd:∀n,(jMatrix (k:ℂ) (pairScore (squareY Y) (squarePoint (z n)))).det≠0)
    (lg:Tendsto (fun n:ℕ=>Real.log (1+L n)/Real.sqrt n) atTop (𝓝 0))
    (red:Tendsto (fun n:ℕ=>Real.log (detBudget k (pairScore (squareY Y) (squarePoint (z n))))/rankScale n) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,‖detRatio k Y (z n)‖≤Real.exp (ε*rankScale n):=by
  let C:=4*(1+δ⁻¹)
  have Cp:0≤C:=by dsimp [C];positivity
  let A:=2*(1+‖2*(k:ℂ)‖+6*(2+C))
  have Ap:0<A:=by dsimp [A];positivity
  have Hp:0<1+(2*c)⁻¹:=by positivity
  have D(n:ℕ):0<detBudget k (pairScore (squareY Y) (squarePoint (z n))):=
    div_pos (norm_pos_iff.mpr (nd n)) (prod_pos (fun i _=>mul_pos (by norm_num) (cp.trans_le (floor n i))))
  apply product_cap_to_rate Ap Hp (fun _=>norm_nonneg _) (Eventually.of_forall D) lp _ lg red
  filter_upwards [eventually_ge_atTop 1] with n hn
  have P:=microscopic_ratio_envelope k h dp clear cp (lp n) (R n) (floor n) (off n) (nd n)
  apply P.trans
  apply div_le_div_of_nonneg_right _ (D n).le
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg Hp.le n)
  have ln:=lp n
  apply pow_le_pow_left₀ (by unfold headroom;positivity)
  exact head_major hn (2*(k:ℂ)) Cp (lp n)

#print axioms odd_ratio_subexponential
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

