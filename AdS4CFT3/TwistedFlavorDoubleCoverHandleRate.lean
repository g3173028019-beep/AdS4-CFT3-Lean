import AdS4CFT3.TwistedFlavorDoubleCoverRateEnvelope
/-! # Upper rate of the particular covering family, not of the complete index
The normalization is (2m)√(2m). Since the original handle really is a
square of the reduced handle times the odd/even quotient squared, the
reduced rate enters divided by √2, not by 2 nor by 2√2. Singular odd
blocks simply have zero weight and satisfy the same exponential bound. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Real Matrix Finset Filter Abelian Physical
open scoped Topology
theorem double_scale (n:ℕ):rankScale (n+n)=(2*Real.sqrt 2)*rankScale n:=by
  unfold rankScale
  rw [Nat.cast_add,show (n:ℝ)+n=2*n by ring,Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  ring

theorem physical_cover_rate_upper {k:ℕ}{Y:Four}{τ:ℂ}(z:(n:ℕ)→Point n)
    (nz:∀n u,z n u≠0)(R:∀n,regularFour (squareY Y) (squarePoint (z n)))
    (sol:∀n u,fourRows k τ (squareY Y) (squarePoint (z n)) u=1)
    (active:∀n,fourHandle k τ (squareY Y) (squarePoint (z n))≠0)
    {C:ℝ}(rc:Tendsto (fun n=>Real.log ‖fourHandle k τ (squareY Y) (squarePoint (z n))‖/rankScale n) atTop (𝓝 C))
    (ratio:∀ε:ℝ,0<ε→∀ᶠ n in atTop,‖detRatio k Y (z n)‖≤Real.exp (ε*rankScale n)):
    ∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,
      ‖fourHandle (2*k) τ Y (liftPoint (z n))‖≤Real.exp ((C/Real.sqrt 2+ε)*rankScale (n+n)):=by
  intro ε ep
  let d:=ε*Real.sqrt 2/2
  have dp:0<d:=by dsimp [d];positivity
  have sqrtpos:0<Real.sqrt 2:=by positivity
  have up:=rc.eventually_lt_const (show C<C+d by linarith only [dp])
  filter_upwards [up,ratio d dp,eventually_gt_atTop 0] with n r q hn
  have scale:=scale_positive hn
  let H:=fourHandle k τ (squareY Y) (squarePoint (z n))
  have hp:0<‖H‖:=norm_pos_iff.mpr (active n)
  have red:‖H‖≤Real.exp ((C+d)*rankScale n):=(Real.log_le_iff_le_exp hp).mp
    ((div_lt_iff₀ scale).mp r).le
  have eq:fourHandle (2*k) τ Y (liftPoint (z n))=H^2*(detRatio k Y (z n))^2:=by
    rw [original_handle_recursion (nz n) (R n) (sol n),on_solution_jac (sol n)];rfl
  rw [eq,norm_mul,norm_pow,norm_pow,double_scale]
  calc _≤(Real.exp ((C+d)*rankScale n))^2*(Real.exp (d*rankScale n))^2:=
          mul_le_mul (pow_le_pow_left₀ hp.le red 2) (pow_le_pow_left₀ (norm_nonneg _) q 2) (by positivity) (by positivity)
       _=_:=by
         rw [pow_two,pow_two,←Real.exp_add,←Real.exp_add,←Real.exp_add]
         congr 1;dsimp [d];field_simp [sqrtpos.ne'];nlinarith only [Real.sq_sqrt (by norm_num:0≤(2:ℝ))]

/-- Below a strict coefficient threshold, this entire two-sheet branch
is exponentially suppressed against any selected original vacuum with
the specified original positive rate. This is about a branch, not a
superposition or an assertion that other vacua do not exist. -/
theorem strict_branch_suppression {cover base:ℕ→ℂ}{C B:ℝ}(gap:C<B)(nz:∀n,base n≠0)
    (up:∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,‖cover n‖≤Real.exp ((C+ε)*rankScale (n+n)))
    (lim:Tendsto (fun n:ℕ=>Real.log ‖base n‖/rankScale (n+n)) atTop (𝓝 B)):
    ∀ᶠ n:ℕ in atTop,‖cover n‖/‖base n‖≤Real.exp (-((B-C)/2)*rankScale (n+n)):=by
  let a:ℝ:=(B-C)/4
  have ap:0<a:=by dsimp [a];linarith only [gap]
  have lo:=lim.eventually_const_lt (show B-a<B by linarith only [ap])
  filter_upwards [up a ap,lo,eventually_gt_atTop 0] with n u l hn
  have s:=scale_positive (n:=n+n) (by omega)
  have h:(B-a)*rankScale (n+n)≤Real.log ‖base n‖:=((lt_div_iff₀ s).mp l).le
  have b:Real.exp ((B-a)*rankScale (n+n))≤‖base n‖:=(Real.le_log_iff_exp_le (norm_pos_iff.mpr (nz n))).mp h
  calc _≤Real.exp ((C+a)*rankScale (n+n))/Real.exp ((B-a)*rankScale (n+n)):=
         div_le_div₀ (Real.exp_pos _).le u (Real.exp_pos _) b
       _=_:=by rw [←Real.exp_sub];congr 1;dsimp [a];ring

#print axioms physical_cover_rate_upper
#print axioms strict_branch_suppression
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

