import AdS4CFT3.MellinOddGravityResolvent
/-! # True Barnes resolvent as a positive series of evaluated line integrals -/
namespace AdS4CFT3.MellinOddGravityBarnes
open Real Filter Finset MeasureTheory BarnesAsym BarnesProfile BarnesFirst
open MellinOddKKSource MellinOddGravityResolvent
open scoped Topology
noncomputable section
def coef (a b c d x:ℝ)(n:ℕ):ℝ:=BarnesFirst.val (a+n) b c d/rising (n+1) x
theorem point {a b c d x:ℝ}(ha:0<a)(hx:a+1≤x)(n:ℕ)(y:ℝ):
    U a b c d x n y=P (a+n) b c d y/(rising (n+1) x:ℂ)+U a b c d x (n+1) y:=by
  have hh:0<x:=by linarith
  have gz:G (a+(n+1:ℕ)) y=(z a y+n)*G (a+n) y:=by
    unfold G;rw [show z (a+(n+1:ℕ)) y=z (a+n) y+1 by unfold z;push_cast;ring,
      Complex.Gamma_add_one _ (by
        intro e;have q:=congrArg Complex.re e;simp [z] at q;linarith [Nat.cast_nonneg (α:=ℝ) n])]
    rw [show z (a+n) y=z a y+n by unfold z;push_cast;ring]
  unfold U P;rw [gz,rising];push_cast
  have d':(x:ℂ)-z a y≠0:=nz_den hx y
  have r':(rising n x:ℂ)≠0:=by exact_mod_cast (rp hh n).ne'
  have t':(x:ℂ)+n≠0:=by exact_mod_cast (show x+(n:ℝ)≠0 by positivity)
  unfold den;field_simp [d',r',t'] <;>ring
theorem step {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(hx:a+1≤x)(n:ℕ):
    BarnesFirst.B (U a b c d x n)=(coef a b c d x n:ℂ)+BarnesFirst.B (U a b c d x (n+1)):=by
  have eq:U a b c d x n=fun y=>P (a+n) b c d y/(rising (n+1) x:ℂ)+U a b c d x (n+1) y:=funext (point ha hx n)
  have inn:=BarnesFirst.integrable (by positivity:0<a+n) hb hc hd
  have v:=barnes (by positivity:0<a+n) hb hc hd
  unfold BarnesFirst.B at v ⊢;rw [eq,integral_add (inn.div_const _) (intU ha hb hc hd hx _),integral_div]
  unfold coef;push_cast at v ⊢;linear_combination (1/(rising (n+1) x:ℂ))*v
theorem finite {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(hx:a+1≤x)(N:ℕ):
    BarnesFirst.B (U a b c d x 0)=(∑n∈range N,(coef a b c d x n:ℂ))+BarnesFirst.B (U a b c d x N):=by
  induction N with
  | zero=>simp
  | succ n ih=>conv_lhs=>rw [ih,step ha hb hc hd hx n]
               rw [sum_range_succ];ring
theorem pos {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(hx:a+1≤x)(n:ℕ):0<coef a b c d x n:=by
  unfold coef BarnesFirst.val;have z:=rp (show 0<x by linarith) (n+1)
  apply div_pos _ z
  apply div_pos _ (Gamma_pos_of_pos (by positivity))
  repeat' apply mul_pos
  all_goals apply Gamma_pos_of_pos; positivity
theorem measure {a b c d x:ℝ}(ha:0<a)(hb:0<b)(hc:0<c)(hd:0<d)(hx:a+1≤x):
    Summable (coef a b c d x) ∧ BarnesFirst.B (U a b c d x 0)=((∑'n,coef a b c d x n:ℝ):ℂ):=by
  let v:=BarnesFirst.B (U a b c d x 0)
  have h:Tendsto (fun N=>∑n∈range N,(coef a b c d x n:ℂ)) atTop (𝓝 v):=by
    have u (N:ℕ):(∑n∈range N,(coef a b c d x n:ℂ))=v-BarnesFirst.B (U a b c d x N):=by
      dsimp only [v];linear_combination -(finite ha hb hc hd hx N)
    simp only [u];simpa using (tendsto_const_nhds (x:=v)).sub (vanishes ha hb hc hd hx)
  have r:=Complex.continuous_re.continuousAt.tendsto.comp h
  have g:HasSum (coef a b c d x) v.re:=by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n=>(pos ha hb hc hd hx n).le) _).2
    simpa [Function.comp_def,Complex.re_sum] using r
  refine ⟨g.summable,?_⟩
  have q:=Complex.continuous_ofReal.continuousAt.tendsto.comp g.tendsto_sum_nat
  rw [g.tsum_eq];exact tendsto_nhds_unique h (by simpa [Function.comp_def] using q)
#print axioms measure
end
end AdS4CFT3.MellinOddGravityBarnes
