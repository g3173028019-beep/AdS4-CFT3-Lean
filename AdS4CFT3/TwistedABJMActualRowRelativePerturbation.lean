import AdS4CFT3.TwistedABJMActualBalancedChemicalEdgeResponse
import AdS4CFT3.TwistedABJMActualChiralSlopePerturbation
/-! # Exact finite-rank row variation budget from normalized physical letters

For every regular log-ball trial, normalized letter changes are controlled
relative to their center modulus. If every center modulus is ≤L and each
actual normalized divisor at the trial AND center has norm≥d>0, the four
multiplicative matter factor ratios each differ from 1 by at most
a=4rL/d (including the inverse-oriented two factors in the denominator).

Consequently the exact matter ratio differs from unity by at most
(1+a)^4−1. A full original row is a product of N such actual ratios
and one Chern-Simons ratio exp(kδu), with the fixed topological source
unchanged. When kr≤1, its relative perturbation is bounded by
(1+2kr)(1+a)^(4N)−1. This uses actual off-shell rows, no row=1
substitution. It is a conservative sufficient bound.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set Metric
variable {N k:ℕ}{Y:Flavors}{τ:ℂ}

theorem relative_product_deviation {x y:ℂ}{a b:ℝ}
    (a0:0≤a)(b0:0≤b)(X:‖x-1‖≤a)(Y:‖y-1‖≤b):
    ‖x*y-1‖≤(1+a)*(1+b)-1:=by
  have Y':‖y‖≤1+b:=by
    have H:‖y‖≤‖y-1‖+1:=by simpa only [sub_add_cancel,norm_one] using norm_add_le (y-1) (1:ℂ)
    linarith
  rw [show x*y-1=(x-1)*y+(y-1) by ring]
  calc
    _≤‖x-1‖*‖y‖+‖y-1‖:=by simpa only [norm_mul] using norm_add_le ((x-1)*y) (y-1)
    _≤a*(1+b)+b:=add_le_add (mul_le_mul X Y' (norm_nonneg _) a0) Y
    _=_:=by ring

theorem relative_finite_product_deviation {I:Type*}(s:Finset I)(f:I→ℂ){a:ℝ}(a0:0≤a)
    (H:∀i∈s,‖f i-1‖≤a):
    ‖(∏i∈s,f i)-1‖≤(1+a)^s.card-1:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert i s ni IH=>
    have X:=H i (mem_insert_self _ _)
    have Y:=IH (fun j hj=>H j (mem_insert_of_mem hj))
    have b0:0≤(1+a)^s.card-1:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
    rw [prod_insert ni,card_insert_of_notMem ni,pow_succ]
    exact (relative_product_deviation a0 b0 X Y).trans_eq (by ring)

theorem letter_factor_relative_deviation {x y:ℂ}{a d:ℝ}(d0:0<d)
    (D:d≤‖1-y‖)(E:‖x-y‖≤a):
    ‖(1-x)/(1-y)-1‖≤a/d:=by
  have ny:1-y≠0:=norm_pos_iff.mp (lt_of_lt_of_le d0 D)
  rw [show (1-x)/(1-y)-1=(y-x)/(1-y) by field_simp [ny] <;> ring,
    norm_div,norm_sub_rev]
  exact (div_le_div_of_nonneg_right E (lt_of_lt_of_le d0 D).le).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans E) d0 D)

theorem actual_matter_relative_perturbation(ny:∀a,Y a≠0)(l w:CoeffPoint N)
    {r:ℝ}(rhalf:r≤1/2)(W:w∈closedBall l r)
    (R:actualLogChartRegular Y l)(R':actualLogChartRegular Y w)
    {L d:ℝ}(L0:0≤L)(d0:0<d)(i j:Fin N)
    (M:∀a,‖normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖≤L)
    (clear:∀a,d≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖ ∧
      d≤‖1-normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a‖):
    ‖matter Y (actualLogChartRatio w (.inl i) (.inr j))/
      matter Y (actualLogChartRatio l (.inl i) (.inr j))-1‖≤(1+4*r*L/d)^4-1:=by
  let s:=actualLogChartRatio w (.inl i) (.inr j)
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let a:ℝ:=4*r*L/d
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  have r0:0≤r:=(norm_nonneg _).trans rad
  have a0:0≤a:=by positivity
  have SR:regular Y s:=by dsimp [s];rw [actual_log_chart_ratio_eq];exact R'.2.2 i j
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have sn:=actual_normalized_matter_factor_nonzero Y s ny SR
  have tn:=actual_normalized_matter_factor_nonzero Y t ny TR
  let f(b:Fin 4):ℂ:=if b.val<2 then normalizedMatterFactor Y t b/normalizedMatterFactor Y s b
    else normalizedMatterFactor Y s b/normalizedMatterFactor Y t b
  have err(b:Fin 4):‖normalizedLetter Y s b-normalizedLetter Y t b‖≤4*r*L:=
    (actual_normalized_letters_log_perturbation l w rhalf W i j b).trans
      (mul_le_mul_of_nonneg_left (M b) (by positivity))
  have F(b:Fin 4):‖f b-1‖≤a:=by
    by_cases E:b.val<2
    · simp only [f,if_pos E]
      exact letter_factor_relative_deviation d0 (clear b).2 (by rw [norm_sub_rev];exact err b)
    · simp only [f,if_neg E]
      exact letter_factor_relative_deviation d0 (clear b).1 (err b)
  have P:matter Y s/matter Y t=∏b:Fin 4,f b:=by
    rw [actual_normalized_matter_factorization Y s ny,actual_normalized_matter_factorization Y t ny,
      Fin.prod_univ_four]
    change _=normalizedMatterFactor Y t 0/normalizedMatterFactor Y s 0*
      (normalizedMatterFactor Y t 1/normalizedMatterFactor Y s 1)*
      (normalizedMatterFactor Y s 2/normalizedMatterFactor Y t 2)*
      (normalizedMatterFactor Y s 3/normalizedMatterFactor Y t 3)
    field_simp [sn 0,sn 1,sn 2,sn 3,tn 0,tn 1,tn 2,tn 3] <;> ring
  change ‖matter Y s/matter Y t-1‖≤(1+a)^4-1
  rw [P]
  simpa using relative_finite_product_deviation (univ:Finset (Fin 4)) f a0 (fun b _=>F b)

theorem actual_log_cs_relative_perturbation(l w:CoeffPoint N){r:ℝ}
    (kr:(k:ℝ)*r≤1)(W:w∈closedBall l r)(u:CoeffIndex N):
    ‖(actualExpCartanLogPoint w u)^k/(actualExpCartanLogPoint l u)^k-1‖≤2*(k:ℝ)*r:=by
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  have U:‖w u-l u‖≤r:=(norm_le_pi_norm (w-l) u).trans rad
  have E:‖(k:ℂ)*(w u-l u)‖≤(k:ℝ)*r:=by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left U (by positivity)
  have F:(actualExpCartanLogPoint w u)^k/(actualExpCartanLogPoint l u)^k=
      Complex.exp ((k:ℂ)*(w u-l u)):=by
    simp only [actualExpCartanLogPoint,←Complex.exp_nat_mul,←Complex.exp_sub]
    congr 1;ring
  rw [F]
  exact (Complex.norm_exp_sub_one_le (E.trans kr)).trans (by linarith)

theorem actual_log_row_relative_perturbation(ny:∀a,Y a≠0)(nt:τ≠0)
    (l w:CoeffPoint N){r:ℝ}(rhalf:r≤1/2)(kr:(k:ℝ)*r≤1)
    (W:w∈closedBall l r)(R:actualLogChartRegular Y l)(R':actualLogChartRegular Y w)
    {L d:ℝ}(L0:0≤L)(d0:0<d)
    (M:∀i j:Fin N,∀a,‖normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖≤L)
    (clear:∀i j:Fin N,∀a,d≤‖1-normalizedLetter Y (actualLogChartRatio l (.inl i) (.inr j)) a‖ ∧
      d≤‖1-normalizedLetter Y (actualLogChartRatio w (.inl i) (.inr j)) a‖)
    (u:CoeffIndex N):
    ‖trueRows k τ Y (actualExpCartanLogPoint w) u/
      trueRows k τ Y (actualExpCartanLogPoint l) u-1‖≤
      (1+2*(k:ℝ)*r)*(1+4*r*L/d)^(4*N)-1:=by
  let a:ℝ:=4*r*L/d
  let b:ℝ:=(1+a)^4-1
  have rad:‖w-l‖≤r:=by rw [←dist_eq_norm];exact W
  have r0:0≤r:=(norm_nonneg _).trans rad
  have a0:0≤a:=by positivity
  have b0:0≤b:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
  let z:=actualExpCartanLogPoint w
  let z':=actualExpCartanLogPoint l
  let f(i j:Fin N):ℂ:=matter Y (z (.inr j)/z (.inl i))/matter Y (z' (.inr j)/z' (.inl i))
  have E(i j:Fin N):‖f i j-1‖≤b:=by
    dsimp [f,z,z',b,a]
    rw [←actual_log_chart_ratio_eq,←actual_log_chart_ratio_eq]
    exact actual_matter_relative_perturbation ny l w rhalf W R R' L0 d0 i j (M i j) (clear i j)
  have P(g:Fin N→ℂ)(G:∀i,‖g i-1‖≤b):‖(∏i:Fin N,g i)-1‖≤(1+a)^(4*N)-1:=by
    have F:=relative_finite_product_deviation (univ:Finset (Fin N)) g b0 (fun i _=>G i)
    simpa only [card_univ,Fintype.card_fin,b,add_sub_cancel,pow_mul] using F
  have C:=actual_log_cs_relative_perturbation (k:=k) l w kr W u
  have A0:0≤2*(k:ℝ)*r:=by positivity
  have B0:0≤(1+a)^(4*N)-1:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have row(g:Fin N→ℂ)(G:∀i,‖g i-1‖≤b):
      ‖(z u)^k/(z' u)^k*(∏i:Fin N,g i)-1‖≤(1+2*(k:ℝ)*r)*(1+a)^(4*N)-1:=
    (relative_product_deviation A0 B0 C (P g G)).trans_eq (by ring)
  cases u with
  | inl i=>
    change ‖((z (.inl i))^k*∏j:Fin N,matter Y (z (.inr j)/z (.inl i)))/
      ((z' (.inl i))^k*∏j:Fin N,matter Y (z' (.inr j)/z' (.inl i)))-1‖≤_
    rw [mul_div_mul_comm,←Finset.prod_div_distrib]
    exact row (f i) (E i)
  | inr j=>
    change ‖(τ*((z (.inr j))^k*∏i:Fin N,matter Y (z (.inr j)/z (.inl i))))/
      (τ*((z' (.inr j))^k*∏i:Fin N,matter Y (z' (.inr j)/z' (.inl i))))-1‖≤_
    rw [mul_div_mul_left _ _ nt,mul_div_mul_comm,←Finset.prod_div_distrib]
    exact row (fun i=>f i j) (fun i=>E i j)

#print axioms actual_log_row_relative_perturbation
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
