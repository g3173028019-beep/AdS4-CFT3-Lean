import AdS4CFT3.TwistedJacobianKernel
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! # Strict dissipativity and nonvanishing Bethe Jacobian
For real Chern--Simons level k the skew (imaginary) part of the signed Cartan
quadratic form is a positive bipartite edge energy. All trial weights are
strictly dissipative, making the logarithmic Jacobian nonsingular at every
finite rank, without assuming any finite Bethe equation. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset
open scoped ComplexConjugate Matrix
def dissEdge {N:ℕ}(g:Fin N→Fin N→ℂ)(v:Point N)(i j:Fin N):ℝ:=
  -(g i j).im*‖v (high j)-v (low i)‖^2
def energy {N:ℕ}(g:Fin N→Fin N→ℂ)(v:Point N):ℝ:=∑i,∑j,dissEdge g v i j
private theorem phase_work (x y G:ℂ):
    (conj x*(G*(y-x))).im-(conj y*(G*(y-x))).im= -G.im*‖y-x‖^2:=by
  have he:conj x*(G*(y-x))-conj y*(G*(y-x))= -G*(↑(Complex.normSq (y-x)):ℂ):=by
    rw [Complex.normSq_eq_conj_mul_self,map_sub];ring
  rw [←Complex.sub_im,he,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,Complex.neg_im,
    Complex.normSq_eq_norm_sq]
private theorem real_work (k:ℝ)(x:ℂ):(conj x*(↑k*x)).im=0:=by
  rw [show conj x*((k:ℂ)*x)=(k:ℂ)*(conj x*x) by ring,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,Complex.ofReal_im]
theorem energy_identity {N:ℕ}(k:ℝ)(g:Fin N→Fin N→ℂ)(v:Point N):
    energy g v=(∑i,(conj (v (low i))*tangent k g v (low i)).im)-
      ∑j,(conj (v (high j))*tangent k g v (high j)).im:=by
  have e (i j:Fin N):dissEdge g v i j=(conj (v (low i))*(g i j*(v (high j)-v (low i)))).im-
      (conj (v (high j))*(g i j*(v (high j)-v (low i)))).im:=(phase_work _ _ _).symm
  unfold energy;simp_rw [e,Finset.sum_sub_distrib];rw [Finset.sum_comm (f:=fun i j=>(conj (v (high j))*(g i j*(v (high j)-v (low i)))).im)]
  simp only [tangent,low,high,mul_add,Complex.add_im,Finset.mul_sum,Complex.im_sum,real_work,zero_add]
theorem energy_cap {N:ℕ}(k:ℝ)(g:Fin N→Fin N→ℂ)(v:Point N):
    energy g v≤2*N*‖v‖*‖(jMatrix k g).mulVec v‖:=by
  have e (u:Cartan N):|(conj (v u)*tangent k g v u).im|≤‖v‖*‖(jMatrix k g).mulVec v‖:=by
    rw [←jac_action];apply (Complex.abs_im_le_norm _).trans;rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul (norm_le_pi_norm _ u) (norm_le_pi_norm _ u) (norm_nonneg _) (norm_nonneg _)
  rw [energy_identity k,←Finset.sum_sub_distrib]
  calc
    _≤∑_i:Fin N,2*(‖v‖*‖(jMatrix k g).mulVec v‖):=by
      apply sum_le_sum;intro i _;have h:=(abs_le.mp (e (low i))).2;have l:=(abs_le.mp (e (high i))).1;linarith
    _=_:=by simp;ring
theorem edge_le_energy {N:ℕ}{g:Fin N→Fin N→ℂ}(H:∀i j,0≤ -(g i j).im)(v:Point N)(i j:Fin N):
    dissEdge g v i j≤energy g v:=by
  have hp (a b:Fin N):0≤dissEdge g v a b:=mul_nonneg (H a b) (sq_nonneg _)
  exact (Finset.single_le_sum (fun b _=>hp i b) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>hp a b)) (Finset.mem_univ i))
theorem det_ne_zero_dissipative {N:ℕ}{k:ℝ}(hk:k≠0){g:Fin N→Fin N→ℂ}
    (H:∀i j,0< -(g i j).im):(jMatrix k g).det≠0:=by
  intro h
  obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  have E:energy g v≤0:=by simpa [he] using energy_cap k g v
  have diff (i j:Fin N):v (high j)-v (low i)=0:=by
    have b:=(edge_le_energy (fun a b=>(H a b).le) v i j).trans E
    have b':‖v (high j)-v (low i)‖^2≤0:=nonpos_of_mul_nonpos_right b (H i j)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (v (high j)-v (low i))])
  apply hv;funext u
  have ee:=congrFun he u;rw [jac_action] at ee
  have hkc:(k:ℂ)≠0:=by exact_mod_cast hk
  cases u <;>simp only [tangent,diff,mul_zero,Finset.sum_const_zero,add_zero,Pi.zero_apply,mul_eq_zero,hkc,false_or] at ee <;>exact ee
theorem trial_det_ne_zero (N:ℕ)(k:ℝ)(hk:k≠0):(jMatrix k (G (trialPoint N))).det≠0:=
  det_ne_zero_dissipative hk G_dissipative
#print axioms energy_identity
#print axioms trial_det_ne_zero
end AdS4CFT3.Twisted.AlgebraicBethe
