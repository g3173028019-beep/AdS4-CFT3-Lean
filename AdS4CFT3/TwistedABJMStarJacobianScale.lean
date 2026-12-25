import AdS4CFT3.TwistedABJMCyclicOnShellHandle
import AdS4CFT3.TwistedABJMStarRegularization
/-! # Singularly rescaled microscopic rank-two Jacobian
The sign difference of the two gauge-node rows is essential. The
rank-four logarithmic determinant is
 k²[k²−(g00+g11)(g01+g10)].
Two pole edges incident on one upper root have opposite orientations
in the matrix, but their product survives the mass-rescaled
determinant. This replaces a count-based assertion about the index
by a quantitative handle factor. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix

theorem exact_rank_two_edge_determinant (k:ℂ)(g:Fin 2→Fin 2→ℂ):
    (edgeJacobian k g).det=k^2*(k^2-(g 0 0+g 1 1)*(g 0 1+g 1 0)):=by
  let e:Fin 2⊕Fin 2≃Fin 4:=finSumFinEquiv
  let A:Matrix (Fin 4) (Fin 4) ℂ:=
    !![k-g 0 0-g 0 1,0,g 0 0,g 0 1;
       0,k-g 1 0-g 1 1,g 1 0,g 1 1;
       -g 0 0,-g 1 0,k+g 0 0+g 1 0,0;
       -g 0 1,-g 1 1,0,k+g 0 1+g 1 1]
  have E0:e.symm 0=Sum.inl 0:=by decide
  have E1:e.symm 1=Sum.inl 1:=by decide
  have E2:e.symm 2=Sum.inr 0:=by decide
  have E3:e.symm 3=Sum.inr 1:=by decide
  have H:Matrix.reindex e e (edgeJacobian k g)=A:=by
    ext i j;fin_cases i <;>fin_cases j <;>
      simp [A,Matrix.reindex_apply,edgeJacobian,E0,E1,E2,E3,Fin.sum_univ_two] <;>ring
  rw [←Matrix.det_reindex_self e (edgeJacobian k g),H,Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix_apply,A,Fin.succAbove] <;>ring

theorem rescaled_rank_two_edge_determinant (k t:ℂ)(g:Fin 2→Fin 2→ℂ):
    t^2*(edgeJacobian k g).det=
      k^2*(k^2*t^2-(t*g 0 0+t*g 1 1)*(t*g 0 1+t*g 1 0)):=by
  rw [exact_rank_two_edge_determinant];ring

def actualScore (a b t r:ℂ):ℂ:=
  r*((1/(a-r)-Complex.exp t/(a-Complex.exp t*r))+
      (1/(b-r)-Complex.exp (-t)/(b-Complex.exp (-t)*r)))

theorem physical_score_formula {a b:ℂ}(na:a≠0)(nb:b≠0)(t r:ℂ)
    (A:a-r≠0)(B:b-r≠0)(C:a-Complex.exp t*r≠0)(D:b-Complex.exp (-t)*r≠0):
    tangentEdge (pairedMass a b t) r=actualScore a b t r:=by
  have eq:matter (pairedMass a b t)=actualRatio a b t:=funext (microscopic_ratio_identity na nb t)
  rw [tangentEdge,eq];unfold actualRatio actualScore
  let n1(z:ℂ):ℂ:=a-Complex.exp t*z
  let n2(z:ℂ):ℂ:=b-Complex.exp (-t)*z
  let d1(z:ℂ):ℂ:=a-z
  let d2(z:ℂ):ℂ:=b-z
  have hn1:HasDerivAt n1 (-Complex.exp t) r:=by simpa only [mul_one,n1] using ((hasDerivAt_id' r).const_mul (Complex.exp t)).const_sub a
  have hn2:HasDerivAt n2 (-Complex.exp (-t)) r:=by simpa only [mul_one,n2] using ((hasDerivAt_id' r).const_mul (Complex.exp (-t))).const_sub b
  have hd1:HasDerivAt d1 (-1) r:=(hasDerivAt_id' r).const_sub a
  have hd2:HasDerivAt d2 (-1) r:=(hasDerivAt_id' r).const_sub b
  change r*logDeriv ((n1*n2)/(d1*d2)) r=_
  rw [logDeriv_div (f:=n1*n2) (g:=d1*d2) r (mul_ne_zero C D) (mul_ne_zero A B) (hn1.mul hn2).differentiableAt (hd1.mul hd2).differentiableAt,
    logDeriv_mul (f:=n1) (g:=n2) r C D hn1.differentiableAt hn2.differentiableAt,
    logDeriv_mul (f:=d1) (g:=d2) r A B hd1.differentiableAt hd2.differentiableAt]
  simp only [logDeriv_apply,hn1.deriv,hn2.deriv,hd1.deriv,hd2.deriv,n1,n2,d1,d2];ring

theorem regular_four_linear_factors {a b:ℂ}(na:a≠0)(nb:b≠0){t r:ℂ}
    (H:regular (pairedMass a b t) r):
    a-r≠0 ∧ b-r≠0 ∧ a-Complex.exp t*r≠0 ∧ b-Complex.exp (-t)*r≠0:=by
  have I: (a-r)*(b-r)≠0:=H.2
  have J:matter (pairedMass a b t) r≠0:=by
    unfold matter;change (a*b)*(numerator (pairedMass a b t) r/denominator (pairedMass a b t) r)≠0
    exact mul_ne_zero (mul_ne_zero na nb) (div_ne_zero H.1 H.2)
  rw [microscopic_ratio_identity na nb,actualRatio] at J
  have K:(a-Complex.exp t*r)*(b-Complex.exp (-t)*r)≠0:=by intro e;rw [e,zero_div] at J;exact J rfl
  exact ⟨left_ne_zero_of_mul I,right_ne_zero_of_mul I,left_ne_zero_of_mul K,right_ne_zero_of_mul K⟩

theorem original_score_on_regular_pair {a b:ℂ}(na:a≠0)(nb:b≠0){t r:ℂ}(H:regular (pairedMass a b t) r):
    tangentEdge (pairedMass a b t) r=actualScore a b t r:=by
  obtain ⟨A,B,C,D⟩:=regular_four_linear_factors na nb H
  exact physical_score_formula na nb t r A B C D

def normalScoreA (a b t u:ℂ):ℂ:=
  let r:=resolvedA a t u;
  -(r/a)*u*(1-Complex.exp t/(Complex.exp t+u*expSlope t))+
    t*r*(1/(b-r)-Complex.exp (-t)/(b-Complex.exp (-t)*r))
def normalScoreB (a b t v:ℂ):ℂ:=
  let r:=resolvedB b t v;
  -(r/b)*v*(1-Complex.exp (-t)/(Complex.exp (-t)-v*expSlope (-t)))+
    t*r*(1/(a-r)-Complex.exp t/(a-Complex.exp t*r))

theorem first_numerator_resolved (a t u:ℂ)(nu:u≠0):
    a-Complex.exp t*resolvedA a t u=(a-resolvedA a t u)*(Complex.exp t+u*expSlope t):=by
  unfold resolvedA;field_simp [nu];linear_combination a*u*expSlope_identity t

theorem second_numerator_resolved (b t v:ℂ)(nv:v≠0):
    b-Complex.exp (-t)*resolvedB b t v=(b-resolvedB b t v)*(Complex.exp (-t)-v*expSlope (-t)):=by
  unfold resolvedB;field_simp [nv];linear_combination b*v*expSlope_identity (-t)

theorem true_scaled_first_edge {a b t u:ℂ}(na:a≠0)(nb:b≠0)(nt:t≠0)(nu:u≠0)
    (H:regular (pairedMass a b t) (resolvedA a t u)):
    t*tangentEdge (pairedMass a b t) (resolvedA a t u)=normalScoreA a b t u:=by
  obtain ⟨A,B,C,D⟩:=regular_four_linear_factors na nb H
  let r:=resolvedA a t u
  let R:=Complex.exp t+u*expSlope t
  have eA:a-r= -(a*t/u):=by unfold r resolvedA;ring
  have eC:a-Complex.exp t*r=(a-r)*R:=first_numerator_resolved a t u nu
  have nR:R≠0:=by intro e;apply C;rw [eC,e,mul_zero]
  have singular:t*r*(1/(a-r)-Complex.exp t/(a-Complex.exp t*r))= -(r/a)*u*(1-Complex.exp t/R):=by
    rw [eC,eA];field_simp [na,nt,nu,nR] <;>ring
  rw [original_score_on_regular_pair na nb H]
  change t*(r*((1/(a-r)-Complex.exp t/(a-Complex.exp t*r))+
    (1/(b-r)-Complex.exp (-t)/(b-Complex.exp (-t)*r))))=_
  rw [←mul_assoc,mul_add,singular];rfl

theorem true_scaled_second_edge {a b t v:ℂ}(na:a≠0)(nb:b≠0)(nt:t≠0)(nv:v≠0)
    (H:regular (pairedMass a b t) (resolvedB b t v)):
    t*tangentEdge (pairedMass a b t) (resolvedB b t v)=normalScoreB a b t v:=by
  obtain ⟨A,B,C,D⟩:=regular_four_linear_factors na nb H
  let r:=resolvedB b t v
  let R:=Complex.exp (-t)-v*expSlope (-t)
  have eB:b-r= -(b*t/v):=by unfold r resolvedB;ring
  have eD:b-Complex.exp (-t)*r=(b-r)*R:=second_numerator_resolved b t v nv
  have nR:R≠0:=by intro e;apply D;rw [eD,e,mul_zero]
  have singular:t*r*(1/(b-r)-Complex.exp (-t)/(b-Complex.exp (-t)*r))= -(r/b)*v*(1-Complex.exp (-t)/R):=by
    rw [eD,eB];field_simp [nb,nt,nv,nR] <;>ring
  rw [original_score_on_regular_pair na nb H]
  change t*(r*((1/(a-r)-Complex.exp t/(a-Complex.exp t*r))+
    (1/(b-r)-Complex.exp (-t)/(b-Complex.exp (-t)*r))))=_
  rw [←mul_assoc,mul_add,singular];unfold normalScoreB;ring

#print axioms exact_rank_two_edge_determinant
#print axioms true_scaled_first_edge
#print axioms true_scaled_second_edge
end AdS4CFT3.Twisted.CyclicSector.Star

