import AdS4CFT3.TwistedABJMActualPrincipalStripSecant
import AdS4CFT3.TwistedABJMActualLogBetheIntegerBalance
/-! # Genuine all-four-angle global Bethe-label injectivity

For arbitrary physical chemical angles in the common principal
unwrapped pair strip, two Cartan configurations with identical
full original additive Bethe rows have difference governed by
the exact secant-averaged original edge derivative. The signed
bipartite imaginary-work identity makes its kernel trivial at
positive level k. Therefore the full original log map is globally
injective within that convex strip; in particular each fixed
integer Bethe label vector admits at most one labelled vacuum
there. This is stronger than a local inverse certificate, but
does not classify other strips or guarantee a root for every label.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}

def actualPrincipalPairDifference(w:CoeffPoint N)(i j:Fin N):ℂ:=w (.inr j)-w (.inl i)

def actualPrincipalCartanStrip(θ:Fin 4→ℝ)(w:CoeffPoint N):Prop:=
  ∀i j,actualPrincipalEdgeStrip θ (actualPrincipalPairDifference w i j)

def actualPrincipalCartanLogEdges(θ:Fin 4→ℝ)(w:CoeffPoint N)(i j:Fin N):ℂ:=
  actualPrincipalLogEdge θ (actualPrincipalPairDifference w i j)

def actualPrincipalCartanLogRows(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N):CoeffPoint N:=
  Sum.elim (actualLowerUnwrappedBetheRow k (lowerTuple w) (actualPrincipalCartanLogEdges θ w))
    (actualUpperUnwrappedBetheRow k η (upperTuple w) (actualPrincipalCartanLogEdges θ w))

def actualPrincipalCartanSecant(θ:Fin 4→ℝ)(a b:CoeffPoint N)(i j:Fin N):ℂ:=
  actualPrincipalSecantAverage θ (actualPrincipalPairDifference a i j) (actualPrincipalPairDifference b i j)

theorem actual_generic_edge_lower_action(k:ℕ)(g:Fin N→Fin N→ℂ)(w:CoeffPoint N)(i:Fin N):
    (edgeJacobian (k:ℂ) g).mulVec w (.inl i)=
      (k:ℂ)*w (.inl i)+∑j:Fin N,g i j*(w (.inr j)-w (.inl i)):=by
  simp [edgeJacobian,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_sub,sub_mul,
    Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

theorem actual_generic_edge_upper_action(k:ℕ)(g:Fin N→Fin N→ℂ)(w:CoeffPoint N)(j:Fin N):
    (edgeJacobian (k:ℂ) g).mulVec w (.inr j)=
      (k:ℂ)*w (.inr j)+∑i:Fin N,g i j*(w (.inr j)-w (.inl i)):=by
  simp [edgeJacobian,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,mul_sub,add_mul,
    Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_neg_distrib]
  ring

def actualAbstractEdgeEnergy(g:Fin N→Fin N→ℂ)(w:CoeffPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,(-(g i j).im)*‖w (.inr j)-w (.inl i)‖^2

private theorem actual_secant_pair_work(x y v:ℂ):
    (conj x*(v*(y-x))).im-(conj y*(v*(y-x))).im= -v.im*‖y-x‖^2:=by
  have E:conj x*(v*(y-x))-conj y*(v*(y-x))= -v*(Complex.normSq (y-x):ℂ):=by
    rw [Complex.normSq_eq_conj_mul_self,map_sub];ring
  rw [←Complex.sub_im,E,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
    Complex.neg_im,Complex.normSq_eq_norm_sq]

private theorem actual_secant_level_work(k:ℕ)(x:ℂ):(conj x*((k:ℂ)*x)).im=0:=by
  rw [show conj x*((k:ℂ)*x)=((k:ℝ):ℂ)*(conj x*x) by push_cast;ring,
    ←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_mul,Complex.ofReal_im]

theorem actual_generic_signed_edge_energy(k:ℕ)(g:Fin N→Fin N→ℂ)(w:CoeffPoint N):
    actualAbstractEdgeEnergy g w=
      (∑i:Fin N,(conj (w (.inl i))*((edgeJacobian (k:ℂ) g).mulVec w (.inl i))).im)-
      ∑j:Fin N,(conj (w (.inr j))*((edgeJacobian (k:ℂ) g).mulVec w (.inr j))).im:=by
  simp_rw [actualAbstractEdgeEnergy,←actual_secant_pair_work,sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun i j=>(conj (w (.inr j))*(g i j*(w (.inr j)-w (.inl i)))).im)]
  simp only [actual_generic_edge_lower_action,actual_generic_edge_upper_action,mul_add,Complex.add_im,
    Finset.mul_sum,Complex.im_sum,actual_secant_level_work,zero_add]

theorem actual_strict_edge_action_kernel(hk:0<k)(g:Fin N→Fin N→ℂ)(w:CoeffPoint N)
    (H:∀i j,0< -(g i j).im)(K:(edgeJacobian (k:ℂ) g).mulVec w=0):w=0:=by
  have E:actualAbstractEdgeEnergy g w=0:=by rw [actual_generic_signed_edge_energy k g w,K];simp
  let G (i j:Fin N):ℝ:=(-(g i j).im)*‖w (.inr j)-w (.inl i)‖^2
  have pos(i j:Fin N):0≤G i j:=mul_nonneg (H i j).le (sq_nonneg _)
  have edge(i j:Fin N):G i j≤actualAbstractEdgeEnergy g w:=
    (show G i j≤∑b:Fin N,G i b from single_le_sum (fun b _=>pos i b) (mem_univ j)).trans
      (show (∑b:Fin N,G i b)≤actualAbstractEdgeEnergy g w from
        single_le_sum (fun a _=>sum_nonneg fun b _=>pos a b) (mem_univ i))
  have W(i j:Fin N):w (.inr j)-w (.inl i)=0:=by
    have L: G i j≤0:=(edge i j).trans_eq E
    have D:‖w (.inr j)-w (.inl i)‖^2≤0:=nonpos_of_mul_nonpos_right L (H i j)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (w (.inr j)-w (.inl i))])
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  funext u
  have K':=(congrFun K u)
  cases u with
  | inl i=>
    rw [actual_generic_edge_lower_action] at K'
    simp only [W,mul_zero,sum_const_zero,add_zero,Pi.zero_apply] at K'
    exact (mul_eq_zero.mp K').resolve_left kn
  | inr j=>
    rw [actual_generic_edge_upper_action] at K'
    simp only [W,mul_zero,sum_const_zero,add_zero,Pi.zero_apply] at K'
    exact (mul_eq_zero.mp K').resolve_left kn

theorem actual_principal_cartan_finite_secant(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(a b:CoeffPoint N)
    (A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b):
    actualPrincipalCartanLogRows k η θ b-actualPrincipalCartanLogRows k η θ a=
      (edgeJacobian (k:ℂ) (actualPrincipalCartanSecant θ a b)).mulVec (b-a):=by
  have E(i j:Fin N):actualPrincipalCartanSecant θ a b i j*
      ((b (.inr j)-a (.inr j))-(b (.inl i)-a (.inl i)))=
      actualPrincipalCartanLogEdges θ b i j-actualPrincipalCartanLogEdges θ a i j:=by
    rw [show (b (.inr j)-a (.inr j))-(b (.inl i)-a (.inl i))=
        actualPrincipalPairDifference b i j-actualPrincipalPairDifference a i j by
      unfold actualPrincipalPairDifference;ring]
    exact (actual_principal_log_secant_dissipative θ (A i j) (B i j)).1.symm
  funext u
  cases u with
  | inl i=>
    rw [actual_generic_edge_lower_action]
    simp only [Pi.sub_apply,actualPrincipalCartanLogRows,Sum.elim_inl,actualLowerUnwrappedBetheRow,lowerTuple,E,sum_sub_distrib]
    ring
  | inr j=>
    rw [actual_generic_edge_upper_action]
    simp only [Pi.sub_apply,actualPrincipalCartanLogRows,Sum.elim_inr,actualUpperUnwrappedBetheRow,upperTuple,E,sum_sub_distrib]
    ring

theorem actual_principal_cartan_log_injective(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ):
    Set.InjOn (actualPrincipalCartanLogRows (N:=N) k η θ) {w|actualPrincipalCartanStrip θ w}:=by
  intro a A b B E
  have D:=actual_principal_cartan_finite_secant k η θ a b A B
  rw [E,sub_self] at D
  have K:=actual_strict_edge_action_kernel hk (actualPrincipalCartanSecant θ a b) (b-a)
    (fun i j=>(actual_principal_log_secant_dissipative θ (A i j) (B i j)).2) D.symm
  exact (sub_eq_zero.mp K).symm

theorem actual_principal_cartan_log_exponential(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ w)(u:CoeffIndex N):
    Complex.exp (actualPrincipalCartanLogRows k η θ w u)=
      trueRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w) u:=by
  let z:=actualExpCartanLogPoint w
  have E(i j:Fin N):Complex.exp (actualPrincipalCartanLogEdges θ w i j)=
      matter (actualPhysicalAngleFugacity θ) (upperTuple z j/lowerTuple z i):=by
    unfold actualPrincipalCartanLogEdges
    rw [actual_principal_log_edge_exp θ _ (H i j),actualPrincipalPairDifference,Complex.exp_sub]
    rfl
  cases u with
  | inl i=>
    exact actual_lower_unwrapped_bethe_row_exponential (z:=z) (lowerTuple w)
      (actualPrincipalCartanLogEdges θ w) (fun _=>rfl) E i
  | inr j=>
    exact actual_upper_unwrapped_bethe_row_exponential (z:=z) (upperTuple w)
      (actualPrincipalCartanLogEdges θ w) (fun _=>rfl) E rfl j

def actualPrincipalIntegerLabel(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)(n:CoeffIndex N→ℤ):Prop:=
  ∀u,actualPrincipalCartanLogRows k η θ w u=(n u:ℂ)*(2*(Real.pi:ℂ)*I)

theorem actual_principal_vacuum_iff_labels(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ w):
    solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))↔
      ∃n,actualPrincipalIntegerLabel k η θ w n:=by
  constructor
  · intro S
    have E(u:CoeffIndex N):∃a:ℤ,actualPrincipalCartanLogRows k η θ w u=(a:ℂ)*(2*(Real.pi:ℂ)*I):=by
      apply Complex.exp_eq_one_iff.mp
      rw [actual_principal_cartan_log_exponential k η θ w H u,trueRows_at_vacuum S]
      rfl
    choose n N using E
    exact ⟨n,N⟩
  · rintro ⟨n,L⟩
    have E(u:CoeffIndex N):trueRows k (Complex.exp η) (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint w) u=1:=by
      rw [←actual_principal_cartan_log_exponential k η θ w H u]
      exact Complex.exp_eq_one_iff.mpr ⟨n u,L u⟩
    exact ⟨fun i=>E (.inl i),fun j=>E (.inr j)⟩

theorem actual_principal_fixed_integer_unique(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    {a b:CoeffPoint N}{n:CoeffIndex N→ℤ}
    (A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b)
    (L:actualPrincipalIntegerLabel k η θ a n)(R:actualPrincipalIntegerLabel k η θ b n):a=b:=
  actual_principal_cartan_log_injective hk η θ A B (funext fun u=>(L u).trans (R u).symm)

#print axioms actual_principal_cartan_log_injective
#print axioms actual_principal_vacuum_iff_labels
#print axioms actual_principal_fixed_integer_unique
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
