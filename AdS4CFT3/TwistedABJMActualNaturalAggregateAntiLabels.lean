import AdS4CFT3.TwistedABJMActualNaturalAggregateLabelOrbits
import AdS4CFT3.TwistedABJMActualAllGenusCenterWeights

/-! # Exact physical natural-strip anti-center label criterion

At the actual unit topological source τ=1, true node exchange
and conjugation gives w^a_L=conj w_U, w^a_U=conj w_L. The
aggregate pair becomes -conj s with no change of its
centered angle. The genuine logarithm transforms with its
physical -2πi branch correction on every pair. Thus the
integer labels become (-N−n_U,-N−n_L), not naive conjugates.

Using exact global physical orbit-label classification this
gives a necessary and sufficient anti-center fixed criterion.
In particular whenever both node label sets are consecutive
(may have different integer offsets), the label anti-frame
is a common integer shift of the original Weyl frame, giving
a true center-fixed anti-orbit and real original signed weight.
For even permitted exponents this weight is strictly positive.
No claim is made for actual hole labels not satisfying the criterion.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

def actualSplitAntiLog(w:CoeffPoint N):CoeffPoint N:=
  Sum.elim (fun i=>conj (w (.inr i))) (fun j=>conj (w (.inl j)))

def actualSplitAntiLabel(n:CoeffIndex N→ℤ):CoeffIndex N→ℤ:=
  Sum.elim (fun i=>-(N:ℤ)-n (.inr i)) (fun j=>-(N:ℤ)-n (.inl j))

theorem actual_split_anti_log_pair(θ:Fin 4→ℝ)(w:CoeffPoint N)(i j:Fin N):
    actualSplitShiftedPair θ (actualSplitAntiLog w) i j= -conj (actualSplitShiftedPair θ w j i):=by
  unfold actualSplitShiftedPair actualSplitAntiLog
  simp only [Sum.elim_inl,Sum.elim_inr,map_sub,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem actual_split_anti_strip(θ:Fin 4→ℝ)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w):
    actualSplitCartanStrip θ (actualSplitAntiLog w):=by
  intro i j
  rw [actual_split_anti_log_pair]
  exact actual_split_natural_radial_reflection_strip _ _ _ (S j i)

theorem actual_split_anti_exp(w:CoeffPoint N):
    actualExpCartanLogPoint (actualSplitAntiLog w)=compensatedAntiPoint 1 (actualExpCartanLogPoint w):=by
  funext u
  cases u with
  | inl i=>
    change Complex.exp (conj (w (.inr i)))=1*conj (Complex.exp (w (.inr i)))
    rw [Complex.exp_conj,one_mul]
  | inr j=>
    change Complex.exp (conj (w (.inl j)))=1*conj (Complex.exp (w (.inl j)))
    rw [Complex.exp_conj,one_mul]

theorem actual_split_anti_edge(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(i j:Fin N):
    actualSplitCartanEdges θ (actualSplitAntiLog w) i j=
      conj (actualSplitCartanEdges θ w j i)-2*(Real.pi:ℂ)*I:=by
  unfold actualSplitCartanEdges
  rw [actual_split_anti_log_pair,actual_split_natural_log_radial_reflection _ _
    (actual_split_centered_parameters θ P Bal).1 _ (S j i)]
  push_cast
  ring

theorem actual_split_anti_label_transport(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (n:CoeffIndex N→ℤ)(L:actualSplitIntegerLabel k 0 θ w n):
    actualSplitIntegerLabel k 0 θ (actualSplitAntiLog w) (actualSplitAntiLabel n):=by
  intro u
  cases u with
  | inl i=>
    have A:=congrArg conj (L (.inr i))
    change conj (0+((k:ℂ)*w (.inr i)+∑j:Fin N,actualSplitCartanEdges θ w j i))=
      conj ((n (.inr i):ℂ)*(2*(Real.pi:ℂ)*I)) at A
    simp only [zero_add,map_add,map_mul,map_sum,map_natCast,map_intCast,map_ofNat,Complex.conj_ofReal,Complex.conj_I] at A
    change (k:ℂ)*conj (w (.inr i))+(∑j:Fin N,actualSplitCartanEdges θ (actualSplitAntiLog w) i j)=
      ((-(N:ℤ)-n (.inr i):ℤ):ℂ)*(2*(Real.pi:ℂ)*I)
    simp_rw [actual_split_anti_edge θ P Bal w S]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linear_combination A
  | inr j=>
    have A:=congrArg conj (L (.inl j))
    change conj ((k:ℂ)*w (.inl j)+∑i:Fin N,actualSplitCartanEdges θ w j i)=
      conj ((n (.inl j):ℂ)*(2*(Real.pi:ℂ)*I)) at A
    simp only [map_add,map_mul,map_sum,map_natCast,map_intCast,map_ofNat,Complex.conj_ofReal,Complex.conj_I] at A
    change 0+((k:ℂ)*conj (w (.inl j))+(∑i:Fin N,actualSplitCartanEdges θ (actualSplitAntiLog w) i j))=
      ((-(N:ℤ)-n (.inl j):ℤ):ℂ)*(2*(Real.pi:ℂ)*I)
    simp_rw [actual_split_anti_edge θ P Bal w S]
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    linear_combination A

theorem actual_split_anti_center_label_iff(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)(i0:Fin N)
    (w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(n:CoeffIndex N→ℤ)(L:actualSplitIntegerLabel k 0 θ w n):
    actualPrincipalActiveWeylCenterRelated k (compensatedAntiPoint 1 (actualExpCartanLogPoint w))
      (actualExpCartanLogPoint w)↔
      ∃σ π:Equiv.Perm (Fin N),∃r:ℤ,
        (∀i,-(N:ℤ)-n (.inr i)=n (.inl (σ i))+r)∧
        (∀j,-(N:ℤ)-n (.inl j)=n (.inr (π j))+r):=by
  rw [←actual_split_anti_exp]
  rw [actual_split_label_orbit_iff θ P Bal hk 0 i0 S (actual_split_anti_strip θ w S) L
    (actual_split_anti_label_transport θ P Bal w S n L)]
  constructor
  · rintro ⟨σ,π,r,E⟩
    exact ⟨σ,π,r,fun i=>E (.inl i),fun j=>E (.inr j)⟩
  · rintro ⟨σ,π,r,A,B⟩
    refine ⟨σ,π,r,?_⟩
    intro u;cases u with
    | inl i=>exact A i
    | inr j=>exact B j

theorem actual_split_contiguous_label_anti_fixed(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)(i0:Fin N)
    (w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(n:CoeffIndex N→ℤ)(L:actualSplitIntegerLabel k 0 θ w n)
    (a b:ℤ)(σ π:Equiv.Perm (Fin N))
    (NL:∀i,n (.inl (σ i))=a+(i:ℤ))(NU:∀j,n (.inr (π j))=b+(j:ℤ)):
    actualPrincipalActiveWeylCenterRelated k (compensatedAntiPoint 1 (actualExpCartanLogPoint w))
      (actualExpCartanLogPoint w):=by
  apply (actual_split_anti_center_label_iff θ P Bal hk i0 w S n L).mpr
  let r:= -2*(N:ℤ)+1-a-b
  let rev:Equiv.Perm (Fin N):=Fin.revPerm
  refine ⟨π.symm.trans (rev.trans σ),σ.symm.trans (rev.trans π),r,?_,?_⟩
  · intro i
    have A:=NU (π.symm i)
    rw [Equiv.apply_symm_apply] at A
    change -(N:ℤ)-n (.inr i)=n (.inl (σ (Fin.rev (π.symm i))))+r
    rw [A,NL]
    have E:((Fin.rev (π.symm i)):ℤ)=(N:ℤ)-1-((π.symm i):ℤ):=by
      have H:((π.symm i):ℕ)<N:=(π.symm i).isLt
      simp only [Fin.val_rev]
      omega
    rw [E]
    unfold r;ring
  · intro j
    have A:=NL (σ.symm j)
    rw [Equiv.apply_symm_apply] at A
    change -(N:ℤ)-n (.inl j)=n (.inr (π (Fin.rev (σ.symm j))))+r
    rw [A,NU]
    have E:((Fin.rev (σ.symm j)):ℤ)=(N:ℤ)-1-((σ.symm j):ℤ):=by
      have H:((σ.symm j):ℕ)<N:=(σ.symm j).isLt
      simp only [Fin.val_rev]
      omega
    rw [E]
    unfold r;ring

#print axioms actual_split_anti_center_label_iff
#print axioms actual_split_contiguous_label_anti_fixed
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
