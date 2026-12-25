import AdS4CFT3.D4FluxActualKillingSpinorRaritaProjection

/-! # Exact diagonal coefficient of the genuine lowest RS angular projector

For a single Cartesian rotation plane a<b times a Fock
polarization η, the gamma trace has support only at its
two endpoints. Its skew Clifford correction at that
same rotation plane has coefficient 2/7. Consequently
the actual transverse projector retains exactly (5/7)η
in the original plane. This proves each nonzero
individual rotation × polarization has a nonzero
transverse component, not just that their collective
span has rank160.

The calculation uses both true mixed chiral Clifford
anticommutators and the exact previously proved
contraction inverse. The resulting 5/7 agrees with
the ratio 160/(28·8), derived here as a concrete
diagonal entry rather than assumed from symmetry.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualKillingSpinorRaritaDiagonal
open D4FluxChiralRaritaTwoFormRank (Axis Pair Clifford expand contraction ctrace adjust wedge)
open D4FluxEightCliffordChiralRealization (S gamma G)
open D4FluxActualKillingSpinorRaritaProjection
set_option backward.isDefEq.respectTransparency false

def localized (a:Pair) (η:S):TwoSpin:=product (individualRotation a) η

theorem expand_localized (a:Pair) (η:S) (i j:Axis):
    expand (localized a η) i j=
      (if i=a.1.1∧j=a.1.2 then η else 0)-(if j=a.1.1∧i=a.1.2 then η else 0):=by
  obtain ⟨⟨a,b⟩,hab⟩:=a
  rcases lt_trichotomy i j with H|rfl|H
  · have N:¬(j=a∧i=b):=by
      intro ⟨e,f⟩
      rw [←e,←f] at hab
      exact lt_asymm H hab
    simp [expand,H,N,localized,product,individualRotation,Subtype.ext_iff,Prod.mk.injEq]
  · have N:¬(i=a∧i=b):=by
      intro ⟨E,F⟩
      rw [←E,←F] at hab
      exact lt_irrefl _ hab
    simp [expand,N]
  · have N:¬(i=a∧j=b):=by
      intro ⟨e,f⟩
      rw [←e,←f] at hab
      exact lt_asymm H hab
    simp [expand,H,not_lt_of_ge H.le,N,localized,product,individualRotation,
      Subtype.ext_iff,Prod.mk.injEq]

theorem localized_trace (c:Bool) (a:Pair) (η:S) (j:Axis):
    contraction (gamma (!c)) (localized a η) j=
      (if j=a.1.2 then (gamma (!c)).p a.1.1 η else 0)-
        (if j=a.1.1 then (gamma (!c)).p a.1.2 η else 0):=by
  change (∑i:Axis,(gamma (!c)).p i (expand (localized a η) i j))=_
  simp only [expand_localized,map_sub,Finset.sum_sub_distrib]
  congr 1 <;>split_ifs <;>simp_all [apply_ite]

def commutator (c:Bool) (i j:Axis) (η:S):S:=
  (gamma (!c)).m j ((gamma (!c)).p i η)-
    (gamma (!c)).m i ((gamma (!c)).p j η)

theorem trace_commutator (c:Bool) (a:Pair) (η:S):
    ctrace (gamma (!c)) (contraction (gamma (!c)) (localized a η))=
      commutator c a.1.1 a.1.2 η:=by
  unfold ctrace commutator
  have E (i:Axis):(gamma (!c)).m i (contraction (gamma (!c)) (localized a η) i)=
      (if i=a.1.2 then (gamma (!c)).m i ((gamma (!c)).p a.1.1 η) else 0)-
        (if i=a.1.1 then (gamma (!c)).m i ((gamma (!c)).p a.1.2 η) else 0):=by
    rw [localized_trace,map_sub]
    split_ifs <;>simp
  simp_rw [E]
  rw [Finset.sum_sub_distrib]
  simp

theorem anti_other (c:Bool) (i j:Axis) (η:S) (h:i≠j):
    (gamma (!c)).m j ((gamma (!c)).p i η)+
      (gamma (!c)).m i ((gamma (!c)).p j η)=0:=by
  have E:=(gamma c).mixed j i η
  rw [if_neg (Ne.symm h)] at E
  cases c <;>exact E

theorem commutator_twice (c:Bool) (i j:Axis) (η:S) (h:i≠j):
    commutator c i j η=(2:ℂ) • (gamma (!c)).m j ((gamma (!c)).p i η):=by
  have E:=eq_neg_of_add_eq_zero_right (anti_other c i j η h)
  unfold commutator
  rw [E,sub_neg_eq_add,two_smul]

theorem double_product (c:Bool) (i j:Axis) (η:S) (h:i≠j):
    (gamma (!c)).m j ((gamma (!c)).p i
      ((gamma (!c)).m j ((gamma (!c)).p i η)))= -η:=by
  let C:=gamma (!c)
  have E:=C.mixed i j (C.p i η)
  rw [if_neg h] at E
  have F:C.p i (C.m j (C.p i η))= -C.p j (C.m i (C.p i η)):=
    eq_neg_of_add_eq_zero_left E
  change C.m j (C.p i (C.m j (C.p i η)))=_
  rw [F,map_neg,C.m_square,C.m_square]

theorem commutator_square (c:Bool) (i j:Axis) (η:S) (h:i≠j):
    commutator c i j (commutator c i j η)=(-4:ℂ) • η:=by
  rw [commutator_twice c i j _ h,commutator_twice c i j η h,map_smul,map_smul,
    smul_smul,double_product c i j η h,smul_neg]
  module

theorem correction_diagonal (c:Bool) (a:Pair) (η:S):
    correction c (contraction (gamma (!c)) (localized a η)) a=(2/7:ℂ) • η:=by
  have N:a.1.1≠a.1.2:=ne_of_lt a.2
  have V:contraction (gamma (!c)) (localized a η) a.1.2=(gamma (!c)).p a.1.1 η:=by
    rw [localized_trace,if_pos rfl,if_neg (Ne.symm N),sub_zero]
  have U:contraction (gamma (!c)) (localized a η) a.1.1= -(gamma (!c)).p a.1.2 η:=by
    rw [localized_trace,if_neg N,if_pos rfl,zero_sub]
  rw [correction_apply,adjust,adjust,V,U,trace_commutator]
  simp only [map_sub,map_smul,map_neg,(gamma (!c)).m_square]
  have H:(gamma (!c)).m a.1.2 ((gamma (!c)).p a.1.1 (commutator c a.1.1 a.1.2 η))-
        (gamma (!c)).m a.1.1 ((gamma (!c)).p a.1.2 (commutator c a.1.1 a.1.2 η))=(-4:ℂ) • η:=by
    exact commutator_square c a.1.1 a.1.2 η N
  calc
    _=(1/3:ℂ) • η+(1/84:ℂ) •
        ((gamma (!c)).m a.1.2 ((gamma (!c)).p a.1.1 (commutator c a.1.1 a.1.2 η))-
          (gamma (!c)).m a.1.1 ((gamma (!c)).p a.1.2 (commutator c a.1.1 a.1.2 η))):=by module
    _=_:=by rw [H,smul_smul];module

theorem projected_diagonal (c:Bool) (a:Pair) (η:S):
    projected c (localized a η) a=(5/7:ℂ) • η:=by
  rw [projected_apply]
  change localized a η a-correction c (contraction (gamma (!c)) (localized a η)) a=_
  rw [correction_diagonal]
  have L:localized a η a=η:=by simp [localized,product,individualRotation]
  rw [L]
  module
theorem individual_coupling_nonzero (c:Bool) (a:Pair) {η:S} (h:η≠0):
    coupling c a η≠0:=by
  intro E
  have Q:=congrArg (fun v:Transverse c=>v.1 a) E
  change projected c (localized a η) a=0 at Q
  rw [projected_diagonal] at Q
  exact (smul_ne_zero (by norm_num:(5/7:ℂ)≠0) h) Q

end D4FluxActualKillingSpinorRaritaDiagonal
#print axioms AdS4CFT3.D4FluxActualKillingSpinorRaritaDiagonal.projected_diagonal
