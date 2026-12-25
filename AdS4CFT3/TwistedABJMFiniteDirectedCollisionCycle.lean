import AdS4CFT3.TwistedABJMFiniteCollisionRows
import AdS4CFT3.TwistedABJMPrincipalNonresonance
/-! # Every finite chiral singularity contains a directed collision cycle
At a true finite limiting row, nonzero Cartan factors force both
types of exceptional matter divisor or neither. Orient each
numerator divisor from the lower node toward the upper, and each
denominator divisor oppositely. The singular active graph has an
outgoing arrow at every vertex. A finite path must repeat a vertex,
and every arrow multiplies the holonomy by the inverse of one
physical flavor fugacity. Thus singularity forces a nonempty
closed list of labels whose product is one. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

def chiralArrow(Y:Flavors)(ξ η:J→ℂ):J⊕J→J⊕J→Prop
  | .inl i,.inr j=>edgeNum Y (ξ i) (η j)=0
  | .inr j,.inl i=>edgeDen Y (ξ i) (η j)=0
  | _,_=>False

def activeChiralVertex(Y:Flavors)(ξ η:J→ℂ)(v:J⊕J):Prop:=
  ∃w,chiralArrow Y ξ η v w∨chiralArrow Y ξ η w v

theorem chiral_active_outgoing {Y:Flavors}{ξ η:J→ℂ}{k:ℕ}{τ:ℂ}
    (H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0){v:J⊕J}(A:activeChiralVertex Y ξ η v):
    ∃w,chiralArrow Y ξ η v w∧activeChiralVertex Y ξ η w:=by
  obtain ⟨L,U⟩:=finite_row_has_chiral_zero_iff_pole H ny nt nx nz
  obtain ⟨w,E⟩:=A
  have out:∃w,chiralArrow Y ξ η v w:=by
    rcases E with E|E
    · exact ⟨w,E⟩
    · rcases v with i|j<;>rcases w with i'|j'
      · exact False.elim E
      · obtain ⟨j₀,N⟩:=(L i).mpr ⟨j',E⟩
        exact ⟨.inr j₀,N⟩
      · obtain ⟨i₀,D⟩:=(U j).mp ⟨i',E⟩
        exact ⟨.inl i₀,D⟩
      · exact False.elim E
  obtain ⟨w₀,Q⟩:=out
  exact ⟨w₀,Q,⟨v,Or.inr Q⟩⟩

theorem actual_chiral_arrow_label {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (H:chiralArrow Y ξ η v w):
    ∃a:Fin 4,vertexValue ξ η w=vertexValue ξ η v*(Y a)⁻¹:=by
  rcases v with i|j<;>rcases w with i'|j'
  · exact False.elim H
  · rcases mul_eq_zero.mp H with H|H
    · refine ⟨2,?_⟩
      change η j'=ξ i*(Y 2)⁻¹
      have E:=sub_eq_zero.mp H
      rw [E];field_simp [ny 2]
    · refine ⟨3,?_⟩
      change η j'=ξ i*(Y 3)⁻¹
      have E:=sub_eq_zero.mp H
      rw [E];field_simp [ny 3]
  · rcases mul_eq_zero.mp H with H|H
    · refine ⟨0,?_⟩
      change ξ i'=η j*(Y 0)⁻¹
      rw [←(sub_eq_zero.mp H),mul_right_comm,mul_inv_cancel₀ (ny 0),one_mul]
    · refine ⟨1,?_⟩
      change ξ i'=η j*(Y 1)⁻¹
      rw [←(sub_eq_zero.mp H),mul_right_comm,mul_inv_cancel₀ (ny 1),one_mul]
  · exact False.elim H

abbrev ChiralActive(Y:Flavors)(ξ η:J→ℂ):Type _:={v:J⊕J//activeChiralVertex Y ξ η v}

noncomputable instance (Y:Flavors)(ξ η:J→ℂ):Fintype (ChiralActive Y ξ η):=Fintype.ofFinite _

theorem finite_chiral_cycle_word {Y:Flavors}{ξ η:J→ℂ}{k:ℕ}{τ:ℂ}
    (H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)
    (singular:∃i j,¬regularEdge Y (ξ i) (η j)):
    ∃l:ℕ,0<l∧l≤2*Fintype.card J∧∃labels:ℕ→Fin 4,
      (∏t∈range l,Y (labels t))=1:=by
  obtain ⟨i,j,R⟩:=singular
  let V:=ChiralActive Y ξ η
  have ini:activeChiralVertex Y ξ η (.inl i):=by
    simp only [regularEdge,not_and_or,not_ne_iff] at R
    exact ⟨.inr j,R⟩
  let v₀:V:=⟨.inl i,ini⟩
  let next(v:V):V:=⟨(chiral_active_outgoing H ny nt nx nz v.property).choose,
    (chiral_active_outgoing H ny nt nx nz v.property).choose_spec.2⟩
  have arrow(v:V):chiralArrow Y ξ η v.val (next v).val:=
    (chiral_active_outgoing H ny nt nx nz v.property).choose_spec.1
  let g(n:ℕ):V:=next^[n] v₀
  have step(n:ℕ):g (n+1)=next (g n):=by simp [g,Function.iterate_succ_apply']
  have labelsExist(n:ℕ):∃a:Fin 4,vertexValue ξ η (g (n+1)).val=
      vertexValue ξ η (g n).val*(Y a)⁻¹:=by
    rw [step]
    exact actual_chiral_arrow_label ny (arrow (g n))
  let lab(n:ℕ):Fin 4:=(labelsExist n).choose
  have labEq(n:ℕ):vertexValue ξ η (g (n+1)).val=vertexValue ξ η (g n).val*(Y (lab n))⁻¹:=
    (labelsExist n).choose_spec
  have size:Fintype.card V≤2*Fintype.card J:=by
    have Q:=Fintype.card_le_of_injective (fun v:V=>v.val) Subtype.val_injective
    simpa [Fintype.card_sum,two_mul] using Q
  let f(a:Fin (Fintype.card V+1)):V:=g a.val
  have noninj:¬Function.Injective f:=by
    intro inj
    have C:=Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at C;omega
  have repeatPair:∃a b:Fin (Fintype.card V+1),a≠b∧f a=f b:=by
    by_contra! Z;apply noninj
    intro a b E;by_contra H;exact Z a b H E
  obtain ⟨a,b,neq,E⟩:=repeatPair
  have ab:a.val≠b.val:=fun H=>neq (Fin.ext H)
  have length:∃p q:ℕ,p<q∧q≤Fintype.card V∧g p=g q:=by
    rcases lt_or_gt_of_ne ab with D|D
    · exact ⟨a.val,b.val,D,by omega,E⟩
    · exact ⟨b.val,a.val,D,by omega,E.symm⟩
  obtain ⟨p,q,P,Q,eq⟩:=length
  let l:=q-p
  have lp:0<l:=Nat.sub_pos_of_lt P
  have recurrence(m:ℕ):vertexValue ξ η (g (p+m)).val=
      vertexValue ξ η (g p).val*(∏n∈range m,(Y (lab (p+n)))⁻¹):=by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [show p+(m+1)=p+m+1 by omega,labEq,ih,prod_range_succ,mul_assoc]
  have R:=recurrence l
  rw [show p+l=q by omega,←eq] at R
  have G:vertexValue ξ η (g p).val≠0:=by
    rcases (g p).val with i|j
    · exact nx i
    · exact nz j
  have product:(∏n∈range l,(Y (lab (p+n)))⁻¹)=1:=by
    apply mul_left_cancel₀ G
    rw [←R,mul_one]
  have T:(∏n∈range l,Y (lab (p+n)))=1:=by
    rw [prod_inv_distrib] at product
    exact inv_eq_one.mp product
  exact ⟨l,lp,by dsimp [l];omega,fun n=>lab (p+n),T⟩

#print axioms finite_chiral_cycle_word
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
