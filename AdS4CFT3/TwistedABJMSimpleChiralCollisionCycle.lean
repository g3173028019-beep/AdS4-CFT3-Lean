import AdS4CFT3.TwistedABJMPrincipalCycleWinding
/-! # Genuine simple directed chiral cycles with actual vertex labels
The previous closed-word obstruction records only flavor counts.
Here a minimal positive repetition along a directed active
path produces an actual simple closed collision cycle, retaining
its finite lower/upper gauge labels and all arrows. The
orientation-aware flavor assignment distinguishes numerator
labels 2,3 from denominator labels 0,1. The cycle bound is
still 2N, and every actual arrow relation is preserved. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {J:Type*}[Fintype J][DecidableEq J]

def chiralFlavorOrientation(v:J⊕J)(a:Fin 4):Prop:=
  match v with
  | .inl _=>2≤a.val
  | .inr _=>a.val<2

theorem actual_chiral_arrow_oriented_label {Y:Flavors}(ny:∀a,Y a≠0){ξ η:J→ℂ}{v w:J⊕J}
    (H:chiralArrow Y ξ η v w):
    ∃a:Fin 4,chiralFlavorOrientation v a∧vertexValue ξ η w=vertexValue ξ η v*(Y a)⁻¹:=by
  rcases v with i|j<;>rcases w with i'|j'
  · exact False.elim H
  · rcases mul_eq_zero.mp H with H|H
    · refine ⟨2,by change 2≤(2:Fin 4).val;decide,?_⟩
      change η j'=ξ i*(Y 2)⁻¹
      rw [sub_eq_zero.mp H];field_simp [ny 2]
    · refine ⟨3,by change 2≤(3:Fin 4).val;decide,?_⟩
      change η j'=ξ i*(Y 3)⁻¹
      rw [sub_eq_zero.mp H];field_simp [ny 3]
  · rcases mul_eq_zero.mp H with H|H
    · refine ⟨0,by change (0:Fin 4).val<2;decide,?_⟩
      change ξ i'=η j*(Y 0)⁻¹
      rw [←sub_eq_zero.mp H,mul_right_comm,mul_inv_cancel₀ (ny 0),one_mul]
    · refine ⟨1,by change (1:Fin 4).val<2;decide,?_⟩
      change ξ i'=η j*(Y 1)⁻¹
      rw [←sub_eq_zero.mp H,mul_right_comm,mul_inv_cancel₀ (ny 1),one_mul]
  · exact False.elim H

structure SimpleChiralCycle(Y:Flavors)(ξ η:J→ℂ)(l:ℕ) where
  v:ℕ→J⊕J
  label:ℕ→Fin 4
  positive:0<l
  bounded:l≤2*Fintype.card J
  closed:v l=v 0
  simple:∀i j:ℕ,i<l→j<l→v i=v j→i=j
  arrow:∀i<l,chiralArrow Y ξ η (v i) (v (i+1))
  orientation:∀i<l,chiralFlavorOrientation (v i) (label i)
  valueStep:∀i<l,vertexValue ξ η (v (i+1))=vertexValue ξ η (v i)*(Y (label i))⁻¹

theorem every_finite_chiral_singularity_has_simple_cycle {Y:Flavors}{ξ η:J→ℂ}{k:ℕ}{τ:ℂ}
    (H:LimitRows (Y:=Y) ξ η k τ)(ny:∀a,Y a≠0)(nt:τ≠0)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0)(singular:∃i j,¬regularEdge Y (ξ i) (η j)):
    ∃l:ℕ,Nonempty (SimpleChiralCycle Y ξ η l):=by
  obtain ⟨i,j,R⟩:=singular
  let V:=ChiralActive Y ξ η
  have ini:activeChiralVertex Y ξ η (.inl i):=by
    simp only [regularEdge,not_and_or,not_ne_iff] at R
    exact ⟨.inr j,R⟩
  let v₀:V:=⟨.inl i,ini⟩
  let next(v:V):V:=⟨(chiral_active_outgoing H ny nt nx nz v.property).choose,
    (chiral_active_outgoing H ny nt nx nz v.property).choose_spec.2⟩
  let g(n:ℕ):V:=next^[n] v₀
  have step(n:ℕ):g (n+1)=next (g n):=by simp [g,Function.iterate_succ_apply']
  have arrow(n:ℕ):chiralArrow Y ξ η (g n).val (g (n+1)).val:=by
    rw [step]
    exact (chiral_active_outgoing H ny nt nx nz (g n).property).choose_spec.1
  have size:Fintype.card V≤2*Fintype.card J:=by
    have T:=Fintype.card_le_of_injective (fun v:V=>v.val) Subtype.val_injective
    simpa [Fintype.card_sum,two_mul] using T
  let f(a:Fin (Fintype.card V+1)):V:=g a.val
  have ni:¬Function.Injective f:=by
    intro inj
    have T:=Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at T;omega
  have rp:∃a b:Fin (Fintype.card V+1),a≠b∧f a=f b:=by
    by_contra! R
    exact ni (fun a b e=>by by_contra ne;exact R a b ne e)
  obtain ⟨a,b,ne,E⟩:=rp
  have dn:a.val≠b.val:=fun e=>ne (Fin.ext e)
  have P:∃p q:ℕ,p<q∧q≤Fintype.card V∧g p=g q:=by
    rcases lt_or_gt_of_ne dn with H|H
    · exact ⟨a.val,b.val,H,by omega,E⟩
    · exact ⟨b.val,a.val,H,by omega,E.symm⟩
  obtain ⟨p,q,hp,hq,Eq⟩:=P
  let W(l:ℕ):Prop:=0<l∧∃s:ℕ,g (s+l)=g s
  have ex:∃l,W l:=⟨q-p,Nat.sub_pos_of_lt hp,p,by rw [show p+(q-p)=q by omega];exact Eq.symm⟩
  let l:=Nat.find ex
  obtain ⟨lp,s,close⟩:=Nat.find_spec ex
  have lb:l≤2*Fintype.card J:=(Nat.find_min' ex (show W (q-p) from
    ⟨Nat.sub_pos_of_lt hp,p,by rw [show p+(q-p)=q by omega];exact Eq.symm⟩)).trans
      ((Nat.sub_le _ _).trans (hq.trans size))
  let v(n:ℕ):J⊕J:=(g (s+n)).val
  have va(n:ℕ):chiralArrow Y ξ η (v n) (v (n+1)):=by
    unfold v
    rw [show s+(n+1)=s+n+1 by omega]
    exact arrow (s+n)
  choose lab orient val using fun n=>actual_chiral_arrow_oriented_label ny (va n)
  refine ⟨l,⟨⟨v,lab,lp,lb,congrArg Subtype.val close,?_,fun n _=>va n,
    fun n _=>orient n,fun n _=>val n⟩⟩⟩
  intro i j hi hj eq
  by_contra ne
  have E':g (s+i)=g (s+j):=Subtype.ext eq
  rcases lt_or_gt_of_ne ne with lt|lt
  · have small:W (j-i):=⟨Nat.sub_pos_of_lt lt,s+i,by rw [show s+i+(j-i)=s+j by omega];exact E'.symm⟩
    exact (not_le_of_gt (by omega:j-i<l)) (Nat.find_min' ex small)
  · have small:W (i-j):=⟨Nat.sub_pos_of_lt lt,s+j,by rw [show s+j+(i-j)=s+i by omega];exact E'⟩
    exact (not_le_of_gt (by omega:i-j<l)) (Nat.find_min' ex small)

theorem SimpleChiralCycle.word_product {Y:Flavors}{ξ η:J→ℂ}{l:ℕ}
    (C:SimpleChiralCycle Y ξ η l)(nx:∀i,ξ i≠0)(nz:∀j,η j≠0):
    ∏n∈range l,Y (C.label n)=1:=by
  have V:∀m≤l,vertexValue ξ η (C.v m)=vertexValue ξ η (C.v 0)*(∏n∈range m,(Y (C.label n))⁻¹):=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      intro H
      rw [C.valueStep m (by omega),ih (by omega),prod_range_succ,mul_assoc]
  have R:=V l le_rfl
  rw [C.closed] at R
  have nz':vertexValue ξ η (C.v 0)≠0:=by
    rcases C.v 0 with i|j
    · exact nx i
    · exact nz j
  have E:(∏n∈range l,(Y (C.label n))⁻¹)=1:=by
    apply mul_left_cancel₀ nz'
    rw [←R,mul_one]
  rw [prod_inv_distrib] at E
  exact inv_eq_one.mp E

#print axioms every_finite_chiral_singularity_has_simple_cycle
#print axioms SimpleChiralCycle.word_product
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
