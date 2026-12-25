import AdS4CFT3.TwistedChamberSharp
import AdS4CFT3.TwistedChamberComplement
/-! # At most one physical k=1 Bethe orbit in the principal angular chamber
Separate integer labels in each gauge group are forced by global branch
injectivity (transposing two equal labels would give identical coordinates).
At level one all N label slots must be used. Independent sorting of the two
gauge tuples yields one fixed, complementary label vector. No assertion of
existence for arbitrary N, or of exclusivity outside the chamber. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Finset
private theorem swap_fixed {α:Type*}[DecidableEq α]{β:Type*}(f:α→β){i j:α}(h:f i=f j)(v:α):
    f (Equiv.swap i j v)=f v:=by
  by_cases hi:v=i
  · subst v;rw [Equiv.swap_apply_left,h]
  by_cases hj:v=j
  · subst v;rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
theorem labels_inj_of_fix {N:ℕ}{w:Point N}{n:Cartan N→ℤ}(sep:separated w)
    (fix:∀g:Weyl N,n∘wCoord g=n→act g w=w):
    Function.Injective (n∘low) ∧ Function.Injective (n∘high):=by
  constructor
  · intro i j e
    let g:Weyl N:=(Equiv.swap i j,Equiv.refl _)
    have l:n∘wCoord g=n:=by
      funext u;cases u with
      | inl a=>exact swap_fixed (n∘low) e a
      | inr a=>rfl
    have E:=congrFun (fix g l) (low i)
    change w (low (Equiv.swap i j i))=w (low i) at E
    rw [Equiv.swap_apply_left] at E;exact (sep.1 E).symm
  · intro i j e
    let g:Weyl N:=(Equiv.refl _,Equiv.swap i j)
    have l:n∘wCoord g=n:=by
      funext u;cases u with
      | inr a=>exact swap_fixed (n∘high) e a
      | inl a=>rfl
    have E:=congrFun (fix g l) (high i)
    change w (high (Equiv.swap i j i))=w (high i) at E
    rw [Equiv.swap_apply_left] at E;exact (sep.2 E).symm
theorem separated_labels {N k:ℕ}(hk:0<k){w:Point N}{n:Cartan N→ℤ}(hw:chamber w)(hn:label k w n)(sep:separated w):
    Function.Injective (n∘low) ∧ Function.Injective (n∘high):=by
  apply labels_inj_of_fix sep
  intro g H;have J:=label_act hn g;rw [H] at J
  exact unique_with_label hk (chamber_act hw g) hw J hn
def canonical {N:ℕ}(u:Cartan N):ℤ:=match u with
  | .inl i=> -((i:ℕ):ℤ)
  | .inr j=> -((j.rev:ℕ):ℤ)
theorem canonical_complementary (N:ℕ):complementary 1 (@canonical N):=by
  intro i;change -((i:ℕ):ℤ) + -((i.rev:ℕ):ℤ)=1-(N:ℤ)
  rw [Fin.val_rev];omega
private theorem sort_tuple {N:ℕ}(n:Fin N→ℤ)(inj:Function.Injective n)(b:∀i,-(N:ℤ)<n i ∧ n i≤0):
    ∃p:Equiv.Perm (Fin N),∀i,n (p i)= -((i:ℕ):ℤ):=by
  let f (i:Fin N):Fin N:=⟨(-n i).toNat,by obtain ⟨_,_⟩:=b i;omega⟩
  have fi:Function.Injective f:=by
    intro a c e;apply inj;have E:=congrArg Fin.val e
    change (-n a).toNat=(-n c).toNat at E;have :=(b a).2;have :=(b c).2;omega
  let p:Equiv.Perm (Fin N):=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi,rfl⟩)
  refine ⟨p.symm,?_⟩;intro i;have E:=congrArg Fin.val (p.apply_symm_apply i)
  change (-n (p.symm i)).toNat=(i:ℕ) at E;have :=(b (p.symm i)).2;omega
theorem canonical_label_sort {N:ℕ}{n:Cartan N→ℤ}(sl:Function.Injective (n∘low))(sh:Function.Injective (n∘high))
    (range:∀u,-(N:ℤ)<n u ∧ n u≤0):∃g:Weyl N,n∘wCoord g=canonical:=by
  obtain ⟨p,lp⟩:=sort_tuple (n∘low) sl (fun i=>range (low i))
  obtain ⟨q,lq⟩:=sort_tuple (n∘high) sh (fun i=>range (high i))
  let g:Weyl N:=(p,Fin.revPerm.trans q)
  have H:n∘wCoord g=canonical:=by
    funext u;cases u with
    | inl i=>exact lp i
    | inr j=>exact lq j.rev
  exact ⟨g,H⟩
theorem canonicalize {N:ℕ}{w:Point N}(hw:chamber w)(c:physicalChart w)(sol:hol w∈solutionSet N 1)(sep:separated w):
    ∃g:Weyl N,label 1 (act g w) canonical:=by
  obtain ⟨n,hn⟩:=(exponentiation_iff 1 hw).mp sol
  obtain ⟨sl,sh⟩:=separated_labels (by decide:0<1) hw hn sep
  obtain ⟨g,H⟩:=canonical_label_sort sl sh (level_one_band hw c hn)
  refine ⟨g,?_⟩;have J:=label_act hn g;rw [H] at J;exact J
theorem at_most_one_orbit {N:ℕ}{a b:Point N}(ha:chamber a)(ca:physicalChart a)(sa:hol a∈solutionSet N 1)(pa:separated a)
    (hb:chamber b)(cb:physicalChart b)(sb:hol b∈solutionSet N 1)(pb:separated b):
    ∃g h:Weyl N,act g a=act h b:=by
  obtain ⟨g,lg⟩:=canonicalize ha ca sa pa
  obtain ⟨h,lh⟩:=canonicalize hb cb sb pb
  exact ⟨g,h,unique_with_label (by decide) (chamber_act ha g) (chamber_act hb h) lg lh⟩
theorem paired_representative {N:ℕ}{w:Point N}(hw:chamber w)(c:physicalChart w)(sol:hol w∈solutionSet N 1)(sep:separated w):
    ∃g:Weyl N,hol (act g w)=paired (fun i=>hol (act g w) (low i)):=by
  obtain ⟨g,hn⟩:=canonicalize hw c sol sep;exact ⟨g,forced_pairing (by decide) (chamber_act hw g) hn (canonical_complementary N)⟩
#print axioms at_most_one_orbit
#print axioms paired_representative
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber

