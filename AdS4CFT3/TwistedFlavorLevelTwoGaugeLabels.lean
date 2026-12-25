import AdS4CFT3.TwistedFlavorLevelTwoRegularPacking
/-! # Unique Weyl ordering by the two physical half-row signs
Every active Weyl orbit at N=k=2 in the equal chamber has precisely
one ordering in which each node has signs (+,−). The ordering is
intrinsic to the rational equations; complex coordinate ordering is
never imposed. Thus the finite spectral labels count genuine Weyl
vacua rather than labeled Cartan roots. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover
open AdS4CFT3.Twisted.FaedoSphere

def lowSignAt (z:Point 2)(i:Fin 2):ℂ:=z (low i)*∏j:Fin 2,halfEdge (z (low i)) (z (high j))
def highSignAt (z:Point 2)(j:Fin 2):ℂ:=z (high j)*∏i:Fin 2,halfEdge (z (low i)) (z (high j))
theorem low_at (z:Point 2)(i:Fin 2):lowSignAt z i=lowerSign (z (low i)) (z (high 0)) (z (high 1)):=by
  unfold lowSignAt lowerSign;rw [Fin.prod_univ_two];ring
theorem high_at (z:Point 2)(j:Fin 2):highSignAt z j=upperSign (z (low 0)) (z (low 1)) (z (high j)):=by
  unfold highSignAt upperSign;rw [Fin.prod_univ_two];ring

theorem low_sort (g:Weyl 2)(z:Point 2)(i:Fin 2):lowSignAt (act g z) i=lowSignAt z (g.1 i):=by
  change z (low (g.1 i))*(∏j:Fin 2,halfEdge (z (low (g.1 i))) (z (high (g.2 j))))=_
  rw [Equiv.prod_comp g.2 (fun j=>halfEdge (z (low (g.1 i))) (z (high j)))];rfl
theorem high_sort (g:Weyl 2)(z:Point 2)(j:Fin 2):highSignAt (act g z) j=highSignAt z (g.2 j):=by
  change z (high (g.2 j))*(∏i:Fin 2,halfEdge (z (low (g.1 i))) (z (high (g.2 j))))=_
  rw [Equiv.prod_comp g.1 (fun i=>halfEdge (z (low i)) (z (high (g.2 j))))];rfl

private theorem arrange_two (f:Fin 2→ℂ)(sq0:f 0^2=1)(pair:f 1= -f 0):
    ∃g:Equiv.Perm (Fin 2),f (g 0)=1 ∧ f (g 1)= -1:=by
  have p:f 0^2=(1:ℂ)^2:=by simpa using sq0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with e|e
  · exact ⟨Equiv.refl _,e,by change f 1= -1;rw [pair,e]⟩
  · refine ⟨Equiv.swap 0 1,?_,?_⟩
    · rw [Equiv.swap_apply_left,pair,e,neg_neg]
    · rw [Equiv.swap_apply_right,e]

theorem unpack_two (v:Point 2):pack (v (low 0)) (v (low 1)) (v (high 0)) (v (high 1))=v:=by
  funext i;cases i with
  | inl j=>fin_cases j <;>rfl
  | inr j=>fin_cases j <;>rfl

theorem every_orbit_has_sorted_labels (o:Orbit 2 2 1 equalFlavors):
    ∃a A b B:ℂ,Oriented a A b B ∧ o.val=supportOrbit (pack a A b B):=by
  let v:=rep o
  have raw:=original_root_sign_data (rep_spec o).1 (rep_spec o).2.1
  have ch:=only_split_signs raw
  obtain ⟨l,lp,lm⟩:=arrange_two (lowSignAt v) (by rw [low_at];exact raw.ls) (by rw [low_at,low_at];exact ch.1)
  obtain ⟨h,hp,hm⟩:=arrange_two (highSignAt v) (by rw [high_at];exact raw.us) (by rw [high_at,high_at];exact ch.2.1)
  let g:Weyl 2:=(l,h)
  let w:=act g v
  have sol(u:Cartan 2):fourRows 2 1 equalFlavors w u=1:=by dsimp [w];rw [rows_weyl];exact (rep_spec o).1 _
  have nz:fourHandle 2 1 equalFlavors w≠0:=by dsimp [w];rw [full_handle_weyl];exact (rep_spec o).2.1
  have chW:=original_root_sign_data sol nz
  have lo0:= (low_at w 0).symm.trans ((low_sort g v 0).trans lp)
  have lo1:= (low_at w 1).symm.trans ((low_sort g v 1).trans lm)
  have hi0:= (high_at w 0).symm.trans ((high_sort g v 0).trans hp)
  have hi1:= (high_at w 1).symm.trans ((high_sort g v 1).trans hm)
  dsimp only at chW;rw [lo0,lo1,hi0,hi1] at chW
  refine ⟨_,_,_,_,chW,?_⟩;rw [unpack_two];exact (rep_spec o).2.2.trans (support_act g v).symm

private theorem oriented_perm_id {f h:Fin 2→ℂ}(g:Equiv.Perm (Fin 2))(link:∀i,h i=f (g i))
    (f0:f 0=1)(f1:f 1= -1)(h0:h 0=1):g=Equiv.refl _:=by
  have gz:g 0=0:=by
    by_contra ne
    have one:g 0=1:=by have b:=(g 0).isLt;omega
    have e:=link 0;rw [h0,one,f1] at e;norm_num at e
  have go:g 1=1:=by
    by_contra ne
    have z:g 1=0:=by have b:=(g 1).isLt;omega
    exact (by decide:(1:Fin 2)≠0) (g.injective (z.trans gz.symm))
  apply Equiv.ext;intro i;fin_cases i;exact gz;exact go

theorem sorted_labels_unique {a A b B x X y Y:ℂ}(s:Oriented a A b B)(t:Oriented x X y Y)
    (eq:supportOrbit (pack a A b B)=supportOrbit (pack x X y Y)):
    a=x ∧ A=X ∧ b=y ∧ B=Y:=by
  let u:=pack a A b B;let v:=pack x X y Y
  have own:=support_self u;rw [show supportOrbit u=supportOrbit v from eq] at own
  obtain ⟨g,E⟩:=own;change act g v=u at E
  obtain ⟨ul,_,uh,_⟩:=true_oriented_signs s
  obtain ⟨vl,vL,vh,vH⟩:=true_oriented_signs t
  have L:=oriented_perm_id (f:=lowSignAt v) (h:=lowSignAt u) g.1
    (fun i=>E ▸ low_sort g v i) (by rw [low_at];exact vl) (by rw [low_at];exact vL) (by rw [low_at];exact ul)
  have H:=oriented_perm_id (f:=highSignAt v) (h:=highSignAt u) g.2
    (fun i=>E ▸ high_sort g v i) (by rw [high_at];exact vh) (by rw [high_at];exact vH) (by rw [high_at];exact uh)
  have same:v=u:=by
    funext i;cases i with
    | inl j=>have q:=congrFun E (low j);change v (low (g.1 j))=u (low j) at q;rw [L] at q;exact q
    | inr j=>have q:=congrFun E (high j);change v (high (g.2 j))=u (high j) at q;rw [H] at q;exact q
  exact ⟨congrFun same.symm (low 0),congrFun same.symm (low 1),congrFun same.symm (high 0),congrFun same.symm (high 1)⟩

#print axioms every_orbit_has_sorted_labels
#print axioms sorted_labels_unique
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
