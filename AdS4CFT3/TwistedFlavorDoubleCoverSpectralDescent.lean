import AdS4CFT3.TwistedFlavorDoubleCoverFixedSector
/-! # Squaring the two Weyl spectra is faithful on the order-two fixed locus
Square-root choices and the order of both sheets disappear after the
original independent node Weyl quotients. We prove the corresponding
bi-uniqueness on actual regular support, not merely a root count. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical
def lowerSpectrum {m:ℕ}(z:Point m):Set ℂ:=Set.range (z∘low)
def upperSpectrum {m:ℕ}(z:Point m):Set ℂ:=Set.range (z∘high)

private theorem perm_spectrum {m:ℕ}(x:Fin m→ℂ)(g:Equiv.Perm (Fin m)):Set.range (x∘g)=Set.range x:=by
  ext w;constructor
  · rintro ⟨i,e⟩;exact ⟨g i,e⟩
  · rintro ⟨i,e⟩;refine ⟨g.symm i,?_⟩;simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e

theorem actual_spectra_from_support {m:ℕ}{z t:Point m}(h:supportOrbit z=supportOrbit t):
    lowerSpectrum z=lowerSpectrum t ∧ upperSpectrum z=upperSpectrum t:=by
  have s:=support_self t;rw [←h] at s;obtain ⟨g,e⟩:=s
  change act g z=t at e;rw [←e]
  exact ⟨(perm_spectrum _ g.1).symm,(perm_spectrum _ g.2).symm⟩

private theorem relabel_spectrum {m:ℕ}(x y:Fin m→ℂ)(inj:Function.Injective y)(s:Set.range x=Set.range y):
    ∃g:Equiv.Perm (Fin m),∀i,x (g i)=y i:=by
  classical
  have e(i:Fin m):∃j,x j=y i:=by have m:y i∈Set.range y:=⟨i,rfl⟩;rwa [←s] at m
  choose f eq using e
  have fi:Function.Injective f:=by intro i j h;exact inj ((eq i).symm.trans ((congrArg x h).trans (eq j)))
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.surjective_of_injective fi⟩,eq⟩

theorem support_from_actual_spectra {m:ℕ}{z t:Point m}(sep:separated t)
    (L:lowerSpectrum z=lowerSpectrum t)(H:upperSpectrum z=upperSpectrum t):
    supportOrbit z=supportOrbit t:=by
  obtain ⟨g,e⟩:=relabel_spectrum (z∘low) (t∘low) sep.1 L
  obtain ⟨h,f⟩:=relabel_spectrum (z∘high) (t∘high) sep.2 H
  have E:act (g,h) z=t:=by funext u;cases u with
                         | inl i=>exact e i
                         | inr j=>exact f j
  rw [←E,support_act]

theorem square_spectrum {m:ℕ}(x:Fin m→ℂ)(w:ℂ):
    w∈Set.range (sheets x) ↔ w^2∈Set.range (fun i=>x i^2):=by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · exact ⟨j,by simp only [sheets,Fin.addCases_left]⟩
    · exact ⟨j,by simp only [sheets,Fin.addCases_right,neg_sq]⟩
  · rintro ⟨i,e⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with v|v
    · exact ⟨i.castAdd m,by simp only [sheets,Fin.addCases_left,v]⟩
    · exact ⟨i.natAdd m,by simp only [sheets,Fin.addCases_right,v,neg_neg]⟩

theorem ranges_iff {m:ℕ}(x y:Fin m→ℂ):
    Set.range (sheets x)=Set.range (sheets y) ↔ Set.range (fun i=>x i^2)=Set.range (fun i=>y i^2):=by
  constructor
  · intro h;ext w
    obtain ⟨a,eq⟩:=IsAlgClosed.exists_pow_nat_eq w (by norm_num:0<2)
    rw [←eq,←square_spectrum,←square_spectrum,h]
  · intro h;ext w;rw [square_spectrum,square_spectrum,h]

theorem equivalent_cover_implies_equivalent_square {m:ℕ}{z t:Point m}(sep:separated (squarePoint t))
    (eq:supportOrbit (liftPoint z)=supportOrbit (liftPoint t)):
    supportOrbit (squarePoint z)=supportOrbit (squarePoint t):=by
  obtain ⟨l,h⟩:=actual_spectra_from_support eq
  exact support_from_actual_spectra sep ((ranges_iff (z∘low) (t∘low)).mp l) ((ranges_iff (z∘high) (t∘high)).mp h)
theorem equivalent_square_implies_equivalent_cover {m:ℕ}{z t:Point m}(sep:separated (liftPoint t))
    (eq:supportOrbit (squarePoint z)=supportOrbit (squarePoint t)):
    supportOrbit (liftPoint z)=supportOrbit (liftPoint t):=by
  obtain ⟨l,h⟩:=actual_spectra_from_support eq
  exact support_from_actual_spectra sep ((ranges_iff (z∘low) (t∘low)).mpr l) ((ranges_iff (z∘high) (t∘high)).mpr h)

theorem every_weighted_rep {n k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)
    {o:Orbit n k τ Y}{z:Point n}(eq:o.val=supportOrbit z):
    (∀u,fourRows k τ Y z u=1) ∧ fourHandle k τ Y z=weight o ∧ fourHandle k τ Y z≠0 ∧
    (∀u,z u≠0) ∧ regularFour Y z ∧ separated z:=by
  have mem:=support_self z;rw [←eq,(rep_spec o).2.2] at mem;obtain ⟨g,e⟩:=mem
  change act g (rep o)=z at e
  have sol(u:Cartan n):fourRows k τ Y z u=1:=by rw [←e,rows_weyl];exact (rep_spec o).1 _
  have w:fourHandle k τ Y z=weight o:=by rw [←e,full_handle_weyl];rfl
  have h:fourHandle k τ Y z≠0:=w ▸ (rep_spec o).2.1
  have data:=true_domain hk yn sol h
  exact ⟨sol,w,h,data.1,data.2.1,data.2.2.1⟩

theorem single_valued_descent {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)
    {q:Fixed m k τ Y}{o t:Orbit m k τ (squareY Y)}(d:Descends q o)(e:Descends q t):o=t:=by
  obtain ⟨a,qa,oa⟩:=d;obtain ⟨b,qb,tb⟩:=e
  have sep:separated (squarePoint b):=(every_weighted_rep hk (fun i=>pow_ne_zero _ (yn i)) tb).2.2.2.2.2
  exact Subtype.ext (oa.trans ((equivalent_cover_implies_equivalent_square sep (qa.symm.trans qb)).trans tb.symm))

theorem single_valued_ascent {m k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀a,Y a≠0)
    {q r:Fixed m k τ Y}{o:Orbit m k τ (squareY Y)}(d:Descends q o)(e:Descends r o):q=r:=by
  obtain ⟨a,qa,oa⟩:=d;obtain ⟨b,rb,ob⟩:=e
  have sep:separated (liftPoint b):=(every_weighted_rep (by omega:0<2*k) yn rb).2.2.2.2.2
  exact Subtype.ext (Subtype.ext (qa.trans ((equivalent_square_implies_equivalent_cover sep (oa.symm.trans ob)).trans rb.symm)))

#print axioms single_valued_ascent
#print axioms single_valued_descent
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

