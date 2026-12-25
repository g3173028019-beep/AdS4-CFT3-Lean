import AdS4CFT3.TwistedFlavorLevelTwoRegularPacking
/-! # Four free spectral labels and one fixed label, without multiplicity guesses
The two independent nonzero complex square roots give four distinct
sign pairs. The quadratic chart is inverted on the uniquely physically
ordered tuples; its exceptional root is disjoint, not a hidden limit
of a free chart label. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
open Complex Finset Set Abelian Physical DoubleCover

def signedSquare (p:Bool)(r:ℂ):ℂ:=if p then r else -r
theorem signed_sq (p:Bool)(r:ℂ):(signedSquare p r)^2=r^2:=by cases p <;>simp [signedSquare]
theorem signed_exhausts {r t:ℂ}(e:t^2=r^2):∃p:Bool,signedSquare p r=t:=by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with yes|no
  · exact ⟨true,yes.symm⟩
  · exact ⟨false,no.symm⟩
theorem sign_unique {r:ℂ}(n:r≠0){p q:Bool}(e:signedSquare p r=signedSquare q r):p=q:=by
  cases p <;>cases q
  · rfl
  · change -r=r at e;exfalso;apply n;linear_combination -e/2
  · change r= -r at e;exfalso;apply n;linear_combination e/2
  · rfl

def dCode (p:Bool):ℂ:=signedSquare p (sheetRoot (-3))-1
theorem d_code_eqn (p:Bool):(dCode p)^2+2*dCode p+4=0:=by
  unfold dCode;have h:=(signed_sq p (sheetRoot (-3))).trans (sheet_root_sq (-3));linear_combination h
def freeCode (p:Bool×Bool):Free:=
  ⟨dCode p.1,signedSquare p.2 (sheetRoot ((dCode p.1)^2-4)),d_code_eqn p.1,
    (signed_sq _ _).trans (sheet_root_sq _)⟩

theorem free_ext {c r:Free}(d:c.d=r.d)(x:c.x=r.x):c=r:=by
  cases c;cases r;cases d;cases x;rfl

theorem free_codes_bijective :Function.Bijective freeCode:=by
  constructor
  · rintro ⟨p,q⟩ ⟨r,t⟩ eq
    have h:=congrArg Free.d eq
    have hn:sheetRoot (-3)≠0:=by intro z;have e:=sheet_root_sq (-3);rw [z] at e;norm_num at e
    have first:p=r:=by apply sign_unique hn;change dCode p=dCode r at h;unfold dCode at h;linear_combination h
    subst r
    have x:=congrArg Free.x eq
    have ne:sheetRoot ((dCode p)^2-4)≠0:=by
      intro z;apply (spectral_complement (freeCode (p,q))).2.2.1
      change signedSquare q (sheetRoot ((dCode p)^2-4))=0;rw [z];cases q <;>simp [signedSquare]
    have second:q=t:=sign_unique ne x
    rw [second]
  · intro f
    have e:(f.d+1)^2=sheetRoot (-3)^2:=by rw [sheet_root_sq];linear_combination f.quad
    obtain ⟨p,dp⟩:=signed_exhausts e
    have d:dCode p=f.d:=by unfold dCode;linear_combination dp
    have y:f.x^2=sheetRoot ((dCode p)^2-4)^2:=by rw [sheet_root_sq,d,f.gap]
    obtain ⟨q,xq⟩:=signed_exhausts y
    exact ⟨(p,q),free_ext d xq⟩

@[ext] structure Sorted where
  a:ℂ
  A:ℂ
  b:ℂ
  B:ℂ
  valid:Oriented a A b B

def fixedSorted :Sorted:=⟨1,-1,1,-1,by constructor <;>norm_num [Row]⟩
def freeSorted (c:Free):Sorted:=⟨c.a,c.A,c.b,c.B,spectral_realizes_signed c⟩
def orderedCode :Option (Bool×Bool)→Sorted
  | none=>fixedSorted
  | some p=>freeSorted (freeCode p)

theorem fixed_ne_free (c:Free):fixedSorted≠freeSorted c:=by
  intro e
  have d: (2:ℂ)=c.d:=by calc _=fixedSorted.a-fixedSorted.A:=by norm_num [fixedSorted]
                               _=(freeSorted c).a-(freeSorted c).A:=by rw [e]
                               _=_:=(free_coordinates c).2.2.1
  have q:=c.quad;rw [←d] at q;norm_num at q

theorem free_sorted_injective :Function.Injective freeSorted:=by
  intro c t e
  have ea:=congrArg Sorted.a e
  have eA:=congrArg Sorted.A e
  change c.a=t.a at ea;change c.A=t.A at eA
  have f:=free_coordinates c;have g:=free_coordinates t
  exact free_ext (by rw [←f.2.2.1,←g.2.2.1,ea,eA]) (by rw [←f.2.2.2.2.1,←g.2.2.2.2.1,ea,eA])

theorem ordered_codes_bijective :Function.Bijective orderedCode:=by
  constructor
  · intro a b eq
    cases a with
    | none=>cases b with
            | none=>rfl
            | some t=>exact False.elim (fixed_ne_free _ eq)
    | some p=>cases b with
              | none=>exact False.elim (fixed_ne_free _ eq.symm)
              | some t=>exact congrArg some (free_codes_bijective.1 (free_sorted_injective eq))
  · intro s
    rcases oriented_fixed_or_two_branches s.valid with f|f
    · exact ⟨none,Sorted.ext f.1.symm f.2.1.symm f.2.2.1.symm f.2.2.2.symm⟩
    · let c:Free:=⟨s.a-s.A,s.a+s.A,by linear_combination f.1,(oriented_moments s.valid).xs⟩
      have E:c.e=s.b-s.B:=f.2.1.symm
      have T:c.t=s.b+s.B:=by
        unfold Free.t;rw [E];apply (div_eq_iff (sub_ne_zero.mpr s.valid.tep)).mpr
        change I*(s.a+s.A)*(s.a-s.A)=(s.b+s.B)*(s.b-s.B)
        linear_combination I*f.2.2.2.2-((s.b+s.B)*(s.b-s.B))*I_sq
      obtain ⟨p,h⟩:=free_codes_bijective.2 c
      refine ⟨some p,?_⟩
      change freeSorted (freeCode p)=s;rw [h]
      apply Sorted.ext
      · change ((s.a+s.A)+(s.a-s.A))/2=s.a;ring
      · change ((s.a+s.A)-(s.a-s.A))/2=s.A;ring
      · change (c.t+c.e)/2=s.b;rw [T,E];ring
      · change (c.t-c.e)/2=s.B;rw [T,E];ring

#print axioms free_codes_bijective
#print axioms ordered_codes_bijective
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.LevelTwo
