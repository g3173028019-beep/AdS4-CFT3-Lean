import AdS4CFT3.SevenDiracOrbifold
/-! Genuine spinor fields on the lens: the associated orbit bundle and
its sections from equivariant polynomial fields. The covering action on
the sphere and the Clifford spin lift on the fiber are the pre-existing
geometric ones. At other integer twists this is the character-twisted
bundle; genuine alternative spin structures require the admissible sign. -/
noncomputable section
namespace AdS4CFT3.LensSpinorSections
open ABJM Gravity HopfClifford HopfSpinCover SphereSpinConnection SphereKillingCurrent
open SevenSpinPolynomials SevenDiracOrbifold SpinorFischerSplit
local instance : MulAction Circle SevenSphere:=inferInstanceAs (MulAction (Metric.sphere (0:ℂ) 1) (Metric.sphere (0:Transverse) 1))

theorem twist_one (t:ℤ) (v:Spinor):twisted t 1 v=v:=by simp [twisted,spinLift_one]
theorem twist_mul (t:ℤ) (g h:Circle) (v:Spinor):twisted t (g*h) v=twisted t g (twisted t h v):=by
  simp [twisted,spinLift_mul,mul_zpow,smul_smul,mul_comm]

def action (k:ℕ) (t:ℤ):MulAction (HopfGroup k) (SevenSphere×Spinor) where
  smul g x:=(g • x.1,twisted t g.val x.2)
  one_smul x:=Prod.ext (one_smul _ _) (twist_one _ _)
  mul_smul g h x:=Prod.ext (mul_smul _ _ _) (twist_mul _ _ _ _)

def orbit (k:ℕ) (t:ℤ):Setoid (SevenSphere×Spinor):=@MulAction.orbitRel (HopfGroup k) (SevenSphere×Spinor) _ (action k t)
abbrev Total (k:ℕ) (t:ℤ):=Quotient (orbit k t)
def fiber (k:ℕ) (t:ℤ) (s:SevenSphere) (v:Spinor):Total k t:=Quotient.mk _ (s,v)

def foot (k:ℕ) (t:ℤ):Total k t→Lens k:=Quotient.lift (fun x=>Quotient.mk'' x.1) (by
  rintro ⟨s,v⟩ ⟨r,w⟩ ⟨g,hg⟩;apply Quotient.sound;exact ⟨g,congrArg Prod.fst hg⟩)

theorem fiber_injective (k:ℕ) (t:ℤ) (s:SevenSphere):Function.Injective (fiber k t s):=by
  intro v w h;obtain ⟨g,hg⟩:=Quotient.exact h
  have e:g • s=s:=congrArg Prod.fst hg
  have eq:= (LensCover.scalar_fixes_iff k g s).mp e;subst g
  have f:twisted t 1 w=v:=congrArg Prod.snd hg
  simpa [twist_one] using f.symm

def sectionOf {k:ℕ} {t:ℤ} {F:SevenSpinPolynomials.Field} (h:Deck k t F):Lens k→Total k t:=
  Quotient.lift (fun s=>fiber k t s (value (LensKillingSpinors.normal s) F)) (by
    rintro s r ⟨g,hg⟩;subst s;apply Quotient.sound;refine ⟨g,?_⟩
    change (g.val • r,twisted t g.val (value (LensKillingSpinors.normal r) F))=(g.val • r,value (LensKillingSpinors.normal (g.val • r)) F)
    refine Prod.ext rfl ?_
    change twisted t g.val (value (LensKillingSpinors.normal r) F)=value (LensKillingSpinors.normal (g.val • r)) F
    exact (h g (LensKillingSpinors.normal r)).symm.trans (congrArg (fun n=>value n F) (normal_rotation g.val r).symm))

theorem is_section {k:ℕ} {t:ℤ} {F:SevenSpinPolynomials.Field} (h:Deck k t F) (x:Lens k):foot k t (sectionOf h x)=x:=by
  induction x using Quotient.inductionOn with | _ s=>rfl

/-- Polynomial Weyl chirality determined by the actual four-plane
Clifford volume element, not an arbitrary doubled-spinor degeneracy. -/
def bit (s:State):Bool:=decide (Even s.card)
def Chiral (pos:Bool) (F:SevenSpinPolynomials.Field):Prop:=∀s,bit s≠pos→F s=0
private theorem toggled:∀ (a:Fin 4) (s:State),bit (toggle a s)= !(bit s):=by decide
theorem chiral_dirac {b:Bool} {F:SevenSpinPolynomials.Field} (h:Chiral b F):Chiral (!b) (dirac F):=by
  intro s hs;simp only [dirac,Finset.sum_apply,cliff,diff];apply Finset.sum_eq_zero;intro i _
  rw [h (toggle i.1 s) (by rw [toggled];cases z:bit s <;> cases b <;> simp_all),map_zero,mul_zero]
theorem chiral_X {b:Bool} {F:SevenSpinPolynomials.Field} (h:Chiral b F):Chiral (!b) (slashX F):=by
  intro s hs;simp only [slashX,Finset.sum_apply,Pi.smul_apply,cliff];apply Finset.sum_eq_zero;intro i _
  rw [h (toggle i.1 s) (by rw [toggled];cases z:bit s <;> cases b <;> simp_all),mul_zero,smul_zero]
theorem chirality_from {b:Bool} {F:SevenSpinPolynomials.Field} (h:Chiral b F) (n:Vec):
    chirality (value n F)=(if b then (1:ℂ) else -1) • value n F:=by
  funext s;rw [chirality_action];by_cases good:bit s=b
  · cases b <;> simp_all [bit,Pi.smul_apply,smul_eq_mul]
  · have z:value n F s=0:=by rw [value,h s good];exact map_zero _
    simp [z]
theorem chiral_sub {b:Bool} {F G:SevenSpinPolynomials.Field} (h:Chiral b F) (v:Chiral b G):Chiral b (F-G):=by intro s hs;simp [h s hs,v s hs]
theorem chiral_smul {b:Bool} {F:SevenSpinPolynomials.Field} (h:Chiral b F) (c:ℂ):Chiral b (c • F):=by intro s hs;simp [h s hs]

theorem physical_split {k:ℕ} {t:ℤ} (d:ℕ) (F:SevenSpinPolynomials.Field) (h:Hom (d+1) F)
    (hz:lap F=0) (ch:Chiral true F) (dk:Deck k t F):
    ∃ A B:SevenSpinPolynomials.Field,Hom (d+1) A ∧ Hom d B ∧ dirac A=0 ∧ dirac B=0 ∧
      Chiral true A ∧ Chiral false B ∧ Deck k t A ∧ Deck k t (slashX B) ∧
      F=A+((8+2*(d:ℂ))⁻¹) • slashX B:=by
  let B:=dirac F
  have hb:Hom d B:=hom_dirac h
  have zb:dirac B=0:=(square F).trans hz
  have cb:Chiral false B:=chiral_dirac ch
  have db:Deck k t B:=deck_dirac dk
  let c:ℂ:=8+2*(d:ℂ)
  have hc:c≠0:=by dsimp [c];exact_mod_cast (by omega:8+2*d≠0)
  have dx:dirac (slashX B)=c • B:=by rw [anticomm hb,zb,slash_zero,sub_zero]
  refine ⟨F-c⁻¹ • slashX B,B,hom_sub h (hom_smul (hom_X hb) _),hb,?_,zb,
    chiral_sub ch (chiral_smul (chiral_X cb) _),cb,deck_sub dk (deck_smul (deck_slash db) _),deck_slash db,?_⟩
  · rw [dirac_sub,dirac_smul,dx,smul_smul,inv_mul_cancel₀ hc,one_smul];exact sub_self _
  · dsimp [c];abel

end AdS4CFT3.LensSpinorSections
#print axioms AdS4CFT3.LensSpinorSections.physical_split
#print axioms AdS4CFT3.LensSpinorSections.is_section

