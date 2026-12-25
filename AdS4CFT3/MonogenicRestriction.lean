import AdS4CFT3.LensSpinorBands
import AdS4CFT3.LensSpinorTowers
/-! The polynomial dimensions really are dimensions of the displayed
smooth eigensections. Restriction to the actual unit sphere and descent
to the spinor bundle lose no vectors in either Dirac branch. -/
noncomputable section
namespace AdS4CFT3.MonogenicRestriction
open Gravity ABJM HopfClifford SphereSpinConnection SevenSpinPolynomials SpinorWeightCoordinates
open LensKillingSpinors SpinorFischerSplit LensSpinorSections SevenDiracOrbifold SpinorChargedPrimitive

theorem normal_points (u:SevenSphere):points (normal u)=fun j=>u.val j:=by
  funext j; apply Complex.ext <;> rfl

theorem scalar_ray {d:ℕ} {p:P} (h:p.IsHomogeneous d) {n:Vec} {r:ℝ} {u:SevenSphere}
    (e:points n=(r:ℂ) • points (normal u)):scalar n p=(r:ℂ)^d*scalar (normal u) p:=by
  have h₁:=(scalar_dict (dict.symm p) n);have h₂:=(scalar_dict (dict.symm p) (normal u))
  rw [dict.apply_symm_apply] at h₁ h₂
  rw [h₁,h₂,e,mixedEval_real_smul (inv_hom h)]

theorem sphere_ext {F G:SevenSpinPolynomials.Field} {d:ℕ} (hf:Hom d F) (hg:Hom d G)
    (h:∀u:SevenSphere,value (normal u) F=value (normal u) G):F=G:=by
  apply SevenSpinPolynomials.ext;intro n
  obtain ⟨r,u,e⟩:=transverse_real_ray (WithLp.toLp 2 (points n))
  have he:points n=(r:ℂ) • points (normal u):=by
    rw [normal_points];funext j;exact congrArg (fun z:Transverse=>z j) e
  funext s;change scalar n (F s)=scalar n (G s)
  rw [scalar_ray (hf s) he,scalar_ray (hg s) he,show scalar (normal u) (F s)=scalar (normal u) (G s) from congrFun (h u) s]

theorem slash_injective (u:SevenSphere):Function.Injective (slash (normal u)):=by
  have sq:slash (normal u)*slash (normal u)=1:=by rw [slash_square,normal_unit];simp
  intro v w h
  have q:=congrArg (slash (normal u)) h
  change (slash (normal u)*slash (normal u)) v=(slash (normal u)*slash (normal u)) w at q
  simpa [sq] using q

def rep (b:Bool) (n:Vec) (F:SevenSpinPolynomials.Field):Spinor:=if b then value n F else slash n (value n F)
def realize (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):modes k t d b→ₗ[ℂ](SevenSphere→Spinor) where
  toFun F u:=rep b (normal u) F.val.val
  map_add' F G:=by funext u;change rep b _ (F.val.val+G.val.val)=rep b _ _+rep b _ _;cases b <;> simp [rep,value_add]
  map_smul' z F:=by funext u;change rep b _ (z • F.val.val)=z • rep b _ _;cases b <;> simp [rep,value_smul]

theorem realizes_faithfully (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Function.Injective (realize k t d b):=by
  intro F G h;apply Subtype.ext;apply Subtype.ext;apply sphere_ext F.val.property.1.1 G.val.property.1.1
  intro u;have e:=congrFun h u;change rep b _ _=rep b _ _ at e
  cases b
  · exact slash_injective u e
  · exact e

def representative (b:Bool) (F:SevenSpinPolynomials.Field):SevenSpinPolynomials.Field:=if b then F else slashX F
theorem rep_value (b:Bool) (F:SevenSpinPolynomials.Field) (n:Vec):value n (representative b F)=rep b n F:=by
  cases b <;> simp [representative,rep,value_X]

theorem rep_deck {b:Bool} {k:ℕ} {t:ℤ} {F:SevenSpinPolynomials.Field} (h:Deck k t F):Deck k t (representative b F):=by cases b;exact deck_slash h;exact h

def descended (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool) (F:modes k t d b):Lens k→Total k t:=
  sectionOf (rep_deck (b:=b) F.val.property.2)

theorem descends_faithfully (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Function.Injective (descended k t d b):=by
  intro F G h;apply realizes_faithfully k t d b;funext u
  have q:=fiber_injective k t u (congrFun h (Quotient.mk'' u))
  change value (normal u) (representative b F.val.val)=value (normal u) (representative b G.val.val) at q
  simpa [realize,rep_value] using q

theorem actual_rank (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Module.finrank ℂ (LinearMap.range (realize k t d b))=Module.finrank ℂ (modes k t d b):=
  LinearMap.finrank_range_of_inj (realizes_faithfully k t d b)

end AdS4CFT3.MonogenicRestriction
#print axioms AdS4CFT3.MonogenicRestriction.actual_rank
#print axioms AdS4CFT3.MonogenicRestriction.descends_faithfully
