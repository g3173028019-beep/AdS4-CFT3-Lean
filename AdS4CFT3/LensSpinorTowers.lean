import AdS4CFT3.LensSpinorWeights
/-! The explicit levels really give nonzero chiral sections and
the indicated Dirac eigenvalue on every unit normal. -/
noncomputable section
namespace AdS4CFT3.LensSpinorTowers
open ABJM Gravity HopfClifford HopfSpinCover SphereSpinConnection RoundSevenDirac SevenSpinPolynomials
open SevenDiracOrbifold LensSpinorSections LensSpinorWeights LensKillingSpinors

def mode (pos:Bool) (d:ℕ) (j:Slot) (s:State):SevenSpinPolynomials.Field:=
  if pos then slashX (wave d j s) else wave d j s
def eigenvalue (pos:Bool) (d:ℕ) (R:ℝ):ℂ:=if pos then ((d:ℂ)+7/2)/R else -((d:ℂ)+7/2)/R

theorem nonvanishing (pos:Bool) (d:ℕ) (j:Slot) (s:State):
    value (normal (axisPoint j)) (mode pos d j s)≠0:=by
  cases pos with
  | false=>exact evaluated_nonzero d j s
  | true=>
    rw [mode,if_pos rfl,value_X]
    intro e;have h:=congrArg (slash (normal (axisPoint j))) e
    rw [←Module.End.mul_apply,slash_square,normal_unit] at h;simp only [Complex.ofReal_one,one_smul,Module.End.one_apply,map_zero] at h
    exact evaluated_nonzero _ _ _ h

theorem physical (k d:ℕ) [NeZero k] (t:ℤ) (j:Slot) (s:State) (pos:Bool)
    (occ:j∈s) (charge:(k:ℤ)∣((d:ℤ)-(t+weight s))) (parity:bit s= !pos):
    ∃ h:Deck k t (mode pos d j s), (∀ x:Lens k,foot k t (sectionOf h x)=x) ∧
      sectionOf h (Quotient.mk'' (axisPoint j))≠fiber k t (axisPoint j) 0 ∧
      (∀ n,chirality (value n (mode pos d j s))=value n (mode pos d j s)) ∧
      ∀ R:ℝ,R≠0→∀ x:SevenSphere,angular R (normal x) (value (normal x) (mode pos d j s)) (jet (mode pos d j s) (normal x))=
        eigenvalue pos d R • value (normal x) (mode pos d j s):=by
  have d0:Deck k t (wave d j s):=(deck_iff k d t j s).mpr charge
  have dm:Deck k t (mode pos d j s):=by cases pos;exact d0;exact deck_slash d0
  refine ⟨dm,is_section dm,?_,?_,?_⟩
  · intro eq;exact nonvanishing pos d j s (fiber_injective k t _ eq)
  · have c:Chiral true (mode pos d j s):=by
      have z:=ch_wave d j s;rw [parity] at z;cases pos;exact z;exact chiral_X z
    intro n;simpa using chirality_from c n
  · intro R hr x;have h:=ladder (hom_wave d j s) (flat d j s occ) R hr _ (normal_unit x)
    cases pos;exact h.1;exact h.2

end AdS4CFT3.LensSpinorTowers
#print axioms AdS4CFT3.LensSpinorTowers.physical

