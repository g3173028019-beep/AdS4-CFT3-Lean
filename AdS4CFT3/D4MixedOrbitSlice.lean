import AdS4CFT3.D4VacuumSeparatedOrbitTangent
import AdS4CFT3.D4MixedTimeDependentGauge

/-! # Simultaneous removal of all off-stack gauge directions

The linearized matter equations force every separated pair to be pure
gauge, including pairs amongst otherwise degenerate stacks. A *single* pair
of anti-Hermitian generators removes them all. On equal phase orbits the
generators are set to zero, so every within-stack matrix entry is left
unchanged. This is a gauge slice for velocities, not a global choice of
diagonalizing matrices along a path. -/
noncomputable section
namespace AdS4CFT3.D4MixedOrbitSlice
open Matrix
open D4VacuumMatterVariation (Field quadratic)
open D4CollectiveCSDiagonalVacua (V)
open D4CollectiveHiggsGram (gap)
open D4VacuumColorBlocks (diagonalField block)
open D4VacuumTangentCone (IsVelocity)
open D4VacuumSeparatedOrbitTangent (act antiFill fill_skew fill_upper fill_lower fill_diag)
open ABJM (ColorMatrix)
theorem gap_self (a:V):gap a a=0 :=
  (D4CollectiveHiggsGram.signature ..).mpr ⟨1,by simp,by simp⟩
theorem gap_symm (a b:V):gap b a=gap a b := by
  have e:D4CollectiveHiggsGram.overlap b a=star (D4CollectiveHiggsGram.overlap a b):=by
    simp [D4CollectiveHiggsGram.overlap,mul_comm]
  simp only [gap,e,Complex.star_def,Complex.normSq_conj,add_comm (D4CollectiveHiggsGram.radius b)]
def keep {n:ℕ} (v:Fin n→V) (Z:Field n):Field n:=fun a i j=>if gap (v i) (v j)=0 then Z a i j else 0
def legs {n:ℕ} (v:Fin n→V) (α:Fin n→Fin n→ℂ):ColorMatrix n:=
  antiFill (fun i j=>if gap (v i) (v j)=0 then 0 else α i j)
theorem same_legs {n:ℕ} (v:Fin n→V) (α:Fin n→Fin n→ℂ) {i j:Fin n}
    (h:gap (v i) (v j)=0):legs v α i j=0 := by
  rcases lt_trichotomy i j with l|eq|l
  · simp only [legs,fill_upper _ l,if_pos h]
  · subst j;apply fill_diag
  · have e:gap (v j) (v i)=0:=(gap_symm ..).trans h
    simp [legs,fill_lower _ l,e]
theorem decompose {n:ℕ} (v:Fin n→V) {Z:Field n} (null:quadratic (diagonalField v) Z=0) :
    ∃L R:ColorMatrix n,star L= -L ∧ star R= -R ∧
      (∀i j,gap (v i) (v j)=0→L i j=0∧R i j=0) ∧
      Z=keep v Z+act L R (diagonalField v) := by
  have N:=(D4VacuumFinitePotential.null_directions v Z).mp null
  have ex (i j:Fin n):∃α β:ℂ,i<j→gap (v i) (v j)≠0→block Z i j=D4VacuumPairKernel.gauge (v i) (v j) α β:=by
    by_cases l:i<j
    · by_cases h:gap (v i) (v j)=0
      · exact ⟨0,0,fun _ n=>(n h).elim⟩
      · obtain ⟨α,β,e⟩:=N i j l h;exact ⟨α,β,fun _ _=>e⟩
    · exact ⟨0,0,fun e _=>(l e).elim⟩
  choose α β E using ex
  refine ⟨legs v α,legs v β,fill_skew _,fill_skew _,fun _ _ h=>⟨same_legs v α h,same_legs v β h⟩,?_⟩
  funext a;ext i j
  change Z a i j=keep v Z a i j+act (legs v α) (legs v β) (diagonalField v) a i j
  rw [D4VacuumSeparatedOrbitTangent.act_entry]
  by_cases same:gap (v i) (v j)=0
  · simp [keep,same,same_legs v α same,same_legs v β same]
  · rw [keep,if_neg same,zero_add]
    rcases lt_trichotomy i j with l|eq|l
    · have u:=congrArg (fun x:D4VacuumPairKernel.Pair=>x.1 a) (E i j l same)
      change Z a i j=α i j*v j a-β i j*v i a at u
      simp only [legs,fill_upper _ l,if_neg same];rw [u];ring
    · subst j;exact (same (gap_self _)).elim
    · have ne:gap (v j) (v i)≠0:=by rw [gap_symm];exact same
      have u:=congrArg (fun x:D4VacuumPairKernel.Pair=>star (x.2 a)) (E j i l ne)
      change star (star (Z a i j))=star (-α j i*star (v j a)+β j i*star (v i a)) at u
      simp only [star_star,star_add,star_mul,star_neg] at u
      simp only [legs,fill_lower _ l,if_neg ne];rw [u];ring
theorem equivalent {n:ℕ} (v:Fin n→V) (Z:Field n) :
    IsVelocity (diagonalField v) Z ↔
    quadratic (diagonalField v) Z=0 ∧ IsVelocity (diagonalField v) (keep v Z) := by
  constructor
  · intro h
    have q:=D4VacuumSeparatedOrbitTangent.necessary (ABJM.diagonal_vacuum v) h
    obtain ⟨L,R,l,r,_,e⟩:=decompose v q
    exact ⟨q,(D4MixedTimeDependentGauge.add_iff _ _ l r).mp (e ▸ h)⟩
  · rintro ⟨q,h⟩;obtain ⟨L,R,l,r,_,e⟩:=decompose v q
    rw [e];exact D4MixedTimeDependentGauge.add_orbit l r h

end AdS4CFT3.D4MixedOrbitSlice
#print axioms AdS4CFT3.D4MixedOrbitSlice.equivalent
