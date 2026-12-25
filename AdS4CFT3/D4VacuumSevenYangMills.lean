import AdS4CFT3.D4VacuumHiggsQuadratures
import AdS4CFT3.D4VacuumEnhancedVelocity

/-! # The emergent bosonic seven-scalar Yang--Mills potential

With one occupied flavor at the coincident-brane point, the true
fourth-order term of ABJM is exactly 12 times the ordered sum of
the 7×7 single-trace commutator squares (24 times the unordered
sum). The omitted eighth quadrature is the Goldstone direction.
The coefficient is the coefficient for the archive's 2Υ-normalized
sextic action. The equality is off shell, for every finite N; it
is not a reconstruction of gauge kinetic or fermionic terms. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSevenYangMills
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumMatterVariation (Field)
open D4VacuumEnhancedCommutators (axis comm herm)
open D4VacuumEnhancedQuarticAction
open D4VacuumHiggsQuadratures (imag)
open D4VacuumFlatDirectionOrders (quartic)
abbrev Direction := Option (J × Bool)
def part {n : ℕ} (M : ColorMatrix n) (k : Bool) := if k then imag M else herm M
def seven {n : ℕ} (Z:Field n) : Direction→ColorMatrix n
  | none=>herm (Z 0)
  | some (a,p)=> part (Z a.succ) p

theorem seven_count : Fintype.card Direction=7 := by decide

theorem hermitian {n : ℕ} (Z:Field n) (i:Direction) : star (seven Z i)=seven Z i := by
  cases i with
  | none=>exact D4VacuumEnhancedCommutators.self_herm _
  | some p=>rcases p with ⟨a,p⟩;cases p <;> simp [seven,part,D4VacuumEnhancedCommutators.self_herm,
      D4VacuumHiggsQuadratures.imag_hermitian]

def sq {n : ℕ} (A B : ColorMatrix n) := hilbertSchmidtSq (comm A B)
theorem symmetric {n : ℕ} (A B : ColorMatrix n) : sq A B=sq B A := by
  have h:comm A B= -comm B A:=by unfold D4VacuumEnhancedCommutators.comm;abel
  rw [sq,h,hs_neg];rfl
theorem self {n : ℕ} (A : ColorMatrix n) : sq A A=0 := by simp [sq,D4VacuumEnhancedCommutators.comm,hs_zero]

def transversal {n : ℕ} (Z : Field n) :=
  ∑ a:J,∑ b:J,∑ p:Bool,∑ q:Bool,sq (part (Z a.succ) p) (part (Z b.succ) q)
def radial {n : ℕ} (Z : Field n) := ∑ a:J,∑ p:Bool,sq (herm (Z 0)) (part (Z a.succ) p)

theorem two_parts {n : ℕ} (A B : ColorMatrix n) :
    sq A B+sq (star A) B=2*∑ p:Bool,∑ q:Bool,sq (part A p) (part B q) := by
  rw [show sq A B+sq (star A) B=_ from D4VacuumHiggsQuadratures.four_real A B]
  simp only [Fintype.sum_bool,part,Bool.false_eq_true,ite_false,ite_true,sq];ring

theorem longitudinal_parts {n : ℕ} (A B : ColorMatrix n) :
    sq (A+star A) B=4*∑ p:Bool,sq (herm A) (part B p) := by
  rw [show sq (A+star A) B=_ from D4VacuumHiggsQuadratures.radial_real A B]
  simp only [Fintype.sum_bool,part,Bool.false_eq_true,ite_false,ite_true,sq];ring

theorem transverse_real {n : ℕ} (Z : Field n) :
    holEnergy Z+mixedEnergy Z=2*transversal Z := by
  simp only [holEnergy,mixedEnergy,hol,mixed,transversal,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro a _;apply Finset.sum_congr rfl;intro b _
  simpa only [Finset.mul_sum,sq] using two_parts (Z a.succ) (Z b.succ)

theorem rad_real {n : ℕ} (Z : Field n) : radialEnergy Z=4*radial Z := by
  simp only [radialEnergy,radial,rad,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro a _
  simpa only [Finset.mul_sum,sq] using longitudinal_parts (Z 0) (Z a.succ)

def yangMills {n : ℕ} (X : Direction→ColorMatrix n) := ∑ i,∑ j,sq (X i) (X j)

theorem split_real {n : ℕ} (Z:Field n) : yangMills (seven Z)=2*radial Z+transversal Z := by
  simp only [yangMills,Fintype.sum_option,Fintype.sum_prod_type,seven,Finset.sum_add_distrib,self,zero_add]
  have flip (a:J) (p:Bool) : sq (part (Z a.succ) p) (herm (Z 0))=sq (herm (Z 0)) (part (Z a.succ) p):=symmetric _ _
  simp only [flip]
  have switch (a:J) : (∑ p:Bool,∑ b:J,∑ q:Bool,sq (part (Z a.succ) p) (part (Z b.succ) q))=
      ∑ b:J,∑ p:Bool,∑ q:Bool,sq (part (Z a.succ) p) (part (Z b.succ) q):=Finset.sum_comm
  simp only [switch,radial,transversal];ring

theorem full_quartic {n : ℕ} (Z:Field n) : quartic (axis n) Z=12*yangMills (seven Z) := by
  have E:=D4VacuumHiggsMomentMap.energy_decompose Z
  have R:=rad_real Z;have T:=transverse_real Z
  rw [D4VacuumHiggsMomentMap.positive_action,split_real];linarith

theorem zero_iff_commute {n : ℕ} (X : Direction→ColorMatrix n) :
    yangMills X=0 ↔ ∀ i j,Commute (X i) (X j) := by
  unfold yangMills
  have pos (i j:Direction):0≤sq (X i) (X j):=ABJM.hilbertSchmidtSq_nonneg _
  constructor
  · intro h i j
    have r:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>Finset.sum_nonneg fun j _=>pos i j)).mp h i (Finset.mem_univ _)
    have e:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>pos i j)).mp r j (Finset.mem_univ _)
    exact (D4VacuumEnhancedCommutators.comm_zero ..).mp ((ABJM.hilbertSchmidtSq_eq_zero_iff _).mp e)
  · intro h;apply Finset.sum_eq_zero;intro i _;apply Finset.sum_eq_zero;intro j _
    exact (ABJM.hilbertSchmidtSq_eq_zero_iff _).mpr ((D4VacuumEnhancedCommutators.comm_zero ..).mpr (h i j))

theorem true_velocities {n : ℕ} (Z:Field n) : D4VacuumTangentCone.IsVelocity (axis n) Z ↔
    ∀ i j,Commute (seven Z i) (seven Z j) := by
  rw [← D4VacuumEnhancedVelocity.quartic_iff_curve,full_quartic,mul_eq_zero,zero_iff_commute]
  norm_num

end AdS4CFT3.D4VacuumSevenYangMills
#print axioms AdS4CFT3.D4VacuumSevenYangMills.full_quartic
#print axioms AdS4CFT3.D4VacuumSevenYangMills.true_velocities
