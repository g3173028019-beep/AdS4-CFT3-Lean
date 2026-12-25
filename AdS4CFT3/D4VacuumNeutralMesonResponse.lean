import AdS4CFT3.D4VacuumEdgeTorus
import AdS4CFT3.D4VacuumHiggsCovariantKinetic
import AdS4CFT3.D4VacuumCFTSphereFrequency

/-! # A gauge-invariant meson that detects the neutral edge pair

The single-trace scalar meson Σ Tr(Y†Y) cannot see one charged
off-diagonal fluctuation linearly, but its *exact* second-order
response detects every nonzero two-orientation vector, at any
rank. A real standing wave consequently yields a doubled frequency
in this classical readout; a uniform complex phase rotation yields
none. Neither statement identifies a quantum single-particle pole. -/
noncomputable section
namespace AdS4CFT3.D4VacuumNeutralMesonResponse
open Matrix Complex
open ABJM (ColorMatrix hilbertSchmidtSq)
open D4VacuumMatterVariation (Field)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumPairKernel (Pair)
open D4VacuumEdgeTorus (Invariant insert)
open D4VacuumMatterDiscriminant (lengthSq)
open D4VacuumHiggsGaugeMetric (hs)
def meson {n : ℕ} (Y : Field n) := ∑ a,hilbertSchmidtSq (Y a)
theorem invariant {n : ℕ} : Invariant (meson (n:=n)) := by
  intro p Y;simp only [meson,D4VacuumBiunitaryHessian.transform,D4VacuumBiunitaryHessian.hs_invariant]

theorem orthogonal {n : ℕ} (v:Fin n→V) {i j:Fin n} (ij:i≠j) (x:Pair) (a:Fin 4) :
    hs (diagonalField v a) (insert i j x a)=0 := by
  simp only [hs,diagonalField,Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,
    Matrix.trace,Matrix.diag,Matrix.diagonal_mul,D4VacuumEdgeTorus.diag_insert ij,mul_zero,
    Finset.sum_const_zero,Complex.zero_re]

theorem entry_energy {n : ℕ} {i j:Fin n} (ij:i≠j) (x:Pair) (a:Fin 4) :
    hilbertSchmidtSq (insert i j x a)=normSq (x.1 a)+normSq (x.2 a) := by
  have rows (p:Fin n) : (∑ q,normSq (insert i j x a p q))=
      (if p=i then normSq (x.1 a) else 0)+(if p=j then normSq (x.2 a) else 0):=by
    by_cases P:p=i
    · subst p;simp [D4VacuumEdgeTorus.insert,ij,apply_ite]
    · by_cases Q:p=j
      · subst p;simp [D4VacuumEdgeTorus.insert,P,apply_ite]
      · simp [D4VacuumEdgeTorus.insert,P,Q]
  simp only [hilbertSchmidtSq,rows,Finset.sum_add_distrib]
  simp

theorem inserted_norm {n : ℕ} {i j:Fin n} (ij:i≠j) (x:Pair) : meson (insert i j x)=lengthSq x := by
  simp only [meson,entry_energy ij,Finset.sum_add_distrib,lengthSq,D4CollectiveHiggsGram.radius]

theorem curve {n : ℕ} (v:Fin n→V) {i j:Fin n} (ij:i≠j) (x:Pair) (t:ℝ) :
    meson (diagonalField v+t • insert i j x)=meson (diagonalField v)+t^2*lengthSq x := by
  rw [← inserted_norm ij]
  simp only [meson,Pi.add_apply,Pi.smul_apply,D4VacuumHiggsCovariantKinetic.hs_sum,
    D4VacuumHiggsGaugeMetric.hs_scale,orthogonal v ij,mul_zero,zero_add,add_zero,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro a _
  change hilbertSchmidtSq ((t:ℂ) • insert i j x a)=_
  rw [D4VacuumHiggsQuadratures.hs_scale,Complex.normSq_ofReal];ring

theorem visible {n : ℕ} (v:Fin n→V) {i j:Fin n} (ij:i≠j) (x:Pair) :
    meson (diagonalField v+insert i j x)=meson (diagonalField v) ↔ x=0 := by
  have e:=curve v ij x 1
  simp only [one_smul,one_pow,one_mul] at e
  rw [e,add_eq_left,D4VacuumHorizontalSplit.length_zero]

def standing {n : ℕ} (v:Fin n→V) (i j:Fin n) (x:Pair) (ω t:ℝ) :=
  diagonalField v+Real.cos (ω*t) • insert i j x

theorem double_frequency {n : ℕ} (v:Fin n→V) {i j:Fin n} (ij:i≠j) (x:Pair) (ω t:ℝ) :
    meson (standing v i j x ω t)=meson (diagonalField v)+lengthSq x/2+
      lengthSq x/2*Real.cos (2*ω*t) := by
  rw [standing,curve v ij]
  have e:=Real.cos_two_mul (ω*t);rw [← mul_assoc] at e;rw [e];ring

/-- A phase-rotating polarization can have exactly constant neutral
readout, illustrating why the charged-mode frequency should not
be advertised as an automatic gauge-invariant pole. -/
theorem phase_norm (g:Circle) (x:Pair) : lengthSq ((g:ℂ) • x)=lengthSq x := by
  have R (a:V):D4CollectiveHiggsGram.radius ((g:ℂ) • a)=D4CollectiveHiggsGram.radius a:=by
    change D4CollectiveHiggsGram.radius (fun k=>(g:ℂ)*a k)=_
    rw [D4CollectiveHiggsGram.homogeneous_radius,Circle.normSq_coe,one_mul]
  simp only [lengthSq,Prod.smul_fst,Prod.smul_snd,R]

theorem uniform_phase {n : ℕ} (v:Fin n→V) {i j:Fin n} (ij:i≠j) (x:Pair) (g:Circle) :
    meson (diagonalField v+insert i j ((g:ℂ) • x))=meson (diagonalField v+insert i j x) := by
  have a:=curve v ij ((g:ℂ) • x) 1;have b:=curve v ij x 1
  rw [phase_norm] at a
  simpa only [one_smul] using a.trans b.symm

end AdS4CFT3.D4VacuumNeutralMesonResponse
#print axioms AdS4CFT3.D4VacuumNeutralMesonResponse.double_frequency
#print axioms AdS4CFT3.D4VacuumNeutralMesonResponse.uniform_phase
