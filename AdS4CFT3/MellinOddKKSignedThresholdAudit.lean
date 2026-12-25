import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic
/-!
# The first physical odd cut: locating the published sign disagreement

At p=t=3 and J=0 there is just one permitted odd KK multiplet.
There can be no cancellation between different charges. Isolate the
first nonzero [0040] radial coefficient (pole s=7), its positive
superblock head, and the independently projected complete-loop residue.
This pinpoints which named source would have to change sign; it does
not silently change the sign of the ancillary or any action vertex.

The analytic inputs are the ACR main-text crossed Einstein exchange,
its convergent angular Barnes/Gauss sum, the main-text R⁴ vertex, the
free norm and the ancillary one-loop polynomial. Their evaluations are
done separately. Units remove the common positive 2π² C₄(1).
-/
namespace AdS4CFT3.MellinOddKKSignedThresholdAudit
open Real
noncomputable section

def tensor (s p:ℝ):ℝ:=2/3*(p-s)*(p-s+2)
theorem soft_and_visible :
    tensor 3 3=0 ∧ tensor 5 3=0 ∧ tensor 7 3=16/3 := by norm_num [tensor]

/-- At s=7, the soft zeros removed the two earlier would-be poles.
The remaining radial Gamma factor is Γ(−5/2); the integrated crossed
angular tower below is positive. -/
def exchangeNormal : ℝ := 32*3*Gamma (5/2)/(3*π*Gamma 1)
def angular : ℝ := 2*Gamma (7/2)^2*Gamma 3/Gamma 7
def source : ℝ := 2*exchangeNormal*Gamma (-5/2)/π*angular
def superHead : ℝ := 128*(3-1)/(3*(3+3)*4^7)

theorem halfG :
    Gamma (5/2)=3*sqrt π/4 ∧ Gamma (7/2)=15*sqrt π/8 ∧
    Gamma (-5/2)= -8*sqrt π/15 := by
  have step (x:ℝ) (h:x≠0):Gamma (x+1)=x*Gamma x:=Gamma_add_one h
  have p1:=step (1/2) (by norm_num)
  have p2:=step (3/2) (by norm_num)
  have p3:=step (5/2) (by norm_num)
  have n1:=step (-1/2) (by norm_num)
  have n2:=step (-3/2) (by norm_num)
  have n3:=step (-5/2) (by norm_num)
  norm_num [Gamma_one_half_eq] at p1 p2 p3 n1 n2 n3
  exact ⟨by linarith,by linarith,by linarith⟩

theorem raw_tree :
    exchangeNormal=24/sqrt π ∧ angular=5*π/256 ∧
    source= -1/2 ∧ superHead=1/1152 := by
  have G3:Gamma 3=2:=by convert! Gamma_nat_eq_factorial 2 using 1 <;> norm_num
  have G7:Gamma 7=720:=by convert! Gamma_nat_eq_factorial 6 using 1 <;> norm_num
  have A:exchangeNormal=24/sqrt π:=by
    unfold exchangeNormal
    rw [halfG.1,Gamma_one]
    field_simp [pi_ne_zero,(sqrt_pos.mpr pi_pos).ne']
    nlinarith [sq_sqrt pi_nonneg]
  have Q:angular=5*π/256:=by
    unfold angular;rw [halfG.2.1,G3,G7]
    nlinarith [sq_sqrt pi_nonneg]
  refine ⟨A,Q,?_,by norm_num [superHead]⟩
  unfold source;rw [A,Q,halfG.2.2]
  field_simp [pi_ne_zero,(sqrt_pos.mpr pi_pos).ne'] <;> ring

/-- Converting the original s-variable meromorphic weight into the
right-contour coefficient multiplies by −1/2 with the measure ds/(4πi);
taking the raw residue as the OPE would get the sign wrong. -/
def quartic (s:ℚ):ℚ:=700*s^4-15435*s^3+130070*s^2-495930*s+720846
def polarPolynomial (s:ℚ):ℚ:=16384/315*(s-5)*(s-4)*(s-3)*(s-2)*(s-1)*quartic s
def signedResidue:ℝ:= -2*(polarPolynomial 7:ℝ)*(15/8)/(π*6)
def visible:ℝ:= -signedResidue/2*Gamma (-5/2)^2
theorem raw_loop :
    quartic 7=9261 ∧ polarPolynomial 7=346816512 ∧
    signedResidue= -216760320/π ∧ visible=154140672/5 := by
  have Q:polarPolynomial 7=346816512:=by decide +kernel
  have R:signedResidue= -216760320/π:=by
    unfold signedResidue;rw [Q];norm_num;ring
  refine ⟨by decide +kernel,Q,R,?_⟩
  unfold visible;rw [R,halfG.2.2]
  field_simp [pi_ne_zero]
  nlinarith [sq_sqrt pi_nonneg]

def cut (e h n : ℝ) : ℝ := e*h/n
theorem literal_comparison :
    source/superHead= -576 ∧
    cut (source/superHead) (-3628800) (8/7)=1828915200 ∧
    cut 576 (-3628800) (8/7)= -1828915200 := by
  rw [raw_tree.2.2.1,raw_tree.2.2.2]
  norm_num [cut]

/-- Even a non-unit rescaling of the single Gram basis cannot fix
the discrepancy: both tree vectors and the free metric must transform
together. This is stronger than choosing one sign for a plotted curve. -/
theorem basis_invariant (e h n a : ℝ) (a0:a≠0) :
    cut (a*e) (a*h) (a^2*n)=cut e h n := by
  by_cases zero:n=0
  · simp [zero,cut]
  · unfold cut;field_simp [a0,zero] <;> ring

theorem no_basis_fix (a:ℝ) (nz:a≠0) :
    cut (a*576) (a*(-3628800)) (a^2*(8/7))≠
      cut (source/superHead) (-3628800) (8/7) := by
  rw [basis_invariant _ _ _ a nz,literal_comparison.2.1,literal_comparison.2.2]
  norm_num

/-- Fixing the literal paper's R⁴ input leaves only one relative
vertex conversion at this pole. The equality does *not* derive a
common all-twist sign conversion for missing ancillary entries. -/
theorem unique_conversion (c:ℝ) :
    cut (c*576) (-3628800) (8/7)=
      cut (source/superHead) (-3628800) (8/7) ↔ c= -1 := by
  rw [literal_comparison.2.1]
  unfold cut
  constructor <;> intro h <;> linarith
#print axioms no_basis_fix
#print axioms raw_loop
end
end AdS4CFT3.MellinOddKKSignedThresholdAudit
