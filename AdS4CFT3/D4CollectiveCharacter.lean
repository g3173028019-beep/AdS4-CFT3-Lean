import AdS4CFT3.D4CollectiveMixedTensorAnalytic
import AdS4CFT3.D4CollectiveFourth

/-! # Seven occupation multiplicities and the stabilized parity character

We collect the six positive-κ generators of the CP² D4 probe *after*
holomorphic collective-coordinate quantization. Each rank on the
left is the rank of a global constrained-section space, not a tensor
power of its space of sections. The two degree-two irreducibles are
the external triplet (Λ²E) and singlet (Sym²E); the actual spin
intertwiner is constructed in D4CollectiveSpinPair. Degree three has
two extremal determinant lines and two vector–bivector middle columns.

A cancellation not visible in the isolated Fock fibers results: for
every N≥3 each parity contains precisely 32·choose(N+1,3) collective
amplitudes. At N=0,1,2 the projective positivity boundary gives three
different exceptions. This is an equality of polarized dimensions,
not a claim about a protected index of the interacting brane. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCharacter
open D4CollectiveAnalytic (BivectorSections TangentSections)
open D4GoldstinoLevels (sections)

def occupations (N : ℕ) : Fin 7 → ℕ := ![
  Module.finrank ℂ (sections N),
  2*Module.finrank ℂ (BivectorSections N),
  3*Module.finrank ℂ (TangentSections ((N:ℤ)-1))+
    Module.finrank ℂ (D4CollectiveCurvatureAnalytic.hol N),
  2*Module.finrank ℂ (sections ((N:ℤ)-2))+
    2*Module.finrank ℂ (D4CollectiveMixedTensorAnalytic.hol ((N:ℤ)-1)),
  D4CollectiveFourth.allFour N,
  2*Module.finrank ℂ (TangentSections ((N:ℤ)-3)),
  Module.finrank ℂ (sections ((N:ℤ)-4))]

def even (N : ℕ) := occupations N 0+occupations N 2+occupations N 4+occupations N 6
def odd (N : ℕ) := occupations N 1+occupations N 3+occupations N 5
def total (N : ℕ) := even N + odd N
def parityDifference (N : ℕ) : ℤ := (even N:ℤ)-odd N

theorem shell_zero (N : ℕ) : occupations N 0=(N+3).choose 3 :=
  (D4GoldstinoLevels.ranks N).1

theorem shell_one (N : ℕ) : occupations N 1=N*(N+1)*(N+3) :=
  D4CollectiveAnalytic.bivector_rank N

theorem shell_two (N : ℕ) : 2*occupations N 2=
    3*((N-1)*(N-1+2)*(N-1+3))+2*(N*(N-1)*(N+3)) := by
  change 2*(3*Module.finrank ℂ (TangentSections ((N:ℤ)-1))+
    Module.finrank ℂ (D4CollectiveCurvatureAnalytic.hol N))=_
  rw [D4CollectiveCurvatureAnalytic.rank]
  have e : 2*Module.finrank ℂ (TangentSections ((N:ℤ)-1))=(N-1)*(N-1+2)*(N-1+3) :=
    D4CollectiveFluxCounts.tangent_rank N 1
  omega

theorem shell_three (N : ℕ) : occupations N 3=
    2*(N+1).choose 3+(N-1+1)*(3*(N-1)^2+6*(N-1)-8) := by
  change 2*Module.finrank ℂ (sections ((N:ℤ)-2))+
    2*Module.finrank ℂ (D4CollectiveMixedTensorAnalytic.hol ((N:ℤ)-1))=_
  have f : Module.finrank ℂ (sections ((N:ℤ)-2))=(N+3-2).choose 3 :=
    D4CollectiveFluxCounts.line_rank N 2
  have g : 2*Module.finrank ℂ (D4CollectiveMixedTensorAnalytic.hol ((N:ℤ)-1))=
      (N-1+1)*(3*(N-1)^2+6*(N-1)-8) := D4CollectiveMixedTensorAnalytic.shifted N 1
  rw [f,g,show N+3-2=N+1 by omega]

theorem shell_four (N : ℕ) : 2*occupations N 4=
    3*((N-2)*(N-2+1)*(N-2+3))+2*((N-2-1)*(N-2+2)*(N-2+3)) :=
  D4CollectiveFourth.exact_four N

theorem shell_five (N : ℕ) : occupations N 5=(N-3)*(N-3+2)*(N-3+3) :=
  D4CollectiveFluxCounts.tangent_rank N 3

theorem shell_six (N : ℕ) : occupations N 6=(N-1).choose 3 := by
  change Module.finrank ℂ (sections ((N:ℤ)-4))=_
  have f : Module.finrank ℂ (sections ((N:ℤ)-4))=(N+3-4).choose 3 :=
    D4CollectiveFluxCounts.line_rank N 4
  rw [f,show N+3-4=N-1 by omega]

/-- Uniform table including low-flux boundary effects. Doubling the
entire row avoids a division of an odd intermediate quantity. -/
theorem character (N : ℕ) :
    (fun j=>2*occupations N j)=![
      2*(N+3).choose 3, 2*(N*(N+1)*(N+3)),
      3*((N-1)*(N-1+2)*(N-1+3))+2*(N*(N-1)*(N+3)),
      2*(2*(N+1).choose 3+(N-1+1)*(3*(N-1)^2+6*(N-1)-8)),
      3*((N-2)*(N-2+1)*(N-2+3))+2*((N-2-1)*(N-2+2)*(N-2+3)),
      2*((N-3)*(N-3+2)*(N-3+3)), 2*(N-1).choose 3] := by
  funext i; fin_cases i
  · exact congrArg (2*·) (shell_zero N)
  · exact congrArg (2*·) (shell_one N)
  · exact shell_two N
  · exact congrArg (2*·) (shell_three N)
  · exact shell_four N
  · exact congrArg (2*·) (shell_five N)
  · exact congrArg (2*·) (shell_six N)

private theorem undouble {a b : Fin 7 → ℕ} (h : (fun i=>2*a i)=fun i=>2*b i) : a=b := by
  funext i
  have e := congrFun h i
  change 2*a i=2*b i at e
  omega

theorem small_flux :
    occupations 0=![1,0,0,0,0,0,0] ∧
    occupations 1=![4,8,0,0,0,0,0] ∧
    occupations 2=![10,30,28,4,0,0,0] ∧
    occupations 3=![20,72,96,56,12,0,0] ∧
    occupations 4=![35,140,219,168,65,12,1] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply undouble
  all_goals rw [character]
  all_goals decide

private theorem cubic (d : ℕ) : 6*(d+3).choose 3=(d+1)*(d+2)*(d+3) :=
  D4BosonicCharacter.choose3 d

/-- At N=d+4 every degree, including both extreme determinant twists,
is positive or zero, so the cancellations can be done over polynomials
without extending choose to negative arguments. -/
theorem stable_interior (d : ℕ) :
    even (d+4)=32*(d+5).choose 3 ∧ odd (d+4)=32*(d+5).choose 3 := by
  have o0 := shell_zero (d+4)
  have o1 := shell_one (d+4)
  have o2 := shell_two (d+4)
  have o3 := shell_three (d+4)
  have o4 := shell_four (d+4)
  have o5 := shell_five (d+4)
  have o6 := shell_six (d+4)
  have c0 := cubic (d+4)
  have c1 := cubic (d+2)
  have c2 := cubic d
  rw [show d+4-1=d+3 by omega] at o2 o3 o6
  rw [show d+4-2=d+2 by omega,show d+2-1=d+1 by omega] at o4
  rw [show d+4-3=d+1 by omega] at o5
  have form : 3*(d+3)^2+6*(d+3)-8=3*d^2+24*d+37 := by
    rw [Nat.sub_eq_iff_eq_add (by nlinarith : 8≤3*(d+3)^2+6*(d+3))]
    ring
  rw [form] at o3
  unfold even odd
  ring_nf at o0 o1 o2 o3 o4 o5 o6 c0 c1 c2 ⊢
  constructor <;> omega

theorem stable {N : ℕ} (h : 3≤N) :
    even N=32*(N+1).choose 3 ∧ odd N=32*(N+1).choose 3 := by
  by_cases e : N=3
  · subst N; simp [even,odd,small_flux.2.2.2.1]
  · have f : N-4+4=N := by omega
    simpa only [f,show N-4+5=N+1 by omega] using stable_interior (N-4)

theorem total_stable {N : ℕ} (h : 3≤N) : total N=64*(N+1).choose 3 := by
  rw [total,(stable h).1,(stable h).2]; omega

theorem index_stable {N : ℕ} (h : 3≤N) : parityDifference N=0 := by
  rw [parityDifference,(stable h).1,(stable h).2,sub_self]

theorem exceptional_parities :
    (even 0,odd 0)=(1,0) ∧ (even 1,odd 1)=(4,8) ∧ (even 2,odd 2)=(38,34) := by
  simp [even,odd,small_flux.1,small_flux.2.1,small_flux.2.2.1]

end AdS4CFT3.D4CollectiveCharacter
#print axioms AdS4CFT3.D4CollectiveCharacter.character
#print axioms AdS4CFT3.D4CollectiveCharacter.total_stable
#print axioms AdS4CFT3.D4CollectiveCharacter.index_stable
