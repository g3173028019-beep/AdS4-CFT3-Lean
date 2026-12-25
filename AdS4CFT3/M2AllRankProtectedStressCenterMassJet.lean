import AdS4CFT3.M2AllRankProtectedStressRelativeWardSpectrum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-!
# Actual center-stripped partition jets in the original mass-source convention

The original normalized mass function is written literally
as the quotient of original real partition values. Divide
it by its rank-one normalized partner (the free center).
The preceding relative Gaussian moment formulas imply the
unique same second/fourth jets. Here the existing historical
full mass jet theorem and smooth/even source hypotheses are
explicit inputs: the old 32-module OLean closure is not replayed.
This is a relation of the actual defined partition quotient,
not a new model for an unspecified interacting CFT.
-/
namespace AdS4CFT3.M2AllRankProtectedStressBounds
open MassGas Real Filter Finset Oscillatory QuantumGas MeasureTheory
open M2AllRankTraceGram
open scoped ContDiff Topology
noncomputable section

def centerStrippedMass (N:ℕ) (m:ℝ):ℝ:=
    (((partition 1 N m).re/(partition 1 N 0).re)/
      ((partition 1 1 m).re/(partition 1 1 0).re))

theorem actual_mass_zero_nonzero (N:ℕ):(partition 1 N 0).re≠0:=by
  have U (x:Vec N):twist 0 x=1:=by simp [twist,char]
  unfold partition
  simp only [neg_zero,zero_div,U,one_mul,integral_complex_ofReal]
  change (((N.factorial:ℂ)⁻¹*(vacuumMinorMass N:ℂ))).re≠0
  rw [show (N.factorial:ℂ)⁻¹=(((N.factorial:ℝ)⁻¹:ℝ):ℂ) by push_cast;rfl,
    ←Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N))
    (vacuum_minor_mass_pos N).ne'

theorem stripped_mass_jets (N:ℕ)
    (S:ContDiffAt ℝ 4 (fun m=>(partition 1 N m).re/(partition 1 N 0).re) 0)
    (S₁:ContDiffAt ℝ 4 (fun m=>(partition 1 1 m).re/(partition 1 1 0).re) 0)
    (O₁:iteratedDeriv 1 (fun m=>(partition 1 1 m).re/(partition 1 1 0).re) 0=0)
    (O₃:iteratedDeriv 3 (fun m=>(partition 1 1 m).re/(partition 1 1 0).re) 0=0)
    (J₂:∀n:ℕ,iteratedDeriv 2 (fun m=>(partition 1 n m).re/(partition 1 n 0).re) 0=
      -(π^2/2)*G n)
    (J₄:∀n:ℕ,iteratedDeriv 4 (fun m=>(partition 1 n m).re/(partition 1 n 0).re) 0=
      (π^4/8)*(3*A n-4*G n)):
    iteratedDeriv 2 (centerStrippedMass N) 0= -(π^2/2)*relativeG N ∧
    iteratedDeriv 4 (centerStrippedMass N) 0=(π^4/8)*(3*relativeA N-4*relativeG N):=by
  let f:ℝ→ℝ:=fun m=>(partition 1 N m).re/(partition 1 N 0).re
  let g:ℝ→ℝ:=fun m=>(partition 1 1 m).re/(partition 1 1 0).re
  let h:=centerStrippedMass N
  have F:f 0=1:=div_self (actual_mass_zero_nonzero N)
  have G0:g 0=1:=div_self (actual_mass_zero_nonzero 1)
  have Gnz:g 0≠0:=by rw [G0];norm_num
  have H:h 0=1:=by change f 0/g 0=1;rw [F,G0];norm_num
  have C:ContDiffAt ℝ 4 h 0:=by
    change ContDiffAt ℝ 4 (fun t=>f t/g t) 0
    exact S.div S₁ Gnz
  have near:∀ᶠt in 𝓝 0,g t≠0:=S₁.continuousAt.eventually_ne Gnz
  have E:(fun t=>h t*g t)=ᶠ[𝓝 0] f:=by
    filter_upwards [near] with t ht
    change (f t/g t)*g t=f t
    exact div_mul_cancel₀ _ ht
  have g2:iteratedDeriv 2 g 0= -(π^2/2)*(1/2):=by
    exact (J₂ 1).trans (by rw [rank_one_actual.1])
  have g4:iteratedDeriv 4 g 0=(π^4/8)*(3*(3/2)-4*(1/2)):=by
    exact (J₄ 1).trans (by rw [rank_one_actual.1,rank_one_actual.2])
  have Cg:ContDiffAt ℝ 4 g 0:=S₁
  change iteratedDeriv 1 g 0=0 at O₁
  change iteratedDeriv 3 g 0=0 at O₃
  have e2:h 0*iteratedDeriv 2 g 0+2*iteratedDeriv 1 h 0*iteratedDeriv 1 g 0+
      iteratedDeriv 2 h 0*g 0=iteratedDeriv 2 f 0:=by
    calc
      _=∑i∈range 3,(2:ℕ).choose i*iteratedDeriv i h 0*iteratedDeriv (2-i) g 0:=by
        norm_num [sum_range_succ,iteratedDeriv_zero,show Nat.choose 4 2=6 by decide]
      _=iteratedDeriv 2 (fun t=>h t*g t) 0:=
        (iteratedDeriv_fun_mul (C.of_le (by norm_num)) (Cg.of_le (by norm_num))).symm
      _=_:=E.iteratedDeriv_eq 2
  rw [H,G0,O₁,g2] at e2
  have h2:iteratedDeriv 2 h 0= -(π^2/2)*relativeG N:=by
    have P:=J₂ N
    change iteratedDeriv 2 f 0= -(π^2/2)*G N at P
    unfold relativeG
    linarith
  refine ⟨h2,?_⟩
  have e4:h 0*iteratedDeriv 4 g 0+4*iteratedDeriv 1 h 0*iteratedDeriv 3 g 0+
      6*iteratedDeriv 2 h 0*iteratedDeriv 2 g 0+
      4*iteratedDeriv 3 h 0*iteratedDeriv 1 g 0+
      iteratedDeriv 4 h 0*g 0=iteratedDeriv 4 f 0:=by
    calc
      _=∑i∈range 5,(4:ℕ).choose i*iteratedDeriv i h 0*iteratedDeriv (4-i) g 0:=by
        norm_num [sum_range_succ,iteratedDeriv_zero,show Nat.choose 4 2=6 by decide]
      _=iteratedDeriv 4 (fun t=>h t*g t) 0:=(iteratedDeriv_fun_mul C Cg).symm
      _=_:=E.iteratedDeriv_eq 4
  rw [H,G0,O₁,O₃,g2,g4,h2] at e4
  have P:=J₄ N
  change iteratedDeriv 4 f 0=(π^4/8)*(3*A N-4*G N) at P
  change iteratedDeriv 4 h 0=_
  unfold relativeA relativeG at *
  linear_combination e4+P

end
end AdS4CFT3.M2AllRankProtectedStressBounds
