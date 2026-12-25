import AdS4CFT3.DistantDiskFLMDiracRadialUV
import Mathlib.Analysis.Calculus.LHopital

/-!
# The actual normalizable response branch at every positive integer mass

The half-sum of the two fundamental integer-mass branches is regular
at the UV boundary, whereas the half-difference carries the source
with the opposite reflection parity. The coupled first-order equation
fixes successive normalizable coefficients. We use a genuine
one-sided l'Hôpital step for z^m g, not a formal Bessel expansion.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracRadial

def linearComb (a b : ℝ) (Y W : Pair) : Pair :=
  ⟨fun z=>a*Y.f z+b*W.f z,fun z=>a*Y.g z+b*W.g z⟩
def response (p : ℝ) (m : ℕ) := linearComb (1/2) (1/2) (decaying p m) (growing p m)
def sourcePart (p : ℝ) (m : ℕ) := linearComb (1/2) (-1/2) (decaying p m) (growing p m)
def UVresponse (p : ℝ) (m : ℕ) := (-1:ℝ)^m*p^m/leading m

theorem linear_solution {p m : ℝ} {Y W : Pair} (H : Solution p m Y) (K : Solution p m W) (a b : ℝ) :
    Solution p m (linearComb a b Y W) := by
  intro z Z; obtain ⟨F,G⟩:=H z Z; obtain ⟨U,V⟩:=K z Z
  constructor
  · apply ((F.const_mul a).fun_add (U.const_mul b)).congr_deriv; unfold linearComb; dsimp; ring
  · apply ((G.const_mul a).fun_add (V.const_mul b)).congr_deriv; unfold linearComb; dsimp; ring

theorem response_solution {p : ℝ} (P : 0<p) (m : ℕ) :
    Solution p (m:ℝ) (response p m) :=
  linear_solution (branch_solution P (-1) (by norm_num) m) (branch_solution P 1 (by norm_num) m) _ _

theorem raising_response (p : ℝ) (m : ℕ) :
    response p (m+1)=raise p m (response p m) := by
  have E (Y Z : Pair) : linearComb (1/2) (1/2) (raise p m Y) (raise p m Z)=
      raise p m (linearComb (1/2) (1/2) Y Z) := by
    cases Y; cases Z; simp only [linearComb,raise,Pair.mk.injEq]; constructor <;> funext z <;> ring
  exact E (decaying p m) (growing p m)

theorem leading_response_step {p : ℝ} (P : 0<p) (m : ℕ) :
    UVresponse p (m+1)= -p*UVresponse p m/(2*(m:ℝ)+1) := by
  unfold UVresponse; rw [leading,pow_succ,pow_succ]; field_simp [(leading_positive m).ne',(show 2*(m:ℝ)+1≠0 by positivity)] <;> ring

theorem regular_second_from_first {p A : ℝ} {m : ℕ} {Y : Pair} (H : Solution p (m:ℝ) Y)
    (F : Tendsto (fun z:ℝ=>Y.f z/z^m) (𝓝[>] (0:ℝ)) (𝓝 A))
    (G : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun z:ℝ=>Y.g z/z^(m+1)) (𝓝[>] (0:ℝ)) (𝓝 (p*A/(2*(m:ℝ)+1))) := by
  have D (z : ℝ) (Z : 0<z) : HasDerivAt (fun z:ℝ=>z^m*Y.g z) (p*z^m*Y.f z) z := by
    apply (((hasDerivAt_id' z).fun_pow m).fun_mul (H z Z).2).congr_deriv
    by_cases M:m=0
    · subst m; simp
    · have Y0 : z^m=z^(m-1)*z := by rw [←pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr M)]
      rw [Y0] at ⊢; field_simp [Z.ne'] <;> ring
  have R := (F.const_mul (p/(2*(m:ℝ)+1)))
  rw [show p/(2*(m:ℝ)+1)*A=p*A/(2*(m:ℝ)+1) by ring] at R
  have J : Tendsto (fun z:ℝ=>(p*z^m*Y.f z)/((2*(m:ℝ)+1)*z^(2*m))) (𝓝[>] (0:ℝ))
      (𝓝 (p*A/(2*(m:ℝ)+1))) := by
    apply R.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
    rw [pow_mul]; field_simp [Z.ne',(show 2*(m:ℝ)+1≠0 by positivity)] <;> ring
  have T : Tendsto (fun z:ℝ=>(z^m*Y.g z)/z^(2*m+1)) (𝓝[>] (0:ℝ)) (𝓝 (p*A/(2*(m:ℝ)+1))) := by
    apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun z=>p*z^m*Y.f z) (g':=fun z=>(2*(m:ℝ)+1)*z^(2*m))
    · filter_upwards [self_mem_nhdsWithin] with z (Z:0<z) using D z Z
    · exact Eventually.of_forall fun z=>by simpa [Nat.cast_add,Nat.cast_mul] using (hasDerivAt_id' z).fun_pow (2*m+1)
    · filter_upwards [self_mem_nhdsWithin] with z (Z:0<z); positivity
    · exact G
    · have V : Tendsto (fun z:ℝ=>z) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
      simpa using V.pow (2*m+1)
    · exact J
  apply T.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [pow_add,pow_mul,pow_one,pow_succ]; field_simp [Z.ne'] <;> ring

theorem response_UV {p : ℝ} (P : 0<p) (m : ℕ) :
    Tendsto (fun z:ℝ=>(response p m).f z/z^m) (𝓝[>] (0:ℝ)) (𝓝 (UVresponse p m)) ∧
    Tendsto (fun z:ℝ=>(response p m).g z/z^(m+1)) (𝓝[>] (0:ℝ)) (𝓝 (p*UVresponse p m/(2*(m:ℝ)+1))) := by
  induction m with
  | zero =>
    have C : Continuous (fun z:ℝ=>(response p 0).f z) := by unfold response decaying growing branch seed linearComb; dsimp; fun_prop
    have S : Continuous (fun z:ℝ=>(response p 0).g z) := by unfold response decaying growing branch seed linearComb; dsimp; fun_prop
    have F : Tendsto (fun z:ℝ=>(response p 0).f z/z^0) (𝓝[>] (0:ℝ)) (𝓝 (UVresponse p 0)) := by
      have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
      have V : (response p 0).f 0=1 := by norm_num [response,decaying,growing,branch,seed,linearComb]
      rw [V] at H; simpa [UVresponse,leading] using H
    refine ⟨F,regular_second_from_first (response_solution P 0) F ?_⟩
    have H:=S.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
    simpa [response,decaying,growing,branch,seed,linearComb] using H
  | succ m IH =>
    let Y:=response p m
    let W:=response p (m+1)
    have F : Tendsto (fun z:ℝ=>W.f z/z^(m+1)) (𝓝[>] (0:ℝ)) (𝓝 (UVresponse p (m+1))) := by
      rw [leading_response_step P]
      have J:=IH.2.neg
      rw [show -(p*UVresponse p m/(2*(m:ℝ)+1))= -p*UVresponse p m/(2*(m:ℝ)+1) by ring] at J
      apply J.congr; intro z; unfold W; rw [raising_response]; unfold raise; dsimp; ring
    have Q : Tendsto (fun z:ℝ=>z^(m+1)*W.g z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have Z : Tendsto (fun z:ℝ=>z) (𝓝[>] (0:ℝ)) (𝓝 0):=nhdsWithin_le_nhds
      have T:=((Z.pow (2*m+1)).mul (IH.1.neg.add (IH.2.const_mul ((2*(m:ℝ)+1)/p))))
      simp only [zero_pow (Nat.succ_ne_zero _),zero_mul] at T
      apply T.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z0:0<z)
      unfold W; rw [raising_response]; unfold raise factor; dsimp
      rw [pow_add,pow_mul,pow_one,pow_succ]; field_simp [P.ne',Z0.ne'] <;> ring
    exact ⟨F,regular_second_from_first (response_solution P (m+1)) F Q⟩

#print axioms regular_second_from_first
#print axioms response_UV
end AdS4CFT3.DistantDiskFLM.DiracRadial
