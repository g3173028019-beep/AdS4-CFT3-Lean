import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Exact integer-mass radial Dirac solutions in the AdS₄ Poincaré chart

After the standard conformal spinor weight and chiral decomposition
at Euclidean momentum p>0, the radial system is
f'=p g+m f/z, g'=p f−m g/z (m=m_bulk L).
We construct the half-integer-Bessel elementary solutions at
integer m by an actual first-order raising map, preserving the
differential equations and the fundamental Wronskian. No special
function approximation or assumed solution is needed.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracRadial

structure Pair where
  f : ℝ→ℝ
  g : ℝ→ℝ

def Solution (p m : ℝ) (Y : Pair) : Prop :=
  ∀z>0,HasDerivAt Y.f (p*Y.g z+m/z*Y.f z) z ∧
    HasDerivAt Y.g (p*Y.f z-m/z*Y.g z) z

def factor (p m z : ℝ) := (2*m+1)/(p*z)
def raise (p m : ℝ) (Y : Pair) : Pair := ⟨fun z=> -Y.g z,fun z=> -Y.f z+factor p m z*Y.g z⟩
def seed (p s : ℝ) : Pair := ⟨fun z=>exp (s*p*z),fun z=>s*exp (s*p*z)⟩

def branch (p s : ℝ) : ℕ→Pair
  | 0 => seed p s
  | n+1 => raise p n (branch p s n)

theorem seed_solution (p s : ℝ) (S : s^2=1) : Solution p 0 (seed p s) := by
  intro z _
  have E:=((hasDerivAt_id' z).const_mul (s*p)).exp
  constructor
  · apply E.congr_deriv; simp [seed]; ring
  · apply (E.const_mul s).congr_deriv; unfold seed
    linear_combination (norm:=ring_nf) (p*exp (s*p*z))*S

theorem factor_d {p z : ℝ} (P : 0<p) (Z : 0<z) (m : ℝ) :
    HasDerivAt (factor p m) (-(2*m+1)/(p*z^2)) z := by
  apply ((hasDerivAt_const z (2*m+1)).fun_div ((hasDerivAt_id' z).const_mul p) (mul_ne_zero P.ne' Z.ne')).congr_deriv
  field_simp [P.ne',Z.ne'] <;> ring

theorem raise_solution {p m : ℝ} (P : 0<p) {Y : Pair} (H : Solution p m Y) :
    Solution p (m+1) (raise p m Y) := by
  intro z Z; obtain ⟨F,G⟩:=H z Z
  constructor
  · apply G.neg.congr_deriv
    unfold raise factor; dsimp; field_simp [P.ne',Z.ne'] <;> ring
  · apply (F.neg.fun_add ((factor_d P Z m).fun_mul G)).congr_deriv
    unfold raise factor; dsimp; field_simp [P.ne',Z.ne'] <;> ring

theorem branch_solution {p : ℝ} (P : 0<p) (s : ℝ) (S : s^2=1) (m : ℕ) :
    Solution p (m:ℝ) (branch p s m) := by
  induction m with
  | zero => exact seed_solution p s S
  | succ m IH =>
    simpa only [Nat.cast_succ,branch] using raise_solution P IH

def wronskian (Y Z : Pair) (z : ℝ) := Y.f z*Z.g z-Y.g z*Z.f z

theorem raise_wronskian (p m z : ℝ) (Y Z : Pair) :
    wronskian (raise p m Y) (raise p m Z) z= -wronskian Y Z z := by
  unfold wronskian raise; dsimp; ring

theorem seed_wronskian (p z : ℝ) : wronskian (seed p (-1)) (seed p 1) z=2 := by
  unfold wronskian seed; dsimp; simp only [one_mul,neg_one_mul]
  have H : exp (-p*z)*exp (p*z)=1 := by rw [←exp_add,show -p*z+p*z=0 by ring,exp_zero]
  nlinarith only [H]

theorem fundamental_wronskian (p z : ℝ) (m : ℕ) :
    wronskian (branch p (-1) m) (branch p 1 m) z=2*(-1:ℝ)^m := by
  induction m with
  | zero => simpa [branch] using seed_wronskian p z
  | succ m IH => simp only [branch,raise_wronskian,IH,pow_succ]; ring

theorem wronskian_d {p m : ℝ} {Y W : Pair} (A : Solution p m Y) (B : Solution p m W)
    {z : ℝ} (Z : 0<z) : HasDerivAt (wronskian Y W) 0 z := by
  obtain ⟨F,G⟩:=A z Z; obtain ⟨H,J⟩:=B z Z
  apply ((F.fun_mul J).fun_sub (G.fun_mul H)).congr_deriv; ring

def fromData (Y Z : Pair) (u v z : ℝ) :=
  ((u*Z.g z-v*Z.f z)/wronskian Y Z z,(Y.f z*v-Y.g z*u)/wronskian Y Z z)

theorem unique_initial_coeffs {Y Z : Pair} {z : ℝ} (W : wronskian Y Z z≠0) (u v : ℝ) :
    let c:=fromData Y Z u v z
    c.1*Y.f z+c.2*Z.f z=u ∧ c.1*Y.g z+c.2*Z.g z=v := by
  dsimp [fromData]; constructor <;> field_simp [W] <;> unfold wronskian <;> ring

theorem branch_initial_data (p z : ℝ) (m : ℕ) (u v : ℝ) :
    let Y:=branch p (-1) m; let Z:=branch p 1 m; let c:=fromData Y Z u v z
    c.1*Y.f z+c.2*Z.f z=u ∧ c.1*Y.g z+c.2*Z.g z=v := by
  apply unique_initial_coeffs
  rw [fundamental_wronskian]; positivity

#print axioms raise_solution
#print axioms fundamental_wronskian
#print axioms branch_initial_data
end AdS4CFT3.DistantDiskFLM.DiracRadial
