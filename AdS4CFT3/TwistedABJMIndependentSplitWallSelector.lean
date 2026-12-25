import AdS4CFT3.TwistedABJMIndependentSplitWallLimit
import AdS4CFT3.TwistedABJMContinuumSignedWallOrientation
/-! # Separate diagonal force moments without a rowwise strong law
At each physical angular mark the actual pole ratio A/B determines
both signed parts of the force. The continuous selector
(A−B)/(A+B) approximates the absolute force uniformly to error ≤2.
Hence the negative and positive parts can each be extracted using
bounded smooth multipliers, and only the already available weak
signed row laws are needed. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open Real Finset Filter

def clearanceSelector (α β q:ℝ):ℝ:=
    (highClear β q-lowClear α q)/(lowClear α q+highClear β q)

theorem selector_formula (α β q:ℝ):
    clearanceSelector α β q=(Real.cos β-Real.cos α-2*Real.sin q)/(Real.cos α+Real.cos β):=by
  unfold clearanceSelector lowClear highClear
  congr 1 <;>ring

theorem clearance_selector_continuous (α β:ℝ):Continuous (clearanceSelector α β):=by
  rw [show clearanceSelector α β=(fun q=>(Real.cos β-Real.cos α-2*Real.sin q)/(Real.cos α+Real.cos β)) from funext (selector_formula α β)]
  fun_prop

theorem selector_at_walls {α β:ℝ}(A:0<α)(B:0<β)(S:α+β<π):
    clearanceSelector α β (α-π/2)=1 ∧ clearanceSelector α β (π/2-β)= -1:=by
  have P:0<Real.cos α+Real.cos β:=by
    rw [Real.cos_add_cos]
    have h:0<cos ((α+β)/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
    have j:0<cos ((α-β)/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
    positivity
  unfold clearanceSelector lowClear highClear
  rw [Real.sin_sub_pi_div_two,Real.sin_pi_div_two_sub]
  have Q:Real.cos β+Real.cos α≠0:=by rw [add_comm];exact P.ne'
  constructor <;>field_simp [P.ne',Q] <;>ring

theorem relative_clearance_log_defect {a b:ℝ}(A:0<a)(B:0<b):
    0≤|Real.log (a/b)|-(a-b)/(a+b)*Real.log (a/b) ∧
      |Real.log (a/b)|-(a-b)/(a+b)*Real.log (a/b)≤2:=by
  have pos (x y:ℝ)(X:0<x)(Y:0<y)(le: y≤x):
      0≤Real.log (x/y)-(x-y)/(x+y)*Real.log (x/y) ∧
        Real.log (x/y)-(x-y)/(x+y)*Real.log (x/y)≤2:=by
    have H:0<x+y:=add_pos X Y
    have L:0≤Real.log (x/y):=Real.log_nonneg ((one_le_div Y).mpr le)
    have E:Real.log (x/y)-(x-y)/(x+y)*Real.log (x/y)=
      (2*y/(x+y))*Real.log (x/y):=by field_simp <;>ring
    rw [E]
    constructor
    · positivity
    · have h:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos X Y))
        (show 0≤2*y/(x+y) by positivity)
      apply h.trans
      rw [show (2*y/(x+y))*(x/y-1)=2*(x-y)/(x+y) by field_simp <;>ring,div_le_iff₀ H]
      linarith
  rcases le_total a b with h|h
  · have L:Real.log (a/b)≤0:=Real.log_nonpos (div_nonneg A.le B.le) ((div_le_one B).mpr h)
    have E:Real.log (b/a)= -Real.log (a/b):=by rw [←inv_div,Real.log_inv]
    have F:(b-a)/(b+a)= -((a-b)/(a+b)):=by rw [add_comm b a];ring
    rw [abs_of_nonpos L]
    simpa only [E,F,neg_mul_neg] using pos b a B A h
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div B).mpr h))]
    exact pos a b A B h

theorem original_signed_wall_selector_error {α β q:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (Q:q∈openChamber α β):
    let F:=diagonalForce α β q
    let χ:=clearanceSelector α β q
    |max (-F) 0-(χ+1)*F/(-2)|≤1 ∧
      |max F 0-(χ-1)*F/(-2)|≤1:=by
  have ⟨a,b⟩:=positive_two_clearances A B S Q
  have E:=relative_clearance_log_defect a b
  let F:=diagonalForce α β q
  let χ:=clearanceSelector α β q
  have E':0≤|F|+χ*F ∧ |F|+χ*F≤2:=by
    have G:χ= -((lowClear α q-highClear β q)/(lowClear α q+highClear β q)):=by
      dsimp [χ,clearanceSelector];ring
    rw [G];simpa [F,diagonalForce,neg_mul,sub_eq_add_neg] using E
  dsimp
  change |max (-F) 0-(χ+1)*F/(-2)|≤1 ∧ |max F 0-(χ-1)*F/(-2)|≤1
  rcases le_total F 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h),max_eq_right h,abs_of_nonpos h] at *
    exact ⟨abs_le.mpr ⟨by linarith [E'.1],by linarith [E'.2]⟩,
      abs_le.mpr ⟨by linarith [E'.1],by linarith [E'.2]⟩⟩
  · rw [max_eq_right (neg_nonpos.mpr h),max_eq_left h,abs_of_nonneg h] at *
    exact ⟨abs_le.mpr ⟨by linarith [E'.1],by linarith [E'.2]⟩,
      abs_le.mpr ⟨by linarith [E'.1],by linarith [E'.2]⟩⟩

#print axioms original_signed_wall_selector_error
end AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

