import AdS4CFT3.TwistedHomotopyKernels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! # Uniform phase tail of the principal logarithmic interaction
The exact phase is 2 atan(sinh s / cos α), determined from both sine
and cosine of the unwrapped argument, not merely its tangent modulo π.
Since 0<cos α≤1, its convergence to π as s→+∞ is uniform even for angles
approaching the two chamber walls. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Set Filter
open scoped Topology
theorem B_formula {a:ℝ}(ha:angle a)(s:ℝ):B s a=2*Real.arctan (Real.sinh s/Real.cos a):=by
  let z:=Complex.exp (sa s a);let u:=1-I*z;let v:=1+I*z
  let th:=u.arg-v.arg
  have re:z.re=Real.exp s*Real.cos a:=by simp [z,sa,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hz:0<z.re:=inside (sa_strip ha s)
  have n:‖z‖=Real.exp s:=by simp [z,Complex.norm_exp,sa,Complex.mul_re]
  obtain ⟨nu,nv⟩:=right_regular hz
  have pu:‖u‖≠0:=norm_ne_zero_iff.mpr nu;have pv:‖v‖≠0:=norm_ne_zero_iff.mpr nv
  have si:Real.sin th=(-2*z.re)/(‖u‖*‖v‖):=by
    dsimp only [th];rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg nu,Complex.cos_arg nv,
      div_mul_div_comm,div_mul_div_comm,←sub_div];congr 1;simp [u,v,Complex.mul_re,Complex.mul_im];ring
  have co:Real.cos th=(1-(Real.exp s)^2)/(‖u‖*‖v‖):=by
    dsimp only [th];rw [Real.cos_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg nu,Complex.cos_arg nv,
      div_mul_div_comm,div_mul_div_comm,←add_div];congr 1
    have E:Complex.normSq z=(Real.exp s)^2:=by rw [Complex.normSq_eq_norm_sq,n]
    simp only [Complex.normSq_apply] at E;simp [u,v,Complex.mul_re,Complex.mul_im];nlinarith
  have E:(L (sa s a)).im=2*th:=by simp [L,u,v,z,th,Complex.mul_im,Complex.log_im]
  have range:=sharp_phase (sa_strip ha s);rw [E] at range
  have HA:-(Real.pi/2)<th+Real.pi/2:=by linarith [range.1]
  have HB:th+Real.pi/2<Real.pi/2:=by linarith [range.2]
  have cos:0<Real.cos a:=Real.cos_pos_of_mem_Ioo ha
  have e:Real.exp s*Real.exp (-s)=1:=by rw [←Real.exp_add];simp
  have tan:Real.tan (th+Real.pi/2)= -(Real.sinh s/Real.cos a):=by
    rw [Real.tan_eq_sin_div_cos,Real.sin_add_pi_div_two,Real.cos_add_pi_div_two,co,si,←neg_div,show -(-2*z.re)=2*z.re by ring,
      div_div_div_cancel_right₀ (mul_ne_zero pu pv),re,Real.sinh_eq]
    field_simp [cos.ne',Real.exp_ne_zero];linear_combination -e
  have A:=Real.arctan_tan HA HB;rw [tan,Real.arctan_neg] at A
  unfold B;rw [E];linarith
theorem uniform_phase_tail {ε:ℝ}(hε:0<ε):
    ∃D:ℝ,0≤D ∧ ∀s≥D,∀a,angle a→Real.pi-ε≤B s a:=by
  have t:=tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have ev:=t.eventually (lt_mem_nhds (show (Real.pi-ε)/2<Real.pi/2 by linarith))
  obtain ⟨M,hM⟩:=eventually_atTop.1 ev
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro s hs a ha
  have ss:0≤s:=(le_max_left _ _).trans hs
  have h: (Real.pi-ε)/2<Real.arctan (Real.sinh s):=hM _ (((le_max_right _ _).trans hs).trans (Real.self_le_sinh_iff.mpr ss))
  have pos:=Real.cos_pos_of_mem_Ioo ha
  have inc:Real.sinh s≤Real.sinh s/Real.cos a:=(le_div_iff₀ pos).mpr (mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr ss) (Real.cos_le_one a))
  rw [B_formula ha];linarith [Real.arctan_le_arctan_iff.mpr inc]
#print axioms uniform_phase_tail
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
