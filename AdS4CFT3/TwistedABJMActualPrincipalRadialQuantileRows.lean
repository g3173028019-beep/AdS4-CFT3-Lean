import AdS4CFT3.TwistedABJMActualPrincipalPhaseTail
import AdS4CFT3.TwistedABJMActualRadialShellCounting
import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
/-! # Opposite-node radial quantile ranks from actual Bethe integers

Each genuine principal lower Bethe integer equals minus the number
of upper roots above its real logarithmic radial position, plus the
CS angle and an error controlled by exponentially weighted radial
neighbors. The analogous upper row counts lower roots strictly
below that upper root, and retains the true physical η source.
Summing the uniform phase-tail bound gives errors ≤2B/(1−e⁻¹)
for an actual radial unit-shell population bound B. No uniform
angular margin, root spacing, radial order, or density limit is
used for these exact finite equations and estimates.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}

def actualLowerOppositeAbove(w:CoeffPoint N)(i:Fin N):ℕ:=
  (univ.filter fun j:Fin N=>(w (.inl i)).re<(w (.inr j)).re).card

def actualUpperOppositeBelow(w:CoeffPoint N)(j:Fin N):ℕ:=
  (univ.filter fun i:Fin N=>(w (.inl i)).re<(w (.inr j)).re).card

theorem actual_principal_lower_phase_step_sum(w:CoeffPoint N)(i:Fin N):
    (∑j:Fin N,actualPrincipalRadialPhaseStep (actualPrincipalPairDifference w i j))=
      -(2*Real.pi)*(actualLowerOppositeAbove w i:ℝ):=by
  unfold actualPrincipalRadialPhaseStep actualPrincipalPairDifference actualLowerOppositeAbove
  simp only [Complex.sub_re,sub_pos]
  rw [←Finset.sum_filter]
  simp [mul_comm]

theorem actual_principal_upper_phase_step_sum(w:CoeffPoint N)(j:Fin N):
    (∑i:Fin N,actualPrincipalRadialPhaseStep (actualPrincipalPairDifference w i j))=
      -(2*Real.pi)*(actualUpperOppositeBelow w j:ℝ):=by
  unfold actualPrincipalRadialPhaseStep actualPrincipalPairDifference actualUpperOppositeBelow
  simp only [Complex.sub_re,sub_pos]
  rw [←Finset.sum_filter]
  simp [mul_comm]

theorem actual_principal_lower_phase_sum_error(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalCartanStrip θ w)
    {B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)(i:Fin N):
    |(∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).im) + (2*Real.pi)*(actualLowerOppositeAbove w i:ℝ)|≤
      4*Real.pi*(B/(1-Real.exp (-1))):=by
  let f(j:Fin N):ℝ:=(actualPrincipalCartanLogEdges θ w i j).im-
    actualPrincipalRadialPhaseStep (actualPrincipalPairDifference w i j)
  have E:(∑j:Fin N,f j)=(∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)+(2*Real.pi)*(actualLowerOppositeAbove w i:ℝ):=by
    unfold f
    rw [Finset.sum_sub_distrib,actual_principal_lower_phase_step_sum]
    ring
  rw [←E]
  calc
    _≤∑j:Fin N,|f j|:=Finset.abs_sum_le_sum_abs f univ
    _≤∑j:Fin N,4*Real.pi*min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹:=by
      apply Finset.sum_le_sum
      intro j _
      rw [actual_radial_tail_weight_eq]
      exact actual_principal_matter_phase_radial_tail θ _ Bal (S i j)
    _=4*Real.pi*(∑j:Fin N,min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹):=by
      simp_rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left ((actual_radial_row_tail_population_bound w B0 H).1 i) (by positivity)

theorem actual_principal_upper_phase_sum_error(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalCartanStrip θ w)
    {B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)(j:Fin N):
    |(∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)+(2*Real.pi)*(actualUpperOppositeBelow w j:ℝ)|≤
      4*Real.pi*(B/(1-Real.exp (-1))):=by
  let f(i:Fin N):ℝ:=(actualPrincipalCartanLogEdges θ w i j).im-
    actualPrincipalRadialPhaseStep (actualPrincipalPairDifference w i j)
  have E:(∑i:Fin N,f i)=(∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)+(2*Real.pi)*(actualUpperOppositeBelow w j:ℝ):=by
    unfold f
    rw [Finset.sum_sub_distrib,actual_principal_upper_phase_step_sum]
    ring
  rw [←E]
  calc
    _≤∑i:Fin N,|f i|:=Finset.abs_sum_le_sum_abs f univ
    _≤∑i:Fin N,4*Real.pi*min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹:=by
      apply Finset.sum_le_sum
      intro i _
      rw [actual_radial_tail_weight_eq]
      exact actual_principal_matter_phase_radial_tail θ _ Bal (S i j)
    _=4*Real.pi*(∑i:Fin N,min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹):=by
      simp_rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left ((actual_radial_row_tail_population_bound w B0 H).2 j) (by positivity)

def actualPrincipalQuantileError(B:ℝ):ℝ:=2*(B/(1-Real.exp (-1)))

theorem actual_principal_lower_bethe_quantile_row(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(L:actualPrincipalIntegerLabel k η θ w n)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalCartanStrip θ w)
    {B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)(i:Fin N):
    |(n (.inl i):ℝ)+(actualLowerOppositeAbove w i:ℝ)-(k:ℝ)*(w (.inl i)).im/(2*Real.pi)|≤
      actualPrincipalQuantileError B:=by
  have E:=congrArg Complex.im (L (.inl i))
  change ((k:ℂ)*w (.inl i)+∑j:Fin N,actualPrincipalCartanLogEdges θ w i j).im=
    ((n (.inl i):ℂ)*(2*(Real.pi:ℂ)*I)).im at E
  simp only [Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at E
  norm_num at E
  have S':=(actual_principal_lower_phase_sum_error θ w Bal S B0 H i)
  let x:ℝ:=(n (.inl i):ℝ)+(actualLowerOppositeAbove w i:ℝ)-(k:ℝ)*(w (.inl i)).im/(2*Real.pi)
  have p:0<2*Real.pi:=by positivity
  have V:2*Real.pi*x=(∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)+(2*Real.pi)*(actualLowerOppositeAbove w i:ℝ):=by
    unfold x
    rw [mul_sub,mul_add,mul_comm (2*Real.pi) (_/(2*Real.pi)),div_mul_cancel₀ _ p.ne']
    linarith [E]
  rw [←V,abs_mul,abs_of_pos p] at S'
  unfold actualPrincipalQuantileError
  change |x|≤_
  exact (le_of_mul_le_mul_left (show 2*Real.pi*|x|≤2*Real.pi*(2*(B/(1-Real.exp (-1)))) by linarith) p)

theorem actual_principal_upper_bethe_quantile_row(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(L:actualPrincipalIntegerLabel k η θ w n)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(S:actualPrincipalCartanStrip θ w)
    {B:ℝ}(B0:0≤B)(H:actualRadialRowShellPopulationBound w B)(j:Fin N):
    |(n (.inr j):ℝ)+(actualUpperOppositeBelow w j:ℝ)-((k:ℝ)*(w (.inr j)).im+η.im)/(2*Real.pi)|≤
      actualPrincipalQuantileError B:=by
  have E:=congrArg Complex.im (L (.inr j))
  change (η+((k:ℂ)*w (.inr j)+∑i:Fin N,actualPrincipalCartanLogEdges θ w i j)).im=
    ((n (.inr j):ℂ)*(2*(Real.pi:ℂ)*I)).im at E
  simp only [Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at E
  norm_num at E
  have S':=(actual_principal_upper_phase_sum_error θ w Bal S B0 H j)
  let x:ℝ:=(n (.inr j):ℝ)+(actualUpperOppositeBelow w j:ℝ)-((k:ℝ)*(w (.inr j)).im+η.im)/(2*Real.pi)
  have p:0<2*Real.pi:=by positivity
  have V:2*Real.pi*x=(∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)+(2*Real.pi)*(actualUpperOppositeBelow w j:ℝ):=by
    unfold x
    rw [mul_sub,mul_add,mul_comm (2*Real.pi) (_/(2*Real.pi)),div_mul_cancel₀ _ p.ne']
    linarith [E]
  rw [←V,abs_mul,abs_of_pos p] at S'
  unfold actualPrincipalQuantileError
  change |x|≤_
  exact (le_of_mul_le_mul_left (show 2*Real.pi*|x|≤2*Real.pi*(2*(B/(1-Real.exp (-1)))) by linarith) p)

#print axioms actual_principal_lower_bethe_quantile_row
#print axioms actual_principal_upper_bethe_quantile_row
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
