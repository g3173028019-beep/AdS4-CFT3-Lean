import AdS4CFT3.TwistedABJMClosedSquareLoopConstraint
/-! # The normalized loops of two chiral squares sharing one zero
This is the scalar algebra needed for the next overlapping-square
physical charts. Suppose the common zero defect a is proportional
to the product of the two outer pole defects on either side,
and each secondary zero defect c_i has two proportional outer
poles. The two superpotential multiplicative loop identities
give exact divided relations and the shared product condition.
At a zero-defect limit with finite coefficients the resulting
necessary conditions are A D₁ D₂=C B₁ B₂ and B_i+D_i=1.
The true shared-zero physical coefficient normalization must be
supplied by original microscopic row identities; it is not
postulated here as already verified. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter

theorem shared_zero_overlap_loop_algebra
    {a c₁ c₂ b₁ b₂ d₁ d₂ A B₁ B₂ C D₁ D₂:ℂ}
    (n₁:c₁≠0)(n₂:c₂≠0)
    (E:a=A*d₁*d₂)(F:a=C*b₁*b₂)
    (L₁:b₁=B₁*c₁)(L₂:b₂=B₂*c₂)(R₁:d₁=D₁*c₁)(R₂:d₂=D₂*c₂)
    (loop₁:(1-a)*(1-c₁)=(1-b₁)*(1-d₁))
    (loop₂:(1-a)*(1-c₂)=(1-b₂)*(1-d₂)):
    A*D₁*D₂=C*B₁*B₂∧
    B₁+D₁=1+A*D₁*D₂*c₂-a+B₁*D₁*c₁∧
    B₂+D₂=1+A*D₁*D₂*c₁-a+B₂*D₂*c₂:=by
  rw [R₁,R₂] at E
  rw [L₁,L₂] at F
  rw [L₁,R₁] at loop₁
  rw [L₂,R₂] at loop₂
  refine ⟨?_,?_,?_⟩
  · apply mul_right_cancel₀ (mul_ne_zero n₁ n₂)
    linear_combination F-E
  · apply mul_right_cancel₀ n₁
    linear_combination loop₁+E
  · apply mul_right_cancel₀ n₂
    linear_combination loop₂+E

theorem shared_zero_overlap_finite_loop_limit {ι:Type*}{F:Filter ι}[NeBot F]
    (a c₁ c₂ A B₁ B₂ C D₁ D₂:ι→ℂ)
    (A₀ B₁₀ B₂₀ C₀ D₁₀ D₂₀:ℂ)
    (a0:Tendsto a F (𝓝 0))(c10:Tendsto c₁ F (𝓝 0))(c20:Tendsto c₂ F (𝓝 0))
    (HA:Tendsto A F (𝓝 A₀))(HB₁:Tendsto B₁ F (𝓝 B₁₀))(HB₂:Tendsto B₂ F (𝓝 B₂₀))
    (HC:Tendsto C F (𝓝 C₀))(HD₁:Tendsto D₁ F (𝓝 D₁₀))(HD₂:Tendsto D₂ F (𝓝 D₂₀))
    (E:∀ᶠt in F,A t*D₁ t*D₂ t=C t*B₁ t*B₂ t∧
      B₁ t+D₁ t=1+A t*D₁ t*D₂ t*c₂ t-a t+B₁ t*D₁ t*c₁ t∧
      B₂ t+D₂ t=1+A t*D₁ t*D₂ t*c₁ t-a t+B₂ t*D₂ t*c₂ t):
    A₀*D₁₀*D₂₀=C₀*B₁₀*B₂₀∧B₁₀+D₁₀=1∧B₂₀+D₂₀=1:=by
  have Aprod: Tendsto (fun t=>A t*D₁ t*D₂ t) F (𝓝 (A₀*D₁₀*D₂₀)):=(HA.mul HD₁).mul HD₂
  have Cprod: Tendsto (fun t=>C t*B₁ t*B₂ t) F (𝓝 (C₀*B₁₀*B₂₀)):=(HC.mul HB₁).mul HB₂
  have P:=tendsto_nhds_unique Aprod (Cprod.congr' (E.mono (fun t h=>h.1.symm)))
  have R₁:Tendsto (fun t=>1+A t*D₁ t*D₂ t*c₂ t-a t+B₁ t*D₁ t*c₁ t) F (𝓝 1):=by
    simpa only [mul_zero,add_zero,sub_zero] using
      ((tendsto_const_nhds.add (Aprod.mul c20)).sub a0).add ((HB₁.mul HD₁).mul c10)
  have R₂:Tendsto (fun t=>1+A t*D₁ t*D₂ t*c₁ t-a t+B₂ t*D₂ t*c₂ t) F (𝓝 1):=by
    simpa only [mul_zero,add_zero,sub_zero] using
      ((tendsto_const_nhds.add (Aprod.mul c10)).sub a0).add ((HB₂.mul HD₂).mul c20)
  exact ⟨P,tendsto_nhds_unique (HB₁.add HD₁) (R₁.congr' (E.mono (fun t h=>h.2.1.symm))),
    tendsto_nhds_unique (HB₂.add HD₂) (R₂.congr' (E.mono (fun t h=>h.2.2.symm)))⟩

#print axioms shared_zero_overlap_loop_algebra
#print axioms shared_zero_overlap_finite_loop_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
