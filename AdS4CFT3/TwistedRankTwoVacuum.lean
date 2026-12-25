import AdS4CFT3.TwistedRankTwoBranch
import AdS4CFT3.TwistedRankTwoRegular
import AdS4CFT3.TwistedBetheIsolation
/-! # Certified interacting genus-three Bethe vacuum, including full-space isolation
For k=1, N=2, on an explicit branch of the finite saturated equations, a
unique r∈[3,4] lies in [3.634145,3.634146]. Its orbit has distinct eigenvalues
in both gauge groups, no pole, positive finite original handle and invertible
ordinary Jacobian. It is an isolated zero in the complete complex Cartan space. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
open Complex Finset Set
theorem z2_regular {r:ℝ}(h:3≤r):regular (z2 r):=by
  have nz:=z2_nonzero (r:=r) (by linarith:0<r)
  refine ⟨nz,?_⟩;intro i j
  let x:=z2 r (low i);let y:=z2 r (high j)
  have hx:x≠0:=nz _
  change x+I*y≠0
  rw [show x+I*y=x*(1+I*(y/x)) by field_simp [hx]];exact mul_ne_zero hx (z2_scattering h i j).2
theorem z2_separated {r:ℝ}(h:3≤r):separated (z2 r):=by
  exact ⟨two_injective h,(starRingEnd ℂ).injective.comp (two_injective h)⟩
theorem z2_isolated {r:ℝ}(hr:3≤r)(h:eqn r=0):IsolatedAt (zeroSet 2 1) (z2 r):=
  isolated_polynomial (z2_regular hr) (nonsingular_isolated (z2_nonzero (by linarith)) (z2_scattering hr) (finite_solution hr h) (z2_det hr h))
def Certified (r:ℝ):Prop:=eqn r=0 ∧ regular (z2 r) ∧ separated (z2 r) ∧ IsolatedAt (zeroSet 2 1) (z2 r)
    ∧ z2 r∈solutionSet 2 1 ∧ (ordinaryAt 1 (z2 r)).det≠0 ∧ 0<(handleAt 1 (z2 r)).re
attribute [local irreducible] z2 ordinaryAt handleAt in
theorem interacting_vacuum:∃!r:ℝ,r∈Icc (3634145/1000000:ℝ) (3634146/1000000) ∧ Certified r:=by
  obtain ⟨r,⟨hr,h⟩,uq⟩:=certified_root
  have lo:3≤r:=(show (3:ℝ)≤3634145/1000000 by norm_num).trans hr.1
  refine ⟨r,⟨hr,h,z2_regular lo,z2_separated lo,z2_isolated lo h,finite_solution lo h,z2_det lo h,z2_positive lo h⟩,?_⟩
  intro s hs;exact uq s ⟨hs.1,hs.2.1⟩
#print axioms interacting_vacuum
end AdS4CFT3.Twisted.AlgebraicBethe.RankTwo
