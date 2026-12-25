import AdS4CFT3.ThermalHairPolarDynamicBaldFullCurrentRobinExclusion

/-! # Linear combinations of the true static bald physical and advanced fields

The independent static chart must not be inferred by
dividing out the dynamic frequency. Its polynomial
Hamiltonian rows, mixed constraint, and actual advanced
regularity are homogeneous linear conditions. These are
the statements needed to turn a singular static two-source
matrix into an actual nonzero static exterior mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex
open scoped Topology

def staticAdvancedCombine (a b:ℂ) (U V:Advanced):Advanced:=
  ⟨a*U.size+b*V.size,a*U.matter+b*V.matter,a*U.shift+b*V.shift,
    a*U.normal+b*V.normal,a*U.lapse+b*V.lapse,a*U.volumeJet+b*V.volumeJet⟩

theorem static_advanced_stationary_linear (a b r S:ℂ) (U V:Advanced):
    stationary r S 0 1 (staticAdvancedCombine a b U V)=
      cellCombine a b (stationary r S 0 1 U) (stationary r S 0 1 V):=by
  funext i
  fin_cases i <;> dsimp [stationary,staticAdvancedCombine,cellCombine,pack] <;> ring

theorem bald_static_equations_linear {lam γ:ℂ} {M:ℝ→ℂ} {w v:ℝ→Cell}
    (W:Bald.Static.Equations lam γ M w) (V:Bald.Static.Equations lam γ M v) (a b:ℂ):
    Bald.Static.Equations lam γ M (waveCombine a b w v):=by
  constructor
  · intro r hr i
    have K:=((W.radial r hr i).const_mul a).add ((V.radial r hr i).const_mul b)
    apply K.congr_deriv
    change a*polynomialVelocity r 1 (Bald.f r) (2*r) 0 0 (M r) γ lam 0 (w r) i+
      b*polynomialVelocity r 1 (Bald.f r) (2*r) 0 0 (M r) γ lam 0 (v r) i=_
    fin_cases i <;> dsimp [polynomialVelocity,waveCombine,cellCombine,hamiltonLoad,pack] <;> ring
  · intro r hr
    change lam*(a*w r 1+b*v r 1)/(2*(r:ℂ)^2)=0
    calc _=a*(lam*w r 1/(2*(r:ℂ)^2))+b*(lam*v r 1/(2*(r:ℂ)^2)):=by ring
      _=0:=by rw [W.mixed r hr,V.mixed r hr];ring

theorem bald_static_advanced_regular_linear
    {w v:ℝ→Cell} {U V:ℝ→Advanced} {u0 v0:Advanced}
    (W:Bald.Static.Regular w U u0) (V0:Bald.Static.Regular v V v0) (a b:ℂ):
    Bald.Static.Regular (waveCombine a b w v) (fun r=>staticAdvancedCombine a b (U r) (V r)) (staticAdvancedCombine a b u0 v0):=by
  constructor
  · apply tendsto_pi_nhds.mpr
    intro i
    have L:∀r,asFields (staticAdvancedCombine a b (U r) (V r)) i=a*asFields (U r) i+b*asFields (V r) i:=by
      intro r
      fin_cases i <;> rfl
    have R:asFields (staticAdvancedCombine a b u0 v0) i=a*asFields u0 i+b*asFields v0 i:=by fin_cases i <;> rfl
    rw [R]
    simp_rw [L]
    exact (((tendsto_pi_nhds.mp W.finite) i).const_mul a).add (((tendsto_pi_nhds.mp V0.finite) i).const_mul b)
  · filter_upwards [W.metric,V0.metric] with r e1 e2
    unfold waveCombine
    rw [e1,e2,static_advanced_stationary_linear]

theorem bald_static_advanced_size_matter_limits {w:ℝ→Cell} {U:ℝ→Advanced} {u0:Advanced}
    (W:Bald.Static.Regular w U u0):
    Tendsto (fun r=>w r 2) (𝓝[>](1:ℝ)) (𝓝 u0.size)∧
    Tendsto (fun r=>w r 3) (𝓝[>](1:ℝ)) (𝓝 u0.matter):=by
  constructor
  · apply (show Tendsto (fun r=>(U r).size) _ _ from tendsto_pi_nhds.mp W.finite 0).congr'
    filter_upwards [W.metric] with r e
    rw [e]
    simp [stationary,pack]
  · apply (show Tendsto (fun r=>(U r).matter) _ _ from tendsto_pi_nhds.mp W.finite 1).congr'
    filter_upwards [W.metric] with r e
    rw [e]
    simp [stationary,pack]

theorem static_two_source_kernel {m n α β:ℂ} (D:m*β-n*α=0):
    ∃a b:ℂ,(a≠0∨b≠0)∧a*m+b*n=0∧a*α+b*β=0:=by
  by_cases z:m=0∧n=0
  · by_cases k:α=0∧β=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [z.1],by simp [k.1]⟩
    · refine ⟨β,-α,?_,by simp [z.1,z.2],by ring⟩
      by_contra! h
      exact k ⟨neg_eq_zero.mp h.2,h.1⟩
  · refine ⟨n,-m,?_,by ring,?_⟩
    · by_contra! h
      exact z ⟨neg_eq_zero.mp h.2,h.1⟩
    · linear_combination -D

#print axioms bald_static_advanced_regular_linear
#print axioms static_two_source_kernel
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart

