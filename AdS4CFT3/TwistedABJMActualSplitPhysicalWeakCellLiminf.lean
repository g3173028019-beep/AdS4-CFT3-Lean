import AdS4CFT3.TwistedABJMActualSplitPhysicalCellLiminf
import AdS4CFT3.TwistedABJMActualSplitPhysicalNonatomicLimit
/-! # Exact local continuum lower limit on the actual split vacuum roots

The genuine active split family has atomless weak subsequences.
Every closed macroscopic interval then has convergent physical
occupation fraction by Portmanteau. At each fixed strict physical
test angle, the normalized true short-kernel sum restricted to
the actual roots in that interval has lower limit at least
  mass(I)^2 / length(I) * bethePoly(D,d+alpha)/(2π).
This is the local cell lower bound of the true continuum
functional, not yet the global saddle convergence theorem:
the actual marks may vary, the physical angular mean must be
preserved across cells, and a matching recovery sequence remains
to be supplied.
-/
noncomputable section
open scoped Classical Topology ENNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Filter MeasureTheory Finset
open AdS4CFT3.Twisted
variable {k:ℕ}

theorem actual_split_physical_local_occupation_limit(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (μ:ProbabilityMeasure ℝ)(φ:ℕ→ℕ)(M:StrictMono φ)
    (L:Tendsto (fun n=>actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n))
      (actualSplitPhysicalRadialFamily k hk θ P Bal (φ n))) atTop (𝓝 μ))
    {l u:ℝ}(LU:l<u):
    Tendsto (fun n=>((actualEqualPhysicalInterval (actualSplitPhysicalRadialFamily k hk θ P Bal (φ n))
        (Real.sqrt ((φ n+1:ℕ):ℝ)*l) (Real.sqrt ((φ n+1:ℕ):ℝ)*u)).card:ℝ)/
      ((φ n+1:ℕ):ℝ)) atTop (𝓝 (((μ:Measure ℝ) (Set.Icc l u)).toReal)):=by
  have Atom:=actual_split_physical_any_weak_limit_atomless hk θ P Bal μ φ M L
  have B:(μ:Measure ℝ) (frontier (Set.Icc l u))=0:=by
    rw [frontier_Icc LU.le,show ({l,u}:Set ℝ)={l}∪{u} by ext; simp [or_comm]]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [Atom l,Atom u,zero_add])) (zero_le)
  have E:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' L B
  have R: Tendsto (fun n=>((actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n))
      (actualSplitPhysicalRadialFamily k hk θ P Bal (φ n)):Measure ℝ) (Set.Icc l u)).toReal)
    atTop (𝓝 (((μ:Measure ℝ) (Set.Icc l u)).toReal)):=
    (ENNReal.tendsto_toReal (measure_ne_top (μ:Measure ℝ) (Set.Icc l u))).comp E
  simp_rw [actual_empirical_interval_from_count] at R
  exact R

theorem actual_split_physical_weak_cell_liminf(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)(α:ℝ)
    (A:α∈actualSplitAllowedAngles (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    (μ:ProbabilityMeasure ℝ)(φ:ℕ→ℕ)(M:StrictMono φ)
    (L:Tendsto (fun n=>actualEqualScaledEmpiricalProbability (Nat.succ_pos (φ n))
      (actualSplitPhysicalRadialFamily k hk θ P Bal (φ n))) atTop (𝓝 μ))
    {l u:ℝ}(LU:l<u){q:ℝ}
    (Q:q<(((μ:Measure ℝ) (Set.Icc l u)).toReal)^2/(u-l)*
        (bethePoly (actualSplitOrderedCharges θ) (actualSplitAngleCenter θ+α)/(2*Real.pi))):
    let x(n:ℕ):=actualSplitPhysicalRadialFamily k hk θ P Bal (φ n)
    let J(n:ℕ):=actualEqualPhysicalInterval (x n) (Real.sqrt ((φ n+1:ℕ):ℝ)*l) (Real.sqrt ((φ n+1:ℕ):ℝ)*u)
    ∀ᶠ n:ℕ in atTop,q≤
      (∑i∈J n,∑j∈J n,actualSplitPhysicalKernel (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) α
        (x n i-x n j))/(((φ n+1:ℕ):ℝ)*Real.sqrt ((φ n+1:ℕ):ℝ)):=by
  let r(n:ℕ):ℕ:=φ n+1
  let x(n:ℕ):Fin (r n)→ℝ:=actualSplitPhysicalRadialFamily k hk θ P Bal (φ n)
  let J(n:ℕ):Finset (Fin (r n)):=actualEqualPhysicalInterval (x n) (Real.sqrt (r n:ℝ)*l) (Real.sqrt (r n:ℝ)*u)
  have Par:=actual_split_centered_parameters θ P Bal
  have F:=actual_split_physical_local_occupation_limit hk θ P Bal μ φ M L LU
  have T:Tendsto r atTop atTop:=(tendsto_add_atTop_nat 1).comp M.tendsto_atTop
  have X(n:ℕ)(i:Fin (r n))(hi:i∈J n):x n i∈Set.Icc (Real.sqrt (r n:ℝ)*l) (Real.sqrt (r n:ℝ)*u):=
    (Finset.mem_filter.mp hi).2
  have QM:bethePoly (actualSplitCenteredCharges (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)) α=
      bethePoly (actualSplitOrderedCharges θ) (actualSplitAngleCenter θ+α):=
    (actual_split_centered_bethe_polynomial θ Bal α).symm
  rw [←QM] at Q
  exact actual_split_physical_local_liminf r (fun _=>Nat.succ_pos _) T x J Par.1 A LU X F Q

#print axioms actual_split_physical_weak_cell_liminf
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
