import AdS4CFT3.TwistedABJMInfinityEscapeCompactness
import Mathlib.Analysis.SpecificLimits.Basic
/-! # Quantifier-level local bound for all regular Bethe vacua
For a fixed rank, positive level, and reciprocal fugacity satisfying
the discrete nonresonance condition, there is a single small mass
neighborhood and a single finite radius containing *all* regular
physical solutions. This is not just boundedness of a chosen
analytic branch: failure of a common bound would construct a
sequence of actual vacua with norm tending to infinity. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Filter Complex
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem uniform_local_no_infinite_holonomy (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1):
    ∃ε M:ℝ,0<ε ∧ 0<M ∧
      ∀(t:ℂ)(x y:J→ℂ),‖t‖<ε→solutions k τ (pairedMass a b t) x y→
        configurationRegular (pairedMass a b t) x y→cartanRadius x y≤M:=by
  by_contra! bad
  have choose_sequence(n:ℕ):∃t:ℂ,∃x y:J→ℂ,‖t‖<1/((n:ℝ)+1) ∧
      solutions k τ (pairedMass a b t) x y ∧ configurationRegular (pairedMass a b t) x y ∧
      (n:ℝ)+1<cartanRadius x y:=by
    exact bad (1/((n:ℝ)+1)) ((n:ℝ)+1) (by positivity) (by positivity)
  choose t x y hmass hs hr hnorm using choose_sequence
  have ht:Tendsto t atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hmass n).le) (tendsto_one_div_add_atTop_nhds_zero_nat)
  have H0:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have H:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=tendsto_atTop_mono (fun n=>le_add_of_nonneg_right (by norm_num)) H0
  exact bounded_sequence_excludes_infinity k hk na nb nt NR t x y ht hs hr
    (tendsto_atTop_mono (fun n=>(hnorm n).le) H)

#print axioms uniform_local_no_infinite_holonomy
end AdS4CFT3.Twisted.CyclicSector.Star

