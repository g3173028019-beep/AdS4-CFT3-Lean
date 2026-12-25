import AdS4CFT3.TwistedHomotopyOpen
import AdS4CFT3.TwistedHomotopyCompact
/-! # Existence and uniqueness of the true canonical level-one ABJM Bethe vacuum
For every rank, the analytic finite-dimensional homotopy starts at its
explicit zero, cannot bifurcate, cannot escape, and cannot meet a logarithmic
wall at positive time. At its endpoint the *unexpanded, exponentiated*
equations hold, not just their continuum or trial approximations. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Finset Filter Set
open scoped Topology
theorem every_stage (N:ℕ):∀t:TwistedContinuation.Interval,∃w:Point N,State t w:=by
  apply TwistedContinuation.propagate_from_zero (fun t w=>State (N:=N) (t:ℝ) w)
    ⟨_,initial N⟩ open_state
  intro ts s w hs ht H
  obtain ⟨v,hv,φ,m,conv⟩:=limit_inside ts s w hs ht H
  have tv:Tendsto (fun n=>((ts (φ n):TwistedContinuation.Interval):ℝ)) atTop (𝓝 (s:ℝ)):=
    continuous_subtypeVal.continuousAt.tendsto.comp (ht.comp m.tendsto_atTop)
  have p:Tendsto (fun n=>(((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 ((s:ℝ),v)):=tv.prodMk_nhds conv
  have E:Tendsto (fun n=>residual (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n))) atTop (𝓝 (residual ((s:ℝ),v))):=
    (smooth_resid _ hv).continuousAt.tendsto.comp p
  have eq:(fun n=>residual (((ts (φ n):TwistedContinuation.Interval):ℝ),w (φ n)))=fun _=>(0:Point N):=funext (fun n=>sub_eq_zero.mpr (H (φ n)).2)
  rw [eq] at E
  exact ⟨v,hv,sub_eq_zero.mp (tendsto_nhds_unique E tendsto_const_nhds)⟩
theorem unique_stage (N:ℕ)(t:TwistedContinuation.Interval):∃!w:Point N,State t w:=by
  obtain ⟨w,S⟩:=every_stage N t;exact ⟨w,S,fun v T=>stage_inj (t:ℝ) T.1 S.1 (T.2.trans S.2.symm)⟩
theorem endpoint_solution {N:ℕ}{w:Point N}(S:State 1 w):hol w∈solutionSet N 1:=(exponentiation_iff 1 S.1).mpr ⟨canonical,final_label S⟩
theorem all_rank_genuine (N:ℕ):∃!w:Point N,chamber w ∧ physicalChart w ∧ label 1 w canonical ∧ hol w∈solutionSet N 1:=by
  obtain ⟨w,S⟩:=every_stage N ⟨1,zero_le_one,le_rfl⟩
  exact ⟨w,⟨S.1,state_chart S,final_label S,endpoint_solution S⟩,fun v h=>unique_with_label (by decide) h.1 S.1 h.2.2.1 (final_label S)⟩
#print axioms every_stage
#print axioms all_rank_genuine
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

