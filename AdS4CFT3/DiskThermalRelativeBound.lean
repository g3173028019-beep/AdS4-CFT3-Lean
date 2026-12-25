import AdS4CFT3.DiskThermalTrialCutoff
/-! Consequence for any entropy obtained by true RT minimization:
since the actual admissible deformed trial gives an upper bound on its
entropy change, the relative-entropy deficit has a positive lower bound.
The input is explicitly the entropy comparison, not a claim that the
full nonlinear extremal surface has been constructed. -/
noncomputable section
namespace AdS4CFT3.DiskThermal
open Real Set Filter
open scoped Topology

def relCoefficient (L G R:ℝ):ℝ:=Real.pi*L^2*R^6/(560*G)

theorem relative_margin {L G R:ℝ}(hL:0<L)(hG:0<G)(hR:0<R){S:ℝ→ℝ}
    (h:∀ᶠ m:ℝ in 𝓝[>]0,S m≤trialEntropy L G R m):
    ∀ᶠ m:ℝ in 𝓝[>]0,relCoefficient L G R/2*m^2<modularChange L G R m-S m:=by
  have hp:0<relCoefficient L G R:=by unfold relCoefficient;positivity
  have T:=@relative_second L G R hR
  have T':Tendsto (fun m=>trialRelative L G R m/m^2) (𝓝[>]0) (𝓝 (relCoefficient L G R)):=
    T.mono_left (nhdsWithin_mono _ (fun m hm=>ne_of_gt hm))
  have e:=T'.eventually (eventually_gt_nhds (show relCoefficient L G R/2<relCoefficient L G R by linarith))
  filter_upwards [e,h,self_mem_nhdsWithin] with m em hm m0
  have p:0<m^2:=sq_pos_of_pos m0
  have E:relCoefficient L G R/2*m^2<trialRelative L G R m:=(lt_div_iff₀ p).mp em
  unfold trialRelative at E
  exact E.trans_le (sub_le_sub_left hm _)

theorem coefficient_liminf {L G R:ℝ}(hR:0<R){S:ℝ→ℝ}
    (h:∀ᶠ m:ℝ in 𝓝[>]0,S m≤trialEntropy L G R m)
    {c:ℝ}(hc:c<relCoefficient L G R):
    ∀ᶠ m:ℝ in 𝓝[>]0,c<(modularChange L G R m-S m)/m^2:=by
  have T:=@relative_second L G R hR
  have T':Tendsto (fun m=>trialRelative L G R m/m^2) (𝓝[>]0) (𝓝 (relCoefficient L G R)):=
    T.mono_left (nhdsWithin_mono _ (fun m hm=>ne_of_gt hm))
  have e:=T'.eventually (eventually_gt_nhds hc)
  filter_upwards [e,h] with m e hm
  apply e.trans_le
  unfold trialRelative
  exact div_le_div_of_nonneg_right (sub_le_sub_left hm _) (sq_nonneg _)

#print axioms relative_margin
#print axioms coefficient_liminf
end AdS4CFT3.DiskThermal
