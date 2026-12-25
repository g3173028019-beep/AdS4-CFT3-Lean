import AdS4CFT3.TwistedABJMActualSplitPairedStationarity
import Mathlib.Analysis.Convex.Extrema
/-! # Genuine whole affine split Yang–Yang saddle, not a truncated solution

The physical finite Sion construction was initially carried out on
compact radial/angle boxes. Its proved strict interior on both sides
makes it a local minimax on the complete mean-constrained physical
domains. Actual radial convexity and angle concavity turn the local
extrema into global ones. Thus inequalities against every real mean-zero
radial trial and every split natural-angle trial of physical mean −d
are available, with neither a box nor a radius hypothesis in the
comparison. This is the variational starting point of the actual
general split large-N coercivity/density argument.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Filter Finset
variable {N k:ℕ}{A B d:ℝ}

def actualSplitFullAngleSet(N:ℕ)(A B d:ℝ):Set (ActualPairedRealPoint N):=
  actualSplitPairedAllowed N A B∩actualSplitMeanSet N (-(N:ℝ)*d)

theorem actual_split_full_saddle_radial(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B):
    IsMinOn (fun x=>actualSplitPairedEnergy k A B d x S.δ) (actualSplitMeanSet N 0) S.x:=by
  have X:S.x∈actualSplitMeanSet N 0:=S.x_mem.2
  have Near:∀ᶠx in 𝓝[actualSplitMeanSet N 0] S.x,x∈actualSplitRadialBox N S.radialBox:=by
    have H:∀ᶠx in 𝓝 S.x,‖x‖<S.radialBox:=continuous_norm.continuousAt.eventually (eventually_lt_nhds S.x_interior)
    filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x Hx XM
    exact (actual_split_radial_box_mem _ _).mpr ⟨Hx.le,XM⟩
  have Min:IsLocalMinOn (fun x=>actualSplitPairedEnergy k A B d x S.δ) (actualSplitMeanSet N 0) S.x:=by
    filter_upwards [Near] with x X
    exact S.saddle x X S.δ S.δ_mem
  exact IsMinOn.of_isLocalMinOn_of_convexOn X Min
    ((actual_split_paired_energy_radial_convex k A B d P S.δ (actual_split_saddle_allowed S)).subset
      (subset_univ _) (actual_split_mean_convex N 0))

theorem actual_split_full_saddle_angle(hN:0<N)(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    IsMaxOn (actualSplitPairedEnergy k A B d S.x) (actualSplitFullAngleSet N A B d) S.δ:=by
  have X:S.δ∈actualSplitFullAngleSet N A B d:=⟨actual_split_saddle_allowed S,S.δ_mem.2⟩
  have Int:=actual_split_saddle_angle_interior hN S P D
  have NearCoord (i : Fin N) :∀ᶠδ in 𝓝 S.δ,S.lowerCut<δ i∧δ i<S.upperCut:=
    ((continuous_apply i).continuousAt.eventually (eventually_gt_nhds (Int i).1)).and
      ((continuous_apply i).continuousAt.eventually (eventually_lt_nhds (Int i).2))
  have Near0:∀ᶠδ in 𝓝 S.δ,∀i:Fin N,S.lowerCut<δ i∧δ i<S.upperCut:=Filter.eventually_all.mpr NearCoord
  have Near:∀ᶠδ in 𝓝[actualSplitFullAngleSet N A B d] S.δ,δ∈actualSplitAngleBox N d S.lowerCut S.upperCut:=by
    filter_upwards [Near0.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ Hδ DM
    exact (actual_split_angle_box_mem _ _ _ _).mpr ⟨fun i=>⟨(Hδ i).1.le,(Hδ i).2.le⟩,DM.2⟩
  have Max:IsLocalMaxOn (actualSplitPairedEnergy k A B d S.x) (actualSplitFullAngleSet N A B d) S.δ:=by
    filter_upwards [Near] with δ DD
    exact S.saddle S.x S.x_mem δ DD
  exact IsMaxOn.of_isLocalMaxOn_of_concaveOn X Max
    ((actual_split_paired_energy_angle_concave k A B d P S.x).subset
      Set.inter_subset_left ((actual_split_paired_allowed_convex N A B).inter (actual_split_mean_convex N _)))

theorem actual_split_full_mean_saddle(hN:0<N)(S:ActualSplitControlledSaddle N k A B d)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    IsSaddlePointOn (actualSplitMeanSet N 0) (actualSplitFullAngleSet N A B d)
      (actualSplitPairedEnergy k A B d) S.x S.δ:=by
  intro x XX δ DD
  exact (actual_split_full_saddle_angle hN S P D DD).trans (actual_split_full_saddle_radial S P XX)

theorem actual_split_full_mean_saddle_exists(A B d:ℝ)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(hk:0<k)(hN:0<N):
    ∃x δ:ActualPairedRealPoint N,x∈actualSplitMeanSet N 0∧δ∈actualSplitFullAngleSet N A B d∧
      IsSaddlePointOn (actualSplitMeanSet N 0) (actualSplitFullAngleSet N A B d)
        (actualSplitPairedEnergy k A B d) x δ∧
      (∀i:Fin N,actualSplitPairedPhaseGradient k A B d x δ i=0)∧
      (∀i j:Fin N,actualSplitPairedRealRow k A B x δ i=actualSplitPairedRealRow k A B x δ j):=by
  obtain ⟨S⟩:=actual_split_controlled_saddle_exists A B d P D hk hN
  exact ⟨S.x,S.δ,S.x_mem.2,⟨actual_split_saddle_allowed S,S.δ_mem.2⟩,
    actual_split_full_mean_saddle hN S P D,actual_split_saddle_phase_stationarity S P,
    actual_split_saddle_real_rows_equal hN S P D⟩

#print axioms actual_split_full_mean_saddle_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
