import AdS4CFT3.TwistedABJMActualSplitPhysicalActiveCompactness
import AdS4CFT3.TwistedABJMActualEqualPairedGlobalSaddle
/-! # True uncentered original physical split saddle has no mean restriction

The actual common real translation eliminates the constrained
angular multiplier, so all original derivatives of the physical
energy vanish at the finally shifted real roots. Convexity
and concavity of the same original finite energy consequently
give radial minimization on the full real space and angular
maximization on the full strict natural chamber. The physical
actual root still has zero mean physical angle; crucially,
comparison trials no longer need that mean constraint. This
is the correct starting point for direct comparison with the
uncentered continuum minimax profile.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ} {A B d:ℝ}

theorem actual_split_physical_radial_global(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)
    (G:∀i,actualSplitPairedPhaseGradient k A B d x δ i=0):
    ∀y:ActualPairedRealPoint N,actualSplitPairedEnergy k A B d x δ≤actualSplitPairedEnergy k A B d y δ:=by
  intro y
  let L:=actualPairedLine x (y-x)
  let f:=fun t:ℝ=>actualSplitPairedEnergy k A B d (L t) δ
  have C:ConvexOn ℝ (L ⁻¹' univ) f:=
    actual_paired_line_convex_precomp x (y-x) (actual_split_paired_energy_radial_convex k A B d P δ OK)
  have D:=actual_split_paired_energy_radial_direction_deriv k A B d P x δ (y-x) OK
  simp only [G,zero_mul,Finset.sum_const_zero] at D
  have E:HasDerivAt f 0 0:=D
  have T:=C.le_slope_of_hasDerivAt (show (0:ℝ)∈L ⁻¹' univ from mem_univ _)
    (show (1:ℝ)∈L ⁻¹' univ from mem_univ _) (by norm_num:(0:ℝ)<1) E
  have a:L 0=x:=actual_paired_line_zero _ _
  have b:L 1=y:=actual_paired_line_one _ _
  simp [slope,f,a,b] at T
  linarith

theorem actual_split_physical_angle_global(P:actualSplitNaturalParameters A B)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N A B)
    (G:∀i,actualSplitPairedRealRow k A B x δ i=0):
    ∀ε∈actualSplitPairedAllowed N A B,actualSplitPairedEnergy k A B d x ε≤actualSplitPairedEnergy k A B d x δ:=by
  intro ε E
  let L:=actualPairedLine δ (ε-δ)
  let f:=fun t:ℝ=> -actualSplitPairedEnergy k A B d x (L t)
  have C0:ConvexOn ℝ (actualSplitPairedAllowed N A B)
    (fun z=> -actualSplitPairedEnergy k A B d x z):=(actual_split_paired_energy_angle_concave k A B d P x).neg
  have C:ConvexOn ℝ (L ⁻¹' actualSplitPairedAllowed N A B) f:=
    actual_paired_line_convex_precomp δ (ε-δ) C0
  have D:=actual_split_paired_energy_angle_direction_deriv k A B d P x δ (ε-δ) OK
  simp only [actualSplitPairedAngleGradient,G,neg_zero,zero_div,zero_mul,Finset.sum_const_zero] at D
  have J:HasDerivAt f 0 0:=by simpa only [f,L,neg_zero] using D.fun_neg
  have a:L 0=δ:=actual_paired_line_zero _ _
  have b:L 1=ε:=actual_paired_line_one _ _
  have X:(0:ℝ)∈L ⁻¹' actualSplitPairedAllowed N A B:=by change L 0∈actualSplitPairedAllowed N A B;rwa [a]
  have Y:(1:ℝ)∈L ⁻¹' actualSplitPairedAllowed N A B:=by change L 1∈actualSplitPairedAllowed N A B;rwa [b]
  have T:=C.le_slope_of_hasDerivAt X Y (by norm_num:(0:ℝ)<1) J
  simp [slope,f,a,b] at T
  linarith

theorem actual_split_physical_original_global_saddle(hN:0<N)(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d):
    (∀y:ActualPairedRealPoint N,actualSplitPhysicalRenorm k A B d
      (actualSplitPhysicalRadialPoint hN S) S.δ≤actualSplitPhysicalRenorm k A B d y S.δ)∧
    (∀ε∈actualSplitPairedAllowed N A B,actualSplitPhysicalRenorm k A B d
        (actualSplitPhysicalRadialPoint hN S) ε≤actualSplitPhysicalRenorm k A B d
          (actualSplitPhysicalRadialPoint hN S) S.δ):=by
  have R:=actual_split_physical_radial_exact_rows hN hk P D S
  constructor
  · intro y
    unfold actualSplitPhysicalRenorm
    exact add_le_add (actual_split_physical_radial_global P _ _ (actual_split_saddle_allowed S) R.1 y) le_rfl
  · intro ε E
    unfold actualSplitPhysicalRenorm
    exact add_le_add (actual_split_physical_angle_global P _ _ (actual_split_saddle_allowed S) R.2 ε E) le_rfl

#print axioms actual_split_physical_original_global_saddle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
