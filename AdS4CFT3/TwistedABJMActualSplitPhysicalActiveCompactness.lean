import AdS4CFT3.TwistedABJMActualSplitPhysicalCommonShift
import AdS4CFT3.TwistedABJMActualSplitPhysicalHistogram
import AdS4CFT3.TwistedABJMActualSplitAllRankBetheExistence
/-! # General split actual active original physical roots have macroscopic compactness

The same actual controlled split saddle, translated by its
proved common real residual, has all physical integer-labelled
Bethe equations and regular active handle. Its original physical
x values themselves satisfy N sqrt N moment and unit-bin squared
occupancy budgets for every positive balanced split. No artificial
center constraint remains on the final physical roots.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Complex
variable {N k:ℕ} {A B d:ℝ}

def actualSplitPhysicalRadialPoint(hN:0<N)(S:ActualSplitControlledSaddle N k A B d):ActualPairedRealPoint N:=
  actualSplitCommonShift S.x (-actualSplitPairedRealRow k A B S.x S.δ ⟨0,hN⟩/(k:ℝ))

theorem actual_split_physical_radial_first_moment(hN:0<N)(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d):
    (∑i:Fin N,|actualSplitPhysicalRadialPoint hN S i|)≤
      (12*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d))*(N:ℝ)*Real.sqrt (N:ℝ):=by
  let c:= -actualSplitPairedRealRow k A B S.x S.δ ⟨0,hN⟩/(k:ℝ)
  have H:=actual_split_physical_centered_first_moment hN hk P D S
  have J:=actual_split_physical_common_shift_bound hN hk P D S ⟨0,hN⟩
  change |c|≤_ at J
  have T:(∑i:Fin N,|actualSplitPhysicalRadialPoint hN S i|)≤
      (∑i:Fin N,|S.x i|)+(N:ℝ)*|c|:=by
    unfold actualSplitPhysicalRadialPoint actualSplitCommonShift
    change (∑i:Fin N,|S.x i+c|)≤_
    have E:=Finset.sum_le_sum (s:=(univ:Finset (Fin N))) (fun i _=>abs_add_le (S.x i) c)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using E
  have U:=mul_le_mul_of_nonneg_left J (by positivity:0≤(N:ℝ))
  exact T.trans (by convert add_le_add H U using 1 <;> ring)

theorem actual_split_physical_radial_exact_rows(hN:0<N)(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d):
    (∀i:Fin N,actualSplitPairedPhaseGradient k A B d (actualSplitPhysicalRadialPoint hN S) S.δ i=0)∧
    (∀i:Fin N,actualSplitPairedRealRow k A B (actualSplitPhysicalRadialPoint hN S) S.δ i=0):=by
  constructor
  · intro i
    unfold actualSplitPhysicalRadialPoint
    rw [actual_split_shift_phase]
    exact actual_split_saddle_phase_stationarity S P i
  · intro i
    unfold actualSplitPhysicalRadialPoint
    rw [actual_split_shift_real,actual_split_saddle_real_rows_equal hN S P D i ⟨0,hN⟩]
    have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    field_simp [K] <;>ring

theorem actual_split_physical_active_of_saddle(hN:0<N)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):
    ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ)
        (actualSplitPhysicalRadialPoint hN S) S.δ)):=by
  have Par:=actual_split_centered_parameters θ P Bal
  have G:=actual_split_physical_radial_exact_rows hN hk Par.1 Par.2 S
  have X:=actual_split_saddle_allowed S
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) (actualSplitPhysicalRadialPoint hN S) S.δ
  let n:=actualTriangularPhaseLabels N
  have L:actualSplitIntegerLabel k 0 θ w n:=
    actual_split_paired_full_labels hk θ P Bal _ _ X G.1 G.2
  have W:actualSplitCartanStrip θ w:=actual_split_paired_cartan_in_strip k θ _ _ X
  have Dist:actualLogChartDistinct w:=by
    apply actual_split_distinct_labels_distinct_roots k 0 θ w ⟨0,hN⟩ P Bal W n L
    · intro i j E
      change (i.val:ℤ)-(N:ℤ)=(j.val:ℤ)-(N:ℤ) at E
      exact Fin.ext (by omega)
    · intro i j E
      change -(i.val:ℤ)-1= -(j.val:ℤ)-1 at E
      exact Fin.ext (by omega)
  have Sol:solutions k (Complex.exp 0) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w)):=
    (actual_split_cartan_vacuum_iff_labels θ P Bal k 0 w W).mpr ⟨n,L⟩
  simpa only [Complex.exp_zero] using actual_split_strict_vacuum_active hk 0 θ P Bal w W Dist Sol

theorem actual_split_physical_active_compactness(hN:0<N)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    let A:=actualSplitLowerAngle θ
    let B:=actualSplitUpperAngle θ
    let d:=actualSplitAngleCenter θ
    ∃S:ActualSplitControlledSaddle N k A B d,
      let x:=actualSplitPhysicalRadialPoint hN S
      ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
        (actualExpCartanLogPoint (actualSplitPairedCartan k d x S.δ))∧
      (∑i:Fin N,|x i|)≤
        (12*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d))*(N:ℝ)*Real.sqrt (N:ℝ)∧
      (∑m∈actualEqualPhysicalBinSupport x,((actualEqualPhysicalBinFiber x m).card:ℝ)^2)≤
        (actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2)*(N:ℝ)*Real.sqrt (N:ℝ)∧
      (∀a b:ℝ,a≤b→
        (((actualEqualPhysicalInterval x (Real.sqrt (N:ℝ)*a) (Real.sqrt (N:ℝ)*b)).card:ℝ)/(N:ℝ))^2≤
          (actualSplitPhysicalCap k/actualSplitPhysicalDefect A B (-d) 2)*(b-a+2/Real.sqrt (N:ℝ))):=by
  dsimp only
  have Par:=actual_split_centered_parameters θ P Bal
  obtain ⟨S⟩:=actual_split_controlled_saddle_exists _ _ _ Par.1 Par.2 hk hN
  exact ⟨S,actual_split_physical_active_of_saddle hN hk θ P Bal S,
    actual_split_physical_radial_first_moment hN hk Par.1 Par.2 S,
    actual_split_physical_histogram_l2 hN Par.1 Par.2 S _,
    fun _ _ H=>actual_split_physical_histogram_scaled_interval hN Par.1 Par.2 S _ H⟩

#print axioms actual_split_physical_active_compactness
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
