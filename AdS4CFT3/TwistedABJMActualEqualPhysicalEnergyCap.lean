import AdS4CFT3.TwistedABJMActualEqualPairedGlobalSaddle
import AdS4CFT3.TwistedABJMActualEqualLongRangeGap
import AdS4CFT3.TwistedABJMActualEqualSqrtMesh
/-! # N^(3/2) energy cap for true all-rank equal-angle ABJM saddle

The square-root lattice is merely a comparison configuration.
The actual original paired global saddle has no assumed
spacing or density. Its true long-range integer-label forces
cancel on the trial, its wall-uniform short-range interaction
is bounded by the radial lattice sum, and the level/angular
coupling costs at most k N sqrt N / 4. This yields the
actual, shifted Yang--Yang energy estimate for all N,k>0.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ}

def actualEqualEnergyCapConstant(k:ℕ):ℝ:=
  8/(1-Real.exp (-1))+(k:ℝ)/4

theorem actual_equal_energy_cap_constant_pos(k:ℕ):0<actualEqualEnergyCapConstant k:=by
  have d0:0<1-Real.exp (-1):=by
    apply sub_pos.mpr;rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num)
  unfold actualEqualEnergyCapConstant
  positivity

theorem actual_equal_angle_magnitude_bound (δ:ActualPairedRealPoint N)
    (A:δ∈actualPairedAllowed N)(i:Fin N):|δ i|≤Real.pi/2:=by
  have h:=A i
  rw [actual_equal_principal_allowed] at h
  exact (abs_lt.mpr ⟨by linarith [h.1],h.2⟩).le

theorem actual_equal_coupling_point_bound (k:ℕ)(x δ:ActualPairedRealPoint N)
    (A:δ∈actualPairedAllowed N)(i:Fin N):
    -(k:ℝ)/(2*Real.pi)*(δ i*x i)≤(k:ℝ)/4*|x i|:=by
  have h:=actual_equal_angle_magnitude_bound δ A i
  have p0:0≤(k:ℝ)/(2*Real.pi):=by positivity
  have E:-(δ i*x i)≤Real.pi/2*|x i|:=calc
    _≤|δ i*x i|:=neg_le_abs _
    _=|δ i| * |x i|:=abs_mul _ _
    _≤_:=mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have X:=mul_le_mul_of_nonneg_left E p0
  calc
    _=(k:ℝ)/(2*Real.pi)* -(δ i*x i):=by ring
    _≤(k:ℝ)/(2*Real.pi)*(Real.pi/2*|x i|):=X
    _=_:=by field_simp [Real.pi_ne_zero];ring

theorem actual_equal_sqrt_mesh_level_cap(hN:0<N)(k:ℕ)
    (δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    -(k:ℝ)/(2*Real.pi)*(∑i:Fin N,δ i*actualEqualSqrtMesh N i)≤
      (k:ℝ)/4*(N:ℝ)*Real.sqrt (N:ℝ):=by
  rw [Finset.mul_sum]
  calc
    _≤∑i:Fin N,(k:ℝ)/4*|actualEqualSqrtMesh N i|:=
      Finset.sum_le_sum fun i _=>actual_equal_coupling_point_bound k _ δ A i
    _≤∑i:Fin N,(k:ℝ)/4*Real.sqrt (N:ℝ):=
      Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (actual_equal_sqrt_mesh_bound hN i) (by positivity)
    _=_:=by simp [nsmul_eq_mul];ring

theorem actual_equal_sqrt_mesh_renormalized_cap(hN:0<N)(k:ℕ)
    (δ:ActualPairedRealPoint N)(A:δ∈actualPairedAllowed N):
    actualEqualRenormalizedPairedEnergy k (actualEqualSqrtMesh N) δ≤
      actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  rw [actual_equal_paired_renormalized_exact,
    actual_equal_step_defect_zero_sorted _ (actual_equal_sqrt_mesh_monotone N),zero_add]
  have H:=actual_equal_sqrt_mesh_short_pair_cap hN δ A
  change actualEqualShortPairEnergy (actualEqualSqrtMesh N) δ≤_ at H
  have J:=actual_equal_sqrt_mesh_level_cap hN k δ A
  unfold actualEqualEnergyCapConstant
  convert add_le_add H J using 1 <;> ring

theorem actual_equal_paired_true_energy_cap(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k):
    actualEqualRenormalizedPairedEnergy k S.x S.δ≤
      actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  have H:actualEqualRenormalizedPairedEnergy k S.x S.δ≤
      actualEqualRenormalizedPairedEnergy k (actualEqualSqrtMesh N) S.δ:=by
    unfold actualEqualRenormalizedPairedEnergy
    exact add_le_add ((actual_equal_paired_controlled_saddle_is_global S).1 _) le_rfl
  exact H.trans (actual_equal_sqrt_mesh_renormalized_cap hN k S.δ A)

theorem actual_equal_paired_true_angle_comparison(hN:0<N)
    (S:ActualEqualPairedControlledSaddle N k)
    (ε:ActualPairedRealPoint N)(A:ε∈actualPairedAllowed N):
    actualEqualRenormalizedPairedEnergy k S.x ε≤
      actualEqualEnergyCapConstant k*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have H:actualEqualRenormalizedPairedEnergy k S.x ε≤actualEqualRenormalizedPairedEnergy k S.x S.δ:=by
    unfold actualEqualRenormalizedPairedEnergy
    exact add_le_add ((actual_equal_paired_controlled_saddle_is_global S).2 ε A) le_rfl
  exact H.trans (actual_equal_paired_true_energy_cap hN S)

#print axioms actual_equal_paired_true_energy_cap
#print axioms actual_equal_paired_true_angle_comparison
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
