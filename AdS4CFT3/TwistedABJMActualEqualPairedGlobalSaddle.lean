import AdS4CFT3.TwistedABJMActualEqualPairedBetheExistence
/-! # The actual stationary paired solution is a global convex-concave saddle

The existing all-rank solution was constructed on finite
truncated boxes and then proved stationary at every physical
radial and angular direction. Convexity/concavity of the same
original Yang--Yang functional now gives the global saddle
comparison on the full radial space and the entire strict
allowed angular box. In particular genuine solutions may be
compared against rank-scaled radial trials without retaining
the artificial truncation scale. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset

variable {N:ℕ}

theorem actual_paired_line_affine_combo(x d:ActualPairedRealPoint N)(u v a b:ℝ)(h:a+b=1):
    actualPairedLine x d (a*u+b*v)=a • actualPairedLine x d u+b • actualPairedLine x d v:=by
  funext i
  simp only [actualPairedLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination -x i*h

theorem actual_paired_line_convex_precomp
    (x d:ActualPairedRealPoint N){A:Set (ActualPairedRealPoint N)}{F:ActualPairedRealPoint N→ℝ}
    (C:ConvexOn ℝ A F):
    ConvexOn ℝ (actualPairedLine x d ⁻¹' A) (fun t=>F (actualPairedLine x d t)):=by
  refine ⟨?_,?_⟩
  · intro u hu v hv a b ha hb h
    change actualPairedLine x d (a*u+b*v)∈A
    rw [actual_paired_line_affine_combo x d u v a b h]
    exact C.1 hu hv ha hb h
  · intro u hu v hv a b ha hb h
    change F (actualPairedLine x d (a*u+b*v))≤a*F (actualPairedLine x d u)+b*F (actualPairedLine x d v)
    rw [actual_paired_line_affine_combo x d u v a b h]
    exact C.2 hu hv ha hb h

theorem actual_paired_line_one(x y:ActualPairedRealPoint N):
    actualPairedLine x (y-x) 1=y:=by funext i;simp [actualPairedLine]

theorem actual_paired_stationary_radial_global_min(k:ℕ)(x δ:ActualPairedRealPoint N)
    (A:δ∈actualPairedAllowed N)
    (P:∀i:Fin N,actualEqualPairedPhaseGradient k x δ i=0):
    ∀y:ActualPairedRealPoint N,actualEqualPairedEnergy k x δ≤actualEqualPairedEnergy k y δ:=by
  intro y
  let L:=actualPairedLine x (y-x)
  let f:=fun t:ℝ=>actualEqualPairedEnergy k (L t) δ
  have C:ConvexOn ℝ (L ⁻¹' univ) f:=
    actual_paired_line_convex_precomp x (y-x) (actual_equal_paired_energy_radial_convex k δ A)
  have E:=actual_equal_paired_energy_radial_direction_deriv k x δ (y-x) A
  simp_rw [P,zero_mul,Finset.sum_const_zero] at E
  have D:HasDerivAt f 0 0:=E
  have S:=C.le_slope_of_hasDerivAt (show (0:ℝ)∈L ⁻¹' univ from mem_univ _)
    (show (1:ℝ)∈L ⁻¹' univ from mem_univ _) (by norm_num:(0:ℝ)<1) D
  have a:L 0=x:=actual_paired_line_zero x (y-x)
  have b:L 1=y:=actual_paired_line_one x y
  simp [slope,f,a,b] at S
  linarith

theorem actual_paired_stationary_angle_global_max(k:ℕ)(x δ:ActualPairedRealPoint N)
    (A:δ∈actualPairedAllowed N)
    (R:∀i:Fin N,actualEqualPairedAngleGradient k x δ i=0):
    ∀ε∈actualPairedAllowed N,actualEqualPairedEnergy k x ε≤actualEqualPairedEnergy k x δ:=by
  intro ε H
  let L:=actualPairedLine δ (ε-δ)
  let f:=fun t:ℝ=> -actualEqualPairedEnergy k x (L t)
  have C0:ConvexOn ℝ (actualPairedAllowed N) (fun z=> -actualEqualPairedEnergy k x z):=
    (actual_equal_paired_energy_angle_concave k x).neg
  have C:ConvexOn ℝ (L ⁻¹' actualPairedAllowed N) f:=
    actual_paired_line_convex_precomp δ (ε-δ) C0
  have E:=actual_equal_paired_energy_angle_direction_deriv k x δ (ε-δ) A
  simp_rw [R,zero_mul,Finset.sum_const_zero] at E
  have D:HasDerivAt f 0 0:=by simpa only [f,L,neg_zero] using E.fun_neg
  have a:L 0=δ:=actual_paired_line_zero δ (ε-δ)
  have b:L 1=ε:=actual_paired_line_one δ ε
  have X:(0:ℝ)∈L ⁻¹' actualPairedAllowed N:=by change L 0∈actualPairedAllowed N;rwa [a]
  have Y:(1:ℝ)∈L ⁻¹' actualPairedAllowed N:=by change L 1∈actualPairedAllowed N;rwa [b]
  have S:=C.le_slope_of_hasDerivAt X Y (by norm_num:(0:ℝ)<1) D
  simp [slope,f,a,b] at S
  linarith

theorem actual_equal_paired_controlled_saddle_is_global {k:ℕ}(S:ActualEqualPairedControlledSaddle N k):
    (∀y:ActualPairedRealPoint N,actualEqualPairedEnergy k S.x S.δ≤actualEqualPairedEnergy k y S.δ)∧
    (∀ε∈actualPairedAllowed N,actualEqualPairedEnergy k S.x ε≤actualEqualPairedEnergy k S.x S.δ):=by
  have A:=actual_paired_odd_box_allowed N S.angleBox_upper S.δ_mem
  exact ⟨actual_paired_stationary_radial_global_min k S.x S.δ A (actual_equal_paired_saddle_radial_stationarity S),
    actual_paired_stationary_angle_global_max k S.x S.δ A (fun i=>by
      simp [actualEqualPairedAngleGradient,actual_equal_paired_saddle_angle_stationarity S i])⟩

#print axioms actual_equal_paired_controlled_saddle_is_global
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
