import AdS4CFT3.TwistedABJMActualSplitPhysicalLogDetLower
/-!
# True two-sided N sqrt N bound on the selected original physical Jacobian

For every fixed positive level and positive balanced split, on
the actual constructed all-rank natural paired split saddle,
the absolute logarithm of the original on-shell Jacobian
determinant is at most C N sqrt N.  The independent local
weights are selected from the proven physical radial and
near-wall first-moment budgets.  No fixed spacing, uniform wall
margin or continuum density is assumed.  A limit of this scaled
quantity, or its vanishing, is NOT implied by this estimate.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {A B d:ℝ} {k:ℕ}

set_option maxHeartbeats 500000 in
theorem actual_split_physical_logdet_lower_scale(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(hN:0<N)(S:ActualSplitControlledSaddle N k A B d),
      let x:=actualSplitPhysicalRadialPoint hN S;
      -C*(N:ℝ)*Real.sqrt (N:ℝ)≤
        Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖:=by
  obtain ⟨W,W0,HW⟩:=actual_split_physical_self_force_scale hk P D
  let F:=12*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d)
  let C:=actualSplitAdmittanceConstant A B
  let Q:=actualSplitDissFloor A B
  let L0:=1+8/(k:ℝ)^2+16*C/(k:ℝ)^2+12/Q
  let T:=|Real.log L0| +4+8*(F+W)
  have F0:0≤F:=by
    dsimp [F]
    have M:=actual_split_physical_margin_pos D
    exact div_nonneg (by positivity [actual_split_physical_cap_pos k]) (by positivity)
  have C0:0<C:=actual_split_admittance_constant_pos A B P
  have Q0:0<Q:=actual_split_diss_floor_pos A B P
  have T0:0≤T:=by unfold T;positivity
  refine ⟨4*(F+4*W)+2*T,by positivity,?_⟩
  intro N hN S
  dsimp only
  let x:=actualSplitPhysicalRadialPoint hN S
  let s:=Real.sqrt (N:ℝ)
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have n1:1≤(N:ℝ):=by exact_mod_cast hN
  have s0:0≤s:=Real.sqrt_nonneg _
  have s1:1≤s:=(Real.le_sqrt (show 0≤(1:ℝ) by norm_num) n0.le).mpr (by simpa using n1)
  have HF:∑i:Fin N,|x i|≤F*(N:ℝ)*s:=
    actual_split_physical_radial_first_moment hN hk P D S
  have HR:∑i:Fin N,|actualSplitSelfForce A B S.δ i|≤W*(N:ℝ)*s:=HW hN S
  have HC:(∑i:Fin N,(|x i| + |actualSplitSelfForce A B S.δ i|))≤(N:ℝ)*((F+W)*s):=by
    rw [sum_add_distrib]
    have H:=add_le_add HF HR
    exact H.trans_eq (by ring)
  obtain ⟨i0,I⟩:=actual_split_reference_row_exists hN x S.δ ((F+W)*s) HC
  let r:=|x i0| + |actualSplitSelfForce A B S.δ i0|
  have X:(∑i:Fin N,(|x i| +4* |actualSplitSelfForce A B S.δ i|))≤(F+4*W)*(N:ℝ)*s:=by
    rw [sum_add_distrib,←Finset.mul_sum]
    have H:=add_le_add HF (mul_le_mul_of_nonneg_left HR (by norm_num:0≤(4:ℝ)))
    exact H.trans_eq (by ring)
  have Y:Real.log L0+2*Real.log (N:ℝ)+8*r≤T*s:=by
    have L:Real.log L0≤|Real.log L0| *s:=(le_abs_self _).trans (by simpa using mul_le_mul_of_nonneg_left s1 (abs_nonneg (Real.log L0)))
    have H:=actual_log_nat_le_two_sqrt hN
    change Real.log (N:ℝ)≤2*s at H
    change r≤(F+W)*s at I
    unfold T
    nlinarith
  have Ref:=actual_split_paired_reference_log_lower hk hN P x S.δ (actual_split_saddle_allowed S) i0
  dsimp only at Ref
  change -(4*(∑i:Fin N,(|x i| +4* |actualSplitSelfForce A B S.δ i|))+
    2*(N:ℝ)*(Real.log L0+2*Real.log (N:ℝ)+8*r))≤_ at Ref
  change -(4*(F+4*W)+2*T)*(N:ℝ)*s≤_
  calc
    _= -(4*((F+4*W)*(N:ℝ)*s)+2*(N:ℝ)*(T*s)):=by ring
    _≤_:=neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left X (by norm_num))
      (mul_le_mul_of_nonneg_left Y (by positivity)))
    _≤_:=Ref

theorem actual_split_physical_logdet_two_sided_scale(hk:0<k)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(hN:0<N)(S:ActualSplitControlledSaddle N k A B d),
      let x:=actualSplitPhysicalRadialPoint hN S
      |Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖|≤
        C*(N:ℝ)*Real.sqrt (N:ℝ):=by
  obtain ⟨L,L0,HL⟩:=actual_split_physical_logdet_lower_scale hk P D
  obtain ⟨U,U0,HU⟩:=actual_split_physical_logdet_upper_scale hk P D
  let C:=actualSplitSlopeWallConstant A B
  let c:ℝ:=(k:ℝ)+2*C
  let G:=2*(|Real.log c| +2)+U
  have C0:=actual_split_slope_constant_pos P
  have c0:0<c:=add_pos (by exact_mod_cast hk) (by positivity)
  have G0:0≤G:=by unfold G;positivity
  refine ⟨max L G,le_max_of_le_left L0,?_⟩
  intro N hN S
  dsimp only
  let x:=actualSplitPhysicalRadialPoint hN S
  let s:=Real.sqrt (N:ℝ)
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have n1:1≤(N:ℝ):=by exact_mod_cast hN
  have s1:1≤s:=(Real.le_sqrt (show 0≤(1:ℝ) by norm_num) n0.le).mpr (by simpa using n1)
  have H1:(k:ℝ)+2*(N:ℝ)*C≤c*(N:ℝ):=by
    dsimp [c]
    nlinarith [mul_le_mul_of_nonneg_left n1 (show 0≤(k:ℝ) by positivity)]
  have H2:=Real.log_le_log (show 0<(k:ℝ)+2*(N:ℝ)*C by positivity) H1
  rw [Real.log_mul c0.ne' n0.ne'] at H2
  have H3:=actual_log_nat_le_two_sqrt hN
  have H4:Real.log c≤|Real.log c| *s:=(le_abs_self _).trans (by simpa using mul_le_mul_of_nonneg_left s1 (abs_nonneg (Real.log c)))
  have H5:Real.log ((k:ℝ)+2*(N:ℝ)*C)≤(|Real.log c| +2)*s:=by
    change Real.log (N:ℝ)≤2*s at H3
    nlinarith
  have Lower:=HL hN S
  have Upper:=HU hN S
  dsimp only at Lower Upper
  change -L*(N:ℝ)*s≤Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖ at Lower
  change Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖≤
    2*(N:ℝ)*Real.log ((k:ℝ)+2*(N:ℝ)*C)+U*(N:ℝ)*s at Upper
  change |Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖|≤max L G*(N:ℝ)*s
  apply abs_le.mpr
  constructor
  · have H:=mul_le_mul_of_nonneg_right (le_max_left L G) (show 0≤(N:ℝ)*s by positivity)
    linarith only [Lower,H]
  · have E:Real.log ‖(edgeJacobian (k:ℂ) (actualSplitPairedSlope A B x S.δ)).det‖≤G*(N:ℝ)*s:=by
      have H:=mul_le_mul_of_nonneg_left H5 (show 0≤2*(N:ℝ) by positivity)
      dsimp [G]
      linarith only [Upper,H]
    exact E.trans (by have H:=mul_le_mul_of_nonneg_right (le_max_right L G) (show 0≤(N:ℝ)*s by positivity)
                      convert H using 1 <;>ring)

theorem actual_split_physical_original_J_logdet_two_sided(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi):
    ∃C:ℝ,0≤C∧∀{N:ℕ}(hN:0<N)
      (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
        (actualSplitAngleCenter θ)),
      let x:=actualSplitPhysicalRadialPoint hN S
      let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x S.δ
      let z:=actualExpCartanLogPoint w
      let J:=originalJacobian k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)
      |Real.log ‖J.det‖|≤C*(N:ℝ)*Real.sqrt (N:ℝ):=by
  have Par:=actual_split_centered_parameters θ P Bal
  obtain ⟨C,C0,H⟩:=actual_split_physical_logdet_two_sided_scale hk Par.1 Par.2
  refine ⟨C,C0,?_⟩
  intro N hN S
  dsimp only
  have V:=actual_split_physical_active_of_saddle hN hk θ P Bal S
  rw [original_on_solutions V.1.2.2.2,
    actual_split_paired_original_J_blocks k θ P Bal _ _ (actual_split_saddle_allowed S)]
  exact H hN S

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_split_physical_original_J_logdet_two_sided
