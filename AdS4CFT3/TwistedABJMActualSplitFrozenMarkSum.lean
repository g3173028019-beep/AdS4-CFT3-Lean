import AdS4CFT3.TwistedABJMActualSplitVariableMarkBound
import AdS4CFT3.TwistedABJMActualSplitContinuumVoltageLipschitz
import AdS4CFT3.TwistedABJMActualSplitInteriorKernelLower
/-! # True aggregate variable-mark freezing estimate on the actual split saddle

The CFT lane independently proved the actual fixed interior comparison
kernel gives Σexp(−|xj−xi|)≤C N√N for arbitrary split physical roots.
Cauchy–Schwarz yields a half-exponential pair sum bound N√(C N√N).
Combining the genuine uniform angular response with a Lipschitz
macroscopic trial yields an explicit normalized O(N^(-1/4)) error,
so the actual varying midpoint trial mark can be frozen at either color
without any inter-color spacing or uniform wall clearance assumption.
The actual physical continuum profile supplies such strict marks by
shrinking voltage toward zero.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
variable {N k:ℕ} {A B d:ℝ}

theorem actual_split_half_exp_pair_bound(x:ActualPairedRealPoint N):
    (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|/2))≤
      (N:ℝ)*Real.sqrt (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)):=by
  let f(u:Fin N×Fin N):ℝ:=Real.exp (-|x u.2-x u.1|/2)
  have H:((∑u:Fin N×Fin N,f u))^2≤(N:ℝ)^2*(∑u:Fin N×Fin N,(f u)^2):=by
    have E:=sq_sum_le_card_mul_sum_sq (s:=univ) (f:=f)
    simpa [Fintype.card_prod,pow_two] using E
  have E(u:Fin N×Fin N):(f u)^2=Real.exp (-|x u.2-x u.1|):=by
    unfold f
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  simp_rw [E,Fintype.sum_prod_type] at H
  change (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|/2))^2≤_ at H
  have Q:0≤∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|):=sum_nonneg fun _ _=>sum_nonneg fun _ _=>(Real.exp_pos _).le
  have W:((N:ℝ)*Real.sqrt (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)))^2=
    (N:ℝ)^2*(∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)):=by rw [mul_pow,Real.sq_sqrt Q]
  rw [←W] at H
  exact le_of_pow_le_pow_left₀ (by norm_num:2≠0) (by positivity) H

def actualSplitFrozenTrialMark(x:ActualPairedRealPoint N)(f:ℝ→ℝ)(i:Fin N):ℝ:=f (x i/Real.sqrt (N:ℝ))

def actualSplitFrozenMarkError(A B:ℝ)(x:ActualPairedRealPoint N)(f:ℝ→ℝ):ℝ:=
  ∑i:Fin N,∑j:Fin N,
    |actualSplitPhysicalKernel A B (actualPairedAngleAvg (actualSplitFrozenTrialMark x f) i j) (actualPairedRadialDiff x i j)-
      actualSplitPhysicalKernel A B (actualSplitFrozenTrialMark x f i) (actualPairedRadialDiff x i j)|

theorem actual_split_trial_frozen_mark_sum(hN:0<N)(P:actualSplitNaturalParameters A B)
    (x:ActualPairedRealPoint N)(f:ℝ→ℝ)
    (F:∀t,f t∈actualSplitAllowedAngles A B)
    (C:ℝ)(C0:0≤C)(L:∀s t,|f t-f s|≤C*|t-s|):
    actualSplitFrozenMarkError A B x f≤
      (4*C/(Real.pi*Real.sqrt (N:ℝ)))*(N:ℝ)*
        Real.sqrt (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)):=by
  let s:=Real.sqrt (N:ℝ)
  have N0:0<s:=Real.sqrt_pos.mpr (by exact_mod_cast hN)
  let δ:=actualSplitFrozenTrialMark x f
  have OK:δ∈actualSplitPairedAllowed N A B:=fun i=>F _
  have H(i j:Fin N):|actualPairedAngleAvg δ i j-δ i|≤(C/(2*s))*|actualPairedRadialDiff x i j|:=by
    have E:=L (x i/s) (x j/s)
    rw [←sub_div,abs_div,abs_of_pos N0] at E
    unfold actualPairedAngleAvg actualPairedRadialDiff
    have R:((δ i+δ j)/2-δ i)=(δ j-δ i)/2:=by ring
    rw [R,abs_div,show |(2:ℝ)|=2 by norm_num]
    have D:|δ j-δ i|≤C*(|x j-x i|/s):=E
    have W:=div_le_div_of_nonneg_right D (by norm_num:0≤(2:ℝ))
    exact W.trans_eq (by ring)
  have G(i j:Fin N):
    |actualSplitPhysicalKernel A B (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)-
      actualSplitPhysicalKernel A B (δ i) (actualPairedRadialDiff x i j)|≤
      (4*C/(Real.pi*s))*Real.exp (-|x j-x i|/2):=by
    have E:=actual_split_kernel_frozen_mark_error A B P (actualPairedRadialDiff x i j) (δ i)
      (actualPairedAngleAvg δ i j) (C/(2*s)) (by positivity) (F _) (actual_split_paired_angle_allowed_avg A B δ OK i j) (H i j)
    unfold actualPairedRadialDiff at E
    exact E.trans_eq (by ring)
  unfold actualSplitFrozenMarkError
  have U:=sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin N)))=>sum_le_sum (s:=univ) (fun j (_:j∈(univ:Finset (Fin N)))=>G i j))
  simp_rw [←Finset.mul_sum] at U
  have V:=mul_le_mul_of_nonneg_left (actual_split_half_exp_pair_bound x)
    (show 0≤4*C/(Real.pi*s) by positivity)
  exact (U.trans V).trans_eq (by ring)

set_option maxHeartbeats 550000 in
theorem actual_split_frozen_mark_sum_scaled(hN:0<N)(P:actualSplitNaturalParameters A B)
    (x:ActualPairedRealPoint N)(f:ℝ→ℝ)
    (F:∀t,f t∈actualSplitAllowedAngles A B)(C H:ℝ)(C0:0≤C)(H0:0≤H)
    (L:∀s t,|f t-f s|≤C*|t-s|)
    (Budget: (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))≤H*(N:ℝ)*Real.sqrt (N:ℝ)):
    actualSplitFrozenMarkError A B x f/((N:ℝ)*Real.sqrt (N:ℝ))≤
      (4*C*Real.sqrt H/Real.pi)/Real.sqrt (Real.sqrt (N:ℝ)):=by
  let n:ℝ:=N
  let s:=Real.sqrt n
  let q:=Real.sqrt s
  have N0:0<n:=by change 0<(N:ℝ);exact_mod_cast hN
  have S0:0<s:=Real.sqrt_pos.mpr N0
  have Q0:0<q:=Real.sqrt_pos.mpr S0
  have S2:s^2=n:=Real.sq_sqrt N0.le
  have Q2:q^2=s:=Real.sq_sqrt S0.le
  have E:=actual_split_trial_frozen_mark_sum hN P x f F C C0 L
  have W:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt Budget) (show 0≤(4*C/(Real.pi*s))*n by positivity)
  change actualSplitFrozenMarkError A B x f≤(4*C/(Real.pi*s))*n*Real.sqrt
      (∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|)) at E
  have U:=E.trans W
  change _/(n*s)≤(4*C*Real.sqrt H/Real.pi)/q
  apply (div_le_iff₀ (mul_pos N0 S0)).mpr
  have Z:Real.sqrt (H*n*s)=Real.sqrt H*s*q:=by
    rw [show H*n*s=H*(n*s) by ring,Real.sqrt_mul H0,Real.sqrt_mul N0.le]
    ring
  change _≤(4*C/(Real.pi*s))*n*Real.sqrt (H*n*s) at U
  rw [Z] at U
  have Q:(4*C/(Real.pi*s))*n*(Real.sqrt H*s*q)=
      (4*C*Real.sqrt H/Real.pi)/q*(n*s):=by
    calc
      _=(4*C*Real.sqrt H/Real.pi)*n*q:=by field_simp [Real.pi_ne_zero,S0.ne']
      _=_:=by field_simp [Real.pi_ne_zero,Q0.ne'];rw [Q2]
  exact U.trans_eq Q

set_option maxHeartbeats 400000 in
theorem actual_split_actual_frozen_mark_scaled(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)(shift:ℝ)
    (f:ℝ→ℝ)(F:∀t,f t∈actualSplitAllowedAngles A B)(C:ℝ)(C0:0≤C)
    (L:∀s t,|f t-f s|≤C*|t-s|):
    actualSplitFrozenMarkError A B (actualSplitCommonShift S.x shift) f/((N:ℝ)*Real.sqrt (N:ℝ))≤
      (4*C*Real.sqrt (actualSplitPhysicalCap k/actualSplitInteriorKernelFloor B (-d))/Real.pi)/
        Real.sqrt (Real.sqrt (N:ℝ)):=by
  let H:=actualSplitPhysicalCap k/actualSplitInteriorKernelFloor B (-d)
  let x:=actualSplitCommonShift S.x shift
  have Budget:(∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|))≤H*(N:ℝ)*Real.sqrt (N:ℝ):=
    actual_split_physical_aggregate_exponential hN P D S shift
  have N0:0<(N:ℝ):=by exact_mod_cast hN
  have S0:0<Real.sqrt (N:ℝ):=Real.sqrt_pos.mpr N0
  have E:0≤∑i:Fin N,∑j:Fin N,Real.exp (-|x j-x i|):=
    sum_nonneg fun _ _=>sum_nonneg fun _ _=>(Real.exp_pos _).le
  have HH:0≤H*(N:ℝ)*Real.sqrt (N:ℝ):=E.trans Budget
  have H0:0≤H:=nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left HH S0) N0
  exact actual_split_frozen_mark_sum_scaled hN P x f F C H C0 H0 L Budget

#print axioms actual_split_actual_frozen_mark_scaled
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
