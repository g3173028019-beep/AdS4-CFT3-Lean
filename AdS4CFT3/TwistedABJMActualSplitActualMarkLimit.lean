import AdS4CFT3.TwistedABJMActualSplitActualMarkProfile
/-! # True paired mark convergence in the microscopic exp-weighted norm

This proves a two-particle angular concentration statement on the
actual finite-rank original split root, not just a macroscopic
weak measure. The test voltage reference is the exact untrimmed
three-cell Euler solution. The true finite variational comparator
stays strict throughout. Uniform strict-doublet slope positivity
is essential in this particular quadratic proof.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitPhysicalMarkedProfileError{N k:ℕ}(θ:Fin 4→ℝ)(hN:0<N)
    (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):ℝ:=
  let x:=actualSplitPhysicalRadialPoint hN S
  actualSplitMarkedPairSquare (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x S.δ
    (actualSplitPhysicalReferenceMark θ k x)/((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_actual_marked_profile_limit(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (A:actualSplitLowerAngle θ<Real.pi/2)(B:actualSplitUpperAngle θ<Real.pi/2)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ)):
    Tendsto (fun n=>actualSplitPhysicalMarkedProfileError θ (Nat.succ_pos n) (S n)) atTop (𝓝 0):=by
  let D:=actualSplitOrderedCharges θ
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let m:=actualSplitUniformSlopeFloor a b
  let C:=actualSplitPhysicalCap k/actualSplitInteriorKernelFloor b (-d)
  let V:=Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)
  let Bc:=max D.a D.c
  let c:ℝ:=(k:ℝ)/(2*Real.pi)*Bc
  obtain ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have Par:=actual_split_centered_parameters θ P Bal
  have m0:0<m:=actual_split_uniform_slope_floor_pos Par.1 A B
  have C0:0<C:=div_pos (actual_split_physical_cap_pos k)
    (actual_split_interior_kernel_floor_pos Par.1 Par.2)
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have V0:0<V:=by
    unfold V
    have X:0<D.prod:=by unfold Charges.prod;rcases H with ⟨a,b,c,d⟩;positivity
    positivity
  have B0:0<Bc:=H.1.trans_le (le_max_left _ _)
  obtain ⟨L,L0,Lip⟩:=actual_split_uncentered_voltage_global_lipschitz H O K0
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro q Q
    filter_upwards [] with n
    unfold actualSplitPhysicalMarkedProfileError
    exact Q.trans_le (div_nonneg (actual_split_marked_pair_square_nonneg _ _ _ _ _) (by positivity))
  · intro q Q
    let τ:=m*q/32
    let h:=Real.sqrt (q/(8*C))
    have τ0:0<τ:=by unfold τ;positivity
    have h0:0<h:=by unfold h;positivity
    have hsq:h^2=q/(8*C):=Real.sq_sqrt (by positivity)
    let ε:=min (1/2:ℝ) (min (τ/(4*V)) (h/(2*Bc)))
    have E:ε∈Set.Ioo 0 1:=⟨lt_min (by norm_num)
      (lt_min (by positivity) (by positivity)),(min_le_left _ _).trans_lt (by norm_num)⟩
    have EV:ε*V≤τ/4:=by
      have T:=mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
        (min_le_left (τ/(4*V)) (h/(2*Bc))):ε≤τ/(4*V)) V0.le
      have F:τ/(4*V)*V=τ/4:=by field_simp [V0.ne']
      rwa [F] at T
    have EB:ε*Bc≤h/2:=by
      have T:=mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
        (min_le_right (τ/(4*V)) (h/(2*Bc))):ε≤h/(2*Bc)) B0.le
      have F:h/(2*Bc)*Bc=h/2:=by field_simp [B0.ne']
      rwa [F] at T
    have TL:Tendsto (fun M:ℕ=>L*actualSplitRawGridStep D k M) atTop (𝓝 0):=by
      simpa only [mul_zero] using (actual_split_raw_grid_step_zero D k).const_mul L
    have TC:Tendsto (fun M:ℕ=>c*actualSplitRawGridStep D k M) atTop (𝓝 0):=by
      simpa only [mul_zero] using (actual_split_raw_grid_step_zero D k).const_mul c
    obtain ⟨M,⟨M0,Hw⟩,Cw⟩:=((eventually_gt_atTop (0:ℕ)).and
      (TL.eventually (Iio_mem_nhds (show 0<h/2 by positivity))) |>.and
      (TC.eventually (Iio_mem_nhds (show 0<τ/4 by positivity)))).exists
    let w:=actualSplitRawGridStep D k M
    let η:=τ/(8*(M:ℝ))
    have η0:0<η:=by unfold η;positivity
    have ηm:2*(M:ℝ)*η=τ/4:=by unfold η;field_simp [show (M:ℝ)≠0 by positivity] <;> norm_num
    have Cw':(k:ℝ)/(2*Real.pi)*w*Bc<τ/4:=by
      change c*w<τ/4 at Cw
      unfold c at Cw
      nlinarith only [Cw]
    have Budget:ε*V+(k:ℝ)/(2*Real.pi)*w*Bc+2*(M:ℝ)*η<τ:=by
      linarith only [EV,Cw',ηm,τ0]
    obtain ⟨s,Sample,T⟩:=actual_split_physical_grid_saturation θ P Bal hk S M0 E η0 Budget
    filter_upwards [T] with n tn
    let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
    let f:=actualSplitGridTrial θ k ε x s
    let g:=actualSplitPhysicalReferenceMark θ k x
    let R:=((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)
    have R0:0<R:=by unfold R;positivity
    obtain ⟨G0,L0',A0,S0,Test⟩:=tn
    have Sl:0≤∑c:Fin M,actualSplitGridCellSlack θ k ε η x s c:=
      Finset.sum_nonneg fun i _=>S0 i
    have Ang:actualSplitGridAngleLoss (k:=k) θ ε x s (S n).δ<τ:=by
      change actualSplitGridTotalLoss (k:=k) θ ε η x s (S n).δ<τ at Test
      unfold actualSplitGridTotalLoss at Test
      change 0≤actualSplitGridDensityLoss θ k ε x s at G0
      change 0≤actualSplitGridCrossLoss θ k ε x s at L0'
      linarith only [G0,L0',Sl,Test]
    have Allowed:=actual_split_grid_trial_allowed θ P Bal K0 E x s
    have Gap:=actual_split_true_mark_gap (Nat.succ_pos n) hk Par.1 A B Par.2 (S n) f Allowed
    change m/4*actualSplitMarkedPairSquare a b x (S n).δ f≤_ at Gap
    have AG:=div_le_div_of_nonneg_right Gap R0.le
    change (m/4*actualSplitMarkedPairSquare a b x (S n).δ f)/R≤
      actualSplitGridAngleLoss (k:=k) θ ε x s (S n).δ at AG
    rw [mul_div_assoc] at AG
    have Err1:actualSplitMarkedPairSquare a b x (S n).δ f/R<q/8:=by
      apply (lt_of_mul_lt_mul_left ?_ (show 0≤m/4 by positivity))
      have X:m/4*(q/8)=τ:=by unfold τ;ring
      rw [X]
      exact AG.trans_lt Ang
    have Drift(i:Fin (n+1)):|f i-g i|≤h:=by
      have U:=actual_split_grid_profile_mark_pointwise θ P Bal K0 E M0 L0 Lip x s Sample i
      change |f i-g i|≤L*w+ε*Bc at U
      have W:L*w<h/2:=Hw
      exact U.trans (by linarith only [W,EB])
    have Err:=actual_split_marked_pair_uniform_error a b x f g h0.le Drift
    have Agg:=actual_split_physical_aggregate_exponential (Nat.succ_pos n) Par.1 Par.2 (S n)
      (-actualSplitPairedRealRow k a b (S n).x (S n).δ ⟨0,Nat.succ_pos n⟩/(k:ℝ))
    change (∑i:Fin (n+1),∑j:Fin (n+1),Real.exp (-|actualPairedRadialDiff x i j|))≤C*((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ) at Agg
    have U:=mul_le_mul_of_nonneg_left Agg (sq_nonneg h)
    have Err2:actualSplitMarkedPairSquare a b x f g/R≤q/8:=by
      apply (div_le_iff₀ R0).mpr
      have HC:h^2*C=q/8:=by rw [hsq];field_simp [C0.ne']
      calc
        _≤h^2*(∑i:Fin (n+1),∑j:Fin (n+1),Real.exp (-|actualPairedRadialDiff x i j|)):=Err
        _≤h^2*(C*((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)):=U
        _=(q/8)*R:=by unfold R;rw [←HC];ring
    have Tri:=div_le_div_of_nonneg_right (actual_split_marked_pair_triangle a b x (S n).δ f g) R0.le
    rw [add_div,mul_div_assoc,mul_div_assoc] at Tri
    change actualSplitMarkedPairSquare a b x (S n).δ g/R<q
    linarith only [Tri,Err1,Err2,Q]

#print axioms actual_split_actual_marked_profile_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
