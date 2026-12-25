import AdS4CFT3.TwistedABJMActualSplitActualAnnulusTest
import AdS4CFT3.TwistedABJMActualSplitHandleWeylKernel
import AdS4CFT3.TwistedABJMActualSplitUniformAngleKernel
/-! # Genuine original split short-handle kernel on every fixed annulus

The phase/mean-mark and Weyl/difference-mark controls prove
convergence of the difference of the *actual original* short
handle and its continuum-profile sampled marks away from the
coincident radial origin. This includes the two genuine chiral
factors and the paired same-node Weyl denominator, with no
uniform distance between microscopic roots or angular walls.
The singular origin and whole signed Bethe sum require separate
arguments.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

theorem actual_split_actual_annulus_test_limit(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (A:actualSplitLowerAngle θ<Real.pi/2)(B:actualSplitUpperAngle θ<Real.pi/2)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    (r R:ℝ)(F:ℝ×ℝ×ℝ→ℝ)(FC:ContinuousOn F (actualSplitMarkedAnnulus r R)):
    Tendsto (fun n:ℕ=>
      let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
      actualSplitAnnulusError r R F x (S n).δ (actualSplitPhysicalReferenceMark θ k x))
      atTop (𝓝 0):=by
  let D:=actualSplitOrderedCharges θ
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let C:=actualSplitPhysicalCap k/actualSplitInteriorKernelFloor b (-d)
  have Par:=actual_split_centered_parameters θ P Bal
  have ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have ⟨da,_,dc,_⟩:=actual_split_physical_charge_center θ Bal
  have C0:0<C:=div_pos (actual_split_physical_cap_pos k)
    (actual_split_interior_kernel_floor_pos Par.1 Par.2)
  have Mean:=actual_split_actual_marked_profile_limit θ P Bal hk A B S
  have Diff:=(actual_split_actual_difference_and_row_profile_limit θ P Bal hk A B S).1
  have T:Tendsto (fun n=>actualSplitPhysicalMarkedProfileError θ (Nat.succ_pos n) (S n)+
      actualSplitPhysicalDifferenceProfileError θ (Nat.succ_pos n) (S n)) atTop (𝓝 0):=by
    simpa only [add_zero] using Mean.add Diff
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro q Q
    filter_upwards [] with n
    unfold actualSplitAnnulusError
    exact Q.trans_le (div_nonneg (Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>by
      split <;> positivity) (by positivity))
  · intro q Q
    let e:=q/(4*Real.exp R*C)
    have e0:0<e:=by unfold e;positivity
    obtain ⟨c,c0,L⟩:=actual_split_annulus_transfer_bound r R F FC e0
    have Q0:0<q/(4*Real.exp R*c):=by positivity
    filter_upwards [T.eventually (Iio_mem_nhds Q0)] with n tn
    let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
    let f:=(S n).δ
    let g:=actualSplitPhysicalReferenceMark θ k x
    let Z:=((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ)
    have Z0:0<Z:=by unfold Z;positivity
    have fB(i:Fin (n+1)):|f i|≤Real.pi:=by
      have U:=actual_split_saddle_allowed (S n) i
      change -b<f i ∧ f i<a at U
      exact abs_le.mpr ⟨by linarith [U.1,Par.1.2.2.2,Real.pi_pos],
        by linarith [U.2,Par.1.2.1,Real.pi_pos]⟩
    have gB(i:Fin (n+1)):|g i|≤Real.pi:=by
      have T:actualSplitUncenteredVoltage D k (x i/Real.sqrt ((n+1:ℕ):ℝ))∈Set.Icc (-D.c) D.a:=
        (actual_split_uncentered_profile_angle H K0 _).2
      change D.a=a+d at da
      change D.c=b-d at dc
      rw [da,dc] at T
      change |actualSplitUncenteredVoltage D k (x i/Real.sqrt ((n+1:ℕ):ℝ))-d|≤Real.pi
      exact abs_le.mpr ⟨by linarith [T.1,Par.1.2.2.2,Real.pi_pos],
        by linarith [T.2,Par.1.2.1,Real.pi_pos]⟩
    have U:=L (n+1) (Nat.succ_pos n) x f g fB gB
    have Agg:=actual_split_physical_aggregate_exponential (Nat.succ_pos n) Par.1 Par.2 (S n)
      (-actualSplitPairedRealRow k a b (S n).x (S n).δ ⟨0,Nat.succ_pos n⟩/(k:ℝ))
    change (∑i:Fin (n+1),∑j:Fin (n+1),Real.exp (-|actualPairedRadialDiff x i j|))≤
      C*((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ) at Agg
    have Ecap:(∑i:Fin (n+1),∑j:Fin (n+1),Real.exp (-|actualPairedRadialDiff x i j|))/Z≤C:=by
      apply (div_le_iff₀ Z0).mpr
      unfold Z
      nlinarith only [Agg]
    have X:actualSplitAnnulusError r R F x f g≤Real.exp R*
      (e*((∑i:Fin (n+1),∑j:Fin (n+1),Real.exp (-|actualPairedRadialDiff x i j|))/Z)+
       c*(actualSplitPhysicalMarkedProfileError θ (Nat.succ_pos n) (S n)+
          actualSplitPhysicalDifferenceProfileError θ (Nat.succ_pos n) (S n))):=by
      change actualSplitAnnulusError r R F x f g≤_ at U
      convert U using 1
      let E:=∑i:Fin (n+1),∑j:Fin (n+1),Real.exp (-|actualPairedRadialDiff x i j|)
      let M:=actualSplitMarkedPairSquare 0 0 x f g
      let Df:=actualSplitMarkedDifferenceSquare x f g
      change Real.exp R*(e*(E/Z)+c*(M/Z+Df/Z))=Real.exp R*(e*E+c*(M+Df))/Z
      ring
    have EC:Real.exp R*(e*C)=q/4:=by unfold e;field_simp [C0.ne',Real.exp_ne_zero R]
    have CC:Real.exp R*(c*(q/(4*Real.exp R*c)))=q/4:=by field_simp [c0.ne',Real.exp_ne_zero R]
    have U1:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Ecap e0.le) (Real.exp_pos R).le
    have U2:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left tn c0) (Real.exp_pos R)
    change actualSplitAnnulusError r R F x f g<q
    nlinarith only [X,U1,U2,EC,CC,Q]

theorem actual_split_short_handle_continuous_annulus(a b:ℝ){r R:ℝ}(r0:0<r):
    ContinuousOn (fun z:ℝ×ℝ×ℝ=>actualSplitShortHandleKernel a b z.1 z.2.1 z.2.2)
      (actualSplitMarkedAnnulus r R):=by
  let K:=actualSplitMarkedAnnulus r R
  have NZ(z:ℝ×ℝ×ℝ)(hz:z∈K):z.1≠0:=by
    rcases hz.1 with L|U
    · exact ne_of_lt (L.2.trans_lt (by linarith))
    · exact ne_of_gt (r0.trans_le U.1)
  have C:Continuous (fun z:ℝ×ℝ×ℝ=>‖actualSplitUniversalChiral a b
    (actualFixedAngleLogPoint z.2.1 z.1)‖):=by
    unfold actualSplitUniversalChiral actualFixedAngleLogPoint
    fun_prop
  have P0(z:ℝ×ℝ×ℝ)(hz:z∈K):‖actualSplitUniversalChiral a b
    (actualFixedAngleLogPoint z.2.1 z.1)‖≠0:=by
    have Z:0<Real.cosh z.1-1:=sub_pos.mpr (Real.one_lt_cosh.mpr (NZ z hz))
    have L:0<‖Complex.sinh (actualFixedAngleLogPoint z.2.1 z.1)-Complex.I*(Real.sin a:ℂ)‖:=by
      have U:|-Real.sin a|≤1:=by rw [abs_neg];exact Real.abs_sin_le_one _
      have H:Real.cosh z.1-1≤‖Complex.sinh (actualFixedAngleLogPoint z.2.1 z.1)-Complex.I*(Real.sin a:ℂ)‖:=by
        simpa only [Complex.ofReal_neg,mul_neg,←sub_eq_add_neg] using
          (actual_split_sinh_shift_norm_bound z.1 z.2.1 (-Real.sin a) U).1
      exact Z.trans_le H
    have U':0<‖Complex.sinh (actualFixedAngleLogPoint z.2.1 z.1)+Complex.I*(Real.sin b:ℂ)‖:=
      Z.trans_le (actual_split_sinh_shift_norm_bound z.1 z.2.1 (Real.sin b) (Real.abs_sin_le_one _)).1
    unfold actualSplitUniversalChiral
    rw [norm_mul,norm_mul]
    exact ne_of_gt (mul_pos (mul_pos (by norm_num) L) U')
  have W:Continuous (fun z:ℝ×ℝ×ℝ=>actualSplitWeylCore z.1 z.2.2):=by
    unfold actualSplitWeylCore
    fun_prop
  have W0(z:ℝ×ℝ×ℝ)(hz:z∈K):actualSplitWeylCore z.1 z.2.2≠0:=by
    unfold actualSplitWeylCore
    have U:=Real.one_lt_cosh.mpr (NZ z hz)
    exact ne_of_gt (by linarith [Real.cos_le_one z.2.2])
  exact (C.continuousOn.log P0).sub ((W.continuousOn.log W0).const_mul 2)

theorem actual_split_actual_short_handle_annulus_limit(θ:Fin 4→ℝ)
    (P:∀i,0<θ i∧θ i<Real.pi)(Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (A:actualSplitLowerAngle θ<Real.pi/2)(B:actualSplitUpperAngle θ<Real.pi/2)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {r R:ℝ}(r0:0<r):
    Tendsto (fun n:ℕ=>
      let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos n) (S n)
      actualSplitAnnulusError r R
        (fun z=>actualSplitShortHandleKernel (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) z.1 z.2.1 z.2.2)
        x (S n).δ (actualSplitPhysicalReferenceMark θ k x)) atTop (𝓝 0):=
  actual_split_actual_annulus_test_limit θ P Bal hk A B S r R _
    (actual_split_short_handle_continuous_annulus _ _ r0)

#print axioms actual_split_actual_short_handle_annulus_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
