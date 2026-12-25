import AdS4CFT3.TwistedABJMActualSplitPhysicalFirstMoment
import AdS4CFT3.TwistedABJMActualEqualPairedGlobalSaddle
import AdS4CFT3.TwistedABJMActualSplitPairedCenteredRows
/-! # Actual O(sqrt N) physical common real translation

The centered split variational problem has an exactly common
real-row residual r. Its physical Bethe root shifts every
radial point by -r/k. To control that shift, use the actual
angular concavity tangent inequality against two strict constant
angle trials with means -d ± m/2 (m is the physical distance
to the nearest natural wall). These off-constraint trials have
nonnegative renormalized energy because the radial mean is zero.
The common residual is the physical angular Lagrange multiplier,
and its bound follows without a uniform real-force bound near
the physical matter singularities.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset
variable {N k:ℕ} {A B d:ℝ}

theorem actual_split_physical_angle_tangent(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)
    (ε:ActualPairedRealPoint N)(OK:ε∈actualSplitPairedAllowed N A B)(i0:Fin N):
    actualSplitPhysicalRenorm k A B d S.x ε-actualSplitPhysicalRenorm k A B d S.x S.δ≤
      -actualSplitPairedRealRow k A B S.x S.δ i0/(2*Real.pi)*
        ((∑i:Fin N,ε i)+(N:ℝ)*d):=by
  let r:=actualSplitPairedRealRow k A B S.x S.δ i0
  let L:=actualPairedLine S.δ (ε-S.δ)
  let f:=fun t:ℝ=> -actualSplitPairedEnergy k A B d S.x (L t)
  have C0:ConvexOn ℝ (actualSplitPairedAllowed N A B)
    (fun z=> -actualSplitPairedEnergy k A B d S.x z):=
    (actual_split_paired_energy_angle_concave k A B d P S.x).neg
  have C:ConvexOn ℝ (L ⁻¹' actualSplitPairedAllowed N A B) f:=
    actual_paired_line_convex_precomp S.δ (ε-S.δ) C0
  have ED:=actual_split_paired_energy_angle_direction_deriv k A B d P S.x S.δ (ε-S.δ) (actual_split_saddle_allowed S)
  have R(i:Fin N):actualSplitPairedAngleGradient k A B S.x S.δ i= -r/(2*Real.pi):=by
    unfold actualSplitPairedAngleGradient r
    rw [actual_split_saddle_real_rows_equal hN S P D i i0]
  simp_rw [R] at ED
  have E:HasDerivAt f (r/(2*Real.pi)*((∑i:Fin N,ε i)+(N:ℝ)*d)) 0:=by
    have J:(∑i:Fin N,-r/(2*Real.pi)*(ε-S.δ) i)=
        -r/(2*Real.pi)*((∑i:Fin N,ε i)+(N:ℝ)*d):=by
      simp only [Pi.sub_apply,←Finset.mul_sum,Finset.sum_sub_distrib]
      have F:∑i:Fin N,S.δ i= -(N:ℝ)*d:=S.δ_mem.2
      rw [F];ring
    rw [J] at ED
    convert ED.fun_neg using 1 <;> ring
  have a:L 0=S.δ:=actual_paired_line_zero _ _
  have b:L 1=ε:=actual_paired_line_one _ _
  have X:(0:ℝ)∈L ⁻¹' actualSplitPairedAllowed N A B:=by change L 0∈actualSplitPairedAllowed N A B;rw [a];exact actual_split_saddle_allowed S
  have Y:(1:ℝ)∈L ⁻¹' actualSplitPairedAllowed N A B:=by change L 1∈actualSplitPairedAllowed N A B;rwa [b]
  have T:=C.le_slope_of_hasDerivAt X Y (by norm_num:(0:ℝ)<1) E
  simp [slope,f,a,b] at T
  unfold actualSplitPhysicalRenorm
  change _≤ -r/(2*Real.pi)*_
  have T':actualSplitPairedEnergy k A B d S.x ε-actualSplitPairedEnergy k A B d S.x S.δ≤
      -(r/(2*Real.pi)*((∑i:Fin N,ε i)+(N:ℝ)*d)):=by linarith
  convert T' using 1 <;> ring

theorem actual_split_physical_constant_angle_renorm_nonneg(k:ℕ)(P:actualSplitNaturalParameters A B)
    (x:ActualPairedRealPoint N)(X:x∈actualSplitMeanSet N 0){α:ℝ}(H:α∈actualSplitAllowedAngles A B):
    0≤actualSplitPhysicalRenorm k A B d x (fun _=>α):=by
  have OK:(fun _:Fin N=>α)∈actualSplitPairedAllowed N A B:=fun _=>H
  rw [actual_split_physical_renorm_exact k P x _ OK]
  have E:(∑i:Fin N,(d+α)*x i)=0:=by rw [←Finset.mul_sum,show (∑i:Fin N,x i)=0 from X,mul_zero]
  rw [E,mul_zero,sub_zero]
  exact add_nonneg (actual_equal_step_defect_nonneg x) (actual_split_physical_pair_nonneg P x _ OK)

theorem actual_split_physical_offset_trial_allowed(D:-d∈actualSplitAllowedAngles A B):
    -d+actualSplitPhysicalMargin A B d/2∈actualSplitAllowedAngles A B∧
    -d-actualSplitPhysicalMargin A B d/2∈actualSplitAllowedAngles A B:=by
  have m0:=actual_split_physical_margin_pos D
  have mA:actualSplitPhysicalMargin A B d≤A+d:=min_le_left _ _
  have mB:actualSplitPhysicalMargin A B d≤B-d:=min_le_right _ _
  exact ⟨⟨by linarith [D.1],by linarith⟩,⟨by linarith,by linarith [D.2]⟩⟩

theorem actual_split_physical_common_residual_bound(hN:0<N)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)(i0:Fin N):
    |actualSplitPairedRealRow k A B S.x S.δ i0|≤
      (4*Real.pi*actualSplitPhysicalCap k/actualSplitPhysicalMargin A B d)*Real.sqrt (N:ℝ):=by
  let m:=actualSplitPhysicalMargin A B d
  let r:=actualSplitPairedRealRow k A B S.x S.δ i0
  have m0:0<m:=actual_split_physical_margin_pos D
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have hpos:=actual_split_physical_constant_angle_renorm_nonneg (d:=d) k P S.x S.x_mem.2
    (actual_split_physical_offset_trial_allowed D).1
  have hneg:=actual_split_physical_constant_angle_renorm_nonneg (d:=d) k P S.x S.x_mem.2
    (actual_split_physical_offset_trial_allowed D).2
  have Cp:=actual_split_physical_angle_tangent hN P D S (fun _=> -d+m/2)
    (fun _=>(actual_split_physical_offset_trial_allowed D).1) i0
  have Cn:=actual_split_physical_angle_tangent hN P D S (fun _=> -d-m/2)
    (fun _=>(actual_split_physical_offset_trial_allowed D).2) i0
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Cp Cn
  change _≤ -r/(2*Real.pi)*((N:ℝ)*(-d+m/2)+(N:ℝ)*d) at Cp
  change _≤ -r/(2*Real.pi)*((N:ℝ)*(-d-m/2)+(N:ℝ)*d) at Cn
  have Cap:=actual_split_physical_true_energy_cap hN P D S
  have Bp:r/(4*Real.pi)*(N:ℝ)*m≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
    have E: -r/(2*Real.pi)*((N:ℝ)*(-d+m/2)+(N:ℝ)*d)= -(r/(4*Real.pi)*(N:ℝ)*m):=by ring
    rw [E] at Cp
    linarith
  have Bn:-(r/(4*Real.pi)*(N:ℝ)*m)≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
    have E: -r/(2*Real.pi)*((N:ℝ)*(-d-m/2)+(N:ℝ)*d)=r/(4*Real.pi)*(N:ℝ)*m:=by ring
    rw [E] at Cn
    linarith
  have V:|r|/(4*Real.pi)*(N:ℝ)*m≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by
    rcases le_total 0 r with H|H
    · rw [abs_of_nonneg H];exact Bp
    · rw [abs_of_nonpos H];convert Bn using 1 <;> ring
  have Z:(m/(4*Real.pi)*(N:ℝ))*|r|≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ):=by convert V using 1 <;>ring
  have coef0:0<m/(4*Real.pi)*(N:ℝ):=by positivity
  have J:|r|≤actualSplitPhysicalCap k*(N:ℝ)*Real.sqrt (N:ℝ)/(m/(4*Real.pi)*(N:ℝ)):=
    (le_div_iff₀ coef0).mpr (by simpa only [mul_comm] using Z)
  change |r|≤(4*Real.pi*actualSplitPhysicalCap k/m)*Real.sqrt (N:ℝ)
  convert J using 1 <;> field_simp [n0.ne',m0.ne',Real.pi_ne_zero] <;>ring

theorem actual_split_physical_common_shift_bound(hN:0<N)(hk:0<k)(P:actualSplitNaturalParameters A B)
    (D:-d∈actualSplitAllowedAngles A B)(S:ActualSplitControlledSaddle N k A B d)(i0:Fin N):
    |-(actualSplitPairedRealRow k A B S.x S.δ i0)/(k:ℝ)|≤
      (4*Real.pi*actualSplitPhysicalCap k/((k:ℝ)*actualSplitPhysicalMargin A B d))*Real.sqrt (N:ℝ):=by
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  rw [abs_div,abs_neg,abs_of_pos k0]
  have H:=div_le_div_of_nonneg_right (actual_split_physical_common_residual_bound hN P D S i0) k0.le
  convert H using 1 <;>ring

#print axioms actual_split_physical_common_residual_bound
#print axioms actual_split_physical_common_shift_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
