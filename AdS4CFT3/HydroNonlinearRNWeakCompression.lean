import AdS4CFT3.HydroNonlinearRNShockCharge

/-!
# Third-order onset of entropy per charge at a weak RN compression

The exact Hugoniot composition loss is cubic in the pressure jump.
Inverting the actual horizon constitutive law has a finite,
charge-dependent Jacobian for every fixed strictly subextremal charged
state. As a consequence the first nontrivial entropy-per-carrier
defect and its coefficient are measured rather than assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem loss_continuousAt : ContinuousAt compositionLoss 1 := by
  unfold compositionLoss; fun_prop (disch:=norm_num)

theorem normalized_loss {z : ℕ → ℝ} (zp : ∀n,1<z n) (zt : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun n=>(1-compositionLoss (z n))/(z n-1)^3) atTop (𝓝 (2/27)) := by
  have T:=((zt.add_const 1).div (zt.mul ((zt.add_const 2).pow 3)) (by norm_num))
  norm_num at T; apply T.congr; intro n
  change (z n+1)/(z n*(z n+2)^3)=_
  rw [weak_compression_identity (zero_lt_one.trans (zp n))]
  field_simp [(sub_pos.mpr (zp n)).ne']

theorem selected_charge_recovers {Q : ℝ} (qp : 0<Q) (hot : Q^2<3) {P z : ℕ → ℝ}
    (zp : ∀n,1<z n) (zt : Tendsto z atTop (𝓝 1)) (pp : ∀n,0<P n) (hi : ∀n,P n<Q)
    (H : ∀n,horizonComposition (P n)=horizonComposition Q*compositionLoss (z n)) :
    Tendsto P atTop (𝓝 Q) := by
  have U:Tendsto (fun n=>horizonComposition (P n)) atTop (𝓝 (horizonComposition Q)) := by
    have b:=(loss_continuousAt.tendsto.comp zt).const_mul (horizonComposition Q)
    have one:compositionLoss 1=1 := by norm_num [compositionLoss]
    rw [one,mul_one] at b
    exact b.congr (fun n=>(H n).symm)
  have q:=hot_mem qp hot
  apply Metric.tendsto_nhds.mpr; intro ε ep
  let δ:=min (ε/2) (Q/2)
  have dp:0<δ := lt_min (by linarith) (by linarith)
  have de:δ<ε := (min_le_left _ _).trans_lt (by linarith)
  have r:0<Q-δ := by have h:δ≤Q/2 := min_le_right ..; linarith
  have lt:Q-δ<Q := sub_lt_self Q dp
  have m:Q-δ∈Ioo 0 (Real.sqrt 3) := ⟨r,lt.trans q.2⟩
  have sub:=composition_strict m q lt
  filter_upwards [U.eventually_const_lt sub] with n f
  have np:P n∈Ioo 0 (Real.sqrt 3) := ⟨pp n,(hi n).trans q.2⟩
  have g:Q-δ<P n := (composition_strict.lt_iff_lt m np).mp f
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr (hi n))]; linarith

def weakChargeCoefficient (Q : ℝ) := Q*(1+Q^2)/(27*(3-Q^2))
def weakEntropyCoefficient (Q : ℝ) := 2*Real.pi*(1+Q^2)/(27*Q*(3-Q^2))

theorem cubic_charge_defect {Q : ℝ} (qp : 0<Q) (hot : Q^2<3) {P z : ℕ → ℝ}
    (zp : ∀n,1<z n) (zt : Tendsto z atTop (𝓝 1)) (pp : ∀n,0<P n) (hi : ∀n,P n<Q)
    (H : ∀n,horizonComposition (P n)=horizonComposition Q*compositionLoss (z n)) :
    Tendsto (fun n=>(Q-P n)/(z n-1)^3) atTop (𝓝 (weakChargeCoefficient Q)) := by
  let C:=horizonComposition; let D:=128*Q^5*(3-Q^2)/(1+Q^2)^5
  have Pz:=selected_charge_recovers qp hot zp zt pp hi H
  have pt:Tendsto P atTop (𝓝[≠] Q) :=
    tendsto_nhdsWithin_iff.mpr ⟨Pz,Eventually.of_forall (fun n=>(hi n).ne)⟩
  have s:=((hasDerivAt_iff_tendsto_slope.mp (composition_deriv Q)).comp pt)
  have sl:Tendsto (fun n=>(C (P n)-C Q)/(P n-Q)) atTop (𝓝 D) := by
    apply s.congr
    intro n
    change slope horizonComposition Q (P n)=_
    rw [slope_def_field]
  have dp:0<D := by unfold D; have :=sub_pos.mpr hot; positivity
  have raw:=((normalized_loss zp zt).const_mul (C Q)).div sl dp.ne'
  have c:C Q*(2/27)/D=weakChargeCoefficient Q := by
    unfold C D horizonComposition weakChargeCoefficient
    field_simp [qp.ne',(sub_pos.mpr hot).ne',show 1+Q^2≠0 by positivity]; ring
  rw [c] at raw; apply raw.congr; intro n
  have cpos:0<C Q := by unfold C horizonComposition; positivity
  have loss:=composition_bounds (zp n)
  have n1:C (P n)-C Q≠0 := sub_ne_zero.mpr (by
    rw [show C (P n)=C Q*compositionLoss (z n) from H n]
    exact (mul_lt_of_lt_one_right cpos loss.2).ne)
  change (C Q*((1-compositionLoss (z n))/(z n-1)^3))/((C (P n)-C Q)/(P n-Q))=_
  field_simp [n1,(sub_neg.mpr (hi n)).ne,(sub_pos.mpr (zp n)).ne']
  rw [show C (P n)=C Q*compositionLoss (z n) from H n]; ring

theorem cubic_entropy_defect {Q : ℝ} (qp : 0<Q) (hot : Q^2<3) {P z : ℕ → ℝ}
    (zp : ∀n,1<z n) (zt : Tendsto z atTop (𝓝 1)) (pp : ∀n,0<P n) (hi : ∀n,P n<Q)
    (H : ∀n,horizonComposition (P n)=horizonComposition Q*compositionLoss (z n)) :
    Tendsto (fun n=>(RN.entropyPerCharge (P n)-RN.entropyPerCharge Q)/(z n-1)^3) atTop
      (𝓝 (weakEntropyCoefficient Q)) := by
  have A:=cubic_charge_defect qp hot zp zt pp hi H
  have B:=((tendsto_const_nhds (x:=(2*Real.pi))).div
    ((selected_charge_recovers qp hot zp zt pp hi H).mul_const Q) (mul_ne_zero qp.ne' qp.ne'))
  have u:=A.mul B
  have c:weakChargeCoefficient Q*(2*Real.pi/(Q*Q))=weakEntropyCoefficient Q := by
    unfold weakChargeCoefficient weakEntropyCoefficient; field_simp [qp.ne',(sub_pos.mpr hot).ne'] <;> ring
  rw [c] at u; apply u.congr; intro n; unfold RN.entropyPerCharge
  change (Q-P n)/(z n-1)^3*(2*Real.pi/(P n*Q))=_
  field_simp [qp.ne',(pp n).ne',(sub_pos.mpr (zp n)).ne'] <;> ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
