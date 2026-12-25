import AdS4CFT3.ThermalHairCharacteristicBalance

/-!
# Physical boundary work, horizon loss and null-slice stability

The sharp, static Picone inequality can now actually be applied to an
evolving field. Its bound is on the renormalized energy along incoming
characteristics, not a positive definite spacelike Sobolev norm. No
spectral completeness, quasinormal expansion, global existence, or
decay rate is assumed. A positive Robin gap gives zero-data uniqueness
within this smooth finite-energy characteristic class.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

variable {R μ κ t0 t1 : ℝ} {D F U f : ℝ→ℝ} {H V : ℝ→ℝ→ℝ} {z : QBFTrace}
variable {α β dα dβ d p : ℝ→ℝ}

structure QCharEvolution (R μ κ t0 t1 : ℝ) (D F U : ℝ→ℝ) (H V : ℝ→ℝ→ℝ) (α β dα dβ d p : ℝ→ℝ) : Prop where
  wave : QCharacteristicWave R D F U H V
  slab : QCharSlabRegular R D F U H V
  traces : QCharTraceWindow R μ t0 t1 H V α β dα dβ d p
  domination : QCharFluxBounds R μ κ t0 t1 D F H V α dα

def qCharHeatLoss (R t0 t1 : ℝ) (d : ℝ→ℝ) := ∫t in t0..t1,R^2*(d t)^2
def qCharExternalWork (κ t0 t1 : ℝ) (α β dα : ℝ→ℝ) := ∫t in t0..t1,(κ*α t-β t)*dα t

lemma qChar_loss_nonnegative (T : t0≤t1) : 0≤qCharHeatLoss R t0 t1 d :=
  intervalIntegral.integral_nonneg T (fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma qChar_external_source_off (C : ∀ t∈Icc t0 t1,β t=κ*α t) (T : t0≤t1) :
    qCharExternalWork κ t0 t1 α β dα=0 := by
  unfold qCharExternalWork
  calc
    _ = ∫ _ in t0..t1,(0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t h
      rw [uIcc_of_le T] at h
      simp [C t h]
    _ = 0 := by simp

lemma qChar_undouble {t e : ℝ} (B : Tendsto (qCharSliceEnergy μ κ D F U H α t) (qBFPhysicalExhaustion R) (𝓝 e)) :
    Tendsto (fun c : ℝ×ℝ=>qBFRadialForm μ κ (α t) D F U (H t) c.1 c.2) (qBFPhysicalExhaustion R) (𝓝 (2*e)) := by
  apply (B.const_mul 2).congr'
  filter_upwards with c; unfold qCharSliceEnergy; ring

variable (A : QBFStabilityReference R μ D F U f z) (N : QArealOpticalEnd R D F)
variable (Y : QCharEvolution R μ κ t0 t1 D F U H V α β dα dβ d p)
variable (T : t0≤t1) {E0 : ℝ}
variable (E : Tendsto (qCharSliceEnergy μ κ D F U H α t0) (qBFPhysicalExhaustion R) (𝓝 E0))
variable (F1 : QBFQuadraticTrial R μ (H t1) (α t1) (β t1))

include A N Y T E F1 in
theorem qChar_driven_budget :
    (κ-z.response/z.source)*(α t1)^2/2 + qCharHeatLoss R t0 t1 d ≤ E0+qCharExternalWork κ t0 t1 α β dα := by
  have e:=qChar_renormalized_evolution A N Y.wave Y.slab Y.traces Y.domination T E
  have b:=bf_sharp_robin_lower_bound A F1 tendsto_fst tendsto_snd (qChar_undouble e)
  unfold qCharHeatLoss qCharExternalWork; linarith only [b]

include A N Y T E in
theorem qChar_closed_energy (C : ∀ t∈Icc t0 t1,β t=κ*α t) :
    Tendsto (qCharSliceEnergy μ κ D F U H α t1) (qBFPhysicalExhaustion R) (𝓝 (E0-qCharHeatLoss R t0 t1 d)) := by
  have b:=qChar_renormalized_evolution A N Y.wave Y.slab Y.traces Y.domination T E
  change Tendsto _ _ (𝓝 (E0+(qCharExternalWork κ t0 t1 α β dα-qCharHeatLoss R t0 t1 d))) at b
  simpa only [qChar_external_source_off (dα:=dα) C T,zero_sub,sub_eq_add_neg,zero_add] using b

include A N Y T E F1 in
theorem qChar_sourceless_lyapunov (K : z.response/z.source≤κ) (C : ∀ t∈Icc t0 t1,β t=κ*α t) :
    ∃ E1 : ℝ,Tendsto (qCharSliceEnergy μ κ D F U H α t1) (qBFPhysicalExhaustion R) (𝓝 E1) ∧
    0≤E1 ∧ E1≤E0 ∧ E1+qCharHeatLoss R t0 t1 d=E0 ∧
      (κ-z.response/z.source)*(α t1)^2/2≤E1 := by
  have e:=qChar_closed_energy A N Y T E C
  have b:=bf_sharp_robin_lower_bound A F1 tendsto_fst tendsto_snd (qChar_undouble e)
  have n:=mul_nonneg (sub_nonneg.mpr K) (sq_nonneg (α t1))
  have h:=qChar_loss_nonnegative (R:=R) (d:=d) T
  exact ⟨_,e,by linarith only [b,n],by linarith only [h],by ring,by linarith only [b]⟩

include A N Y T E F1 in
theorem qChar_horizon_velocity_estimate (K : z.response/z.source≤κ) (C : ∀ t∈Icc t0 t1,β t=κ*α t) :
    (∫t in t0..t1,(d t)^2)≤E0/R^2 := by
  obtain ⟨_,_,e,_,eqh,_⟩:=qChar_sourceless_lyapunov A N Y T E F1 K C
  unfold qCharHeatLoss at eqh; rw [intervalIntegral.integral_const_mul] at eqh
  apply (le_div_iff₀ (sq_pos_of_pos N.radius)).mpr; linarith only [e,eqh]

include A N Y T E F1 in
theorem qChar_zero_initial_unique (K : z.response/z.source<κ) (C : ∀ t∈Icc t0 t1,β t=κ*α t) (Z : E0=0) :
    (∀ r,R<r → H t1 r=0) ∧ qCharHeatLoss R t0 t1 d=0 := by
  obtain ⟨e,L,h,j,b,_⟩:=qChar_sourceless_lyapunov A N Y T E F1 K.le C
  have e0:e=0:=by linarith only [h,j,Z]
  have P:∀ r,R<r → qBFJacobiPrincipal D F r≠0:=by
    intro r p
    have q:=N.radius.trans p
    change D r*r^2*F r≠0
    rw [show D r*r^2*F r=r^2*qArealSpeed D F r by unfold qArealSpeed; ring]
    exact (mul_pos (sq_pos_of_pos q) (N.positive r p)).ne'
  have V:=(bf_supercritical_zero_iff A F1 P K tendsto_fst tendsto_snd (qChar_undouble L)).mp (by rw [e0,mul_zero])
  exact ⟨V,by linarith only [e0,b,Z]⟩

#print axioms qChar_driven_budget
#print axioms qChar_sourceless_lyapunov
#print axioms qChar_zero_initial_unique
end
end AdS4CFT3.Scalar.Thermal
