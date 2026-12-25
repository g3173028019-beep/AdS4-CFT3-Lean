import AdS4CFT3.HydroElectricRNChargedDriftProblem
import AdS4CFT3.HydroElectricRNNeutralChargeResponse

/-!
# Global first charge variation of a finite-amplitude RN viscous shock

The *velocity jump* is not linearized. On its exact neutral finite-width
profile, solve the full linearized charge transport equation with both
thermal reservoirs represented by regular local RN states. Small electric
flux is the expansion parameter; the nonlinear charged stress backreaction
starts beyond the order claimed here.
-/
noncomputable section
set_option maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem local_coefficients {A B z : ℝ} (zp : 0<z) (zl : z<1) (pp : 0<pressureAt A B z) (j : ℝ) :
    ContinuousAt (fun x=>physicalRate (pressureAt A B x) x) z ∧
    ContinuousAt (fun x=>reservoir j (pressureAt A B x) x) z := by
  let p:=pressureAt A B
  have pc:= (pressure_slope (A:=A) (B:=B) zp.ne').continuousAt
  have rc:ContinuousAt (fun x=>neutralRadius (p x)) z := pc.rpow_const (Or.inl pp.ne')
  have tc:ContinuousAt (fun x=>neutralTemperature (p x)) z := (rc.mul continuousAt_const).div_const _
  have cc:ContinuousAt (fun x=>convected (p x) x) z := (rc.mul tc).mul (drift_deriv zp zl).continuousAt
  have den:1-z^2≠0 := by nlinarith only [mul_pos (sub_pos.mpr zl) (show 0<1+z by positivity)]
  have kc:ContinuousAt (fun x=>neutralκ (p x) x) z := tc.div (continuousAt_const.sub (continuousAt_id.pow 2)) den
  obtain ⟨k,c,_⟩:=subluminal_transport pp zp zl
  exact ⟨cc.div kc k.ne',continuousAt_const.div cc c.ne'⟩

/-- Charge current is fixed throughout the front. The electric field
is the spatial derivative of α=μ/T; its dissipative current is not
dropped anywhere in the interior. -/
theorem conserved_probe_current {j p v a slope : ℝ} (pp : 0<p) (vp : 0<v) (vl : v<1)
    (d : slope=physicalRate p v*(a-reservoir j p v)) :
    susceptibility p*a*drift v-neutralκ p v*slope=j := by
  obtain ⟨k,c,_⟩:=subluminal_transport pp vp vl
  rw [d];unfold physicalRate reservoir
  rw [show susceptibility p*a*drift v=convected p v*a by unfold convected;ring]
  field_simp [c.ne',k.ne'];ring

theorem charged_probe_on_orbit {A B L R : ℝ} {v : ℝ→ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L) (lp : L<1)
    (l : stressAt A B L=0) (S : IsStressFront A B L R (Neutral.ηOf ∘ pressureAt A B) v) (j : ℝ) :
    let p:=pressureAt A B;let g:=fun x=>physicalRate (p (v x)) (v x);let b:=fun x=>reservoir j (p (v x)) (v x)
    ∃! a:ℝ→ℝ,DriftProfile g b (reservoir j (p L) L) (reservoir j (p R) R) a := by
  let p:=pressureAt A B
  let g:=fun w:ℝ=>physicalRate (p w) w;let b:=fun w:ℝ=>reservoir j (p w) w
  have pos:=Neutral.pressure_positive_closed ap rp rl lp l
  have range (x:ℝ):v x∈Icc R L := Ioo_subset_Icc_self (S.interior x)
  have cv:Continuous v := continuous_iff_continuousAt.mpr (fun x=>(S.ode x).continuousAt)
  have co (w:ℝ) (hw:w∈Icc R L):ContinuousAt g w ∧ ContinuousAt b w :=
    local_coefficients (rp.trans_le hw.1) (hw.2.trans_lt lp) (pos w hw) j
  have gc:ContinuousOn g (Icc R L) := fun w hw=>(co w hw).1.continuousWithinAt
  have bc:ContinuousOn b (Icc R L) := fun w hw=>(co w hw).2.continuousWithinAt
  obtain ⟨w,hw,H⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr rl.le) gc
  obtain ⟨C,D⟩:=isCompact_Icc.exists_bound_of_continuousOn bc
  have δ:0<g w := (subluminal_transport (pos w hw) (rp.trans_le hw.1) (hw.2.trans_lt lp)).2.2
  apply unique_bounded_profile (rate:=g ∘ v) (equilibrium:=b ∘ v)
    (continuous_iff_continuousAt.mpr (fun x=>(co _ (range x)).1.comp cv.continuousAt)) δ (fun x=>H (range x))
    (continuous_iff_continuousAt.mpr (fun x=>(co _ (range x)).2.comp cv.continuousAt)) (fun x=>D _ (range x))
  · exact (co L ⟨rl.le,le_rfl⟩).2.tendsto.comp S.left
  · exact (co R ⟨le_rfl,rl.le⟩).2.tendsto.comp S.right

theorem finite_stress_charged_probe {A B L R : ℝ} (ap : 0<A) (rp : 0<R) (rl : R<L) (lp : L<1)
    (l : stressAt A B L=0) (r : stressAt A B R=0) (j : ℝ) :
    ∃v a:ℝ→ℝ, IsStressFront A B L R (Neutral.ηOf ∘ pressureAt A B) v ∧ v 0=(L+R)/2 ∧ StrictAnti v ∧
      Tendsto a atBot (𝓝 (reservoir j (pressureAt A B L) L)) ∧
      Tendsto a atTop (𝓝 (reservoir j (pressureAt A B R) R)) ∧
      ∀x,susceptibility (pressureAt A B (v x))*a x*drift (v x)-neutralκ (pressureAt A B (v x)) (v x)*deriv a x=j := by
  obtain ⟨v,S,mid,anti,pos⟩:=Neutral.front_exists ap rp rl lp l r
  obtain ⟨a,A,_⟩:=charged_probe_on_orbit ap rp rl lp l S j
  refine ⟨v,a,S,mid,anti,A.left,A.right,?_⟩;intro x
  exact conserved_probe_current (pos x) (rp.trans (S.interior x).1) ((S.interior x).2.trans lp) (A.ode x).deriv

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
