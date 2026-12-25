import AdS4CFT3.ThermalHairIsoAreaNodeless
import AdS4CFT3.ThermalHairUndressedKG

/-!
# A physical annular mixed derivative in the fixed-horizon family

The archive gives differentiable Banach representatives on compact
u-windows. An areal mixed derivative is obtained using the inverse
chart r=1/√u, never treating fixed u and fixed r as interchangeable
for moving horizons. In this section the horizon is identically one.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qIsoInvR (u : ℝ) : ℝ := 1/Real.sqrt u

lemma qIsoInvR_pos {u : ℝ} (P : 0<u) : 0<qIsoInvR u := div_pos zero_lt_one (Real.sqrt_pos.mpr P)

lemma qIsoInvR_exterior {u : ℝ} (P : u∈Ioo (0:ℝ) 1) : 1<qIsoInvR u :=
  qCutRadius_ext (R:=fun _ => 1) (s:=0) zero_lt_one P

lemma qIsoInvR_left {u : ℝ} (P : 0<u) : qUAR 1 (qIsoInvR u)=u :=
  qCutRadius_inverse (R:=fun _ => 1) (s:=0) P one_ne_zero

lemma qIsoInvR_right {r : ℝ} (p : 1<r) : qIsoInvR (qUAR 1 r)=r := by
  rw [qIsoInvR,qUAR_sqrt zero_lt_one p]; simp

lemma qIsoInvR_c1 {u : ℝ} (p : 0<u) : ContDiffAt ℝ 1 qIsoInvR u := by
  unfold qIsoInvR; fun_prop (disch := positivity)

lemma qIsoInvR_slope_cont {u : ℝ} (p : 0<u) : ContinuousAt (deriv qIsoInvR) u :=
  ((qIsoInvR_c1 p).continuousAt_fderiv one_ne_zero).clm_apply (g:=fun _ => 1) continuousAt_const

lemma qIsoInvR_slope_inverse {r : ℝ} (p : 1<r) :
    deriv qIsoInvR (qUAR 1 r)*qUDr 1 r=1 := by
  have V := (((qIsoInvR_c1 (qUAR_mem zero_lt_one p).1).differentiableAt one_ne_zero).hasDerivAt.comp r
    (qUAR_jet 1 (zero_lt_one.trans p).ne'))
  exact (V.congr_of_eventuallyEq (show (fun x : ℝ => x) =ᶠ[𝓝 r] qIsoInvR ∘ qUAR 1 from by
    filter_upwards [Ioi_mem_nhds p] with x X using (qIsoInvR_right X).symm)).unique (hasDerivAt_id' r)

/-- A radial derivative and a parameter derivative commute on a physical
annulus when the physical radial derivative has a differentiable
compact-window Banach representative. No joint C² regularity of h or
its parameter lapse is assumed. -/
theorem qIsoArea_swap {b r : ℝ} {h j : ℝ → ℝ → ℝ} (P : 1<r)
    (V : QParamRep (qWindowAt (qUAR_mem zero_lt_one P)) b (fun s u => h s (qIsoInvR u)))
    (G : QParamRep (qWindowAt (qUAR_mem zero_lt_one P)) b
      (fun s u => j s (qIsoInvR u)*deriv qIsoInvR u))
    (J : ∀ᶠ s : ℝ in 𝓝 b, ∀ x, 1<x → HasDerivAt (h s) (j s x) x) :
    HasDerivAt (qPDot h b) (qPDot j b r) r := by
  let u := qUAR 1 r
  have U : u∈Ioo (0:ℝ) 1 := qUAR_mem zero_lt_one P
  let W := qWindowAt U
  have X : u∈W.mid := qWindowAt_center U
  have K : ∀ᶠ s : ℝ in 𝓝 b, ∀ x∈W.mid, HasDerivAt (fun t => h s (qIsoInvR t))
      (j s (qIsoInvR x)*deriv qIsoInvR x) x := by
    filter_upwards [J] with s H x Y
    exact (H _ (qIsoInvR_exterior (W.inside Y))).comp x
      ((qIsoInvR_c1 (W.inside Y).1).differentiableAt one_ne_zero).hasDerivAt
  have B := qParam_swap G X (qRep_diff V X) K
  have D := B.comp r (qUAR_jet 1 (zero_lt_one.trans P).ne')
  have E : qPDot h b =ᶠ[𝓝 r] (fun t => deriv (fun s => h s (qIsoInvR (qUAR 1 t))) b) := by
    filter_upwards [Ioi_mem_nhds P] with t T
    rw [qIsoInvR_right T]; rfl
  apply (D.congr_of_eventuallyEq E).congr_deriv
  change deriv (fun s => j s (qIsoInvR (qUAR 1 r))*deriv qIsoInvR (qUAR 1 r)) b*qUDr 1 r=_
  rw [deriv_mul_const_field,qIsoInvR_right P,mul_assoc,qIsoInvR_slope_inverse P,mul_one]
  rfl

/-- Radial multipliers are continuous up to the endpoints of a fixed
positive compact window. The ends u=0,1 themselves are never used by
this local mixed-derivative construction. -/
lemma qLocalInv_rep (W : QWindow) (b : ℝ) : QParamRep W b (fun _ u => qIsoInvR u) :=
  QParamRep.radial qIsoInvR (fun _ p => (qIsoInvR_c1 (W.left.trans_le p.1)).continuousAt.continuousWithinAt)

lemma qLocalInvDeriv_rep (W : QWindow) (b : ℝ) : QParamRep W b (fun _ u => deriv qIsoInvR u) :=
  QParamRep.radial _ (fun _ p => (qIsoInvR_slope_cont (W.left.trans_le p.1)).continuousWithinAt)

lemma qLocalInvRecip_rep (W : QWindow) (b : ℝ) : QParamRep W b (fun _ u => 1/qIsoInvR u) :=
  QParamRep.radial _ (fun _ p => (continuousAt_const.div (qIsoInvR_c1
    (W.left.trans_le p.1)).continuousAt (qIsoInvR_pos (W.left.trans_le p.1)).ne').continuousWithinAt)

lemma qLocalUD_rep (W : QWindow) (b : ℝ) : QParamRep W b (fun _ u => qUDr 1 (qIsoInvR u)) := by
  apply QParamRep.radial
  intro x p
  have U := W.left.trans_le p.1
  have R := qIsoInvR_pos U
  have I := (qIsoInvR_c1 U).continuousAt
  have C := (qUAR_jet 1 R.ne').continuousAt.comp I
  exact ((continuousAt_const.mul C).div I R.ne').continuousWithinAt

#print axioms qIsoArea_swap
end
end AdS4CFT3.Scalar.Thermal
