import AdS4CFT3.ThermalHairCharacteristicEndpoints
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact regulated null-slab energy balance

Integrate the *derived* time/radial conservation law over a compact
rectangle lying inside the physical exterior. Fubini is justified by
continuity on the finite slab. Differentiate the actual counterterm
and mixed boundary energy at its UV cutoff. No limit of a derivative
or unregulated interchange of integrals is used.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

structure QCharSlabRegular (R : ℝ) (D F U : ℝ→ℝ) (H V : ℝ→ℝ→ℝ) : Prop where
  spatialEnergy : ∀ t,ContinuousOn (qCharEnergyDensity D F U H t) (Ioi R)
  timeFlux : ∀ r,R<r → Continuous (fun t=>qCharOutward D F H V t r)
  work : ContinuousOn (Function.uncurry (qCharLocalWork D F U H V)) (univ ×ˢ Ioi R)

variable {R μ κ : ℝ} {D F U : ℝ→ℝ} {H V : ℝ→ℝ→ℝ}

private lemma qChar_slice_rad {w : ℝ→ℝ→ℝ} (C : ContinuousOn (Function.uncurry w) (univ ×ˢ Ioi R)) (t : ℝ) :
    ContinuousOn (w t) (Ioi R) :=
  C.comp (continuousOn_const.prodMk continuousOn_id) (fun _ p=>⟨mem_univ _,p⟩)

private lemma qChar_slice_t {w : ℝ→ℝ→ℝ} (C : ContinuousOn (Function.uncurry w) (univ ×ˢ Ioi R)) {r : ℝ} (p : R<r) :
    Continuous (fun t=>w t r) :=
  continuousOn_univ.mp (C.comp (continuousOn_id.prodMk continuousOn_const) (fun _ _=>⟨mem_univ _,p⟩))

lemma qChar_work_radial (J : QCharSlabRegular R D F U H V) (t : ℝ) :
    ContinuousOn (qCharLocalWork D F U H V t) (Ioi R) := qChar_slice_rad (w:=qCharLocalWork D F U H V) J.work t

lemma qChar_work_time (J : QCharSlabRegular R D F U H V) {r : ℝ} (p : R<r) :
    Continuous (fun t=>qCharLocalWork D F U H V t r) := qChar_slice_t (w:=qCharLocalWork D F U H V) J.work p

theorem qChar_bulk_slab (Q : QCharacteristicWave R D F U H V) (J : QCharSlabRegular R D F U H V)
    {l h t0 t1 : ℝ} (p : R<l) (B : l≤h) (T : t0≤t1) :
    (∫ r in l..h,qCharEnergyDensity D F U H t1 r)-(∫ r in l..h,qCharEnergyDensity D F U H t0 r)=
      ∫ t in t0..t1,qCharOutward D F H V t h-qCharOutward D F H V t l := by
  have slab : [[l,h]]⊆Ioi R:=by rw [uIcc_of_le B]; exact fun _ x=>p.trans_le x.1
  let w:=qCharLocalWork D F U H V
  have I : IntegrableOn (Function.uncurry w) (uIoc t0 t1 ×ˢ uIoc l h):=by
    rw [uIoc_of_le T,uIoc_of_le B]
    apply (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      (J.work.mono (show Icc t0 t1 ×ˢ Icc l h⊆univ ×ˢ Ioi R from fun _ z=>⟨mem_univ _,p.trans_le z.2.1⟩))).mono_set
    exact Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  rw [←intervalIntegral.integral_sub (((J.spatialEnergy t1).mono slab).intervalIntegrable)
    (((J.spatialEnergy t0).mono slab).intervalIntegrable)]
  calc
    _ = ∫ r in l..h, ∫ t in t0..t1, w t r := by
      apply intervalIntegral.integral_congr; intro r z
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>qChar_energy_jet Q t (slab z))
        ((qChar_work_time J (slab z)).intervalIntegrable _ _)).symm
    _ = ∫ t in t0..t1, ∫ r in l..h,w t r := (intervalIntegral_intervalIntegral_swap I).symm
    _ = _ := by
      apply intervalIntegral.integral_congr; intro t _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ z=>qChar_flux_jet Q t (slab z))
        (((qChar_work_radial J t).mono slab).intervalIntegrable)

def qCharStoredEnd (μ κ : ℝ) (α : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (r t : ℝ) :=
  qBFPiconeCounter μ (H t) r/2+κ*(α t)^2/2

lemma qCharStoredEnd_jet (Q : QCharacteristicWave R D F U H V) {α : ℝ→ℝ} {r t da : ℝ}
    (p : R<r) (A : HasDerivAt α da t) : HasDerivAt (qCharStoredEnd μ κ α H r)
      (qCharCutWork μ (H t) (V t) r+κ*α t*da) t := by
  have Z:=((Q.field t r p).const_mul (r^(3/2:ℝ))).fun_pow 2
  apply (((Z.const_mul (2*qBFCutCoeff 1 μ r)).div_const 2).fun_add (((A.fun_pow 2).const_mul κ).div_const 2)).congr_deriv
  unfold qCharCutWork qBFScaledX; ring

lemma qChar_form_decompose (μ κ : ℝ) (α : ℝ→ℝ) (D F U : ℝ→ℝ) (H : ℝ→ℝ→ℝ) (l h t : ℝ) :
    qBFRadialForm μ κ (α t) D F U (H t) l h/2=
      (∫r in l..h,qCharEnergyDensity D F U H t r)+qCharStoredEnd μ κ α H h t := by
  unfold qBFRadialForm qCharEnergyDensity qCharStoredEnd
  rw [intervalIntegral.integral_div]; ring

theorem qChar_regulated_balance (Q : QCharacteristicWave R D F U H V) (J : QCharSlabRegular R D F U H V)
    (α dα : ℝ→ℝ) (A : ∀ t,HasDerivAt α (dα t) t) {l h t0 t1 : ℝ} (p : R<l) (B : l≤h) (T : t0≤t1)
    (C : IntervalIntegrable (fun t=>qCharCutWork μ (H t) (V t) h+κ*α t*dα t) volume t0 t1) :
    qBFRadialForm μ κ (α t1) D F U (H t1) l h/2-qBFRadialForm μ κ (α t0) D F U (H t0) l h/2=
      (∫t in t0..t1,qCharUVWork μ κ (α t) (dα t) D F (H t) (V t) h)-
        ∫t in t0..t1,qCharOutward D F H V t l := by
  have E:=qChar_bulk_slab Q J p B T
  have c:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>qCharStoredEnd_jet Q (p.trans_le B) (A t)) C
  have Hh:=(J.timeFlux h (p.trans_le B)).intervalIntegrable (μ:=volume) t0 t1
  have Hl:=(J.timeFlux l p).intervalIntegrable (μ:=volume) t0 t1
  have Vh : (fun t=>qCharUVWork μ κ (α t) (dα t) D F (H t) (V t) h)=
      (fun t=>qCharOutward D F H V t h+(qCharCutWork μ (H t) (V t) h+κ*α t*dα t)) := by
    funext t; unfold qCharUVWork qCharOutward; ring
  rw [Vh,intervalIntegral.integral_add Hh C,qChar_form_decompose,qChar_form_decompose]
  rw [intervalIntegral.integral_sub Hh Hl] at E
  linarith only [E,c]

#print axioms qChar_regulated_balance
end
end AdS4CFT3.Scalar.Thermal
