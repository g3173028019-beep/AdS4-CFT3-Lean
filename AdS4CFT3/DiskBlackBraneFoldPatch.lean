import AdS4CFT3.DiskBlackBraneFoldIntegral

/-!
# A genuine finite-fold annulus estimate, with no projected endpoint slope bounds

For an oriented surface that is vertically multi-valued, count its physical
area unsigned while keeping the orientation in its boundary trace. Ordered
sheets may meet at a fold, even with unbounded projected derivative. The
inequality controls every reverse sheet's area penalty and reduces the
remaining boundary dependence to a single signed trace.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskThermal.BlackBrane

structure FoldPatch {X : Type*} (M a b : ℝ) (t : SheetStack X) (v p q : X→ℝ→ℝ) : Prop where
  exterior : ∀i x,x∈Icc a b→v i x∈exteriorHeight M
  continuous : ∀i,ContinuousOn (v i) (Icc a b)
  tangent : ∀i x,x∈Ioo a b→HasDerivAt (v i) (p i x) x
  ordering : ∀x∈Ioo a b,t.ordered (fun i=>v i x)
  localArea : ∀i,ContinuousOn (fun x=>verticalAreaDensity M x (v i x) (p i x) (q i x)) (Ioo a b)
  finite : ∀i,IntervalIntegrable (fun x=>verticalAreaDensity M x (v i x) (p i x) (q i x)) volume a b

def foldAreaDensity {X : Type*} (M : ℝ) (t : SheetStack X) (v p q : X→ℝ→ℝ) (x : ℝ) :=
  t.unsigned fun i=>verticalAreaDensity M x (v i x) (p i x) (q i x)
def foldReverseDensity {X : Type*} (M R : ℝ) (t : SheetStack X) (v : X→ℝ→ℝ) (x : ℝ) :=
  t.reversed fun i=>reversePenalty M R x (v i x)
def foldBoundaryWork {X : Type*} (M R l : ℝ) (t : SheetStack X) (v : X→ℝ→ℝ) (x : ℝ) :=
  t.signed fun i=>heightWork M R l (v i) x
def foldRayArea {X : Type*} (M a b : ℝ) (t : SheetStack X) (v p q : X→ℝ→ℝ) :=
  ∫x in a..b,foldAreaDensity M t v p q x
def foldReverseCost {X : Type*} (M R a b : ℝ) (t : SheetStack X) (v : X→ℝ→ℝ) :=
  ∫x in a..b,foldReverseDensity M R t v x

theorem fold_reverse_cont {X : Type*} {M R a b : ℝ} {t : SheetStack X} {v p q : X→ℝ→ℝ}
    (hM : 0≤M) (hr : 0<R) (ap : 0<a) (bR : b<R) (P : FoldPatch M a b t v p q) :
    ContinuousOn (foldReverseDensity M R t v) (Icc a b) := by
  apply t.reversed_cont
  intro i x hx; have H : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  exact (continuousWithinAt_id.mul (leafNormal_contAt hM hr H).2.continuousWithinAt).div
    ((P.continuous i x hx).pow 2) (pow_ne_zero 2 (P.exterior i x hx).1.ne')

theorem fold_work_cont {X : Type*} {M R l a b : ℝ} {t : SheetStack X} {v p q : X→ℝ→ℝ}
    (hM : 0≤M) (hr : 0<R) (L : l∈exteriorHeight M) (ap : 0<a) (bR : b<R) (P : FoldPatch M a b t v p q) :
    ContinuousOn (foldBoundaryWork M R l t v) (Icc a b) := by
  apply t.signed_cont
  intro i x hx; have H : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  exact (continuousWithinAt_id.mul (leafNormal_contAt hM hr H).1.continuousWithinAt).mul
    (((opticalHeight_d hM L (P.exterior i x hx)).continuousAt.comp_continuousWithinAt (P.continuous i x hx)).sub
    (((opticalHeight_d hM L (altitude_exterior hM hr H)).continuousAt.comp (x:=x) (properAltitude_contAt hM hr H)).continuousWithinAt))

theorem folded_patch_estimate {X : Type*} {M R l a b : ℝ} {t : SheetStack X} {v p q : X→ℝ→ℝ}
    (hM : 0≤M) (hr : 0<R) (L : l∈exteriorHeight M) (ap : 0<a) (ab : a≤b) (bR : b<R) (P : FoldPatch M a b t v p q) :
    leafAnnulusRayArea M R a b+foldReverseCost M R a b t v ≤
      foldRayArea M a b t v p q+foldBoundaryWork M R l t v b-foldBoundaryWork M R l t v a := by
  let A := foldAreaDensity M t v p q
  let B := leafVerticalArea M R
  let E := foldReverseDensity M R t v
  let W := foldBoundaryWork M R l t v
  have sub {x} (hx : x∈Icc a b) : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
  have aI : IntervalIntegrable A volume a b := t.unsigned_integrable P.finite
  have bC : ContinuousOn B (Icc a b) := fun x hx=>(leafVerticalArea_contAt hM hr (sub hx)).continuousWithinAt
  have eC : ContinuousOn E (Icc a b) := fold_reverse_cont hM hr ap bR P
  have integ {f : ℝ→ℝ} (C : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le ab]
  have dI := (aI.sub (integ bC)).sub (integ eC)
  have dC : ContinuousOn (fun x=>A x-B x-E x) (Ioo a b) :=
    ((t.unsigned_cont P.localArea).sub (bC.mono Ioo_subset_Icc_self)).sub (eC.mono Ioo_subset_Icc_self)
  have U := integrate_work_lower (d:=fun x=>A x-B x-E x) (W:=W) ab dI dC (fold_work_cont hM hr L ap bR P) (by
    intro x hx; have J := Ioo_subset_Icc_self hx; have H := sub J
    let k (i : X) := heightWorkRate M R l x (v i x) (p i x)
    have D : HasDerivAt W (t.signed k) x := t.signed_d (fun i=>heightWork_d hM hr H L (P.exterior i x J) (P.tangent i x hx))
    have Q := folded_density_support hM hr H L t (fun i=>v i x) (fun i=>p i x) (fun i=>q i x) (fun i=>P.exterior i x J) (P.ordering x hx)
    change B x+E x≤A x+t.signed k at Q
    exact ⟨_,by linarith only [Q],D⟩)
  rw [intervalIntegral.integral_sub (aI.sub (integ bC)) (integ eC),intervalIntegral.integral_sub aI (integ bC)] at U
  change (∫x in a..b,B x)+(∫x in a..b,E x)≤(∫x in a..b,A x)+W b-W a
  linarith only [U]

theorem fold_positive_reverse {X : Type*} {M R a b : ℝ} {i j : X} {t : SheetStack X} {v p q : X→ℝ→ℝ}
    (hM : 0≤M) (hr : 0<R) (ap : 0<a) (ab : a<b) (bR : b<R) (P : FoldPatch M a b (.prepend i j t) v p q) :
    0<foldReverseCost M R a b (.prepend i j t) v := by
  let E := foldReverseDensity M R (.prepend i j t) v
  have pos (x : ℝ) (hx : x∈Icc a b) : 0<E x := by
    have H : x∈Ioo (0:ℝ) R := ⟨ap.trans_le hx.1,hx.2.trans_lt bR⟩
    exact add_pos_of_pos_of_nonneg (reversePenalty_pos hM hr H (P.exterior j x hx))
      (t.reversed_nonneg (fun k=>(reversePenalty_pos hM hr H (P.exterior k x hx)).le))
  have D := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f:=fun _=>0)
    ab continuousOn_const (fold_reverse_cont hM hr ap bR P) (fun x hx=>(pos x (Ioc_subset_Icc_self hx)).le)
    ⟨a,⟨le_rfl,ab.le⟩,pos a ⟨le_rfl,ab.le⟩⟩
  simpa only [foldReverseCost,intervalIntegral.integral_zero] using D

#print axioms folded_patch_estimate
#print axioms fold_positive_reverse
end AdS4CFT3.DiskThermal.BlackBrane
