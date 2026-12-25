import AdS4CFT3.BulkScalarPacketDiskEnergy
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Faithfulness of the BF-stable wedge energy

The renormalized energy is strictly positive if even one interior value
of the amplitude or its independently specified velocity is nonzero.
Conversely data vanishing on the entire open wedge have zero energy:
their spatial jets vanish there by genuine Fréchet differentiation,
and both geometric endpoints are null sets for the radial integral.
This is localized coercivity, not a positive norm on data in all of AdS.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ScalarPacket

def openWedge (a b R : ℝ) : Set Point :=
  {p | 0<p.2 ∧ p.2<capHeight a b R p.1}

theorem wedge_open (a b R : ℝ) : IsOpen (openWedge a b R) := by
  change IsOpen ({p:Point | (0:ℝ)<p.2}∩{p:Point | p.2<capHeight a b R p.1})
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) continuous_snd).inter
    (isOpen_lt continuous_snd ((height_cont a b R).comp continuous_fst))

theorem span_regular {R : ℝ} (rp : 0<R) (a b : ℝ) :
    closure (interior (span a b R))=span a b R := by
  unfold span; rw [←Icc_prod_Icc,interior_prod_eq,closure_prod_eq,
    closure_interior_Icc (by linarith : a-R≠a+R),closure_interior_Icc (by linarith : b-R≠b+R)]

theorem inside_square {R : ℝ} (rp : 0<R) {a b : ℝ} {p : Point} (h : p∈openWedge a b R) :
    p.1∈span a b R := by
  have H : 0<baseGap a b R p.1 := sqrt_pos.mp (h.1.trans h.2)
  unfold baseGap at H
  have X:=abs_lt_of_sq_lt_sq' (a:=p.1.1-a) (b:=R) (by nlinarith only [H,sq_nonneg (p.1.2-b)]) rp.le
  have Y:=abs_lt_of_sq_lt_sq' (a:=p.1.2-b) (b:=R) (by nlinarith only [H,sq_nonneg (p.1.1-a)]) rp.le
  exact ⟨⟨by linarith [X.1],by linarith [Y.1]⟩,⟨by linarith [X.2],by linarith [Y.2]⟩⟩

theorem density_nonnegative (U : CauchyData) {d H z : ℝ} (D : 3/2≤d) (q : Plane)
    (zp : 0≤z) (cap : z≤H) : 0≤squareDensity U d H q z := by
  have dp : 0≤d := by linarith
  exact le_trans (mul_nonneg (rpow_nonneg zp _) (by positivity)) (positive_head U d H q zp cap)

theorem zero_density_data (U : CauchyData) {d H z : ℝ} (D : 3/2≤d) (q : Plane)
    (zp : 0<z) (cap : z<H) (Z : squareDensity U d H q z=0) :
    U.amp (q,z)=0 ∧ U.vel (q,z)=0 := by
  have dp : 0<2*d := by linarith
  have w : 0<H^2-z^2 := sub_pos.mpr (sq_lt_sq₀ zp.le (zp.trans cap).le |>.2 cap)
  have k : 0≤horizontalTerms U (q,z)+(U.direction eZ (q,z))^2 := by unfold horizontalTerms; positivity
  unfold squareDensity at Z
  have J:=(mul_eq_zero.mp Z).resolve_left (rpow_pos_of_pos zp _).ne'
  have T:=(add_eq_zero_iff_of_nonneg (mul_nonneg w.le k) (mul_nonneg dp.le (sq_nonneg _))).mp J
  have A:=sq_eq_zero_iff.mp ((mul_eq_zero.mp T.2).resolve_left dp.ne')
  have K:=(mul_eq_zero.mp T.1).resolve_left w.ne'
  unfold horizontalTerms at K
  refine ⟨A,?_⟩
  apply sq_eq_zero_iff.mp
  nlinarith only [K,sq_nonneg (U.direction eX (q,z)),sq_nonneg (U.direction eY (q,z)),
    sq_nonneg (U.direction eZ (q,z)),sq_nonneg (U.vel (q,z))]

theorem ray_nonnegative (U : CauchyData) {d H : ℝ} (D : 3/2≤d) (hp : 0≤H) (q : Plane) :
    0≤squareRay U d H 0 q := by
  unfold squareRay; rw [zero_bottom hp]
  exact intervalIntegral.integral_nonneg hp (fun z hz=>density_nonnegative U D q hz.1 hz.2)

theorem zero_all_rays (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2≤d)
    (a b : ℝ) (Z : squareEnergy U L R d a b=0) :
    ∀q∈span a b R,squareRay U d (capHeight a b R q) 0 q=0 := by
  let f (q:Plane):=squareRay U d (capHeight a b R q) 0 q
  have C : Continuous f := ray_square_joint U (by linarith only [D]) (height_cont a b R) continuous_const continuous_id
  have K : ∫q in span a b R,f q=0 := (mul_eq_zero.mp Z).resolve_left (norm_pos lp rp).ne'
  have J : f=ᵐ[volume.restrict (span a b R)] (0:Plane→ℝ) :=
    (integral_eq_zero_iff_of_nonneg (fun q=>ray_nonnegative U D (sqrt_nonneg _) q)
      (C.continuousOn.integrableOn_compact (show IsCompact (span a b R) from isCompact_Icc))).mp K
  have V:=Measure.eqOn_of_ae_eq J C.continuousOn continuousOn_const (span_regular rp a b).symm.subset
  exact fun _ h=>V h

theorem zero_ray_forces_interior (U : CauchyData) {d H : ℝ} (D : 3/2≤d) (hp : 0<H) (q : Plane)
    (Z : squareRay U d H 0 q=0) {z : ℝ} (zp : 0<z) (cap : z<H) :
    U.amp (q,z)=0 ∧ U.vel (q,z)=0 := by
  apply zero_density_data U D q zp cap
  apply le_antisymm _ (density_nonnegative U D q zp.le cap.le)
  by_contra! bad
  have c : Continuous (squareDensity U d H q) :=
    square_cont_comp U (by linarith only [D]) continuous_const continuous_const continuous_id
  have T:=intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun _=>0) hp continuousOn_const c.continuousOn
    (fun t ht=>density_nonnegative U D q ht.1.le ht.2) ⟨z,⟨zp.le,cap.le⟩,bad⟩
  unfold squareRay at Z; rw [zero_bottom hp.le] at Z
  simpa [Z] using T

theorem energy_zero_data (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) (Z : squareEnergy U L R d a b=0) :
    ∀p∈openWedge a b R,U.amp p=0 ∧ U.vel p=0 := by
  intro p h; exact zero_ray_forces_interior U D (h.1.trans h.2) p.1
    (zero_all_rays U lp rp D a b Z _ (inside_square rp h)) h.1 h.2

theorem energy_zero_of_data (U : CauchyData) {d : ℝ} (L R a b : ℝ)
    (Z : ∀p∈openWedge a b R,U.amp p=0 ∧ U.vel p=0) : squareEnergy U L R d a b=0 := by
  have fzero {p : Point} (h : p∈openWedge a b R) : fderiv ℝ U.amp p=0 := by
    have F : U.amp=ᶠ[𝓝 p] fun _=>0 := by
      filter_upwards [(wedge_open a b R).mem_nhds h] with q hq using (Z q hq).1
    simpa using F.fderiv_eq (𝕜:=ℝ)
  have V (q:Plane) : squareRay U d (capHeight a b R q) 0 q=0 := by
    unfold squareRay; rw [zero_bottom (height_nonnegative a b R q)]
    calc _=∫_ in (0:ℝ)..capHeight a b R q,(0:ℝ) := by
           apply intervalIntegral.integral_congr_Ioo_of_le (sqrt_nonneg _)
           intro z h; have hp : (q,z)∈openWedge a b R := h
           simp [squareDensity,horizontalTerms,CauchyData.direction,fzero hp,(Z _ hp).1,(Z _ hp).2]
         _=_ := by simp
  simp [squareEnergy,V]

theorem faithful_iff (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) : squareEnergy U L R d a b=0 ↔
      ∀p∈openWedge a b R,U.amp p=0 ∧ U.vel p=0 :=
  ⟨energy_zero_data U lp rp D a b,energy_zero_of_data U L R a b⟩

theorem detectable_packet (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) {p : Point} (inside : p∈openWedge a b R)
    (excited : U.amp p≠0 ∨ U.vel p≠0) : 0<squareEnergy U L R d a b := by
  apply lt_of_le_of_ne (squareEnergy_nonnegative U lp rp D a b) _
  intro h; have pair:=energy_zero_data U lp rp D a b h.symm p inside
  exact excited.elim (fun v=>v pair.1) (fun v=>v pair.2)

#print axioms faithful_iff
#print axioms detectable_packet
end AdS4CFT3.ScalarPacket
