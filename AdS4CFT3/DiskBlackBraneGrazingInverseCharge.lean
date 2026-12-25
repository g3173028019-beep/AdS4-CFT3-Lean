import AdS4CFT3.DiskBlackBraneEqualDisplacedDisks
import AdS4CFT3.DiskBlackBraneContactUVJet

/-!
# Near-external grazing probes the thermal shape charge

For two equal disks separated by 2R−ε, ε↓0, the deepest common point
has height √(Rε) + R²Q ε + o(ε), where Q is the single-disk cubic
dimensional shape charge. The leading geometric law knows only the
boundary circle; the subleading order measures the thermal deformation.
The inversion is proved for the actual nonperturbative RT height.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

def grazingOverlap (M R z : ℝ) := 2*(R-transverseExtent M R z)
def grazingDepth (M R ε : ℝ) := equalDiskContactDepth M R (2*R-ε)

theorem grazingOverlap_pos {M R z : ℝ} (hM : 0≤M) (hr : 0<R) (I : z∈Ioc (0:ℝ) (capDepth M R)) :
    0<grazingOverlap M R z := mul_pos (by norm_num) (sub_pos.mpr (transverseExtent_lt_boundary hM hr I))

theorem grazingOverlap_quadratic {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>grazingOverlap M R z/z^2) (𝓝[>] (0:ℝ)) (𝓝 (1/R)) := by
  have H := ((((transverseExtent_cubic_jet hM hr).mul uv_id).const_mul 2).const_sub (1/R))
  rw [mul_zero,mul_zero,sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (p : 0<z)
  change 1/R-2*((transverseExtent M R z-R+z^2/(2*R))/z^3*z)=_
  unfold grazingOverlap; field_simp [p.ne',hr.ne']; ring

theorem grazingOverlap_sqrt {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>sqrt (R*grazingOverlap M R z)/z) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have H := ((grazingOverlap_quadratic hM hr).const_mul R).sqrt
  rw [mul_one_div_cancel hr.ne',sqrt_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z (p : 0<z)
  change sqrt (R*(grazingOverlap M R z/z^2))=_
  rw [←mul_div_assoc,sqrt_div' _ (sq_nonneg z),sqrt_sq p.le]

theorem grazing_depth_charge_by_height {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun z=>(z-sqrt (R*grazingOverlap M R z))/grazingOverlap M R z)
      (𝓝[>] (0:ℝ)) (𝓝 (R^2*dimensionalShapeCharge M R)) := by
  let E := grazingOverlap M R
  let Q := dimensionalShapeCharge M R
  have H := ((transverseExtent_cubic_jet hM hr).const_mul (2*R)).div
    ((grazingOverlap_quadratic hM hr).mul ((grazingOverlap_sqrt hM hr).const_add 1))
    (show 1/R*(1+1)≠0 by positivity)
  have L : 2*R*Q/(1/R*(1+1))=R^2*Q := by field_simp [hr.ne']; ring
  change Tendsto _ _ (𝓝 (2*R*Q/(1/R*(1+1)))) at H
  rw [L] at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (capDepth_positive (M:=M) hr)] with z I
  let s := sqrt (R*E z)
  have ep : 0<E z := grazingOverlap_pos hM hr (Ioo_subset_Ioc_self I)
  have sn : 0≤s := sqrt_nonneg _
  have sq : s^2=R*E z := sq_sqrt (mul_nonneg hr.le ep.le)
  have eq : z^2-R*E z=2*R*(transverseExtent M R z-R+z^2/(2*R)) := by
    dsimp [E,grazingOverlap]; field_simp [hr.ne']; ring
  have d1 : 1+s/z≠0 := (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg sn I.1.le)).ne'
  have d2 : z+s≠0 := (add_pos_of_pos_of_nonneg I.1 sn).ne'
  change 2*R*((transverseExtent M R z-R+z^2/(2*R))/z^3)/(E z/z^2*(1+s/z))=(z-s)/E z
  calc
    _ = (2*R*(transverseExtent M R z-R+z^2/(2*R)))/((z+s)*E z) := by
      field_simp [I.1.ne',ep.ne',d1,d2]
    _ = (z^2-s^2)/((z+s)*E z) := by rw [←eq,sq]
    _ = _ := by field_simp [d2,ep.ne']; ring

theorem grazing_inverse_relation {M R ε : ℝ} (hM : 0≤M) (hr : 0<R) (I : ε∈Ioo (0:ℝ) (2*R)) :
    grazingDepth M R ε∈Ioo (0:ℝ) (capDepth M R) ∧ grazingOverlap M R (grazingDepth M R ε)=ε := by
  obtain ⟨A,B⟩ := equalDisk_exact_depth (d:=2*R-ε) hM hr (by linarith only [I.2]) (by linarith only [I.1])
  refine ⟨A,?_⟩
  unfold grazingOverlap grazingDepth; rw [B]; ring

theorem grazingDepth_vanishes {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (grazingDepth M R) (𝓝[>] 0) (𝓝[>] 0) := by
  have V : ∀ᶠ ε:ℝ in 𝓝[>] 0,ε∈Ioo (0:ℝ) (2*R) := Ioo_mem_nhdsGT (by positivity)
  have pos : ∀ᶠ ε:ℝ in 𝓝[>] 0,0<grazingDepth M R ε :=
    V.mono (fun ε I=>(grazing_inverse_relation hM hr I).1.1)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun a ha=>pos.mono (fun _ p=>ha.trans p),?_⟩,pos⟩
  intro a ap
  obtain ⟨z,zp,za⟩ := exists_between (lt_min ap (capDepth_positive (M:=M) hr))
  have I : z∈Ioo (0:ℝ) (capDepth M R) := ⟨zp,za.trans_le (min_le_right _ _)⟩
  filter_upwards [V,Ioo_mem_nhdsGT (grazingOverlap_pos hM hr (Ioo_subset_Ioc_self I))] with ε e L
  obtain ⟨T,E⟩ := grazing_inverse_relation hM hr e
  have q : transverseExtent M R z<transverseExtent M R (grazingDepth M R ε) := by
    have l : ε<2*(R-transverseExtent M R z) := L.2
    unfold grazingOverlap at E; linarith
  exact (((transverseExtent_decreasing hM hr).lt_iff_gt (Ioo_subset_Icc_self I) (Ioo_subset_Icc_self T)).mp q).trans (za.trans_le (min_le_left _ _))

theorem grazing_depth_subleading_charge {M R : ℝ} (hM : 0≤M) (hr : 0<R) :
    Tendsto (fun ε=>(grazingDepth M R ε-sqrt (R*ε))/ε) (𝓝[>] (0:ℝ)) (𝓝 (R^2*dimensionalShapeCharge M R)) := by
  apply ((grazing_depth_charge_by_height hM hr).comp (grazingDepth_vanishes hM hr)).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<2*R by positivity)] with ε I
  change (grazingDepth M R ε-sqrt (R*grazingOverlap M R (grazingDepth M R ε)))/grazingOverlap M R (grazingDepth M R ε)=_
  rw [(grazing_inverse_relation hM hr I).2]

#print axioms grazing_depth_subleading_charge
end AdS4CFT3.DiskThermal.BlackBrane
