import AdS4CFT3.DiskQESAngularRegularInverseSlopeModel

/-! # Actual finite-energy cubic-rim graph reconstructed from regular inverse slopes

The cutoff primitive is a genuine admissible periodic graph, not an
abstract smooth approximation postulate. Its two weighted derivatives
are the original measured Hilbert components multiplied by χδ, plus
one uniformly bounded radial cutoff term. This proves both measured
quadratic energy and the cubic physical UV condition.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

def regularRimCutExtra (δ : ℝ) (R : ℝ×ℝ→ℝ) (x : ℝ×ℝ):ℝ:=
  sqrt (radialWeight x.1)*physicalRationalRimCutDerivative δ x.1*
    anchoredRegularPhysicalPrimitive R x.1 x.2

theorem regular_rim_cut_graph_height_measurable {R : ℝ×ℝ→ℝ} (C : Continuous R) (δ : ℝ):
    Measurable (measuredGraphHeight (regularInverseRimCutGraph δ R)) := by
  have H:Measurable (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2):=
    (anchored_regular_primitive_continuous C).measurable
  unfold measuredGraphHeight regularInverseRimCutGraph physicalRationalRimCut
  exact (measurable_fst.div (measurable_fst.add measurable_const)).mul H

theorem regular_rim_cut_extra_measurable {R : ℝ×ℝ→ℝ} (C : Continuous R) (δ : ℝ):
    Measurable (regularRimCutExtra δ R) := by
  have H:Measurable (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2):=
    (anchored_regular_primitive_continuous C).measurable
  unfold regularRimCutExtra physicalRationalRimCutDerivative radialWeight ang
  fun_prop

theorem regular_rim_cut_graph_measured_derivatives {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    AEMeasurable (measuredGraphR (regularInverseRimCutGraph δ R)) diskMeasure ∧
    AEMeasurable (measuredGraphA (regularInverseRimCutGraph δ R)) diskMeasure := by
  have H:Measurable (fun x:ℝ×ℝ=>anchoredRegularPhysicalPrimitive R x.1 x.2):=
    (anchored_regular_primitive_continuous S.radialSmooth.continuous).measurable
  have C:Measurable (fun x:ℝ×ℝ=>physicalRationalRimCut δ x.1):=by
    unfold physicalRationalRimCut;fun_prop
  have E:Measurable (fun x:ℝ×ℝ=>physicalRationalRimCutDerivative δ x.1):=by
    unfold physicalRationalRimCutDerivative;fun_prop
  have MR:Measurable (fun x:ℝ×ℝ=>physicalRationalRimCutDerivative δ x.1*
      anchoredRegularPhysicalPrimitive R x.1 x.2+physicalRationalRimCut δ x.1*R x):=
    (E.mul H).add (C.mul S.radialSmooth.continuous.measurable)
  have MA:Measurable (fun x:ℝ×ℝ=>physicalRationalRimCut δ x.1*A x):=C.mul S.angularSmooth.continuous.measurable
  constructor
  · apply MR.aemeasurable.congr
    filter_upwards [ae_actual_depth] with x X
    exact (regular_inverse_rim_cut_graph_radial S.radialSmooth.continuous D X.1.le x.2).symm
  · apply MA.aemeasurable.congr
    filter_upwards [ae_actual_depth] with x X
    exact (regular_inverse_rim_cut_graph_angular S δ (Ioo_subset_Icc_self X) x.2).symm

theorem regular_rim_cut_graph_weighted_radial {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    physicalWeightedR (regularInverseRimCutGraph δ R)=ᵐ[diskMeasure]
      fun x=>physicalRationalRimCut δ x.1*u 0 x+regularRimCutExtra δ R x := by
  filter_upwards [S.radialRep,ae_actual_depth] with x Y X
  have P:0<radialWeight x.1:=div_pos (ang_pos X) (sq_pos_of_pos X.1)
  have Y0:sqrt (radialWeight x.1)*R x=u 0 x:=by
    rw [←Y];unfold weakPhysicalUnweightedRadial
    field_simp [(sqrt_pos.mpr P).ne']
  unfold physicalWeightedR measuredGraphR regularRimCutExtra
  rw [regular_inverse_rim_cut_graph_radial S.radialSmooth.continuous D X.1.le x.2]
  calc
    _=physicalRationalRimCut δ x.1*(sqrt (radialWeight x.1)*R x)+
      sqrt (radialWeight x.1)*physicalRationalRimCutDerivative δ x.1*
        anchoredRegularPhysicalPrimitive R x.1 x.2:=by ring
    _=_:=by rw [Y0]

theorem regular_rim_cut_graph_weighted_angular {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) (δ : ℝ):
    physicalWeightedA (regularInverseRimCutGraph δ R)=ᵐ[diskMeasure]
      fun x=>physicalRationalRimCut δ x.1*u 1 x := by
  filter_upwards [S.angularRep,ae_actual_depth] with x Y X
  have P:0<angularWeight x.1:=one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))
  have Y0:sqrt (angularWeight x.1)*A x=u 1 x:=by
    rw [←Y];unfold weakPhysicalUnweightedAngular
    field_simp [(sqrt_pos.mpr P).ne']
  unfold physicalWeightedA measuredGraphA
  rw [regular_inverse_rim_cut_graph_angular S δ (Ioo_subset_Icc_self X) x.2]
  rw [←mul_assoc,mul_comm (sqrt (angularWeight x.1)),mul_assoc,Y0]

theorem actual_regular_cut_weighted_square_bound {r a χ e m : ℝ}
    (C : |χ|≤1) (E : |e|≤m) (M : 0≤m):
    (χ*r+e)^2+(χ*a)^2≤2*r^2+2*m^2+a^2 := by
  have R: |χ*r|≤|r|:=by rw [abs_mul];nlinarith only [mul_nonneg (show 0≤1-|χ| by linarith) (abs_nonneg r)]
  have A: |χ*a|≤|a|:=by rw [abs_mul];nlinarith only [mul_nonneg (show 0≤1-|χ| by linarith) (abs_nonneg a)]
  have R0: (χ*r)^2≤r^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr R
  have A0: (χ*a)^2≤a^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr A
  have E0:e^2≤m^2:=by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) M).mpr E
  nlinarith only [R0,A0,E0,sq_nonneg (χ*r-e)]

theorem regular_rim_cut_graph_finite_quad {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    Integrable (fullQuad (measuredGraphR (regularInverseRimCutGraph δ R))
      (measuredGraphA (regularInverseRimCutGraph δ R))) diskMeasure := by
  obtain ⟨m,M,H⟩:=regular_inverse_model_quadratic_rim_bound S
  have Q:=regular_rim_cut_graph_measured_derivatives S D
  have I:Integrable (fun x:ℝ×ℝ=>2*(u 0 x)^2+2*m^2+(u 1 x)^2) diskMeasure:=
    ((((Lp.memLp (u 0)).integrable_sq.const_mul 2).add (integrable_const _)).add (Lp.memLp (u 1)).integrable_sq)
  have PR:Measurable (fun x:ℝ×ℝ=>radialWeight x.1):=by unfold radialWeight ang;fun_prop
  have PA:Measurable (fun x:ℝ×ℝ=>angularWeight x.1):=by unfold angularWeight ang;fun_prop
  apply I.mono'
  · unfold fullQuad quadratic
    exact ((PR.aemeasurable.mul (Q.1.pow_const (2:ℕ))).add (PA.aemeasurable.mul
      (Q.2.pow_const (2:ℕ)))).div_const _ |>.aestronglyMeasurable
  · filter_upwards [regular_rim_cut_graph_weighted_radial S D,regular_rim_cut_graph_weighted_angular S δ,
      ae_actual_depth] with x X Y T
    have P:0≤radialWeight x.1:=(div_pos (ang_pos T) (sq_pos_of_pos T.1)).le
    have W:0≤angularWeight x.1:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos T.1) (ang_pos T))).le
    have Z:|regularRimCutExtra δ R x|≤m:=rational_rim_cut_extra_weighted_gradient_bound D T M (H x.1 (Ioo_subset_Icc_self T) x.2)
    have C:=rational_rim_cut_bounds D T.1.le
    have B:=actual_regular_cut_weighted_square_bound (r:=u 0 x) (a:=u 1 x) (by rw [abs_of_nonneg C.1];exact C.2.1) Z M
    rw [←X,←Y] at B
    unfold physicalWeightedR physicalWeightedA at B
    rw [mul_pow,sq_sqrt P,mul_pow,sq_sqrt W] at B
    unfold fullQuad quadratic
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith only [B,mul_nonneg P (sq_nonneg (measuredGraphR (regularInverseRimCutGraph δ R) x)),
      mul_nonneg W (sq_nonneg (measuredGraphA (regularInverseRimCutGraph δ R) x))]

theorem regular_rim_cut_graph_admissible {u : DiskEnergyHilbert} {R A : ℝ×ℝ→ℝ}
    (S : RegularInversePhysicalSlopeModel u R A) {δ : ℝ} (D : 0<δ):
    PhysicalFiniteGraph (regularInverseRimCutGraph δ R) := by
  have M:=regular_rim_cut_graph_measured_derivatives S D
  refine ⟨regular_inverse_rim_cut_graph_jets S D,regular_rim_cut_graph_height_measurable S.radialSmooth.continuous δ,
    M.1,M.2,regular_rim_cut_graph_finite_quad S D,?_⟩
  obtain ⟨m,M0,H⟩:=regular_inverse_model_quadratic_rim_bound S
  refine ⟨m/δ,div_nonneg M0 D.le,?_⟩
  intro t T φ
  have C:=rational_rim_cut_bounds D T.1
  unfold regularInverseRimCutGraph
  rw [abs_mul,abs_of_nonneg C.1]
  calc
    _≤(t/δ)*(m*t^2):=mul_le_mul C.2.2 (H t T φ) (abs_nonneg _) (div_nonneg T.1 D.le)
    _=m/δ*t^3:=by ring

#print axioms regular_rim_cut_graph_admissible
end AdS4CFT3.DiskQES.Angular
