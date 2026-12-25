import AdS4CFT3.StripThermalOffsetIdentity
/-! The thermal strip has a global renormalized area minimum in the
admissible translation-invariant two-graph class, not merely an extremum
among the exact Euler solutions. The lower bound at every depth has
derivative with sign of width(Z)-w; unique width matching minimizes it. -/
noncomputable section
namespace AdS4CFT3.StripThermal
open Real Set MeasureTheory Filter
open scoped Topology
def boundAt (w Z:ℝ):ℝ:=w/Z^2+2/Z*(offset Z-1)
def admissible (Z:ℝ)(p:ℝ→ℝ):Prop:=
  IntegrableOn p (Ioo (0:ℝ) 1) ∧
    IntegrableOn (fun t=>counter Z t (p t)) (Ioo (0:ℝ) 1)
def graphWidth (Z:ℝ)(p q:ℝ→ℝ):ℝ:=
  Z*((∫t in Ioo (0:ℝ) 1,p t)+(∫t in Ioo (0:ℝ) 1,q t))
def graphArea (Z:ℝ)(p q:ℝ→ℝ):ℝ:=
  ((∫t in Ioo (0:ℝ) 1,counter Z t (p t))+(∫t in Ioo (0:ℝ) 1,counter Z t (q t))-2)/Z

theorem bound_derivative {Z:ℝ}(hZ:Z∈Ioo 0 1)(w:ℝ):
    HasDerivAt (boundAt w) (2*(width Z-w)/Z^3) Z:=by
  have d:=offset_derivative hZ
  have p:HasDerivAt (fun z:ℝ=>w/z^2) (-2*w/Z^3) Z:=by
    convert (hasDerivAt_const Z w).fun_div ((hasDerivAt_id' Z).pow 2) (pow_ne_zero _ hZ.1.ne') using 1
    simp only [Pi.pow_apply];field_simp [hZ.1.ne'] <;>ring
  have q:HasDerivAt (fun z:ℝ=>2/z*(offset z-1)) (2*offsetD Z/Z-2*(offset Z-1)/Z^2) Z:=by
    convert ((hasDerivAt_const Z (2:ℝ)).fun_div (hasDerivAt_id' Z) hZ.1.ne').fun_mul (d.sub_const 1) using 1
    simp only [zero_mul,one_mul,zero_sub];ring
  apply (p.fun_add q).congr_deriv
  have h:=offset_relation hZ
  unfold width
  field_simp [hZ.1.ne']
  nlinarith [congrArg (fun x:ℝ=>Z*x) h]

theorem branch_lower {Z:ℝ}(hZ:Z∈Ioo 0 1){p:ℝ→ℝ}(hp:admissible Z p):
    offset Z+(∫t in Ioo (0:ℝ) 1,p t)≤∫t in Ioo (0:ℝ) 1,counter Z t (p t):=by
  have ci:=cal_integrable hZ
  have h:=integral_mono_ae (ci.add hp.1) hp.2 (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact calibration hZ ht (p t))
  change (∫t in Ioo (0:ℝ) 1,cal Z t+p t)≤_ at h
  rw [integral_add ci hp.1] at h
  exact h

theorem depth_bound {Z:ℝ}(hZ:Z∈Ioo 0 1){p q:ℝ→ℝ}(hp:admissible Z p)(hq:admissible Z q):
    boundAt (graphWidth Z p q) Z≤graphArea Z p q:=by
  have hp':=branch_lower hZ hp
  have hq':=branch_lower hZ hq
  unfold boundAt graphWidth graphArea
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hZ.1)).mp
  field_simp [hZ.1.ne']
  nlinarith [mul_le_mul_of_nonneg_left hp' hZ.1.le,mul_le_mul_of_nonneg_left hq' hZ.1.le]

theorem boundDepth_min {w Z0 Z:ℝ}(h0:Z0∈Ioo 0 1)(hz:Z∈Ioo 0 1)(eq:width Z0=w):
    boundAt w Z0≤boundAt w Z:=by
  rcases lt_trichotomy Z Z0 with h|h|h
  · have M:StrictAntiOn (boundAt w) (Icc Z Z0):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      · intro t ht
        have hi:t∈Ioo 0 1:=⟨hz.1.trans_le ht.1,ht.2.trans_lt h0.2⟩
        exact (bound_derivative hi w).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hi:t∈Ioo 0 1:=⟨hz.1.trans ht.1,ht.2.trans h0.2⟩
        rw [(bound_derivative hi w).deriv]
        apply div_neg_of_neg_of_pos
        · have lt:=width_strict hi h0 ht.2;rw [eq] at lt;linarith
        · exact pow_pos hi.1 _
    exact (M ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le
  · simp [h]
  · have M:StrictMonoOn (boundAt w) (Icc Z0 Z):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro t ht
        have hi:t∈Ioo 0 1:=⟨h0.1.trans_le ht.1,ht.2.trans_lt hz.2⟩
        exact (bound_derivative hi w).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hi:t∈Ioo 0 1:=⟨h0.1.trans ht.1,ht.2.trans hz.2⟩
        rw [(bound_derivative hi w).deriv]
        apply div_pos
        · have lt:=width_strict h0 hi ht.1;rw [eq] at lt;linarith
        · exact pow_pos hi.1 _
    exact (M ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h).le

theorem exact_graph {Z:ℝ}(hz:Z∈Ioo 0 1):
    admissible Z (slope Z) ∧ graphWidth Z (slope Z) (slope Z)=width Z ∧
      graphArea Z (slope Z) (slope Z)=area Z:=by
  have si:=slope_integrable_thermal hz
  have ci:=cal_integrable hz
  refine ⟨⟨si,?_⟩,?_ ,?_⟩
  · apply (ci.add si).congr_fun _ measurableSet_Ioo
    intro t ht;exact calibration_eq hz ht
  · unfold graphWidth width;ring
  · unfold graphArea area;ring

theorem thermal_global_min {w:ℝ}(hw:0<w):
    ∃ Z0:ℝ, Z0∈Ioo 0 1 ∧ graphWidth Z0 (slope Z0) (slope Z0)=w ∧ admissible Z0 (slope Z0) ∧
      ∀ Z p q, Z∈Ioo 0 1→admissible Z p→admissible Z q→graphWidth Z p q=w→
        graphArea Z0 (slope Z0) (slope Z0)≤graphArea Z p q:=by
  obtain ⟨Z0,⟨h0,eq⟩,_⟩:=unique_turning_depth hw
  have e:=exact_graph h0
  refine ⟨Z0,h0,e.2.1.trans eq,e.1,?_⟩
  intro Z p q hz hp hq same
  rw [e.2.2,area_width_identity h0,eq]
  change boundAt w Z0≤graphArea Z p q
  have b:=depth_bound hz hp hq
  rw [same] at b
  exact (boundDepth_min h0 hz eq).trans b

#print axioms bound_derivative
#print axioms thermal_global_min
end AdS4CFT3.StripThermal
