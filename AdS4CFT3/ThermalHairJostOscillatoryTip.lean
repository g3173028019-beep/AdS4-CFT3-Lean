import AdS4CFT3.ThermalHairJostCalculus

/-!
# A one-sided optical quotient lemma even for a spinning horizon phase

Ordinary complex l'Hôpital is inapplicable to a phase with no limit.
Estimate the difference from a candidate leading current along each
punctured radial interval, then remove the lower endpoint. Monotonicity
of the *modulus* of the optical weight suffices, including the
undamped imaginary Laplace axis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Jost
open Set Filter
open scoped Topology

variable {R b : ℝ} {w J e : ℝ→ℂ}

lemma radial_mvt {F D : ℝ→ℂ} {B y : ℝ} (ry : R<y)
    (L : Tendsto F (𝓝[>]R) (𝓝 0))
    (H : ∀ x∈Ioc R y,HasDerivAt F (D x) x)
    (cap : ∀ x∈Ioc R y,‖D x‖≤B) : ‖F y‖≤B*(y-R) := by
  have t:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have f:= (L.const_sub (F y)).norm
  rw [sub_zero] at f
  apply le_of_tendsto_of_tendsto f ((t.const_sub y).const_mul B)
  filter_upwards [Ioo_mem_nhdsGT ry] with x p
  have j:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=F) (f':=D)
    (fun x v=>(H x v).hasDerivWithinAt) cap (convex_Ioc R y)
    (show x∈Ioc R y from ⟨p.1,p.2.le⟩) (show y∈Ioc R y from ⟨ry,le_rfl⟩)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.2.le)] using j

lemma oscillatory_remainder_limit (rb : R<b)
    (mono : MonotoneOn (fun x=>‖w x‖) (Ioc R b))
    (nonzero : ∀ x∈Ioc R b,w x≠0)
    (d : ∀ x∈Ioo R b,HasDerivAt J (w x*e x) x)
    (J0 : Tendsto J (𝓝[>]R) (𝓝 0)) (small : Tendsto e (𝓝[>]R) (𝓝 0)) :
    Tendsto (fun x=>J x/(w x*((x-R:ℝ):ℂ))) (𝓝[>]R) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have near:=small.norm.eventually (Iio_mem_nhds (show ‖(0:ℂ)‖<ε/2 by simpa using half_pos hε))
  obtain ⟨q,rq,Q⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp near
  filter_upwards [Ioo_mem_nhdsGT (lt_min rb rq)] with y u
  have yb:y<b:=u.2.trans_le (min_le_left ..)
  have yq:y<q:=u.2.trans_le (min_le_right ..)
  have v:y∈Ioc R b:=⟨u.1,yb.le⟩
  have a:=radial_mvt (F:=J) (D:=fun x=>w x*e x) u.1 J0
    (fun x h=>d x ⟨h.1,h.2.trans_lt yb⟩)
    (B:=‖w y‖*(ε/2)) (fun x h=>by
      rw [norm_mul]
      exact mul_le_mul (mono ⟨h.1,h.2.trans yb.le⟩ v h.2) (le_of_lt (show ‖e x‖<ε/2 from Q ⟨h.1,h.2.trans yq.le⟩))
        (norm_nonneg _) (norm_nonneg _))
  rw [dist_zero_right,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr u.1)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr (nonzero y v)) (sub_pos.mpr u.1))).mpr
  linarith only [a]

lemma vanishing_weighted_radius (rb : R<b) (mono : MonotoneOn (fun x=>‖w x‖) (Ioc R b)) :
    Tendsto (fun x=>w x*((x-R:ℝ):ℂ)) (𝓝[>]R) (𝓝 0) := by
  have t:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have major:=((t.sub_const R).abs.const_mul ‖w b‖)
  rw [sub_self,abs_zero,mul_zero] at major
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ major
  filter_upwards [Ioo_mem_nhdsGT rb] with x v
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (mono ⟨v.1,v.2.le⟩ ⟨rb,le_rfl⟩ v.2.le) (abs_nonneg _)

#print axioms oscillatory_remainder_limit
end AdS4CFT3.Scalar.Thermal.Jost
