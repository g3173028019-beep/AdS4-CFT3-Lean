import AdS4CFT3.ThermalHairBaldRealGeneralRobinUpperBound

/-!
# Fixed-cut suppression of the BF-normalized field at large growth

The positive canonical momentum cannot exceed α while its derivative
is VY. Over any fixed unit interval [b,b+1], the z² term therefore
bounds Y(b)/α by a constant times z⁻². Combined with the fixed
kinetic tail estimate this forces the exact Robin ratio to tend to
minus infinity for arbitrary nonextremal R in the warm sector.
No special-function solvability of the general-radius equation is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z α β μ : ℝ} {Y P : ℝ→ℝ}

theorem positive_field_monotone (rp : 0<R) (hot : 1<3*R^2)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    StrictMonoOn Y (Ioi R):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi R)
    (fun r h=>(M.y r h).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioi] at hr
  rw [(M.y r hr).deriv]
  exact mul_pos (div_pos (rp.trans hr) (RealWeyl.exterior_speed_pos rp hot hr)) (positive r hr).2

theorem unit_cut_suppression (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (mp : 0<μ) (M : RealWeyl.Mode R lam z Y P)
    (positive : ∀r>R,0<Y r ∧ 0<P r) (ap : 0<α)
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β) {b q : ℝ}
    (hb : R<b) (qp : 0<q) (V : ∀r∈Icc b (b+1),q≤RealWeyl.potential R lam z r):
    Y b/α≤1/q:=by
  have ym:MonotoneOn Y (Ioi R):=(positive_field_monotone rp hot M positive).monotoneOn
  have bound:=source_bounds_momentum rp hot lp warm mp M positive B
  let F:=fun r=>P r-q*Y b*r
  have D(r : ℝ)(hr : b≤r):HasDerivAt F (RealWeyl.potential R lam z r*Y r-q*Y b) r:=by
    apply ((M.p r (hb.trans_le hr)).fun_sub ((hasDerivAt_id' r).const_mul (q*Y b))).congr_deriv
    ring
  have mono:MonotoneOn F (Icc b (b+1)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun r h=>(D r h.1).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Icc] at h
      exact (D r h.1.le).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Icc] at h
      rw [(D r h.1.le).deriv]
      have y:=ym hb (hb.trans h.1) h.1.le
      have t:=mul_le_mul (V r ⟨h.1.le,h.2.le⟩) y (positive b hb).1.le
        ((V r ⟨h.1.le,h.2.le⟩).trans_lt' qp).le
      exact sub_nonneg.mpr t
  have endp:b<b+1:=lt_add_one _
  have C:=mono ⟨le_rfl,endp.le⟩ ⟨endp.le,le_rfl⟩ endp.le
  have Q:=bound (b+1) (hb.trans endp)
  have j: q*Y b≤α:=by dsimp [F] at C; nlinarith [(positive b hb).2]
  exact (div_le_div_iff₀ ap qp).mpr (by simpa [mul_comm] using j)

theorem growth_potential_cut_lower {b : ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (hb : R<b):
    let C:=(b+1)^3+|mass R|;
    0<C ∧ ∀r∈Icc b (b+1), z^2/C≤RealWeyl.potential R lam z r:=by
  let C:=(b+1)^3+|mass R|
  have bp:=rp.trans hb
  have cp:0<C:=add_pos_of_pos_of_nonneg (pow_pos (by linarith) 3) (abs_nonneg _)
  refine ⟨cp,?_⟩
  intro r h
  have rr:=bp.trans_le h.1
  have er:=hb.trans_le h.1
  have f:=RealWeyl.exterior_speed_pos rp hot er
  have den:0<r*RealWeyl.f R r:=mul_pos rr f
  have e:r*RealWeyl.f R r=r^3-r-mass R:=by
    unfold RealWeyl.f mass;field_simp [rr.ne'] <;> ring
  have d: r*RealWeyl.f R r≤C:=by
    rw [e]
    have P:r^3≤(b+1)^3:=pow_le_pow_left₀ rr.le h.2 3
    have m: -mass R≤|mass R|:=neg_le_abs _
    unfold C;linarith
  calc z^2/C≤z^2/(r*RealWeyl.f R r):=div_le_div_of_nonneg_left (sq_nonneg _) den d
       _≤RealWeyl.potential R lam z r:=by
         unfold RealWeyl.potential
         exact le_add_of_nonneg_right (div_nonneg (RealWeyl.pointwise_angular_positive rp lp er warm).le (pow_nonneg rr.le _))

theorem growth_cut_value_bound (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (mp : 0<μ) (M : RealWeyl.Mode R lam z Y P)
    (positive : ∀r>R,0<Y r ∧ 0<P r) (ap : 0<α) (zp : 0<z)
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β) {b : ℝ} (hb : R<b):
    Y b/α≤((b+1)^3+|mass R|)/z^2:=by
  obtain ⟨C,V⟩:=growth_potential_cut_lower (z:=z) rp hot lp warm hb
  have q:0<z^2/((b+1)^3+|mass R|):=div_pos (sq_pos_of_pos zp) C
  have j:=unit_cut_suppression rp hot lp warm mp M positive ap B hb q V
  simpa [one_div,inv_div] using j

theorem growth_response_cut_bound (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (mp : 0<μ) (M : RealWeyl.Mode R lam z Y P)
    (positive : ∀r>R,0<Y r ∧ 0<P r) (ap : 0<α) (zp : 0<z)
    (B : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β) {b : ℝ} (hb : R<b)
    (K : ∀r≥b,RealWeyl.kinetic R r≤1/r+2/r^3):
    β/α≤((b+1)^3+|mass R|)/z^2-log (b/μ)+1/b^2:=by
  have j:=finite_ratio_cut_upper_bound rp hot lp warm mp M positive ap B hb K
  have v:=growth_cut_value_bound rp hot lp warm mp M positive ap zp B hb
  linarith

#print axioms unit_cut_suppression
#print axioms growth_response_cut_bound
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
