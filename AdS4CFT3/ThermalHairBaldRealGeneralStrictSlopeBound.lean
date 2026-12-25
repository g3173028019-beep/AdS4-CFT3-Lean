import AdS4CFT3.ThermalHairBaldRealGeneralResponseFamily

/-!
# Quantitative strict real Weyl slope from a physical finite radial cut

The exact W difference between two distinct exponents exceeds the
integral on any fixed unit exterior interval, where both positive
fields are monotone. Bounding only the known background r f gives
a local lower bound on χ(z)−χ(t), proportional to t²−z² and the
two positive source-normalized fields at the fixed cut. This will
exclude a multiple growing zero once spectral analyticity is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam : ℝ} {rp : 0<R} {hot : 1<3*R^2}

def cutDenom (R b : ℝ):=(b+1)^3+|mass R|

theorem cutDenom_pos {b : ℝ} (hb : 0<b):0<cutDenom R b:=
  add_pos_of_pos_of_nonneg (pow_pos (by linarith) 3) (abs_nonneg _)

theorem cutDenom_bounds {b r : ℝ} (hb : 0<b) (hr : r∈Icc b (b+1)):
    r*RealWeyl.f R r≤cutDenom R b:=by
  have rr:=hb.trans_le hr.1
  have e:r*RealWeyl.f R r=r^3-r-mass R:=by
    unfold RealWeyl.f mass;field_simp [rr.ne'] <;> ring
  rw [e]
  have P:r^3≤(b+1)^3:=pow_le_pow_left₀ rr.le hr.2 3
  unfold cutDenom;linarith [neg_le_abs (mass R)]

theorem real_weyl_cut_gap {z t α β a b : ℝ} {Y P U Q : ℝ→ℝ} {μ d : ℝ}
    (rp : 0<R) (hot : 1<3*R^2) (zp : 0≤z) (zt : z<t)
    (A : RealWeyl.Mode R lam z Y P) (B : RealWeyl.Mode R lam t U Q)
    (Yp : ∀r>R,0<Y r ∧ 0<P r) (Up : ∀r>R,0<U r ∧ 0<Q r)
    (ap : 0<α) (cp : 0<a) (mp : 0<μ)
    (E : RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β)
    (F : RealWeyl.StrongBF (fun r=>log (r/μ)) U Q a b)
    (H : Tendsto (RealWeyl.wronskian Y P U Q) (𝓝[>]R) (𝓝 0))
    (hd : R<d):
    (t^2-z^2)/cutDenom R d*(Y d/α)*(U d/a)≤β/α-b/a:=by
  let W:=RealWeyl.wronskian Y P U Q
  let C:=cutDenom R d
  let L:=(t^2-z^2)/C*Y d*U d
  have dp:=rp.trans hd
  have Cp:0<C:=cutDenom_pos dp
  have q:0<t^2-z^2:=by nlinarith [mul_pos (sub_pos.mpr zt) (show 0<t+z by linarith)]
  have wm:MonotoneOn W (Ioi R):=
    (RealWeyl.strict_weyl_monotone rp hot zp zt A B (fun r h=>(Yp r h).1) (fun r h=>(Up r h).1)).monotoneOn
  have ym:MonotoneOn Y (Ioi R):=(positive_field_monotone rp hot A Yp).monotoneOn
  have um:MonotoneOn U (Ioi R):=(positive_field_monotone rp hot B Up).monotoneOn
  have lo:0≤W d:=by
    apply le_of_tendsto H
    filter_upwards [Ioo_mem_nhdsGT hd] with r h
    exact wm h.1 hd h.2.le
  have J(r : ℝ)(h : d≤r):HasDerivAt (fun x=>W x-L*x)
      ((t^2-z^2)/(r*RealWeyl.f R r)*Y r*U r-L) r:=by
    apply ((RealWeyl.exact_weyl_jet A B (hd.trans_le h)).fun_sub ((hasDerivAt_id' r).const_mul L)).congr_deriv
    ring
  have mono:MonotoneOn (fun r=>W r-L*r) (Icc d (d+1)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun r h=>(J r h.1).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Icc] at h
      exact (J r h.1.le).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Icc] at h
      rw [(J r h.1.le).deriv]
      have er:=hd.trans h.1
      have f:=RealWeyl.exterior_speed_pos rp hot er
      have den:=mul_pos (rp.trans er) f
      have e:=div_le_div_of_nonneg_left q.le den (cutDenom_bounds dp ⟨h.1.le,h.2.le⟩)
      have y:=ym hd er h.1.le
      have u:=um hd er h.1.le
      exact sub_nonneg.mpr (mul_le_mul (mul_le_mul e y (Yp d hd).1.le (div_nonneg q.le den.le)) u
        (Up d hd).1.le
        (mul_nonneg (div_nonneg q.le den.le) (Yp r er).1.le))
  have step:=mono ⟨le_rfl,(lt_add_one _).le⟩ ⟨(lt_add_one _).le,le_rfl⟩ (lt_add_one _).le
  have endp:=E.weyl_limit (RealWeyl.physical_log_limit mp) F
  have hi:W (d+1)≤β*a-α*b:=by
    apply ge_of_tendsto endp
    filter_upwards [eventually_gt_atTop (d+1)] with r h
    have p:=hd.trans (lt_add_one d)
    exact wm p (p.trans h) h.le
  have val:L≤β*a-α*b:=by linarith
  have e:L/(α*a)≤(β*a-α*b)/(α*a):=
    div_le_div_of_nonneg_right val (mul_nonneg ap.le cp.le)
  have e1:(t^2-z^2)/cutDenom R d*(Y d/α)*(U d/a)=L/(α*a):=by
    dsimp [L,C];ring
  have e2:β/α-b/a=(β*a-α*b)/(α*a):=by
    field_simp [ap.ne',cp.ne'] <;> ring
  rw [e1,e2];exact e

theorem ResponseFamily.cut_slope_gap (F : ResponseFamily R lam rp hot)
    (lp : 0<lam) (warm : 6≤4*lam+9*R^2) {μ z t d : ℝ}
    (mp : 0<μ) (zp : 0≤z) (zt : z<t) (hd : R<d):
    let M:=selectedIncoming (lam:=lam) rp hot zp
    let N:=selectedIncoming (lam:=lam) rp hot (zp.trans_lt zt).le
    (t^2-z^2)/cutDenom R d*(M.Y d/F.α z)*(N.Y d/F.α t)≤F.ratio μ z-F.ratio μ t:=by
  let M:=selectedIncoming (lam:=lam) rp hot zp
  let N:=selectedIncoming (lam:=lam) rp hot (zp.trans_lt zt).le
  exact real_weyl_cut_gap rp hot zp zt (M.mode rp hot) (N.mode rp hot)
    (M.globally_positive rp hot lp warm zp) (N.globally_positive rp hot lp warm (zp.trans_lt zt).le)
    (F.real_source_positive lp warm zp) (F.real_source_positive lp warm (zp.trans_lt zt).le) mp
    (F.real_master_trace mp zp) (F.real_master_trace mp (zp.trans_lt zt).le) (different_growth_horizon zp zt) hd

#print axioms real_weyl_cut_gap
#print axioms ResponseFamily.cut_slope_gap
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
