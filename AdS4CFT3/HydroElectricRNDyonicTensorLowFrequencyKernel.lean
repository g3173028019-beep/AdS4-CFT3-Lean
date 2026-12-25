import AdS4CFT3.HydroElectricRNDyonicTensorGlobalInfall
/-!
# Small-frequency shear: a uniform horizon-to-boundary kernel bound

The horizon-normalized Jost derivative divides out its optical phase. At
causal z this phase is ordered in modulus, so it costs no large factor
near the horizon. The integration length r−h cancels the simple RN
zero, leaving a global O(|z|/r²) slope envelope in terms of the field's
maximum on the interval already crossed. Unlike a finite-cutoff
continuity proof this estimate is integrable all the way to the boundary.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open AdS4CFT3.Scalar.Thermal

def coercivity (h n b:ℝ):ℝ:=min 1 (q h n b h/h^3)
theorem coercive {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    0<coercivity h n b:=lt_min zero_lt_one (div_pos (q_positive hp hot le_rfl) (pow_pos hp 3))

theorem cubic_lower {h n b r:ℝ} (hp:0<h) (hr:h≤r):
    coercivity h n b*r^3≤q h n b r:=by
  let c:=coercivity h n b
  have wh:c*h^3≤q h n b h:=(le_div_iff₀ (pow_pos hp 3)).mp (min_le_right _ _)
  have one:c≤1:=min_le_left _ _
  have cube:h^3≤r^3:=pow_le_pow_left₀ hp.le hr 3
  have E:q h n b r-q h n b h-(r^3-h^3)=h*(r-h)*(r+h)+h^2*(r-h):=by unfold q;ring
  have rh:0≤r-h:=sub_nonneg.mpr hr
  have rp:0<r:=hp.trans_le hr
  have diff:0≤q h n b r-q h n b h-(r^3-h^3):=by rw [E];positivity
  change c*r^3≤_;nlinarith only [wh,diff,mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr cube)]

abbrev seed (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ):Prop:=
  Jost.ExteriorSeed h (Jost.phase (-z) (optical h n b)) (Jost.load (-z) (fun _=>0))
    (Jost.principal (black h n b)) 1 H

theorem global_slope_control {h n b r B:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) (hr:h<r) (pos:0≤B)
    (cap:∀u∈Icc h r,‖H u‖≤B):
    ‖deriv H r‖≤(2/coercivity h n b*‖z‖*B)/r^2:=by
  let bg:=jost_background hp hot
  let w:=Jost.phase (-z) (optical h n b)
  let V:=Jost.load (-z) (fun _:ℝ=>0)
  let p:=Jost.principal (black h n b)
  let bnd:=r+1
  have side:0≤(-z).re:=by simpa using neg_nonneg.mpr causal
  have wider:h<bnd:=hr.trans (lt_add_one r)
  obtain ⟨c,M,A⟩:=bg.admissible side bnd wider
  have ctr:=E.slab bnd wider
  have inside:r∈Ioo h bnd:=⟨hr,lt_add_one r⟩
  have J:deriv H r=Jost.inner h bnd w V H r/(w r*(p r:ℂ)):=(ctr.field_jet A inside).deriv
  have rp:=hp.trans hr
  have wpos:0<‖w r‖:=norm_pos_iff.mpr (A.nonzero r ⟨hr,inside.2.le⟩)
  have Ppos:0<p r:=A.positive ⟨hr,inside.2.le⟩
  have inner:‖Jost.inner h bnd w V H r‖≤(‖w r‖*(2*‖z‖*r)*B)*(r-h):=by
    have bound:∀u∈Set.uIoc h r,‖Jost.driving h bnd w V H u‖≤‖w r‖*(2*‖z‖*r)*B:=by
      rw [uIoc_of_le hr.le];intro u U
      have ub:u∈Ioc h bnd:=⟨U.1,U.2.trans inside.2.le⟩
      have lu:‖V u‖=2*‖z‖*u:=by
        dsimp [V,Jost.load];simp only [Complex.ofReal_zero,zero_sub,norm_neg,norm_mul,Complex.norm_ofNat,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp.trans U.1)]
      have wp:‖w u‖≤‖w r‖:=A.order ub ⟨hr,inside.2.le⟩ U.2
      have v:‖V u‖≤2*‖z‖*r:=by rw [lu];exact mul_le_mul_of_nonneg_left U.2 (by positivity)
      simp only [Jost.driving,Jost.trim,if_pos ub,norm_mul]
      calc ‖w u‖*(‖V u‖*‖H u‖) ≤ ‖w r‖*((2*‖z‖*r)*B) :=
             mul_le_mul wp (mul_le_mul v (cap u ⟨U.1.le,U.2⟩) (norm_nonneg _) (by positivity)) (by positivity) wpos.le
           _ = _ := by ring
    unfold Jost.inner;simpa only [abs_of_pos (sub_pos.mpr hr)] using intervalIntegral.norm_integral_le_of_norm_le_const bound
  have qpos:=q_positive hp hot hr.le
  have k:=coercive hp hot
  have P:p r=(r-h)*q h n b r:=(factorization hp.ne' rp.ne' n b).1
  have canceled:‖deriv H r‖≤(2*‖z‖*r)*B/q h n b r:=by
    rw [J,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Ppos]
    apply (div_le_iff₀ (mul_pos wpos Ppos)).mpr
    exact inner.trans_eq (by rw [P];field_simp [qpos.ne'] <;>ring)
  apply canceled.trans
  apply (div_le_div_iff₀ qpos (sq_pos_of_pos rp)).mpr
  have t:=cubic_lower (n:=n) (b:=b) hp hr.le
  have s:=mul_nonneg (mul_nonneg (norm_nonneg z) pos) (sub_nonneg.mpr t)
  calc (2*‖z‖*r)*B*r^2 ≤ (2*‖z‖*B*q h n b r)/coercivity h n b :=
          (le_div_iff₀ k).mpr (by nlinarith only [s])
       _ = _ := by ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
