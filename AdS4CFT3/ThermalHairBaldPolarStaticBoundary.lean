import AdS4CFT3.ThermalHairBaldPolarStaticMaster
import AdS4CFT3.ThermalHairBaldPolarEnds

/-!
# End conditions at exactly zero gravitational frequency

No decaying time phase is available at z=0. Instead, the undivided
mixed equation enforces J=0, and advanced regularity then gives
H=−fY at the horizon. The static canonical momentum itself vanishes
there although the master generally does not. At infinity the same
Neumann source reappears, with the source-free response encoded in h.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
open Set Filter Complex
open scoped Topology

/-- Only continuity of the undivided advanced components and their
metric reconstruction are used. No z=0 version of a 1/z evolution is used. -/
structure Regular (w : ℝ→Cell) (a : ℝ→Advanced) (tip : Advanced) : Prop where
  finite : Tendsto (fun r=>asFields (a r)) (𝓝[>]1) (𝓝 (asFields tip))
  metric : ∀ᶠ r : ℝ in 𝓝[>]1,w r=stationary r (f r) 0 1 (a r)

theorem geometric_horizon {lam γ : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced}
    (ln : lam≠0) (E : Equations lam γ M w) (A : Regular w a tip) :
    Tendsto (field lam w) (𝓝[>]1) (𝓝 ((lam+2)/lam*tip.size)) ∧
    Tendsto (push lam w) (𝓝[>]1) (𝓝 0) := by
  have r0:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]1) (𝓝 (1:ℂ)):=by
    simpa using (Complex.continuous_ofReal.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have f0:Tendsto (fun r : ℝ=>f r) (𝓝[>]1) (𝓝 0):=by
    dsimp [f];simpa using (r0.pow 2).sub_const 1
  have Y:Tendsto (fun r=>(a r).shift) (𝓝[>]1) (𝓝 tip.shift):=tendsto_pi_nhds.mp A.finite 2
  have C:Tendsto (fun r=>w r 2) (𝓝[>]1) (𝓝 tip.size):=by
    apply (show Tendsto (fun r=>(a r).size) _ _ from tendsto_pi_nhds.mp A.finite 0).congr'
    filter_upwards [A.metric] with r eq;rw [eq];simp [stationary,pack]
  have H:Tendsto (fun r=>w r 0) (𝓝[>]1) (𝓝 (0:ℂ)):=by
    apply (show Tendsto (fun r : ℝ=> -(f r*(a r).shift)) _ _ by simpa using (f0.mul Y).neg).congr'
    filter_upwards [A.metric,self_mem_nhdsWithin] with r e er
    have rn:=nonzero_radius er;have fnz:=speed_nonzero er
    have q:=E.mixed r er
    have j:w r 1=0:=(mul_eq_zero.mp ((div_eq_zero_iff.mp q).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero _ rn)))).resolve_left ln
    rw [e] at j ⊢;dsimp [stationary,pack] at j ⊢
    linear_combination (norm:=ring) -j
  have u:Tendsto (field lam w) (𝓝[>]1) (𝓝 ((lam+2)/lam*tip.size)):=by
    have l:=((((f0.mul H).add (C.const_mul 2)).div r0 one_ne_zero).const_mul ((lam+2)/(2*lam)))
    rw [show (lam+2)/(2*lam)*((0*0+2*tip.size)/1)=(lam+2)/lam*tip.size by ring] at l
    exact l
  refine ⟨u,?_⟩
  have p:=(C.const_mul (1+lam/2)).sub (((u.const_mul lam).div (r0.const_mul 2) (by norm_num : (2:ℂ)*1≠0)))
  rw [show (1+lam/2)*tip.size-lam*((lam+2)/lam*tip.size)/(2*1)=0 by field_simp [ln] <;> ring] at p
  exact p

theorem geometric_infinity {lam m h j : ℂ} {w : ℝ→Cell} (B : MetricTrace 0 w m h j) :
    Tendsto (field lam w) atTop (𝓝 ((lam+2)/(2*lam)*h)) ∧
    Tendsto (push lam w) atTop (𝓝 ((1+lam/2)*m)) := by
  have G:Tendsto (fun r : ℝ=>1-((r:ℂ)⁻¹)^2) atTop (𝓝 (1:ℂ)):=by
    simpa using (tendsto_const_nhds (x:=(1:ℂ))).sub (Bald.inverse_radius.pow 2)
  have u:Tendsto (field lam w) atTop (𝓝 ((lam+2)/(2*lam)*h)):=by
    apply (show Tendsto (fun r : ℝ=>(lam+2)/(2*lam)*
      ((1-((r:ℂ)⁻¹)^2)*((r:ℂ)*w r 0)+2*(w r 2*(r:ℂ)⁻¹))) _ _ by
      simpa using ((G.mul B.lapse).add ((B.angular.mul Bald.inverse_radius).const_mul 2)).const_mul ((lam+2)/(2*lam))).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r e
    dsimp [field,U,f];field_simp [nonzero_radius e] <;> ring
  refine ⟨u,?_⟩
  apply (show Tendsto (fun r : ℝ=>(1+lam/2)*w r 2-(lam/2)*(field lam w r*(r:ℂ)⁻¹)) _ _ by
    simpa using (B.angular.const_mul (1+lam/2)).sub ((u.mul Bald.inverse_radius).const_mul (lam/2))).congr'
  filter_upwards with r;dsimp [push,P,field];ring

#print axioms geometric_horizon
#print axioms geometric_infinity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Static
