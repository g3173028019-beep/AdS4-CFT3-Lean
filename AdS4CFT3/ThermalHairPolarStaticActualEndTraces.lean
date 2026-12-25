import AdS4CFT3.ThermalHairPolarStaticAdvancedReduction
import AdS4CFT3.ThermalHairPolarStaticUVReciprocity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Regular advanced and BF endpoint data suffice for the static symplectic theorem

The zero-frequency wave has H=-SY, J=0 and Π=r²Sφ′. A bounded
regular advanced shift and scalar normal therefore make both ordinary
lapse and normal vanish at the nonextremal tip. At infinity the
strong BF normal remainder guarantees Π/r²→0 from the scalar's usual
unscaled falloff; it is not an extra independent regularity assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology

structure AdvancedTip (R : ℝ) (u : ℝ→Advanced) (t : Advanced) : Prop where
  shift : Tendsto (fun r=>(u r).shift) (𝓝[>]R) (𝓝 t.shift)
  size : Tendsto (fun r=>(u r).size) (𝓝[>]R) (𝓝 t.size)
  matter : Tendsto (fun r=>(u r).matter) (𝓝[>]R) (𝓝 t.matter)
  normal : Tendsto (fun r=>(u r).normal) (𝓝[>]R) (𝓝 t.normal)

theorem stationary_actual_tip {R : ℝ} {u : ℝ→Advanced} {t : Advanced} {s : ℝ→ℂ}
    (S : Tendsto s (𝓝[>]R) (𝓝 0)) (U : AdvancedTip R u t) :
    Tip R (stationary s u) t.size t.matter:=by
  have r:Tendsto (fun t : ℝ=>(t:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=(continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine ⟨?_,U.size,U.matter,?_⟩
  · simpa [stationary,reconstructed] using (S.mul U.shift).neg
  · simpa [stationary,reconstructed] using ((r.pow 2).mul S).mul U.normal

theorem BFTrace.normal_finite {L W s : ℝ→ℂ} {u : ℝ→State} {a b : ℂ}
    (H : BFTrace L W s u a b) (G : LogScale L W) : Tendsto (scalarN W s u) atTop (𝓝 a):=by
  apply (show Tendsto (fun r=>L r*(scalarN W s u r-a)*(L r)⁻¹+a) atTop (𝓝 a) by
    simpa using (H.strong.mul G.log_inv).add tendsto_const_nhds).congr'
  filter_upwards [G.log_ne] with r h;field_simp [h] <;> ring

theorem actual_normal_unscaled {d s Z p b L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {u : ℝ→State} {a b₁ : ℂ} (U : BFTrace L W s u a b₁)
    (weight : Tendsto (fun r : ℝ=>(r:ℂ)/W r) atTop (𝓝 0))
    (scalar : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).matter) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ=>(u r).normal/(r:ℂ)^2) atTop (𝓝 0):=by
  have E:=((weight.mul (U.normal_finite S)).sub (scalar.const_mul (3/2:ℂ)))
  have q:∀ᶠ r in atTop,s r/(r:ℂ)^2≠0:=G.speed.eventually_ne one_ne_zero
  apply (show Tendsto (fun r : ℝ=>s r/(r:ℂ)^2*((r:ℂ)/W r*scalarN W s u r-
    (3/2)*((r:ℂ)*(u r).matter))) atTop (𝓝 0) by simpa using G.speed.mul E).congr'
  filter_upwards [uv_nondegenerate G,q,S.squared] with r ⟨rn,zn⟩ h sq
  have wn:W r≠0:=fun z=>pow_ne_zero 3 rn (by rw [←sq,z,zero_pow (by decide : (2:ℕ)≠0)])
  have sn:s r≠0:=fun z=>h (by simp [z])
  dsimp [scalarN];field_simp [rn,wn,sn] <;> ring

theorem actual_metric_data {d s Z p b L W : ℝ→ℂ} (G : Falloff d s Z p b) (S : LogScale L W)
    {u : ℝ→State} {m h a b₁ : ℂ} (U : BFTrace L W s u a b₁)
    (weight : Tendsto (fun r : ℝ=>(r:ℂ)/W r) atTop (𝓝 0))
    (scalar : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).matter) atTop (𝓝 0))
    (size : Tendsto (fun r=>(u r).area) atTop (𝓝 m))
    (lapse : Tendsto (fun r : ℝ=>(r:ℂ)*(u r).lapse) atTop (𝓝 h)) : MetricUV u m h :=
  ⟨size,lapse,scalar,actual_normal_unscaled G S U weight scalar⟩

#print axioms stationary_actual_tip
#print axioms actual_normal_unscaled
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
