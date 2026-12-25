import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonSecondCore
/-!
# Recover the first indicial relation for every regular solution

The previous true master construction fixes the first horizon slope
for its particular incoming solution. The same weighted current
argument gives the indicial row for any strong regular solution
with continuous field and slope. This is needed to prove the
second horizon derivative for arbitrary actual physical Robin
solutions and both physical master roots.
-/
noncomputable section
open Real Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open AdS4CFT3.Scalar.Thermal ComponentCompat

theorem generic_light_first {a:ℝ} {s:ℂ} (ha:0≤a) (hot:a<3) (causal:0≤s.re)
    {Q Z G:ℝ→ℂ} (QC:ContinuousOn Q (Ico 0 1)) (GC:ContinuousOn G (Ico 0 1))
    (D:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (Z x) x)
    (E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*Z x+lightB a s x*Q x=G x):
    G 0=lightB a s 0*Q 0:=by
  let α:=G 0/tipDen a s
  let J:=fun x:ℝ=>w a s x*(p a x:ℂ)*Q x
  let rem:=fun x:ℝ=>J x-w a s x*(x:ℂ)*α
  let e:=fun x:ℝ=>G x-compared a s x*α
  let W:=global_patch (K:=0) (c:=0) ha hot causal
  have n:=tipDen_nonzero hot causal
  have γ:0<tipK a:=sub_pos.mpr hot
  have γ0:(tipK a:ℂ)≠0:=ofReal_ne_zero.mpr γ.ne'
  have B: Tendsto e (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:=(endLeft_Ico GC).sub ((compared_limit hot s).mul_const α)
    have z:G 0-tipDen a s*α=0:=by unfold α;field_simp [n] <;>ring
    simpa only [e,z] using H
  have Wp:Tendsto (fun x:ℝ=>w a s x*(x:ℂ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [sub_zero] using Jost.vanishing_weighted_radius W.width W.order
  have PT:=p_tip_normal hot
  have J0:Tendsto J (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:=(Wp.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp PT)).mul (endLeft_Ico QC)
    simp only [zero_mul] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    unfold J
    simp only [Function.comp_apply,ofReal_div]
    field_simp [ofReal_ne_zero.mpr X.ne'] <;>ring
  have r0:Tendsto rem (𝓝[>](0:ℝ)) (𝓝 0):=by
    simpa only [rem,zero_mul,sub_zero] using J0.sub (Wp.mul_const α)
  have JD:∀x∈Ioo (0:ℝ) 1,HasDerivAt J (w a s x*G x) x:=by
    intro x X
    apply (((weightD ha hot ⟨X.1,X.2.le⟩ s).fun_mul (pD a x).ofReal_comp).fun_mul (D x X)).congr_deriv
    simp only [ofReal_inv,ofReal_neg]
    have eq:=E x X
    unfold lightB at eq
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩]
    linear_combination (norm:=ring) (w a s x)*eq
  have RD:∀x∈Ioo (0:ℝ) 1,HasDerivAt rem (w a s x*e x) x:=by
    intro x X
    apply ((JD x X).sub ((comparison_derivative ha hot ⟨X.1,X.2.le⟩ s).mul_const α)).congr_deriv
    unfold e
    ring
  have R:=Jost.oscillatory_remainder_limit W.width W.order W.nonzero RD r0 B
  have H:Tendsto (fun x:ℝ=>J x/(w a s x*(x:ℂ))) (𝓝[>](0:ℝ)) (𝓝 α):=by
    have T:=R.add_const α
    rw [zero_add] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with x (X:0<x)
    unfold rem
    simp only [sub_zero]
    field_simp [w_nonzero a s x,ofReal_ne_zero.mpr X.ne'] <;>ring
  have q:=H.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (PT.inv₀ γ.ne'))
  have h: Tendsto Q (𝓝[>](0:ℝ)) (𝓝 (α*((tipK a)⁻¹:ℝ))) :=by
    apply q.congr'
    filter_upwards [nhdsGT_in_Ioo] with x X
    unfold J
    simp only [Function.comp_apply,ofReal_inv,ofReal_div]
    field_simp [w_nonzero a s x,ofReal_ne_zero.mpr X.1.ne',p_nonzero ha hot ⟨X.1,X.2.le⟩]
  have P:Q 0=α*((tipK a)⁻¹:ℝ):=tendsto_nhds_unique (endLeft_Ico QC) h
  rw [P,lightB0]
  unfold α tipDen
  push_cast
  have nz:(tipK a:ℂ)+2*s≠0:=by
    intro e
    apply n
    unfold tipDen
    field_simp [γ0]
    linear_combination e
  field_simp [γ0,n,nz] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
