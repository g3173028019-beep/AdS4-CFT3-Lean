import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticOuter
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticUnique
/-!
# Exact static extremal physical Robin BVP

Combines the selected actual AdS₂ outer power series and the
invertible Darboux transformation with the positive polar
deformed energy. The physical static branch is uniquely
selected in the field/momentum-decaying class, not an
artificial strong C¹ class at the degenerate horizon.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ExtremeOuter

lemma static_outer_partner_regular {K c l:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    (h:0<l) (mass:V 3 K c 1=6*l*(l+1)):
    let Y:=uY (c:=c) h.le
    let D:=uD (c:=c) h.le
    let P:=uP (c:=c) h.le
    StaticOuterRegular K c (partnerY K c Y P) (partnerD K c Y D) (partnerP K c Y P):=by
  dsimp only
  have A:=actual_outer_wave h.le mass
  obtain ⟨UVY,UVP,IRY,IRP⟩:=static_outer_data h mass
  have Wc:ContinuousOn (staticW K c) (Icc 0 1):=by
    intro u U
    have d:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
    exact (staticWD (d.1.trans_le d.2).ne').continuousAt.continuousWithinAt
  refine ⟨extremal_static_partner K0 rt A,((end_left Wc).mul UVY).sub UVP,
    ((end_left Wc).mul UVP).sub ((((end_left Wc).pow 2).sub_const ((b K c:ℂ)^2)).mul UVY),?_,?_⟩
  · unfold partnerY
    simpa only [mul_zero,sub_zero] using ((end_right Wc).mul IRY).sub IRP
  · unfold partnerP
    simpa only [mul_zero,sub_zero] using ((end_right Wc).mul IRP).sub
      ((((end_right Wc).pow 2).sub_const ((b K c:ℂ)^2)).mul IRY)

lemma StaticOuterRegular.scale {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P) (g:ℂ):
    StaticOuterRegular K c (fun u=>g*Y u) (fun u=>g*D u) (fun u=>g*P u):=by
  refine ⟨?_,A.uvY.const_mul g,A.uvP.const_mul g,?_,?_⟩
  · constructor
    · intro u U;exact (A.wave.field u U).const_mul g
    · intro u U;rw [A.wave.momentum u U];ring
    · intro u U
      apply ((A.wave.equation u U).const_mul g).congr_deriv
      ring
  · simpa only [mul_zero] using A.irY.const_mul g
  · simpa only [mul_zero] using A.irP.const_mul g

theorem actual_unique_static_polar_outer {K c l:ℝ}
    (K0:0<K) (rt:rootEq 3 K c) (h:0<l)
    (mass:V 3 K c 1=6*l*(l+1)) (R:ℂ):
    ∃Y D P:ℝ→ℂ,∃C:ℂ,
      StaticOuterRegular K c Y D P ∧
      P 0+((c/K:ℝ):ℂ)*Y 0=R ∧
      Tendsto (fun u=>Y u/((1-u)^l:ℝ)) (𝓝[<](1:ℝ)) (𝓝 C) ∧
      (C=0↔R=0) ∧
      ∀X E T:ℝ→ℂ,StaticOuterRegular K c X E T→
        T 0+((c/K:ℝ):ℂ)*X 0=R→
        EqOn X Y (Ico 0 1)∧EqOn E D (Ioo 0 1)∧EqOn T P (Ico 0 1):=by
  obtain ⟨A,n,L⟩:=static_polar_outer_branch K0 rt h mass
  let Y:=partnerY K c (uY (c:=c) h.le) (uP (c:=c) h.le)
  let D:=partnerD K c (uY (c:=c) h.le) (uD (c:=c) h.le)
  let P:=partnerP K c (uY (c:=c) h.le) (uP (c:=c) h.le)
  let g:=R/(P 0+((c/K:ℝ):ℂ)*Y 0)
  have n0:P 0+((c/K:ℝ):ℂ)*Y 0≠0:=n
  have E:StaticOuterRegular K c Y D P:=static_outer_partner_regular K0 rt h mass
  have B:=E.scale g
  have src:g*P 0+((c/K:ℝ):ℂ)*(g*Y 0)=R:=by
    unfold g;field_simp [n0] <;>ring
  refine ⟨fun u=>g*Y u,fun u=>g*D u,fun u=>g*P u,g*(b K c:ℂ),B,src,?_,?_,?_⟩
  · apply (L.const_mul g).congr'
    filter_upwards [] with u
    change g*(Y u/((1-u)^l:ℝ))=_
    ring
  · constructor
    · intro h0
      have e: g=0:=(mul_eq_zero.mp h0).resolve_right (static_b_nonzero K0 rt)
      by_contra R0
      exact (div_ne_zero R0 n0) e
    · intro e;unfold g;simp [e]
  · intro X E T C Csrc
    exact static_outer_unique K0 rt C B (Csrc.trans src.symm)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
