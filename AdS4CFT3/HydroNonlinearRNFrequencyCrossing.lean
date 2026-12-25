import AdS4CFT3.HydroNonlinearRNSpectralCrossing

/-!
# A nonzero real crossing frequency in the exact optical data

Continuity here is derived from the retarded bulk germ on the full
imaginary-frequency axis. An intermediate-value argument applies to
the opposite changes forced by the two distinct measured moments.
The crossing is at positive frequency for every sufficiently small
positive momentum, not just along one chosen sample grid.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

theorem optical_continuity {β α K : ℝ} (bp : 0<β) (ap : 0<α) (kn : K≠0) (u v : Source) :
    Continuous (fun ω:ℝ=>(forceSpectrum β α K u v ω).im) := by
  let Q:=chartCharge α; let r:=chartRadius β α; let ν:=electricUnit Q r
  have p:0<Q := charge_positive ap; have R:0<r := div_pos (radius_positive α) bp
  have H:Q^2<3 := admissible_chart α
  have q:K/r≠0 := div_ne_zero kn R.ne'
  let F:=physical H ν (forceSource u) (forceSource v) (K/r)
  have C:ContinuousOn F half := (trace_differentiable (causal_analytic (ν:=ν) (sq_pos_of_pos p) H q
    (forceSource u) (forceSource v))).continuousOn
  let L:=fun ω:ℝ=>lap (ω/r)
  have D:Continuous L := by unfold L lap; fun_prop
  have E:Continuous (fun ω:ℝ=>(r*RN.horizonTemp Q r)*(F (L ω)).im) :=
    continuous_const.mul (Complex.continuous_im.comp (C.comp_continuous D (fun _=>realAxis _)))
  convert E using 1; funext ω; unfold forceSpectrum
  rw [axis_units]; unfold F L; rw [causal_axis (sq_pos_of_pos p) H q]

def Crossing (β α α' K : ℝ) : Prop :=
  ∃x y z:ℝ,0<x ∧ 0<y ∧ 0<z ∧ z∈uIcc x y ∧
    (forceSpectrum β α K electricSource electricSource x).im<
      (forceSpectrum β α' K electricSource electricSource x).im ∧
    (forceSpectrum β α' K electricSource electricSource y).im<
      (forceSpectrum β α K electricSource electricSource y).im ∧
    (forceSpectrum β α' K electricSource electricSource z).im=
      (forceSpectrum β α K electricSource electricSource z).im

theorem crossings_along {β α α' : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<α')
    {K : ℕ → ℝ} (kp : ∀n,0<K n) (kz : Tendsto K atTop (𝓝 0)) :
    ∀ᶠ n in atTop,Crossing β α α' (K n) := by
  filter_upwards [observed_opposite_changes bp ap lt kp kz] with n s
  obtain ⟨x,y,xp,yp,hx,hy⟩:=s
  let f:=fun ω:ℝ=>(forceSpectrum β α' (K n) electricSource electricSource ω).im-
                    (forceSpectrum β α (K n) electricSource electricSource ω).im
  have C:Continuous f := (optical_continuity bp (ap.trans lt) (kp n).ne' ..).sub
    (optical_continuity bp ap (kp n).ne' ..)
  have px:0<f x := sub_pos.mpr hx; have py:f y<0 := sub_neg.mpr hy
  have mem:(0:ℝ)∈uIcc (f x) (f y) := mem_uIcc.mpr (Or.inr ⟨py.le,px.le⟩)
  obtain ⟨z,zm,ze⟩:=intermediate_value_uIcc C.continuousOn mem
  have pz:0<z := (lt_min xp yp).trans_le zm.1
  exact ⟨x,y,z,xp,yp,pz,zm,hx,hy,sub_eq_zero.mp ze⟩

theorem forced_positive_crossing {β α α' : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<α') :
    ∃δ>0,∀K:ℝ,0<K→K<δ→Crossing β α α' K := by
  by_contra! h
  let d:=fun n:ℕ=>1/((n:ℝ)+1)
  have dp:∀n,0<d n := by intro n; unfold d; positivity
  choose K kp kd fail using fun n=>h (d n) (dp n)
  have z:Tendsto K atTop (𝓝 0) := squeeze_zero (fun n=>(kp n).le) (fun n=>(kd n).le)
    (show Tendsto d atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,c⟩:=(crossings_along bp ap lt kp z).exists
  exact fail n c

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
