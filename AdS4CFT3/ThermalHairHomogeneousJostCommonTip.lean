import AdS4CFT3.ThermalHairHomogeneousJostSlabBound

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex MeasureTheory
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

theorem ActualHomogeneousJostData.common_positive_tip
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ):
    ∃a:ℝ,P.R<a∧∀n:ℝ,0≤n→n≤1→∀r∈Ioc P.R a,P.R/2≤(J.b (n:ℂ) r).re:=by
  obtain ⟨K,L,Kp,Lp,_,rate⟩:=J.common_slab_h_bound (lt_add_one P.R)
  let ε:=1/(2*(L+1))
  have ep:0<ε:=div_pos zero_lt_one (mul_pos (by norm_num) (by linarith))
  have e1:ε≤1:=by
    apply (div_le_iff₀ (show 0<2*(L+1) by linarith)).mpr
    linarith
  let a:=P.R+ε
  have ra:P.R<a:=lt_add_of_pos_right _ ep
  refine ⟨a,ra,?_⟩
  intro n np n1 r hr
  have r0:=J.background.radius.trans hr.1
  have ab:a≤P.R+1:=by dsimp [a];linarith
  have rb:r≤P.R+1:=hr.2.trans ab
  have h:=rate (n:ℂ) (smallGrowthWindow_real np n1) r ⟨hr.1.le,rb⟩
  have bound:‖J.h (n:ℂ) r-1‖≤1/2:=by
    apply h.trans
    have e:r-P.R≤ε:=by linarith [hr.2]
    have M:=mul_le_mul_of_nonneg_left e Lp
    apply M.trans
    calc
      L*ε=L/(2*(L+1)):=by dsimp [ε];ring
      _≤1/2:=(div_le_iff₀ (show 0<2*(L+1) by linarith)).mpr (by linarith)
  have Re:= (Complex.abs_re_le_norm (J.h (n:ℂ) r-1)).trans bound
  simp only [Complex.sub_re,Complex.one_re] at Re
  have hl:1/2≤(J.h (n:ℂ) r).re:=by linarith [neg_abs_le ((J.h (n:ℂ) r).re-1)]
  unfold ActualHomogeneousJostData.b
  simp [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  have q:=mul_le_mul hr.1.le hl (by norm_num : (0:ℝ)≤1/2) r0.le
  linarith

theorem ActualHomogeneousJostData.selected_real_growth_readout
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ) (n r:ℝ):
    (J.ψ (n:ℂ) r).re=Real.exp (n*τ r)*(J.b (n:ℂ) r).re:=by
  have phase:Complex.exp ((n:ℂ)*(τ r:ℂ))=(Real.exp (n*τ r):ℂ):=by
    rw [←Complex.ofReal_mul,Complex.ofReal_exp]
  change ((r:ℂ)*(Complex.exp ((n:ℂ)*(τ r:ℂ))*J.h (n:ℂ) r)).re=
    Real.exp (n*τ r)*((r:ℂ)*J.h (n:ℂ) r).re
  rw [phase]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_add,add_zero]
  ring

theorem ActualHomogeneousJostData.common_positive_static_growing_tip
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ):
    ∃a:ℝ,P.R<a∧∀n:ℝ,0≤n→n≤1→∀r∈Ioc P.R a,
      P.R/2≤(J.ψ 0 r).re∧P.R/2*Real.exp (n*τ r)≤(J.ψ (n:ℂ) r).re:=by
  obtain ⟨a,ra,H⟩:=J.common_positive_tip
  refine ⟨a,ra,?_⟩
  intro n np n1 r hr
  have Z:=H 0 le_rfl zero_le_one r hr
  have q:=J.selected_real_growth_readout 0 r
  simp only [Complex.ofReal_zero,zero_mul,Real.exp_zero,one_mul] at Z q
  constructor
  · rwa [q]
  · rw [J.selected_real_growth_readout]
    exact (mul_le_mul_of_nonneg_right (H n np n1 r hr) (Real.exp_nonneg _)).trans_eq (by ring)

#print axioms ActualHomogeneousJostData.common_positive_static_growing_tip
end AdS4CFT3.Scalar.Thermal.Homogeneous
