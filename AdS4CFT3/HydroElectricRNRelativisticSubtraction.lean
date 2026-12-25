import AdS4CFT3.HydroElectricRNMatrixExpansion

/-!
# Removing relativistic momentum dependence from the optical tail

Multiplying the measured absorption by sqrt(1−K²/ω²) cancels both
neutral momentum-dependent terms at once. This is done with the exact
real timelike factor, not a fit to a truncated square root. The density
coefficient left at fourth inverse order is independent of its expansion.
-/
noncomputable section
set_option maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer

def timelike (K ω : ℝ) := Real.sqrt (1-K^2/ω^2)

theorem timelike_limits (K : ℝ) : Tendsto (timelike K) atTop (𝓝 1) ∧
    ∀ᶠ ω:ℝ in atTop, (timelike K ω)^2=1-K^2/ω^2 := by
  have small:Tendsto (fun ω:ℝ=>K^2/ω^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have a:=small.const_sub 1; simp only [sub_zero] at a
  refine ⟨?_,((tendsto_order.mp a).1 0 zero_lt_one).mono (fun ω h=>Real.sq_sqrt h.le)⟩
  change Tendsto (fun x:ℝ=>Real.sqrt (1-K^2/x^2)) atTop (𝓝 1)
  simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp a

/-- Exact cancellation of the first-order kinematic correction and
its remaining second-order coefficient, before the limit is taken. -/
theorem timelike_identity {K ω b : ℝ} (wn : ω≠0) (bn : 1+b≠0) (eq : b^2=1-K^2/ω^2) :
    ω^4*(b*(1+K^2/(2*ω^2))-1)= -K^4*(b+2)/(2*(1+b)^2) := by
  have q:K^2=ω^2*(1-b)*(1+b) := by field_simp [wn] at eq; linear_combination (norm:=ring) eq
  have p:K^4=(ω^2*(1-b)*(1+b))^2 := by rw [←q]; ring
  rw [p,q]; field_simp [wn,bn]; ring

theorem stripped_coefficient {K U n : ℝ} {j : ℝ→ℝ}
    (h : Tendsto (fun ω:ℝ=>ω^4*(j ω-U-(K^2*U/2)/ω^2)) atTop (𝓝 ((3*K^4/8+n^2/4)*U))) :
    Tendsto (fun ω:ℝ=>ω^4*(timelike K ω*j ω-U)) atTop (𝓝 (n^2*U/4)) := by
  obtain ⟨b,sq⟩:=timelike_limits K
  have dn:Tendsto (fun ω:ℝ=>2*(1+timelike K ω)^2) atTop (𝓝 (2*(1+1)^2)) := ((b.const_add 1).pow 2).const_mul 2
  have e:=((b.add_const 2).const_mul (-K^4)).div dn (by norm_num)
  have f:=(b.mul h).add (e.const_mul U)
  have c:(1:ℝ)*((3*K^4/8+n^2/4)*U)+U*(-K^4*(1+2)/(2*(1+1)^2))=n^2*U/4 := by ring
  rw [c] at f; apply f.congr'
  filter_upwards [sq,eventually_gt_atTop (0:ℝ)] with ω s w
  have pos:0<1+timelike K ω := add_pos_of_pos_of_nonneg one_pos (Real.sqrt_nonneg _)
  change timelike K ω*(ω^4*(j ω-U-(K^2*U/2)/ω^2))+U*(-K^4*(timelike K ω+2)/(2*(1+timelike K ω)^2))=_
  rw [←timelike_identity w.ne' pos.ne' s]; field_simp [w.ne'];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Transfer
