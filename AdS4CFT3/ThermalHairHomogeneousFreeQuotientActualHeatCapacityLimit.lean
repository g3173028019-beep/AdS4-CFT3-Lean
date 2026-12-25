import AdS4CFT3.ThermalHairHomogeneousFreeQuotientActualGibbsCriticalLimits
import AdS4CFT3.ThermalHairHomogeneousFreeQuotientMeasuredPartials

/-! # True fixed-source critical heat capacity

The actual measured Hawking temperature tends to the physical
bald value 1/(2π), since K=2+a²Q and Q is continuous at the
bald control. Combining with the exact genuine fixed-source
Gibbs response yields the physical heat capacity
C_j=T(∂S/∂T)_j→Vol B₄/(4G B_can).
The finite positive enhancement B₄/B_can over the bald
area heat capacity follows for positive γ and original
positive canonical quartic and τ overlap, without a
new phase or dynamical stability premise.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem free_quotient_actual_temperature_bald_limit
    {Q:(ℝ×ℝ)→ℝ} {c₀:ℝ} (C:ContinuousAt Q (0,c₀)):
    Tendsto (fun z:ℝ×ℝ=>freeQuotientMeasuredGravity Q z/(4*Real.pi))
      (𝓝 (0,c₀)) (𝓝 (1/(2*Real.pi))):=by
  have X:ContinuousAt freeQuotientSquareControl (0,c₀):=by unfold freeQuotientSquareControl;fun_prop
  have X0:freeQuotientSquareControl (0,c₀)=(0,c₀):=by simp [freeQuotientSquareControl]
  have CX:ContinuousAt Q (freeQuotientSquareControl (0,c₀)):=by rwa [X0]
  have D:ContinuousAt (fun z:ℝ×ℝ=>freeQuotientMeasuredGravity Q z/(4*Real.pi)) (0,c₀):=by
    unfold freeQuotientMeasuredGravity
    have QX:=CX.comp X
    exact ((continuousAt_const.add ((continuous_fst.continuousAt.pow 2).mul QX))).div_const _
  have e:freeQuotientMeasuredGravity Q (0,c₀)/(4*Real.pi)=1/(2*Real.pi):=by
    simp [freeQuotientMeasuredGravity]
    field_simp [Real.pi_ne_zero] <;> norm_num
  simpa only [e] using D.tendsto

theorem actual_fixed_source_heat_capacity_limit
    {ι:Type*} {l:Filter ι} {z:ι→ℝ×ℝ} {M:ι→RealStaticStateResponse} {T:ι→ℝ}
    {Q:(ℝ×ℝ)→ℝ} {c₀ vol G B₄ Bcan:ℝ}
    (gp:0<G) (Bcp:0<Bcan) (QD:ContinuousAt Q (0,c₀))
    (bald:Tendsto z l (𝓝 (0,c₀)))
    (temp:∀ᶠ s in l,T s=freeQuotientMeasuredGravity Q (z s)/(4*Real.pi))
    (response:Tendsto (fun s=> -(M s).gibbsTT) l (𝓝 (Real.pi*vol*B₄/(2*G*Bcan)))):
    Tendsto (fun s=>T s*(-(M s).gibbsTT)) l (𝓝 (vol*B₄/(4*G*Bcan))):=by
  have T0:=((free_quotient_actual_temperature_bald_limit QD).comp bald).congr' (temp.mono fun _ e=>e.symm)
  convert T0.mul response using 1
  field_simp [Real.pi_ne_zero,gp.ne',Bcp.ne'] <;> ring

theorem original_positive_quartic_heat_capacity_enhancement
    {γ vol G B₄ L:ℝ} (γp:0<γ) (vp:0<vol) (gp:0<G) (Ln:1+4*L≠0)
    (Bcan:0<B₄-γ*(1+4*L)^2/4):
    vol/(4*G)<vol*B₄/(4*G*(B₄-γ*(1+4*L)^2/4)):=by
  let C:=B₄-γ*(1+4*L)^2/4
  have Cpos:0<C:=Bcan
  have δ:0<γ*(1+4*L)^2/4:=div_pos (mul_pos γp (sq_pos_of_ne_zero Ln)) (by norm_num)
  have cb:C<B₄:=by dsimp [C];linarith
  have cap:0<vol/(4*G):=div_pos vp (mul_pos (by norm_num) gp)
  calc
    vol/(4*G)=(vol/(4*G))*1:=by ring
    _<(vol/(4*G))*(B₄/C):=mul_lt_mul_of_pos_left ((lt_div_iff₀ Cpos).mpr (by simpa using cb)) cap
    _=_:=by
      change vol/(4*G)*(B₄/C)=vol*B₄/(4*G*C)
      field_simp [gp.ne',Cpos.ne'] <;> ring

#print axioms free_quotient_actual_temperature_bald_limit
#print axioms actual_fixed_source_heat_capacity_limit
#print axioms original_positive_quartic_heat_capacity_enhancement
end AdS4CFT3.Scalar.Thermal.Homogeneous
