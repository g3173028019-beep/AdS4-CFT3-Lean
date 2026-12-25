import AdS4CFT3.ThermalHairPolarAbelPencil
import AdS4CFT3.ThermalHairPolarUVRealInputs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Absolute integrability of the renormalized five-wave volume

The optical Wronskian itself decays as r^(-3) and its raw vanishing
at infinity would not establish failure of observability. Multiply by
exactly r³. The r⁻¹ coefficient cancels for all momenta and complex
frequencies, including zero; the remaining rate is o(r⁻²) from the
actual Einstein geometry's four standard AdS falloffs.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
open Set Filter Complex MeasureTheory Window
open scoped Topology

def rate (d s Z p : ℝ→ℝ) (γ z : ℂ) (r : ℝ) :=3/(r:ℂ)+traceLoad r (d r) (s r) (Z r) (p r) γ z

theorem rate_split {r N E : ℂ} (rn : r≠0) (sn : N≠0) (zn : E≠0) (d p γ z : ℂ) :
    r^2*(3/r+traceLoad r d (r^2*N) (r*E) p γ z)=
      (2*(r*(N-1))-r*(E-2))*(N+2*E)/(E*N)+
      (2*d*r⁻¹-2*γ*(r*(r*p))^2*r⁻¹*N+2*z^2*r⁻¹/N)/E := by
  dsimp [traceLoad];field_simp [rn,sn,zn] <;> ring

theorem renormalized_density {d s Z φ p : ℝ→ℝ} (F : GeometricRates d s Z φ p) (γ z : ℂ) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*rate d s Z p γ z r) atTop (𝓝 0) := by
  let N:=fun r : ℝ=>s r/r^2;let E:=fun r : ℝ=>Z r/r
  have n:Tendsto N atTop (𝓝 1):=by simpa only [sub_add_cancel,zero_add] using (remove_radius F.speed).add_const 1
  have e:Tendsto E atTop (𝓝 2):=by simpa only [sub_add_cancel,zero_add] using (remove_radius F.redshift).add_const 2
  have l:Tendsto d atTop (𝓝 1):=by simpa only [sub_add_cancel,zero_add] using (remove_radius F.lapse).add_const 1
  have n₁:=lift_rate n;have e₁:=lift_rate e;have l₁:=lift_rate l
  have n₂:=lift_rate F.speed;have e₂:=lift_rate F.redshift;have v:=lift_rate F.slope
  have inv:Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using lift_rate (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have a:=(((n₂.const_mul 2).sub e₂).mul (n₁.add (e₁.const_mul 2))).div (e₁.mul n₁) (by norm_num)
  have b:=((((l₁.const_mul 2).mul inv).sub (((((v.pow 2).const_mul (2*γ)).mul inv).mul n₁))).add
    ((inv.const_mul (2*z^2)).div n₁ (by norm_num))).div e₁ (by norm_num)
  have j:=a.add b
  norm_num only [Complex.ofReal_zero,zero_mul,mul_zero,sub_zero,zero_div,add_zero] at j
  apply j.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ),n.eventually_ne (show (1:ℝ)≠0 by norm_num),e.eventually_ne (show (2:ℝ)≠0 by norm_num)] with r R S Z'
  have rr:=Complex.ofReal_ne_zero.mpr R;have ss:=Complex.ofReal_ne_zero.mpr S;have zz:=Complex.ofReal_ne_zero.mpr Z'
  have k:=rate_split rr ss zz (d r) (p r) γ z
  have u:(r:ℂ)^2*(N r:ℂ)=(s r:ℂ):=by dsimp [N];push_cast;field_simp [rr]
  have v':(r:ℂ)*(E r:ℂ)=(Z r:ℂ):=by dsimp [E];push_cast;field_simp [rr]
  rw [u,v'] at k
  dsimp only [rate,N,E,Pi.div_apply] at k ⊢
  push_cast at k ⊢
  linear_combination (norm:=ring) -k

theorem rate_tail {a : ℝ} {d s Z φ p : ℝ→ℝ} (F : GeometricRates d s Z φ p) (γ z : ℂ)
    (C : ContinuousOn (rate d s Z p γ z) (Ici a)) :
    ∃b : ℝ,a<b ∧ IntegrableOn (rate d s Z p γ z) (Ioi b) := by
  have t:∀ᶠ r : ℝ in atTop,‖(r:ℂ)^2*rate d s Z p γ z r‖<1:=
    (renormalized_density F γ z).norm.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨b,B⟩:=eventually_atTop.1 t
  let c:=max (a+1) (max b 1)
  have ac:a<c:=(lt_add_one a).trans_le (le_max_left ..)
  have bc:b≤c:=(le_max_left ..).trans (le_max_right ..)
  have cp:0<c:=zero_lt_one.trans_le ((le_max_right ..).trans (le_max_right ..))
  refine ⟨c,ac,((integrableOn_Ioi_rpow_of_lt (show (-2:ℝ)< -1 by norm_num) cp)).mono'
    ((C.mono (show Ioi c⊆Ici a from fun _ e=>ac.le.trans e.le)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi c) measurableSet_Ioi] with r e
  have rp:=cp.trans e;have h:=B r (bc.trans e.le)
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at h
  rw [show (-2:ℝ)=-(2:ℕ) by norm_num,Real.rpow_neg rp.le,Real.rpow_natCast,←one_div]
  exact (le_div_iff₀ (sq_pos_of_pos rp)).mpr (by linarith [mul_comm (r^2) ‖rate d s Z p γ z r‖])

#print axioms renormalized_density
#print axioms rate_tail
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Abel
