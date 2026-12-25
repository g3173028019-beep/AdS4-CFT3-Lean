import AdS4CFT3.ThermalHairPolarUVWindowCoefficients

/-!
# The five geometric rates of the finite-hair quartic AdS branch suffice

No analyticity of a compactification, higher coefficients, or uniform
frequency solutions are prescribed. The quartic EKG background has
V′=−9φ/4+gφ³ and V″=−9/4+3gφ². The already established first inverse
radius rates alone force a common operator envelope on every bounded
complex-frequency window in the compact longitudinal channel.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex
open scoped Topology

structure GeometricRates (d s Z φ p : ℝ→ℝ) : Prop where
  lapse : Tendsto (fun r=>r*(d r-1)) atTop (𝓝 0)
  speed : Tendsto (fun r=>r*(s r/r^2-1)) atTop (𝓝 0)
  redshift : Tendsto (fun r=>r*(Z r/r-2)) atTop (𝓝 0)
  scalar : Tendsto (fun r=>r*φ r) atTop (𝓝 0)
  slope : Tendsto (fun r=>r*(r*p r)) atTop (𝓝 0)

def quarticPrime (g φ : ℝ) := -(9/4)*φ+g*φ^3
def quarticHessian (g φ : ℝ) := -(9/4)+3*g*φ^2
def actualGeo (d s Z φ p : ℝ→ℝ) (g : ℝ) (r : ℝ) :=
  normalized r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) (quarticHessian g (φ r))

theorem remove_radius {f : ℝ→ℝ} (h : Tendsto (fun r=>r*f r) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have t:=h.mul (tendsto_inv_atTop_zero (𝕜:=ℝ));rw [zero_mul] at t
  apply t.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;field_simp [n]

theorem quartic_first_rate {φ : ℝ→ℝ} (g : ℝ) (h : Tendsto (fun r=>r*φ r) atTop (𝓝 0)) :
    Tendsto (fun r=>r*quarticPrime g (φ r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>r*(quarticHessian g (φ r)+9/4)) atTop (𝓝 0) := by
  have van:=remove_radius h
  have m:=((h.mul (van.pow 2)).const_mul g).add (h.const_mul (-(9/4):ℝ))
  have n:=(h.mul van).const_mul (3*g)
  constructor
  · apply (show Tendsto (fun r=>g*((r*φ r)*(φ r)^2)+(-(9/4))*(r*φ r)) atTop (𝓝 0) by simpa using m).congr'
    filter_upwards with r;unfold quarticPrime;ring
  · apply (show Tendsto (fun r=>(3*g)*((r*φ r)*φ r)) atTop (𝓝 0) by simpa using n).congr'
    filter_upwards with r;unfold quarticHessian;ring

theorem lift_rate {f : ℝ→ℝ} {L : ℝ} (h : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun r=>(f r:ℂ)) atTop (𝓝 (L:ℂ)) := (Complex.continuous_ofReal.tendsto L).comp h

def unitRadial : Geo:=![1,0,0,0,0,0,0]

theorem GeometricRates.first_packed {d s Z φ p : ℝ→ℝ} (F : GeometricRates d s Z φ p) (g : ℝ) :
    Tendsto (fun r : ℝ=>(r:ℂ) • (actualGeo d s Z φ p g r-ads)) atTop (𝓝 unitRadial) := by
  obtain ⟨p1,p2⟩:=quartic_first_rate g F.scalar
  apply tendsto_pi_nhds.mpr;intro i;fin_cases i
  · apply (tendsto_const_nhds (x:=(1:ℂ))).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r rn
    change 1=(r:ℂ)*((r:ℂ)⁻¹-0);simp [rn]
  · simpa [actualGeo,normalized,ads,unitRadial] using lift_rate F.lapse
  · simpa [actualGeo,normalized,ads,unitRadial] using lift_rate F.speed
  · simpa [actualGeo,normalized,ads,unitRadial] using lift_rate F.redshift
  · simpa [actualGeo,normalized,ads,unitRadial] using lift_rate F.slope
  · simpa [actualGeo,normalized,ads,unitRadial] using lift_rate p1
  · simpa [actualGeo,normalized,ads,unitRadial,sub_neg_eq_add] using lift_rate p2

theorem GeometricRates.normalized_decay {d s Z φ p : ℝ→ℝ} (F : GeometricRates d s Z φ p) (g : ℝ) :
    Tendsto (actualGeo d s Z φ p g) atTop (𝓝 ads) ∧
    ∃K : ℝ,0≤K ∧ ∀ᶠ r in atTop,‖actualGeo d s Z φ p g r-ads‖≤K/r := by
  let Q:=actualGeo d s Z φ p g
  have packed:=F.first_packed g
  let K:=‖unitRadial‖+1
  have e:=packed.norm.eventually (Iio_mem_nhds (lt_add_one ‖unitRadial‖))
  have k:0≤K:=by dsimp [K];positivity
  have bd:∀ᶠ r : ℝ in atTop,‖Q r-ads‖≤K/r:=by
    filter_upwards [e,eventually_gt_atTop (0:ℝ)] with r b rp
    change ‖(r:ℂ) • (Q r-ads)‖<K at b
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at b
    exact (le_div_iff₀ rp).mpr ((mul_comm _ _).trans_le b.le)
  refine ⟨?_,K,k,bd⟩
  apply Metric.tendsto_nhds.mpr;intro ε ep
  have norm0:= (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul K
  rw [mul_zero] at norm0
  filter_upwards [bd,norm0.eventually (Iio_mem_nhds ep)] with r h p
  rw [dist_eq_norm];exact h.trans_lt (by simpa [div_eq_mul_inv] using p)

theorem finite_hair_all_bounded_frequencies {d s Z φ p : ℝ→ℝ} (F : GeometricRates d s Z φ p) (g γ lam T : ℝ) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ r in atTop,∀z : ℂ,‖z‖≤T → ∀v : Cell,
      ‖residual (actualGeo d s Z φ p g r) γ lam z v‖≤(M/r)*‖v‖ := by
  obtain ⟨q,K,k,rate⟩:=F.normalized_decay g
  exact true_uv_common_envelope γ lam q k rate T

#print axioms GeometricRates.first_packed
#print axioms finite_hair_all_bounded_frequencies
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
