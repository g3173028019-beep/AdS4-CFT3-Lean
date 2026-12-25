import AdS4CFT3.HydroElectricRNDyonicMembraneMatrix
/-!
# Second optical jet determines both raw DC heat rows

Here σ₊=σxy+iσxx. The standard zero-momentum, finite-frequency Ward
identities for *raw* retarded currents, including the mechanical
pressure contact, read ω Tα₊=(B−μω)σ₊−n and
ω Tκ̄₊=(B−μω)Tα₊−(w−μn). The calculation uses a two-sided punctured
real-frequency limit; no finite-frequency magnetization-subtraction
rule or convergence of a formal Taylor series is presumed.
-/
noncomputable section
set_option maxHeartbeats 335000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.OpticalWard

def remainder (S:ℝ→ℂ) (n b w:ℝ) (z:ℝ):ℂ:=
  (S z-(n/b:ℝ)-(w/b^2:ℝ)*(z:ℂ))/(z:ℂ)^2
def alpha (S:ℝ→ℂ) (n b μ z:ℝ):ℂ:=
  (((b:ℂ)-(μ:ℂ)*z)*S z-n)/(z:ℂ)
def kappa (S:ℝ→ℂ) (n b w μ z:ℝ):ℂ:=
  (((b:ℂ)-(μ:ℂ)*z)*alpha S n b μ z-(w-μ*n:ℝ))/(z:ℂ)
def intercept (n b w μ:ℝ):ℝ:=(w-μ*n)/b
def slope (S:ℝ→ℂ) (n b w μ z:ℝ):ℂ:=
  ((b:ℂ)-(μ:ℂ)*z)*remainder S n b w z-(μ:ℂ)*(w/b^2:ℝ)
def chargeWeight (n b:ℝ):ℝ:=n^2+b^2
def enthalpy (n b:ℝ):ℝ:=3*mass 1 n b
def entropyT (n b:ℝ):ℝ:=entropy 1*temperature 1 n b
def electricalJet (n b:ℝ):ℂ:=(n*(enthalpy n b)^2/(b^3*chargeWeight n b):ℝ)+
  Complex.I*((entropyT n b)^2/(b^2*chargeWeight n b):ℝ)

theorem pole_cancellations {b z:ℝ} (bn:b≠0) (zn:z≠0) (S:ℝ→ℂ) (n w μ:ℝ):
    alpha S n b μ z=(intercept n b w μ:ℂ)+(z:ℂ)*slope S n b w μ z ∧
    kappa S n b w μ z=((b:ℂ)-(μ:ℂ)*z)*slope S n b w μ z-(μ:ℂ)*intercept n b w μ:=by
  have h:=Complex.ofReal_ne_zero.mpr bn;have k:=Complex.ofReal_ne_zero.mpr zn
  unfold alpha kappa alpha intercept slope remainder;push_cast
  constructor <;>field_simp [h,k] <;>ring

theorem raw_dc {b:ℝ} (bn:b≠0) (S:ℝ→ℂ) (n w μ:ℝ) {C:ℂ}
    (jet:Tendsto (remainder S n b w) (𝓝[≠] (0:ℝ)) (𝓝 C)):
    Tendsto (alpha S n b μ) (𝓝[≠] (0:ℝ)) (𝓝 (intercept n b w μ:ℂ)) ∧
    Tendsto (kappa S n b w μ) (𝓝[≠] (0:ℝ))
      (𝓝 ((b:ℂ)*((b:ℂ)*C-(μ:ℂ)*(w/b^2:ℝ))-(μ:ℂ)*intercept n b w μ)):=by
  have z:Tendsto (fun t:ℝ=>(t:ℂ)) (𝓝[≠] 0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}:Set ℝ)ᶜ))
  have p:Tendsto (fun t:ℝ=>(b:ℂ)-(μ:ℂ)*t) (𝓝[≠] 0) (𝓝 (b:ℂ)):=by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=(b:ℂ))).sub (z.const_mul (μ:ℂ))
  have R:Tendsto (slope S n b w μ) (𝓝[≠] 0) (𝓝 ((b:ℂ)*C-(μ:ℂ)*(w/b^2:ℝ))):=
    (p.mul jet).sub_const _
  have N:∀ᶠ t:ℝ in 𝓝[≠] 0,t≠0:=self_mem_nhdsWithin
  constructor
  · apply Tendsto.congr' ?_ ((show Tendsto (fun t:ℝ=>(intercept n b w μ:ℂ)+(t:ℂ)*slope S n b w μ t) _
        (𝓝 (intercept n b w μ:ℂ)) by simpa only [zero_mul,add_zero] using (z.mul R).const_add (intercept n b w μ:ℂ)))
    filter_upwards [N] with t ht using (pole_cancellations bn ht S n w μ).1.symm
  · apply Tendsto.congr' ?_ ((p.mul R).sub_const ((μ:ℂ)*intercept n b w μ))
    filter_upwards [N] with t ht using (pole_cancellations bn ht S n w μ).2.symm

theorem thermodynamic_closure (n b:ℝ):enthalpy n b=entropyT n b+chargeWeight n b:=by
  unfold enthalpy entropyT chargeWeight mass entropy temperature;field_simp [Real.pi_ne_zero] <;>ring

theorem readout {b:ℝ} (bn:b≠0) (n:ℝ):
    intercept n b (enthalpy n b) n=entropyT n b/b+b ∧
    (b:ℂ)*((b:ℂ)*electricalJet n b-(n:ℂ)*(enthalpy n b/b^2:ℝ))-(n:ℂ)*intercept n b (enthalpy n b) n=
      (n*(entropyT n b)^2/(b*chargeWeight n b)-n*b:ℝ)+Complex.I*((entropyT n b)^2/chargeWeight n b:ℝ):=by
  have B:=Complex.ofReal_ne_zero.mpr bn
  have d:chargeWeight n b≠0:=(add_pos_of_nonneg_of_pos (sq_nonneg n) (sq_pos_of_ne_zero bn)).ne'
  rw [thermodynamic_closure];constructor
  · unfold intercept chargeWeight;field_simp [bn] <;>ring
  · unfold electricalJet intercept;rw [thermodynamic_closure];push_cast
    field_simp [B,Complex.ofReal_ne_zero.mpr d];unfold chargeWeight;push_cast;ring

theorem magnetization_subtracted {b:ℝ} (bn:b≠0) (n:ℝ) (S:ℝ→ℂ)
    (J:Tendsto (remainder S n b (enthalpy n b)) (𝓝[≠] 0) (𝓝 (electricalJet n b))):
    Tendsto (fun t=>alpha S n b n t+(magnetization 1 b:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝 (entropyT n b/b:ℝ)) ∧
    Tendsto (fun t=>kappa S n b (enthalpy n b) n t+(n*b:ℝ)) (𝓝[≠] (0:ℝ))
      (𝓝 ((n*(entropyT n b)^2/(b*chargeWeight n b):ℝ)+Complex.I*((entropyT n b)^2/chargeWeight n b:ℝ))):=by
  obtain ⟨a,k⟩:=raw_dc bn S n (enthalpy n b) n J
  obtain ⟨r,R⟩:=readout bn n
  have eq:(intercept n b (enthalpy n b) n:ℂ)+(magnetization 1 b:ℂ)=(entropyT n b/b:ℝ):=by
    rw [r];simp [magnetization]
  rw [←eq];refine ⟨a.add_const _,?_⟩
  have Q:=k.add_const ((n*b:ℝ):ℂ);rw [R] at Q;convert Q using 2 <;>push_cast <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.OpticalWard
