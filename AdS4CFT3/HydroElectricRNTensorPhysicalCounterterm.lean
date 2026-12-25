import AdS4CFT3.HydroElectricRNTensorRetardedTrace
import AdS4CFT3.HydroElectricRNTensorIntrinsicCounterterm
/-! # Renormalized Brown--York cutoff limit of the dynamical shear solution
The physical mixed stress uses the unit radial normal, whereas the
logarithmic canonical momentum uses r²U. Their ratio is 1/√f.
The genuine intrinsic Einstein-tensor counterterm has the factor 1/f.
Replacing these by one before removing the UV divergence is justified
here by a cubic-order redshift estimate, not by a formal cancellation.
-/
noncomputable section
set_option maxHeartbeats 280000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Readout
open Kernel Germ Radial Trace

def rootF (a u:ℝ) := Real.sqrt (Tensor.black a u)
def byCut (a:ℝ) (V:X) (l:ℂ) (u:ℝ) :=
  (canonical a V l u+l^2/(u:ℂ))/(rootF a u:ℂ)-l^2/((u:ℂ)*(Tensor.black a u:ℂ))
def redshiftError (a u:ℝ) :=
  u^2*(-(1+a)+a*u)/(Tensor.black a u*(rootF a u+1))

theorem redshift_exact {a u:ℝ} (un:u≠0) (fp:0<Tensor.black a u) :
    (1/rootF a u-1/Tensor.black a u)/u=redshiftError a u := by
  let f:=Tensor.black a u;let s:=rootF a u;have sp:0<s:=Real.sqrt_pos_of_pos fp
  have sq:s^2=f:=Real.sq_sqrt fp.le;have den:s+1≠0:=by positivity
  have defn:f-1=u^3*(-(1+a)+a*u):=by unfold f Tensor.black;ring
  have h:s-1=(f-1)/(s+1):=by apply (eq_div_iff den).mpr;nlinarith only [sq]
  have factor:1/s-1/f=(s-1)/f:=by rw [←sq];field_simp [sp.ne'] <;>ring
  change (1/s-1/f)/u=u^2*(-(1+a)+a*u)/(f*(s+1))
  rw [factor,h,defn];field_simp [den,un,fp.ne'] <;>ring

theorem cutoff_algebra {a u:ℝ} (un:u≠0) (fp:0<Tensor.black a u) (V:X) (l:ℂ) :
    byCut a V l u=canonical a V l u/(rootF a u:ℂ)+l^2*(redshiftError a u:ℂ) := by
  rw [←redshift_exact un fp];unfold byCut;push_cast;ring

theorem physical_stress_limit (a:ℝ) (V:X) (l:ℂ) :
    Tendsto (byCut a V l) (𝓝[>] (0:ℝ)) (𝓝 (-DC.lift V 0-l^3)) := by
  have b:Continuous (Tensor.black a):=by unfold Tensor.black;fun_prop
  have cr:Continuous (rootF a):=Real.continuous_sqrt.comp b
  have z:Tensor.black a 0=1:=by simp [Tensor.black]
  have r:rootF a 0=1:=by simp [rootF,z]
  have R:Tendsto (fun u:ℝ=>(rootF a u:ℂ)) (𝓝[>] 0) (𝓝 1):=by
    have d:ContinuousAt (fun u:ℝ=>(rootF a u:ℂ)) 0:=(Complex.continuous_ofReal.comp cr).continuousAt
    simpa only [r,Complex.ofReal_one] using d.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  have C:ContinuousAt (fun u:ℝ=>(redshiftError a u:ℂ)) 0:=by
    apply Complex.continuous_ofReal.continuousAt.comp;unfold redshiftError;fun_prop (disch := simp [z,r])
  have H:=C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))
  rw [show redshiftError a 0=0 by unfold redshiftError;ring,Complex.ofReal_zero] at H
  have L:=((canonical_limit a V l).div R one_ne_zero).add (H.const_mul (l^2))
  simp only [div_one,mul_zero,add_zero] at L
  have P:∀ᶠ u in 𝓝[>] (0:ℝ),u∈Ioi (0:ℝ):=self_mem_nhdsWithin
  have T:Tendsto (Tensor.black a) (𝓝[>] (0:ℝ)) (𝓝 1):=z ▸ ((b.tendsto 0).mono_left nhdsWithin_le_nhds)
  have fp:∀ᶠ u in 𝓝[>] (0:ℝ),0<Tensor.black a u:=T (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  apply L.congr';filter_upwards [P,fp] with u U f;exact (cutoff_algebra U.ne' f V l).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Readout
