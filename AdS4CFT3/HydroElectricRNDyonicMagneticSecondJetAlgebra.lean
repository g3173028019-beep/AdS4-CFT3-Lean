import AdS4CFT3.HydroElectricRNDyonicThermalACRegularizedGraph
import Mathlib.Topology.Algebra.Field
/-!
# Exact magnetic longitudinal and Hall remainder algebra

For a charged representative with G(s)+γ=−s Iq(s), the
actual Hodge-rotated conductivity has two exact pole-free
second-jet quotients away from s=0. This lemma is proved
with G, Iq opaque, then instantiated with the genuine
optical radial moment and the actual all-frequency graph.
-/
noncomputable section
set_option maxHeartbeats 250000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC

def magneticLong (c b:ℝ) (s G:ℂ):ℂ:= -s*G/denom c b s G
def magneticHall (c b:ℝ) (s G:ℂ):ℂ:=(c:ℂ)*(b:ℂ)*(G^2-s^2)/denom c b s G

theorem magnetic_second_algebra {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0)
    {s G γ Iq:ℂ} (s0:s≠0) (g0:γ≠0) (dn:denom c b s G≠0) (Q:G+γ= -s*Iq):
    (magneticLong c b s G-s/((b:ℂ)^2*γ))/s^2=
      ((b:ℂ)^2*G*Iq-(c:ℂ)^2*s)/((b:ℂ)^2*γ*denom c b s G)∧
    (magneticHall c b s G-(c:ℂ)/(b:ℂ))/s^2=
      -(c:ℂ)/((b:ℂ)*denom c b s G):=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  have A:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  unfold magneticLong magneticHall
  constructor
  · field_simp [B,g0,dn,s0]
    unfold denom
    linear_combination (norm:=ring) -(b:ℂ)^2*G*Q
  · field_simp [B,dn,s0]
    unfold denom
    linear_combination (norm:=ring) -(c:ℂ)*s^2*A

theorem magnetic_second_limits {ι:Type*} {l:Filter ι} {s G Iq:ι→ℂ} {γ I0:ℂ}
    (SL:Tendsto s l (𝓝 0)) (gL:Tendsto G l (𝓝 (-γ))) (iL:Tendsto Iq l (𝓝 I0))
    {c b:ℝ} (angle:c^2+b^2=1) (b0:b≠0) (g0:γ≠0)
    (event:∀ᶠ i in l,s i≠0∧denom c b (s i) (G i)≠0∧G i+γ= -s i*Iq i):
    Tendsto (fun i=>(magneticLong c b (s i) (G i)-s i/((b:ℂ)^2*γ))/(s i)^2)
      l (𝓝 (-I0/((b:ℂ)^2*γ^2)))∧
    Tendsto (fun i=>(magneticHall c b (s i) (G i)-(c:ℂ)/(b:ℂ))/(s i)^2)
      l (𝓝 (-(c:ℂ)/((b:ℂ)^3*γ^2))):=by
  have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr b0
  let D:=fun i=>denom c b (s i) (G i)
  have DL:Tendsto D l (𝓝 ((b:ℂ)^2*γ^2)):=by
    have T:=((SL.pow 2).const_mul ((c:ℂ)^2)).add ((gL.pow 2).const_mul ((b:ℂ)^2))
    simpa [D,denom,Pi.pow_def] using T
  have dn:((b:ℂ)^2*γ^2)≠0:=mul_ne_zero (pow_ne_zero 2 B) (pow_ne_zero 2 g0)
  let N:=fun i=>(b:ℂ)^2*G i*Iq i-(c:ℂ)^2*s i
  have NL:Tendsto N l (𝓝 ((b:ℂ)^2*(-γ)*I0-(c:ℂ)^2*0)):=
    (((gL.const_mul ((b:ℂ)^2)).mul iL).sub (SL.const_mul ((c:ℂ)^2)))
  let V:=fun i=>(b:ℂ)^2*γ*D i
  have VL:Tendsto V l (𝓝 ((b:ℂ)^2*γ*((b:ℂ)^2*γ^2))):=DL.const_mul _
  have X:Tendsto (fun i=>N i/V i) l (𝓝 (((b:ℂ)^2*(-γ)*I0-(c:ℂ)^2*0)/((b:ℂ)^2*γ*((b:ℂ)^2*γ^2)))):=
    NL.div VL (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 B) g0) dn)
  have Y:Tendsto (fun i=>-(c:ℂ)/((b:ℂ)*D i)) l (𝓝 (-(c:ℂ)/((b:ℂ)*((b:ℂ)^2*γ^2)))):=
    (tendsto_const_nhds (x:=-(c:ℂ))).div (DL.const_mul (b:ℂ)) (mul_ne_zero B dn)
  have XL:((b:ℂ)^2*(-γ)*I0-(c:ℂ)^2*0)/((b:ℂ)^2*γ*((b:ℂ)^2*γ^2))=
      -I0/((b:ℂ)^2*γ^2):=by field_simp [B,g0];ring
  have YL:-(c:ℂ)/((b:ℂ)*((b:ℂ)^2*γ^2))=-(c:ℂ)/((b:ℂ)^3*γ^2):=by ring
  rw [XL] at X
  rw [YL] at Y
  constructor
  · apply X.congr'
    filter_upwards [event] with i E
    exact (magnetic_second_algebra angle b0 E.1 g0 E.2.1 E.2.2).1.symm
  · apply Y.congr'
    filter_upwards [event] with i E
    exact (magnetic_second_algebra angle b0 E.1 g0 E.2.1 E.2.2).2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThermalAC
