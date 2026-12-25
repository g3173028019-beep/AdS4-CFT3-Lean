import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticLabPotentialGraph
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicPhysicalPassivity
/-!
# Genuine hot dyonic electromagnetic passivity in the full physical bulk

The unified potential-coordinate source graph implies the
actual electric-source response at every nonzero causal s.
At fixed zero metric sources, the real Hermitian quadratic
power is strictly positive for every nonzero applied pair,
while the same true horizon-regular covariant bulk profile
has the prescribed electric/current UV limits. This is the
complete two-source passivity, valid at all magnetic angles.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalLab DyonicBulk

lemma potential_graph_strict_power {k:ℝ} (hk:k≠0) {s l u v z:ℂ} (s0:s≠0)
    (lp:0<(-s*l).re) (up:0<(u/(-s)).re) {c b:ℝ} (angle:c^2+b^2=1)
    (d:labDen l u c b≠0) {atLab ay:ℂ} (src:atLab≠0∨ay≠0):
    let ρ:=extStaticLabDensity k l u v z c b 0 0 atLab ay
    let jy:=extStaticLabCurrent k l u v z c b 0 0 atLab ay
    0<physicalWork (I*(k:ℂ)*atLab) (-s*ay) (-s/(I*(k:ℂ))*ρ) jy:=by

  let x:=extStaticOrigAt k l u v z c b 0 0 atLab ay
  let y:=extStaticOrigAy k l u v z c b 0 0 atLab ay
  let ρ:=extStaticLabDensity k l u v z c b 0 0 atLab ay
  let jy:=extStaticLabCurrent k l u v z c b 0 0 atLab ay
  let q:=I*(k:ℂ)
  have q0:q≠0:=mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hk)
  have qE:q=I*(k:ℂ):=rfl
  have K:((k^2:ℝ):ℂ)= -q^2:=by rw [qE];push_cast;rw [mul_pow,I_sq];ring
  let L:ℂ:= -s*l
  let U:ℂ:=u/(-s)
  obtain ⟨X,Y⟩:=ext_static_potential_source_inverse (v:=v) (z:=z) hk d 0 0 atLab ay
  obtain ⟨J,J',_,_⟩:=ext_static_dual_normal_readout (v:=v) (z:=z) (w:=0) (t:=0) (m:=0) (n:=0) hk d angle 0 0 atLab ay
  simp only [mul_zero,add_zero] at X Y J J'
  have X0:(c:ℂ)*x+(b:ℂ)*(u*y)/q=atLab:=by simpa only [qE,x,y] using X
  have Y0:(c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/q*x=ay:=by simpa only [qE,x,y] using Y
  have R0:(c:ℂ)*(-(k^2:ℝ)*l*x)+(b:ℂ)*q*y=ρ:=by simpa only [qE,x,y,ρ,mul_assoc] using J
  have R1:(c:ℂ)*(u*y)-(b:ℂ)*q*x=jy:=by simpa only [qE,x,y,jy,mul_assoc] using J'
  have hU:U*(-s*y)=u*y:=by unfold U;field_simp [s0]
  have hL:L*(q*x)= -s/q*(-(k^2:ℝ)*l*x):=by unfold L;rw [K];field_simp [q0] <;>ring
  have eX:(c:ℂ)*(q*x)+(b:ℂ)*(U*(-s*y))=q*atLab:=by
    rw [hU,←X0];field_simp [q0] <;>ring
  have eY:(c:ℂ)*(-s*y)-(b:ℂ)*(L*(q*x))= -s*ay:=by
    rw [hL,←Y0];ring
  have jX:(c:ℂ)*(L*(q*x))+(b:ℂ)*(-s*y)= -s/q*ρ:=by
    rw [hL,←R0];field_simp [q0] <;>ring
  have jY:(c:ℂ)*(U*(-s*y))-(b:ℂ)*(q*x)=jy:=by rw [hU];simpa [mul_assoc] using R1
  have nz:q*atLab≠0∨ -s*ay≠0:=src.elim (fun h=>Or.inl (mul_ne_zero q0 h))
    (fun h=>Or.inr (mul_ne_zero (neg_ne_zero.mpr s0) h))
  exact rotated_physical_power_pos angle lp up eX eY jX jY nz



end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
