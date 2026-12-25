import AdS4CFT3.HydroElectricRNFiniteKDyonicCausalAdmittance
/-!
# Actual complex-frequency all-angle electromagnetic/stress response

The real-axis graph is extended to any nonzero closed-causal
Laplace frequency. The physical electric source conversion
α=−ik is independent of frequency; β=−i s/k and the metric
Ward contact use the same analytic Fourier convention ω=i s.
The proven denominator never vanishes on this domain.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def causalV {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0) (C:0≤s.re) (μ:ℝ):ℂ:=
  -I*s/(k:ℂ)*(densityResponse ha.le hot (sq_pos_of_ne_zero hk) C μ).densityMetric+
    (μ:ℂ)*I*s/((2*k*k^2:ℝ):ℂ)
def causalW {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0) (C:0≤s.re) (μ:ℝ):ℂ:=
  (-I*(k:ℂ))*(densityResponse ha.le hot (sq_pos_of_ne_zero hk) C μ).energyElectric
def causalT {a k:ℝ} {s:ℂ} (ha:0<a) (hot:a<3) (hk:k≠0) (C:0≤s.re) (μ:ℝ):ℂ:=
  (densityResponse ha.le hot (sq_pos_of_ne_zero hk) C μ).energyMetric

lemma pure_electric_causal_rows {a k:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (C:0≤s.re) (μ:ℝ) (h E:ℂ):
    let R:=densityResponse ha.le hot (sq_pos_of_ne_zero hk) C μ
    R.energy h (-I*(k:ℂ)*E)=causalW ha hot hk C μ*E+causalT ha hot hk C μ*h ∧
    (-I*s/(k:ℂ))*R.charge h (-I*(k:ℂ)*E)+(μ:ℂ)*I*s/((2*k*k^2:ℝ):ℂ)*h=
      causalL ha hot (sq_pos_of_ne_zero hk) C μ*E+causalV ha hot hk C μ*h:=by
  dsimp [Readout.energy,Readout.charge,causalW,causalT,causalL,causalV]
  constructor
  · ring
  · field_simp [ofReal_ne_zero.mpr hk]
    ring_nf
    rw [I_sq]
    ring

theorem actual_causal_lab_graph {a k μ C S:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (causal:0≤s.re) (sn:s≠0) (angle:C^2+S^2=1)
    (Ex Ey h:ℂ):
    let l:=causalL ha hot (sq_pos_of_ne_zero hk) causal μ
    let u:=causalU ha hot (sq_pos_of_ne_zero hk) causal
    let v:=causalV ha hot hk causal μ
    let w:=causalW ha hot hk causal μ
    let t:=causalT ha hot hk causal μ
    ∃x y Jx Jy E:ℂ,RotatedGraph l u v w t C S Ex Ey h x y Jx Jy E ∧
      ∀x' y' Jx' Jy' E':ℂ,RotatedGraph l u v w t C S Ex Ey h x' y' Jx' Jy' E'→
        x'=x ∧ y'=y ∧ Jx'=Jx ∧ Jy'=Jy ∧ E'=E:=by
  dsimp only
  let l:=causalL ha hot (sq_pos_of_ne_zero hk) causal μ
  let u:=causalU ha hot (sq_pos_of_ne_zero hk) causal
  let v:=causalV ha hot hk causal μ
  let w:=causalW ha hot hk causal μ
  let t:=causalT ha hot hk causal μ
  have d:den l u C S≠0:=all_closed_nonzero_admittances ha hot hk causal sn angle
  refine ⟨_,_,_,_,_,actual_graph (v:=v) (w:=w) (t:=t) d angle Ex Ey h,?_⟩
  intro x y Jx Jy E B
  exact (unique_rotated_graph d angle Ex Ey h x y Jx Jy E).mp B

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
