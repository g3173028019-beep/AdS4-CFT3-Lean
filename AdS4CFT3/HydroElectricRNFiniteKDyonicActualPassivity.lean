import AdS4CFT3.HydroElectricRNFiniteKDyonicLabPassivity
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
set_option maxHeartbeats 600000 in
theorem actual_magnetic_conductivity_passive {a k μ C S:ℝ} {s:ℂ}
    (ha:0<a) (hot:a<3) (hk:k≠0) (hs:0≤s.re) (sn:s≠0) (angle:C^2+S^2=1)
    {Ex Ey:ℂ} (src:Ex≠0∨Ey≠0):
    let l:=causalL ha hot (sq_pos_of_ne_zero hk) hs μ
    let u:=causalU ha hot (sq_pos_of_ne_zero hk) hs
    let v:=causalV ha hot hk hs μ
    0<work Ex Ey (labJx l u v C S Ex Ey 0) (labJy l u v C S Ex Ey 0):=by
  have H:=closed_domain_passive (μ:=μ) ha hot hk hs sn
  exact lab_strict_passive (v:=causalV ha hot hk hs μ) H.1 H.2 angle src


end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
