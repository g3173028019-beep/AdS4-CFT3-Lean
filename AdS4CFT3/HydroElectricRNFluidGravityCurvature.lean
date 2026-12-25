import AdS4CFT3.RenyiShapeTensorWave
import AdS4CFT3.HydroElectricRNFluidGravityTensor

/-!
# The radial tensor operator from the actual linearized mixed Ricci component

Rotate the planar traceless polarization onto the two diagonal spatial
entries. At a local-rest point the seed radial metric can be put in
Schwarzschild coordinates, and the static tensor F(r) has opposite
signs in the x and y components. Use the repository's general
coordinate-jet Ricci contraction and its true parameter derivative,
not an assumed transverse master equation. The promoted velocity's
inhomogeneous source is a separate off-diagonal first-jet calculation.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Ricci
open AdS4CFT3.Renyi AdS4CFT3.Renyi.Shape Graviton
namespace Base
open AdS4CFT3.Renyi.Shape.Tensor

def metric (r U P B:ℝ) (i:I) : J :=
  if i=0 then radial U⁻¹ (-P/U^2) (2*P^2/U^3-B/U^2)
  else if i=1 then radial (-U) (-P) (-B) else radial (r^2) (2*r) 2

def channel (r F F' F'' σ:ℝ) (i:I):J :=
  times (if i=2 then σ else if i=3 then -σ else 0)
    (radial (2*r^2*F) (4*r*F+2*r^2*F') (4*F+8*r*F'+2*r^2*F''))

theorem nondegenerate {r U:ℝ} (rn:r≠0) (un:U≠0) (P B:ℝ) (i:I) : (metric r U P B i).x≠0 := by
  fin_cases i <;> simp [metric,radial,rn,un]

theorem ricci_spatial {r U:ℝ} (rn:r≠0) (un:U≠0) (P B:ℝ) :
    Ric (metric r U P B) 2 2= -r*P-U := by
  norm_num [Ric,Γ,DΓ,di,lo,dlo,inv,metric,radial,Fin.sum_univ_four]
  field_simp [rn,un];ring

theorem covariant_variation {r U:ℝ} (rn:r≠0) (un:U≠0) (P B F F' F'' σ:ℝ) :
    δRic (metric r U P B) (channel r F F' F'' σ) 2 2=
      2*F*σ*(-r*P-U)-σ*(r^2*U*F''+(r^2*P+2*r*U)*F') := by
  norm_num [δRic,δDΓ,δΓ,Γ,di,dg0,dg1,lo,dlo,inv,metric,channel,radial,times,Fin.sum_univ_four]
  field_simp [rn,un];ring

theorem actual_radial_variation {r U:ℝ} (rn:r≠0) (un:U≠0) (P B F F' F'' σ:ℝ) :
    let g:=metric r U P B;let h:=channel r F F' F'' σ
    HasDerivAt (fun e:ℝ=>inv (affine g h e) 2*Ric (affine g h e) 2 2)
      (-σ*(r^2*U*F''+(r^2*P+2*r*U)*F')/r^2) 0 := by
  let g:=metric r U P B;let h:=channel r F F' F'' σ
  apply ((invD g h (nondegenerate rn un P B 2)).fun_mul (actual g h (nondegenerate rn un P B) 2 2)).congr_deriv
  rw [at0,show Ric g 2 2=_ from ricci_spatial rn un P B,show δRic g h 2 2=_ from covariant_variation rn un P B F F' F'' σ]
  norm_num [dg0,inv,g,h,metric,channel,radial,times];field_simp [rn];ring

end Base
end AdS4CFT3.Planar.Hydro.FluidGravity.Ricci
