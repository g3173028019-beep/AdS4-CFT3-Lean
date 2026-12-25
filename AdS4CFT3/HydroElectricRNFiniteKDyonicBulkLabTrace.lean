import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkActualExterior
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialScaledMatrix
import AdS4CFT3.HydroElectricRNFiniteKExtremalScaledLongMatrix
/-!
# Actual normalized ultraviolet limits of the rotated bulk pair

For the common scaled covariant pair F and J, the physical
lab quantities are all divided by the same μ. The
longitudinal Maxwell source/current limits are those of
the true coupled normal matrix, while the transverse
current uses its true metric displacement contact.
The Hodge rotation acts on these very bulk fields and
densities before the ultraviolet limit. Its lab b sign is
opposite the orientation of Planar.Dyon.rotate.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def scaledBulkEx (μ:ℝ) (C:ℝ→Pair) (u:ℝ):ℂ:=Ex (C u)/(μ:ℂ)
def scaledBulkEy (μ:ℝ) (C:ℝ→Pair) (u:ℝ):ℂ:=Ey (C u)/(μ:ℂ)
def scaledBulkJx (μ:ℝ) (C:ℝ→Pair) (u:ℝ):ℂ:=Jx (C u)/(μ:ℂ)
def scaledBulkJy (μ:ℝ) (C:ℝ→Pair) (u:ℝ):ℂ:=Jy (C u)/(μ:ℂ)

structure ActualScaledLabUV (μ:ℝ) (C:ℝ→Pair) (Ex Ey Jx Jy:ℂ):Prop where
  ex:Tendsto (scaledBulkEx μ C) (𝓝[>](0:ℝ)) (𝓝 Ex)
  ey:Tendsto (scaledBulkEy μ C) (𝓝[>](0:ℝ)) (𝓝 Ey)
  jx:Tendsto (scaledBulkJx μ C) (𝓝[>](0:ℝ)) (𝓝 Jx)
  jy:Tendsto (scaledBulkJy μ C) (𝓝[>](0:ℝ)) (𝓝 Jy)

theorem actual_scaled_labUV_rotate {μ:ℝ} {C:ℝ→Pair} {x y jx jy:ℂ}
    (A:ActualScaledLabUV μ C x y jx jy) (c b:ℂ):
    ActualScaledLabUV μ (fun u=>rotate c (-b) (C u))
      (c*x+b*jy) (c*y-b*jx) (c*jx+b*y) (c*jy-b*x):=by
  have H:∀u:ℝ,Ex (rotate c (-b) (C u))=c*Ex (C u)+b*Jy (C u)∧
      Ey (rotate c (-b) (C u))=c*Ey (C u)-b*Jx (C u)∧
      Jx (rotate c (-b) (C u))=c*Jx (C u)+b*Ey (C u)∧
      Jy (rotate c (-b) (C u))=c*Jy (C u)-b*Ex (C u):=by
    intro u
    obtain ⟨_,_,e,f,g,h⟩:=boundary_rotation c (-b) (C u)
    exact ⟨by rw [e];ring,by rw [f];ring,by rw [g];ring,by rw [h];ring⟩
  constructor
  · apply ((A.ex.const_mul c).add (A.jy.const_mul b)).congr'
    filter_upwards [] with u
    unfold scaledBulkEx scaledBulkJy
    rw [(H u).1]
    ring
  · apply ((A.ey.const_mul c).sub (A.jx.const_mul b)).congr'
    filter_upwards [] with u
    unfold scaledBulkEy scaledBulkJx
    rw [(H u).2.1]
    ring
  · apply ((A.jx.const_mul c).add (A.ey.const_mul b)).congr'
    filter_upwards [] with u
    unfold scaledBulkJx scaledBulkEy
    rw [(H u).2.2.1]
    ring
  · apply ((A.jy.const_mul c).sub (A.ex.const_mul b)).congr'
    filter_upwards [] with u
    unfold scaledBulkJy scaledBulkEx
    rw [(H u).2.2.2]
    ring

theorem combined_actual_scaled_uv (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {ψ ψd v vd Y DY A DA:ℝ→ℂ}
    {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    (P:ActualEFComponentJets (extremeEFInput F s ψ ψd v vd) D DD)
    (M:MixedEF 3 ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) s Y DY A DA)
    (T:ActualAxialEFJets (F.μ*F.q) (2*F.μ) s Y DY A E EE)
    {x jx:ℂ}
    (X:Tendsto (actualScaledLongElectric F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 x))
    (J:Tendsto (actualScaledLongCurrent F s ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 jx)):
    ActualScaledLabUV F.μ
      (combinedPhysicalPair F s ψ ψd v vd D (2*F.μ) Y DY A E)
      x (-s*A 0/2) jx (canonical s A DA/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)*Y 0):=by
  let k:=F.μ*F.q
  let n:=2*F.μ
  let C:=combinedPhysicalPair F s ψ ψd v vd D n Y DY A E
  have ke:F.k=I*(k:ℂ):=by unfold ExtremePhysicalFamily.k k;push_cast;ring
  obtain ⟨EyL,JyL⟩:=actual_scaled_axial_UV F.μ0.ne' F.μsq M T
  have Pv:=extreme_ef_maxwell_on F S s0 L
  refine ⟨?_,?_,?_,?_⟩
  · apply X.congr'
    filter_upwards [] with u
    unfold actualScaledLongElectric scaledBulkEx combinedPhysicalPair combinedPair Ex fieldOfModePotential combinedPotential
    ring
  · apply EyL.congr'
    filter_upwards [] with u
    unfold actualScaledAxialElectric scaledBulkEy combinedPhysicalPair combinedPair Ey fieldOfModePotential combinedPotential
    dsimp only
    ring
  · apply J.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold scaledBulkJx combinedPhysicalPair Jx actualScaledLongCurrent
    change _=entry (combinedPair 3 (f 3 u:ℂ) s F.k _ _ _ _).J 1 2/(F.μ:ℂ)
    rw [combined_density_matrix,physical_polar_density_jet_eq F s P Pv U]
    rw [axial_odd_density_components]
    simp [axialOddDensityMatrix]
  · apply JyL.congr'
    filter_upwards [] with u
    unfold scaledBulkJy combinedPhysicalPair Jy actualScaledAxialCurrent
    change _=entry (combinedPair 3 (f 3 u:ℂ) s F.k _ _ _ _).J 1 3/(F.μ:ℂ)
    rw [combined_density_matrix,ef_density_components,ke]
    simp [efDensityMatrix,k]

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
