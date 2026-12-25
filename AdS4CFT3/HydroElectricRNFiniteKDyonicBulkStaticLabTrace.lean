import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkActualExterior
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticScaledUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticScaledUV
/-!
# Genuine static dyonic lab potential and density traces

At s=0 the independent physical lab data are potentials
A_t and A_y, obtained from the actual rotated two-form in
its A_x=0 gauge by division by nonzero spatial momentum
only. Their true boundary traces and the physical normalized
density and transverse current follow directly from the
same combined bulk pair. Both electric/magnetic background
components and the metric displacement contact are retained.
-/
noncomputable section
set_option maxHeartbeats 450000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal ExtremalAxial

def staticBulkAt (F:ExtremePhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=
  Ex (C u)/(F.μ:ℂ)/F.k
def staticBulkAy (F:ExtremePhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=
  magnetic (C u)/(F.μ:ℂ)/F.k
def staticBulkRho (F:ExtremePhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=
  rho (C u)/(F.μ:ℂ)
def staticBulkJy (F:ExtremePhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=
  Jy (C u)/(F.μ:ℂ)

structure ActualStaticBulkUV (F:ExtremePhysicalFamily) (C:ℝ→Pair) (atLab ay ρ jy:ℂ):Prop where
  atUV:Tendsto (staticBulkAt F C) (𝓝[>](0:ℝ)) (𝓝 atLab)
  ayUV:Tendsto (staticBulkAy F C) (𝓝[>](0:ℝ)) (𝓝 ay)
  rhoUV:Tendsto (staticBulkRho F C) (𝓝[>](0:ℝ)) (𝓝 ρ)
  jyUV:Tendsto (staticBulkJy F C) (𝓝[>](0:ℝ)) (𝓝 jy)

lemma physical_k_ne (F:ExtremePhysicalFamily):F.k≠0:=by
  intro H
  have E:=F.k_sq
  rw [H,zero_pow (by norm_num:2≠0)] at E
  exact (neg_ne_zero.mpr (ofReal_ne_zero.mpr F.Kpos.ne')) E.symm

theorem static_actual_bulkUV_rotate (F:ExtremePhysicalFamily) {C:ℝ→Pair} {x y ρ jy:ℂ}
    (A:ActualStaticBulkUV F C x y ρ jy) (c b:ℂ):
    ActualStaticBulkUV F (fun u=>rotate c (-b) (C u))
      (c*x+b*jy/F.k) (c*y-b*ρ/F.k) (c*ρ+b*F.k*y) (c*jy-b*F.k*x):=by
  have k0:=physical_k_ne F
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μ0.ne'
  have H:∀u:ℝ,rho (rotate c (-b) (C u))=c*rho (C u)+b*magnetic (C u)∧
      magnetic (rotate c (-b) (C u))=c*magnetic (C u)-b*rho (C u)∧
      Ex (rotate c (-b) (C u))=c*Ex (C u)+b*Jy (C u)∧
      Jy (rotate c (-b) (C u))=c*Jy (C u)-b*Ex (C u):=by
    intro u
    obtain ⟨a,d,e,_,_,j⟩:=boundary_rotation c (-b) (C u)
    exact ⟨by rw [a];ring,by rw [d];ring,by rw [e];ring,by rw [j];ring⟩
  constructor
  · apply ((A.atUV.const_mul c).add ((A.jyUV.const_mul b).div_const F.k)).congr'
    filter_upwards [] with u
    unfold staticBulkAt staticBulkJy
    rw [(H u).2.2.1]
    ring
  · apply ((A.ayUV.const_mul c).sub ((A.rhoUV.const_mul b).div_const F.k)).congr'
    filter_upwards [] with u
    unfold staticBulkAy staticBulkRho
    rw [(H u).2.1]
    ring
  · apply ((A.rhoUV.const_mul c).add (A.ayUV.const_mul (b*F.k))).congr'
    filter_upwards [] with u
    unfold staticBulkRho staticBulkAy
    rw [(H u).1]
    field_simp [k0,n0] <;>ring
  · apply ((A.jyUV.const_mul c).sub (A.atUV.const_mul (b*F.k))).congr'
    filter_upwards [] with u
    unfold staticBulkJy staticBulkAt
    rw [(H u).2.2.2]
    field_simp [k0,n0] <;>ring

theorem combined_actual_static_bulkUV (F:ExtremePhysicalFamily)
    {ψ ψd v vd Y P A Q:ℝ→ℂ} {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    (Z:ActualEFComponentJets (extremeEFInput F 0 ψ ψd v vd) D DD)
    (M:StaticMixedPair ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) Y P A Q)
    (T:ActualAxialEFJets (F.μ*F.q) (2*F.μ) 0 Y (staticAxialSlope P) A E EE)
    {x ρ:ℂ}
    (X:Tendsto (actualScaledStaticAt F ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 x))
    (R:Tendsto (actualScaledLongDensity F 0 ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 ρ)):
    ActualStaticBulkUV F
      (combinedPhysicalPair F 0 ψ ψd v vd D (2*F.μ) Y (staticAxialSlope P) A E)
      x (A 0/2) ρ (Q 0/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)*Y 0):=by
  let k:=F.μ*F.q
  have hk:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μ0.ne'
  have k0:=physical_k_ne F
  have ke:F.k=I*(k:ℂ):=by unfold ExtremePhysicalFamily.k k;push_cast;ring
  obtain ⟨AyL,JyL⟩:=actual_scaled_static_axial_UV F.μ0.ne' F.μsq hk M
  have J0:=static_axial_EF_jets (n:=2*F.μ) hk M
  have Pv:=static_ef_maxwell_on F L
  refine ⟨?_,?_,?_,?_⟩
  · apply X.congr'
    filter_upwards [] with u
    unfold staticBulkAt actualScaledStaticAt Ex combinedPhysicalPair combinedPair combinedPotential fieldOfModePotential
    dsimp only
    field_simp [n0,k0] <;>ring
  · apply AyL.congr'
    filter_upwards [] with u
    unfold staticBulkAy actualScaledStaticAy magnetic combinedPhysicalPair combinedPair combinedPotential fieldOfModePotential
    dsimp only
    field_simp [n0,k0] <;>ring
  · apply R.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold staticBulkRho actualScaledLongDensity rho combinedPhysicalPair
    change _= -entry (combinedPair 3 (f 3 u:ℂ) 0 F.k _ _ _ _).J 0 1/(F.μ:ℂ)
    rw [combined_density_matrix,physical_polar_density_jet_eq F 0 Z Pv U,axial_odd_density_components]
    simp [axialOddDensityMatrix]
  · apply JyL.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    have d:(E u).gaugeY=(staticAxialEFFirst k (2*F.μ) Y P A Q u).gaugeY:=
      (T.gaugeD u U 3).unique (J0.gaugeD u U 3)
    unfold staticBulkJy actualScaledAxialCurrent Jy combinedPhysicalPair
    change _=entry (combinedPair 3 (f 3 u:ℂ) 0 F.k _ _ _ _).J 1 3/(F.μ:ℂ)
    rw [combined_density_matrix,ef_density_components,ke,axial_odd_density_components,axial_odd_density_components]
    simp [efDensityMatrix,axialOddDensityMatrix,d,k]

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
