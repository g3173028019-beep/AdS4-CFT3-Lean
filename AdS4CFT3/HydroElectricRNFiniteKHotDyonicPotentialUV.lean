import AdS4CFT3.HydroElectricRNFiniteKHotPolarScaledUV
import AdS4CFT3.HydroElectricRNFiniteKHotAxialScaledUV
import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkLabTrace
/-!
# Finite-temperature true lab potential coordinates at every frequency

For k≠0 the actual local A_x=0 representative supplies
both scalar/vector potentials by dividing the appropriate
lower two-form entries by ik, with no division by s. The
UV density and transverse current are the same true rotated
Maxwell displacement. This charts static and dynamic fields
uniformly; the original closed horizon proof is unchanged.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Real Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

def hotBulkAt (F:PhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=Ex (C u)/(F.μ:ℂ)/F.spatialWave
def hotBulkAy (F:PhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=magnetic (C u)/(F.μ:ℂ)/F.spatialWave
def hotBulkRho (F:PhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=rho (C u)/(F.μ:ℂ)
def hotBulkJy (F:PhysicalFamily) (C:ℝ→Pair) (u:ℝ):ℂ:=Jy (C u)/(F.μ:ℂ)
structure ActualHotPotentialUV (F:PhysicalFamily) (C:ℝ→Pair) (atLab ay ρ jy:ℂ):Prop where
  atUV:Tendsto (hotBulkAt F C) (𝓝[>](0:ℝ)) (𝓝 atLab)
  ayUV:Tendsto (hotBulkAy F C) (𝓝[>](0:ℝ)) (𝓝 ay)
  rhoUV:Tendsto (hotBulkRho F C) (𝓝[>](0:ℝ)) (𝓝 ρ)
  jyUV:Tendsto (hotBulkJy F C) (𝓝[>](0:ℝ)) (𝓝 jy)

theorem actual_hot_potentialUV_rotate (F:PhysicalFamily) {C:ℝ→Pair} {x y ρ jy:ℂ}
    (A:ActualHotPotentialUV F C x y ρ jy) (c b:ℂ):
    ActualHotPotentialUV F (fun u=>rotate c (-b) (C u))
      (c*x+b*jy/F.spatialWave) (c*y-b*ρ/F.spatialWave) (c*ρ+b*F.spatialWave*y) (c*jy-b*F.spatialWave*x):=by
  have k0:=physical_hot_wave_ne F
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have H:∀u:ℝ,rho (rotate c (-b) (C u))=c*rho (C u)+b*magnetic (C u)∧
      magnetic (rotate c (-b) (C u))=c*magnetic (C u)-b*rho (C u)∧
      Ex (rotate c (-b) (C u))=c*Ex (C u)+b*Jy (C u)∧
      Jy (rotate c (-b) (C u))=c*Jy (C u)-b*Ex (C u):=by
    intro u
    obtain ⟨a,d,e,_,_,j⟩:=boundary_rotation c (-b) (C u)
    exact ⟨by rw [a];ring,by rw [d];ring,by rw [e];ring,by rw [j];ring⟩
  constructor
  · apply ((A.atUV.const_mul c).add ((A.jyUV.const_mul b).div_const F.spatialWave)).congr'
    filter_upwards [] with u
    unfold hotBulkAt hotBulkJy
    rw [(H u).2.2.1]
    ring
  · apply ((A.ayUV.const_mul c).sub ((A.rhoUV.const_mul b).div_const F.spatialWave)).congr'
    filter_upwards [] with u
    unfold hotBulkAy hotBulkRho
    rw [(H u).2.1]
    ring
  · apply ((A.rhoUV.const_mul c).add (A.ayUV.const_mul (b*F.spatialWave))).congr'
    filter_upwards [] with u
    unfold hotBulkRho hotBulkAy
    rw [(H u).1]
    field_simp [k0,n0] <;>ring
  · apply ((A.jyUV.const_mul c).sub (A.atUV.const_mul (b*F.spatialWave))).congr'
    filter_upwards [] with u
    unfold hotBulkJy hotBulkAt
    rw [(H u).2.2.2]
    field_simp [k0,n0] <;>ring

theorem actual_hot_potentialUV_combined (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight)
    {ψ ψd v vd Y DY A DA:ℝ→ℂ} {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents}
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (P:ClosedPolarJets (physicalEFInput F s ψ ψd v vd).output D DD)
    (M:MixedEF F.a ((F.μ*F.q)^2) ((F.μ*F.q)*(2*F.μ)) s Y DY A DA)
    (T:ClosedAxialJets (hotAxialPhysicalEF F.a (F.μ*F.q) (2*F.μ) s Y DY A) E EE)
    {h z:ℂ} {Q:MetricSources} {N:NormalCoefficients} (UV:CoupledUV F.a F.K F.μ s h z Q N ψ ψd v vd):
    ActualHotPotentialUV F (hotCombinedPair F s ψ ψd v vd D (2*F.μ) Y DY A E)
      (z/(F.K:ℂ)) (A 0/2) (-hotChargeReadout F Q N)
      (canonical s A DA/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)*Y 0):=by
  have k0:=physical_hot_wave_ne F
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  have ke:=physical_hot_wave F
  obtain ⟨X,_,R⟩:=actual_hot_scaled_longitudinal_UV F S L UV
  obtain ⟨_,JyL⟩:=actual_hot_scaled_axial_UV F.μpos.ne' (rfl:F.μ^2=F.a) M T
  have Pm:=actual_ef_maxwell_on F S L
  refine ⟨?_,?_,?_,?_⟩
  · have H:=X.div_const F.spatialWave
    rw [show F.spatialWave*z/(F.K:ℂ)/F.spatialWave=z/(F.K:ℂ) by field_simp [k0]] at H
    apply H.congr'
    filter_upwards [] with u
    unfold hotBulkAt hotScaledLongElectric Ex hotCombinedPair combinedPair combinedPotential fieldOfModePotential
    ring
  · have H: Tendsto (fun u=>A u/2) (𝓝[>](0:ℝ)) (𝓝 (A 0/2)):=
      (axial_static_uv_cont (M.photonC.mono Ico_subset_Icc_self)).div_const 2
    apply H.congr'
    filter_upwards [] with u
    unfold hotBulkAy magnetic hotCombinedPair combinedPair combinedPotential fieldOfModePotential hotAxialPhysicalEF
    dsimp only
    push_cast
    field_simp [k0,n0] <;>ring
  · apply R.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    unfold hotBulkRho hotScaledLongDensity rho hotCombinedPair
    change _= -entry (combinedPair (F.a:ℂ) (f F.a u:ℂ) s F.spatialWave _ _ _ _).J 0 1/(F.μ:ℂ)
    rw [combined_density_matrix,hot_polar_density_jet_eq F s P Pm U,axial_odd_density_components]
    simp [axialOddDensityMatrix]
  · apply JyL.congr'
    filter_upwards [] with u
    unfold hotBulkJy hotScaledAxialCurrent Jy hotCombinedPair
    change _=entry (combinedPair (F.a:ℂ) (f F.a u:ℂ) s F.spatialWave _ _ _ _).J 1 3/(F.μ:ℂ)
    rw [combined_density_matrix,ef_density_components,ke]
    simp [efDensityMatrix,PhysicalFamily.a]

/-- Maxwell and Bianchi on the same rotated pair imply the
actual normalized electric field and longitudinal current
traces directly, even at s=0 (no division by frequency). -/
theorem hot_potentialUV_electric_current (F:PhysicalFamily) {s:ℂ} {C CD:ℝ→Pair}
    (M:ActualMaxwellBianchiOn s F.spatialWave C CD) {x y ρ jy:ℂ}
    (U:ActualHotPotentialUV F C x y ρ jy):
    ActualScaledLabUV F.μ C (F.spatialWave*x) (-s*y) (-s/F.spatialWave*ρ) jy:=by
  have k0:=physical_hot_wave_ne F
  have n0:(F.μ:ℂ)≠0:=ofReal_ne_zero.mpr F.μpos.ne'
  refine ⟨?_,?_,?_,U.jyUV⟩
  · apply (U.atUV.const_mul F.spatialWave).congr'
    filter_upwards [] with u
    unfold hotBulkAt scaledBulkEx
    field_simp [k0]
  · apply (U.ayUV.const_mul (-s)).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u H
    have E:s*(C u).F.xy-F.spatialWave*(C u).F.vy=0:=(M.Bianchi u H).vzy
    unfold hotBulkAy scaledBulkEy Ey magnetic
    field_simp [k0,n0]
    linear_combination (norm:=ring) -E
  · apply (U.rhoUV.const_mul (-s/F.spatialWave)).congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u H
    have E:s*(C u).J.vu-F.spatialWave*(C u).J.ux=0:=by
      simpa [divMode,entry,sub_eq_add_neg] using M.Maxwell u H 1
    unfold hotBulkRho scaledBulkJx rho Jx
    field_simp [k0,n0]
    linear_combination (norm:=ring) E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
