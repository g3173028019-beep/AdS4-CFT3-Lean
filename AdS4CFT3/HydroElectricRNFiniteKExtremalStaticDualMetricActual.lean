import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticLabPotentialGraph
import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticAxialUVCubic
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicMetricGraph
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticScaledUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialStaticScaledUV
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialScaledMatrix
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEFDirect
/-!
# Genuine full static extremal dyonic physical source graph

Use actual static polar Robin and transverse Dirichlet
solutions, including the genuine low-power decaying
throat branch. Two independent metric invariants and two
laboratory gauge potentials determine the original
physical fields through the nonsingular static Hodge map.
Both normal response rows retain their actual Ward/contact
terms and true transverse integrated cubic stress data.
Physical common μ normalization uses A₀=2y and
Z=G_YA/2−μ/k, not the uncalibrated canonical coefficient.
This is a static gauge-potential graph, not an undefined
zero-frequency electric admittance.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

def extStaticL (R:Readout):ℂ:=R.densityElectric
def extStaticV (F:ExtremePhysicalFamily) (R:Readout):ℂ:=
  -R.densityMetric+3/(2*(F.μ:ℂ)*(F.K:ℂ))
def extStaticW (F:ExtremePhysicalFamily) (R:Readout):ℂ:=(F.K:ℂ)*R.energyElectric
def extStaticT (R:Readout):ℂ:=R.energyMetric
def extStaticElectricDrive (x:ℂ):ElectricSources:=⟨x,0⟩

lemma actual_static_electric_drive (F:ExtremePhysicalFamily) (x:ℂ):
    F.z 0 (extStaticElectricDrive x)=(F.K:ℂ)*x:=by
  unfold ExtremePhysicalFamily.z invElectric extStaticElectricDrive
  simp [F.K_eq,ExtremePhysicalFamily.w]
  ring

structure ActualStaticDualLongitudinal (F:ExtremePhysicalFamily) (R:Readout) (h x:ℂ):Prop where
  profile:∃ψ ψd v vd:ℝ→ℂ,
    let M:=metricDrivenSource F h
    let G:=extStaticElectricDrive x
    let P:=F.normalFromPair 0 M G ψ v
    StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd∧
      CoupledUV 3 F.K F.μ 0 h ((F.K:ℂ)*x) M P ψ ψd v vd∧
      UVWard 3 F.q (F.w 0) M G P∧
      ExtremeEFDirectOn F 0 ψ ψd v vd∧
      Tendsto (actualScaledStaticAt F ψ ψd v vd) (𝓝[>](0:ℝ)) (𝓝 x)∧
      Tendsto (actualScaledLongDensity F 0 ψ ψd v vd) (𝓝[>](0:ℝ))
        (𝓝 (-(F.K:ℂ)*extStaticL R*x+extStaticV F R*h))∧
      extremalEnergyReadout M P=extStaticW F R*x+extStaticT R*h

theorem actual_ext_static_dual_longitudinal_of_matrix (F:ExtremePhysicalFamily) (R:Readout)
    (E:∀h z:ℂ,∀M:MetricSources,∀N:NormalCoefficients,∀ψ ψd v vd:ℝ→ℂ,
      StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd→
      CoupledUV 3 F.K F.μ 0 h z M N ψ ψd v vd→
      extremalEnergyReadout M N=R.energy h z∧
      extremalChargeReadout F.K F.μ M N=R.charge h z-3/(2*(F.μ:ℂ)*(F.K:ℂ))*h)
    (h x:ℂ):ActualStaticDualLongitudinal F R h x:=by
  let M:=metricDrivenSource F h
  let G:=extStaticElectricDrive x
  obtain ⟨ψ,ψd,v,vd,A,B,W,_,_⟩:=F.actual_static_coupled M G
  rw [metric_drive_actual_h,actual_static_electric_drive] at B
  obtain ⟨energy,charge⟩:=E h ((F.K:ℂ)*x) M _ ψ ψd v vd A B
  obtain ⟨T,Q⟩:=actual_scaled_static_longitudinal_UV F A B
  have K0:(F.K:ℂ)≠0:=ofReal_ne_zero.mpr F.Kpos.ne'
  have t:(F.K:ℂ)*x/(F.K:ℂ)=x:=by field_simp [K0]
  rw [t] at T
  have q: -extremalChargeReadout F.K F.μ M (F.normalFromPair 0 M G ψ v)=
      -(F.K:ℂ)*extStaticL R*x+extStaticV F R*h:=by
    rw [charge]
    unfold extStaticL extStaticV Readout.charge
    ring
  rw [q] at Q
  refine ⟨ψ,ψd,v,vd,A,B,W,actual_static_ef_direct_on F A,T,Q,?_⟩
  rw [energy]
  unfold extStaticW extStaticT Readout.energy
  ring

structure ActualStaticDualTransverse (μ k:ℝ) (GYY GYA GAA g y:ℂ):Prop where
  fields:∃Y P A Q:ℝ→ℂ,
    StaticMixedPair (k^2) (k*(2*μ)) Y P A Q∧Y 0=g∧A 0=2*y∧
      ActualStaticAxialEFCovariant k (2*μ) Y P A Q∧
      AxialMetric 3 k (2*μ) 0 (staticAxialTime k Y P) (staticAxialSpace 0)
        A (timeSlope k (2*μ) Y A) (spaceSlope 3 0 Y) Q∧
      staticAxialTime k Y P 0=g/(k:ℂ)∧
      P 0=GYY*g+2*GYA*y∧Q 0=GYA*g+2*GAA*y∧
      Tendsto (actualScaledStaticAy μ k Y P A) (𝓝[>](0:ℝ)) (𝓝 y)∧
      Tendsto (actualScaledAxialCurrent μ k 0 Y (staticAxialSlope P) A
        (staticAxialEFFirst k (2*μ) Y P A Q)) (𝓝[>](0:ℝ))
        (𝓝 (GAA*y+scaledMetricCurrent μ k GYA*g))∧
      Tendsto (fun u:ℝ=>(staticAxialTime k Y P u-staticAxialTime k Y P 0+
        (k:ℂ)*g*(u:ℂ)^2/2)/(u:ℂ)^3) (𝓝[>](0:ℝ))
        (𝓝 ((-(k:ℂ)*(GYY*g+2*GYA*y)+(2*μ:ℝ)*(2*y))/3))

theorem actual_ext_static_dual_transverse_of_matrix {μ k:ℝ} (μ0:μ≠0) (μ2:μ^2=3) (hk:k≠0)
    {GYY GYA GAA:ℂ}
    (R:∀Y P A Q:ℝ→ℂ,StaticMixedPair (k^2) (k*(2*μ)) Y P A Q→
      P 0=GYY*Y 0+GYA*A 0∧Q 0=GYA*Y 0+GAA*A 0)
    (g y:ℂ):ActualStaticDualTransverse μ k GYY GYA GAA g y:=by
  have ch:(2*μ)^2=12:=by nlinarith
  obtain ⟨Y,P,A,Q,B,Y0,A0,DY,DA,M,T,X,G,C,_⟩:=
    actual_extremal_static_axial_EF_exterior hk ch (g/(k:ℂ)) 0 (2*y)
  have y0:Y 0=g:=by rw [Y0];field_simp [ofReal_ne_zero.mpr hk]
  obtain ⟨P0,Q0⟩:=R Y P A Q B
  rw [y0,A0] at P0 Q0
  have P':P 0=GYY*g+2*GYA*y:=by rw [P0];ring
  have Q':Q 0=GYA*g+2*GAA*y:=by rw [Q0];ring
  obtain ⟨_,Cubic⟩:=ext_static_axial_actual_UV_normal hk ch B
  rw [y0,P',A0] at Cubic
  obtain ⟨U,V⟩:=actual_scaled_static_axial_UV μ0 μ2 hk B
  rw [A0,show 2*y/2=y by ring] at U
  rw [Q',y0] at V
  have e:(GYA*g+2*GAA*y)/2-(μ:ℂ)/(k:ℂ)*g=
    GAA*y+scaledMetricCurrent μ k GYA*g:=by unfold scaledMetricCurrent;ring
  rw [e] at V
  exact ⟨Y,P,A,Q,B,y0,A0,C,M,T,P',Q',U,V,Cubic⟩

theorem actual_extremal_static_dual_all_angle (F:ExtremePhysicalFamily):
    ∃R:Readout,∃GYY GYA GAA:ℂ,
      (extStaticL R).re<0∧(extStaticL R).im=0∧GAA.re<0∧GAA.im=0∧
      ∀c b:ℝ,c^2+b^2=1→∀h g atLab ay:ℂ,
        let k:=F.μ*F.q
        let l:=extStaticL R
        let v:=extStaticV F R
        let w:=extStaticW F R
        let t:=extStaticT R
        let Z:=scaledMetricCurrent F.μ k GYA
        let x:=extStaticOrigAt k l GAA v Z c b h g atLab ay
        let y:=extStaticOrigAy k l GAA v Z c b h g atLab ay
        ActualStaticDualLongitudinal F R h x∧
        ActualStaticDualTransverse F.μ k GYY GYA GAA g y∧
        labDen l GAA c b≠0∧
        (c:ℂ)*x+(b:ℂ)*(GAA*y+Z*g)/(I*(k:ℂ))=atLab∧
        (c:ℂ)*y+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x=ay+(b:ℂ)*v/(I*(k:ℂ))*h∧
        (c:ℂ)*(-(k^2:ℝ)*l*x+v*h)+(b:ℂ)*I*(k:ℂ)*y=extStaticLabDensity k l GAA v Z c b h g atLab ay∧
        (c:ℂ)*(GAA*y+Z*g)-(b:ℂ)*I*(k:ℂ)*x=extStaticLabCurrent k l GAA v Z c b h g atLab ay∧
        w*x+t*h=extStaticLabEnergy k l GAA v Z w t c b h g atLab ay∧
        GYY*g+(2*GYA)*y=extStaticLabShear k l GAA v Z GYY (2*GYA) c b h g atLab ay∧
        (∀x' y':ℂ,(c:ℂ)*x'+(b:ℂ)*(GAA*y'+Z*g)/(I*(k:ℂ))=atLab→
          (c:ℂ)*y'+(b:ℂ)*(k^2:ℝ)*l/(I*(k:ℂ))*x'=ay+(b:ℂ)*v/(I*(k:ℂ))*h→x'=x∧y'=y):=by
  let k:=F.μ*F.q
  let n:=2*F.μ
  have hk:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have n2:n^2=12:=by dsimp [n];nlinarith [F.μsq]
  have cm:(k*n)^2=4*3*F.K:=by change (k*n)^2=4*3*k^2;rw [mul_pow,n2];ring
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) F.Kpos.le
  obtain ⟨Y,D,P,_,A,ys,_,_,_⟩:=actual_unique_static_polar_outer F.Kpos rp
    (ExtremeOuter.lp_pos F.Kpos) (ExtremeOuter.lp_mass F.Kpos) 1
  obtain ⟨X,E,Q,_,B,xs,_,_,_⟩:=actual_unique_static_polar_outer F.Kpos rm
    (ExtremeOuter.lm_pos F.Kpos) (ExtremeOuter.lm_mass F.Kpos) 1
  let R:=Longitudinal.response 3 (F.K:ℂ) (F.μ:ℂ) (rootP 3 F.K:ℂ) (rootM 3 F.K:ℂ) (Y 0) (X 0)
  have H:=actual_static_longitudinal_matrix_of_masters F.Kpos F.μ0.ne' A ys B xs
  obtain ⟨l0,li⟩:=ext_static_density_entry_negative (ν:=F.μ) F.Kpos A ys B xs
  obtain ⟨ap,am,ar,br,_,_,J⟩:=actual_static_axial_response_matrix F.Kpos cm
  let GYY:=extResponseYY F.K ap am
  let GYA:=extResponseYA F.K (k*n) ap am
  let GAA:=extResponseAA F.K ap am
  obtain ⟨u0,ui⟩:=ext_static_transverse_entry_negative F.Kpos cm ar br J
  refine ⟨R,GYY,GYA,GAA,l0,li,u0,ui,?_⟩
  intro c b angle h g atLab ay
  let l:=extStaticL R
  let v:=extStaticV F R
  let w:=extStaticW F R
  let t:=extStaticT R
  let Z:=scaledMetricCurrent F.μ k GYA
  let x:=extStaticOrigAt k l GAA v Z c b h g atLab ay
  let y:=extStaticOrigAy k l GAA v Z c b h g atLab ay
  have det:=ext_static_labDen_nonzero l0 li u0 ui angle
  obtain ⟨sourcet,sourcey⟩:=ext_static_potential_source_inverse (v:=v) (z:=Z) hk det h g atLab ay
  obtain ⟨denρ,cur,energy,shear⟩:=ext_static_dual_normal_readout (v:=v) (z:=Z)
    (w:=w) (t:=t) (m:=GYY) (n:=2*GYA) hk det angle h g atLab ay
  have L:ActualStaticDualLongitudinal F R h x:=actual_ext_static_dual_longitudinal_of_matrix F R H h x
  have T:ActualStaticDualTransverse F.μ k GYY GYA GAA g y:=
    actual_ext_static_dual_transverse_of_matrix F.μ0.ne' F.μsq hk J g y
  exact ⟨L,T,det,sourcet,sourcey,denρ,cur,energy,shear,
    fun x' y' X Y=>ext_static_potential_source_unique hk det X Y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
