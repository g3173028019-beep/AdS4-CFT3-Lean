import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicUV
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousOpticalPassivity
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicPhysicalPassivity
/-!
# Genuine homogeneous dyonic optical response for arbitrary metric/electric drives

The actual isotropic electric representative has a unique
ingoing optical master and strict positive-real σ on the
nonzero closed-causal domain. The source inversion is now
at k=0, not a limit of the singular finite-k basis. At any
real unit magnetic angle, arbitrary two metric and two
laboratory electric sources generate the same actual closed
covariant magnetic bulk solution and its true normalized UV
currents and cubic normal metric coefficients.
-/
noncomputable section
set_option maxHeartbeats 600000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar.ComponentCompat Polar.ComponentCompat.Homogeneous ExtremalAxial ExtremalLab DyonicBulk

theorem homogeneous_unit_optical {a:ℝ} {s:ℂ} (ha:0≤a) (h3:a≤3) (S:0≤s.re) (s0:s≠0):
    ∃L D:ℝ→ℂ,RegularEF a 0 0 s L D∧L 0=1∧
      ∀Y DY:ℝ→ℂ,RegularEF a 0 0 s Y DY→Y 0=1→EqOn Y L (Icc 0 1):=by
  rcases h3.lt_or_eq with h|h
  · exact actual_homogeneous_optical ha h S 1
  · subst a;exact axial_extremal_complete_dirichlet (by norm_num) homogeneous_optical_root S s0 1

structure ActualHomogeneousLabOptical (a μ:ℝ) (s:ℂ) (c b:ℝ) (σ Bx By x y ex ey jx jy:ℂ):Prop where
  fields:∃Lx Dx Ly Dy:ℝ→ℂ,RegularEF a 0 0 s Lx Dx∧RegularEF a 0 0 s Ly Dy∧
    Lx 0=(μ:ℂ)*x/(-s)∧Ly 0=(μ:ℂ)*y/(-s)∧
    canonical s Lx Dx=(μ:ℂ)*σ*x∧canonical s Ly Dy=(μ:ℂ)*σ*y∧
    ActualHomogeneousDyonicClosed a s (c:ℂ) (-(b:ℂ)) Bx By Lx Dx Ly Dy∧
    ActualScaledLabUV μ (fun u=>rotate (c:ℂ) (-(b:ℂ)) (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy u)) ex ey jx jy∧
    Tendsto (fun u:ℝ=>(vectorB Lx Bx u-Bx)/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 (4/3*((μ:ℂ)*x/(-s))))∧
    Tendsto (fun u:ℝ=>(vectorB Ly By u-By)/(u:ℂ)^3) (𝓝[>](0:ℝ)) (𝓝 (4/3*((μ:ℂ)*y/(-s))))

theorem actual_homogeneous_lab_optical {a μ:ℝ} (ha:0<a) (h3:a≤3) (μ0:0<μ) (μa:μ^2=a)
    {s:ℂ} (S:0≤s.re) (s0:s≠0):
    ∃σ:ℂ,0<σ.re∧∀c b:ℝ,c^2+b^2=1→∀Bx By ex ey:ℂ,
      let V:=-(μ:ℂ)
      let x:=dualMetricOrigX σ σ V V c b Bx By ex ey
      let y:=dualMetricOrigY σ σ V V c b Bx By ex ey
      let D:=labDen σ σ c b
      D≠0∧
      ActualHomogeneousLabOptical a μ s c b σ Bx By x y ex ey
        (σ/D*ex+labHall σ σ c b*ey+(c:ℂ)*V/D*Bx-(b:ℂ)*σ*V/D*By)
        (σ/D*ey-labHall σ σ c b*ex+(b:ℂ)*σ*V/D*Bx+(c:ℂ)*V/D*By)∧
      (∀x' y':ℂ,(c:ℂ)*x'+(b:ℂ)*(σ*y'+V*By)=ex→(c:ℂ)*y'-(b:ℂ)*(σ*x'+V*Bx)=ey→x'=x∧y'=y):=by
  obtain ⟨L,LD,R,L0,_⟩:=homogeneous_unit_optical ha.le h3 S s0
  let σ:=canonical s L LD/(-s)
  have sp:0<σ.re:=actual_homogeneous_optical_positive_real ha h3 S s0 R L0
  refine ⟨σ,sp,?_⟩
  intro c b angle Bx By ex ey
  let V:=-(μ:ℂ)
  let x:=dualMetricOrigX σ σ V V c b Bx By ex ey
  let y:=dualMetricOrigY σ σ V V c b Bx By ex ey
  have d:=ext_lab_den_nonzero sp sp angle
  obtain ⟨X,Y,J,K,_,_⟩:=dual_metric_lab_source_graph (V:=V) (Z:=V) (W:=0) (T:=0) (M:=0) (N:=0) angle d Bx By ex ey
  let r:ℂ:=(μ:ℂ)*x/(-s)
  let t:ℂ:=(μ:ℂ)*y/(-s)
  let Lx:=fun u=>r*L u
  let Dx:=fun u=>r*LD u
  let Ly:=fun u=>t*L u
  let Dy:=fun u=>t*LD u
  have CX:RegularEF a 0 0 s Lx Dx:=R.scale r
  have CY:RegularEF a 0 0 s Ly Dy:=R.scale t
  have ax:Lx 0=r:=by unfold Lx;rw [L0,mul_one]
  have ay:Ly 0=t:=by unfold Ly;rw [L0,mul_one]
  have gx:canonical s Lx Dx=(μ:ℂ)*σ*x:=by unfold Lx Dx r σ canonical;ring
  have gy:canonical s Ly Dy=(μ:ℂ)*σ*y:=by unfold Ly Dy t σ canonical;ring
  have m0:(μ:ℂ)≠0:=ofReal_ne_zero.mpr μ0.ne'
  have H:(c:ℂ)^2+(-(b:ℂ))^2=1:=by
    have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
    rw [neg_sq,E]
  have F:=actual_homogeneous_dyonic_closed ha h3 S s0 H CX CY Bx By
  have U:=actual_homogeneous_scaled_UV μ0.ne' μa CX CY Bx By
  rw [ax,ay,gx,gy] at U
  have rx:-s*r/(μ:ℂ)=x:=by unfold r;field_simp [s0,m0] <;>ring
  have ry:-s*t/(μ:ℂ)=y:=by unfold t;field_simp [s0,m0] <;>ring
  have jx:(μ:ℂ)*σ*x/(μ:ℂ)-(μ:ℂ)*Bx=σ*x+V*Bx:=by unfold V;field_simp [m0] <;>ring
  have jy:(μ:ℂ)*σ*y/(μ:ℂ)-(μ:ℂ)*By=σ*y+V*By:=by unfold V;field_simp [m0] <;>ring
  rw [rx,ry,jx,jy] at U
  have A:=actual_scaled_labUV_rotate U (c:ℂ) (b:ℂ)
  rw [X,Y,J,K] at A
  obtain ⟨BxN,ByN⟩:=actual_homogeneous_metric_UV CX CY Bx By
  rw [ax] at BxN
  rw [ay] at ByN
  exact ⟨d,⟨Lx,Dx,Ly,Dy,CX,CY,ax,ay,gx,gy,F,A,BxN,ByN⟩,fun x' y' X' Y'=>dual_metric_lab_unique d Bx By ex ey x' y' X' Y'⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
