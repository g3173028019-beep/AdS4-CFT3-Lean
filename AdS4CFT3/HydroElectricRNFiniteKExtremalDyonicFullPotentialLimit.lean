import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicPotentialFrequencyBridge
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicEuclideanResidues
import AdS4CFT3.HydroElectricRNFiniteKExtremalStaticDualMetricActual
/-!
# Full physical potential-coordinate Euclidean normal response limit

Both genuine positive-Euclidean master families already
converge to the genuine static decaying branches. In the
common covariant normalization, all eight coefficients
of the two-metric/two-potential graph have their true
static limits. The strictly nonzero static determinant
then permits the exact source inversion and both current
and both normal stress rows to pass to the limit. This
uses finite nonzero momentum and the positive Euclidean
ray; it does not interchange retarded complex-axis limits.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

theorem ext_full_potential_chart_limit {k:ℝ} {l u v z w t p n:ℝ→ℂ}
    {L U V Z W T P N:ℂ} {c b:ℝ}
    (Ll:Tendsto l (𝓝[>](0:ℝ)) (𝓝 L)) (Lu:Tendsto u (𝓝[>](0:ℝ)) (𝓝 U))
    (Lv:Tendsto v (𝓝[>](0:ℝ)) (𝓝 V)) (Lz:Tendsto z (𝓝[>](0:ℝ)) (𝓝 Z))
    (Lw:Tendsto w (𝓝[>](0:ℝ)) (𝓝 W)) (Lt:Tendsto t (𝓝[>](0:ℝ)) (𝓝 T))
    (Lp:Tendsto p (𝓝[>](0:ℝ)) (𝓝 P)) (Ln:Tendsto n (𝓝[>](0:ℝ)) (𝓝 N))
    (D:labDen L U c b≠0) (h g atLab ay:ℂ):
    let x:=fun r:ℝ=>extStaticOrigAt k (l r) (u r) (v r) (z r) c b h g atLab ay
    let y:=fun r:ℝ=>extStaticOrigAy k (l r) (u r) (v r) (z r) c b h g atLab ay
    let X:=extStaticOrigAt k L U V Z c b h g atLab ay
    let Y:=extStaticOrigAy k L U V Z c b h g atLab ay
    Tendsto x (𝓝[>](0:ℝ)) (𝓝 X)∧Tendsto y (𝓝[>](0:ℝ)) (𝓝 Y)∧
    Tendsto (fun r=>(c:ℂ)*(-(k^2:ℝ)*l r*x r+v r*h)+(b:ℂ)*I*(k:ℂ)*y r)
      (𝓝[>](0:ℝ)) (𝓝 ((c:ℂ)*(-(k^2:ℝ)*L*X+V*h)+(b:ℂ)*I*(k:ℂ)*Y))∧
    Tendsto (fun r=>(c:ℂ)*(u r*y r+z r*g)-(b:ℂ)*I*(k:ℂ)*x r)
      (𝓝[>](0:ℝ)) (𝓝 ((c:ℂ)*(U*Y+Z*g)-(b:ℂ)*I*(k:ℂ)*X))∧
    Tendsto (fun r=>w r*x r+t r*h) (𝓝[>](0:ℝ)) (𝓝 (W*X+T*h))∧
    Tendsto (fun r=>p r*g+n r*y r) (𝓝[>](0:ℝ)) (𝓝 (P*g+N*Y)):=by
  let q:=I*(k:ℂ)
  have den:=ext_euclidean_den_limit (c:=c) (b:=b) Ll Lu
  have A:Tendsto (fun r=>extStaticMixA k (u r) b) (𝓝[>](0:ℝ)) (𝓝 (extStaticMixA k U b)):=
    (Lu.const_mul (b:ℂ)).div_const q
  have B:Tendsto (fun r=>extStaticMixB k (l r) b) (𝓝[>](0:ℝ)) (𝓝 (extStaticMixB k L b)):=
    (Ll.const_mul ((b:ℂ)*(k^2:ℝ))).div_const q
  have XX:Tendsto (fun r=>extStaticAtShift k (z r) b g atLab) (𝓝[>](0:ℝ))
      (𝓝 (extStaticAtShift k Z b g atLab)):=
    tendsto_const_nhds.sub (((Lz.const_mul (b:ℂ)).div_const q).mul_const g)
  have YY:Tendsto (fun r=>extStaticAyShift k (v r) b h ay) (𝓝[>](0:ℝ))
      (𝓝 (extStaticAyShift k V b h ay)):=
    (((Lv.const_mul (b:ℂ)).div_const q).mul_const h).const_add ay
  have x:=((XX.const_mul (c:ℂ)).sub (A.mul YY)).div den D
  have y:=((B.neg.mul XX).add (YY.const_mul (c:ℂ))).div den D
  exact ⟨x,y,(((((Ll.const_mul (-(k^2:ℝ):ℂ))).mul x).add (Lv.mul_const h)).const_mul (c:ℂ)).add
      (y.const_mul ((b:ℂ)*I*(k:ℂ))),
    (((Lu.mul y).add (Lz.mul_const g)).const_mul (c:ℂ)).sub (x.const_mul ((b:ℂ)*I*(k:ℂ))),
    (Lw.mul x).add (Lt.mul_const h),(Lp.mul_const g).add (Ln.mul y)⟩

theorem actual_extremal_full_potential_Euclidean_limit (F:ExtremePhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1)
    {Xp Ep Pp Xm Em Pm Zp Sp Qp Zm Sm Qm:ℝ→ℂ}
    (A:AxialStaticRegular F.K (rootP 3 F.K) Xp Ep Pp) (As:Xp 0=1)
    (B:AxialStaticRegular F.K (rootM 3 F.K) Xm Em Pm) (Bs:Xm 0=1)
    (C:StaticOuterRegular F.K (rootP 3 F.K) Zp Sp Qp)
    (Cs:Qp 0+((rootP 3 F.K/F.K:ℝ):ℂ)*Zp 0=1)
    (T:StaticOuterRegular F.K (rootM 3 F.K) Zm Sm Qm)
    (Ts:Qm 0+((rootM 3 F.K/F.K:ℝ):ℂ)*Zm 0=1)
    {Yp Dp Ym Dm Up Jp Um Jm:ℝ→ℝ→ℂ}
    (Ap:∀r:ℝ,0<r→RegularEF 3 F.K (rootP 3 F.K) (r:ℂ) (Yp r) (Dp r)∧Yp r 0=1)
    (Am:∀r:ℝ,0<r→RegularEF 3 F.K (rootM 3 F.K) (r:ℂ) (Ym r) (Dm r)∧Ym r 0=1)
    (P:∀r:ℝ,0<r→Regular 3 F.K (rootP 3 F.K) (r:ℂ) (Up r) (Jp r)∧robin F.K (rootP 3 F.K) (r:ℂ) (Up r) (Jp r)=1)
    (M:∀r:ℝ,0<r→Regular 3 F.K (rootM 3 F.K) (r:ℂ) (Um r) (Jm r)∧robin F.K (rootM 3 F.K) (r:ℂ) (Um r) (Jm r)=1)
    (h g atLab ay:ℂ):
    let k:=F.μ*F.q
    let m:=k*(2*F.μ)
    let Rp:=fun r:ℝ=>Longitudinal.response 3 (F.K:ℂ) (F.μ:ℂ) (rootP 3 F.K:ℂ) (rootM 3 F.K:ℂ) (Up r 0) (Um r 0)
    let R:=Longitudinal.response 3 (F.K:ℂ) (F.μ:ℂ) (rootP 3 F.K:ℂ) (rootM 3 F.K:ℂ) (Zp 0) (Zm 0)
    let a:=fun r:ℝ=>canonical (r:ℂ) (Yp r) (Dp r)
    let d:=fun r:ℝ=>canonical (r:ℂ) (Ym r) (Dm r)
    let l:=fun r=>extStaticL (Rp r)
    let u:=fun r=>extResponseAA F.K (a r) (d r)
    let v:=fun r=>extStaticV F (Rp r)
    let z:=fun r=>scaledMetricCurrent F.μ k (extResponseYA F.K m (a r) (d r))
    let w:=fun r=>extStaticW F (Rp r)
    let t:=fun r=>extStaticT (Rp r)
    let p:=fun r=>extResponseYY F.K (a r) (d r)
    let n:=fun r=>2*extResponseYA F.K m (a r) (d r)
    let L:=extStaticL R
    let U:=extResponseAA F.K (Pp 0) (Pm 0)
    let V:=extStaticV F R
    let Z:=scaledMetricCurrent F.μ k (extResponseYA F.K m (Pp 0) (Pm 0))
    let W:=extStaticW F R
    let T0:=extStaticT R
    let P0:=extResponseYY F.K (Pp 0) (Pm 0)
    let N:=2*extResponseYA F.K m (Pp 0) (Pm 0)
    let x:=fun r:ℝ=>extStaticOrigAt k (l r) (u r) (v r) (z r) c b h g atLab ay
    let y:=fun r:ℝ=>extStaticOrigAy k (l r) (u r) (v r) (z r) c b h g atLab ay
    let X:=extStaticOrigAt k L U V Z c b h g atLab ay
    let Y:=extStaticOrigAy k L U V Z c b h g atLab ay
    labDen L U c b≠0∧
    Tendsto x (𝓝[>](0:ℝ)) (𝓝 X)∧Tendsto y (𝓝[>](0:ℝ)) (𝓝 Y)∧
    Tendsto (fun r=>(c:ℂ)*(-(k^2:ℝ)*l r*x r+v r*h)+(b:ℂ)*I*(k:ℂ)*y r)
      (𝓝[>](0:ℝ)) (𝓝 ((c:ℂ)*(-(k^2:ℝ)*L*X+V*h)+(b:ℂ)*I*(k:ℂ)*Y))∧
    Tendsto (fun r=>(c:ℂ)*(u r*y r+z r*g)-(b:ℂ)*I*(k:ℂ)*x r)
      (𝓝[>](0:ℝ)) (𝓝 ((c:ℂ)*(U*Y+Z*g)-(b:ℂ)*I*(k:ℂ)*X))∧
    Tendsto (fun r=>w r*x r+t r*h) (𝓝[>](0:ℝ)) (𝓝 (W*X+T0*h))∧
    Tendsto (fun r=>p r*g+n r*y r) (𝓝[>](0:ℝ)) (𝓝 (P0*g+N*Y)):=by
  let k:=F.μ*F.q
  let m:=k*(2*F.μ)
  have ch:m^2=4*3*F.K:=by
    change (k*(2*F.μ))^2=4*3*k^2
    rw [mul_pow,show (2*F.μ)^2=12 by nlinarith [F.μsq]]
    ring
  obtain ⟨et,ew,jv,jl,_⟩:=actual_extremal_longitudinal_Euclidean_matrix_limit (ν:=F.μ) F.Kpos A As B Bs C Cs T Ts Ap Am P M
  obtain ⟨py,ny,uy,_⟩:=actual_Euclidean_ext_axial_matrix_limit F.Kpos ch A As B Bs Ap Am
  have D:=(actual_extremal_euclidean_lab_reactive_coefficients (ν:=F.μ) F.Kpos ch angle A As B Bs C Cs T Ts Ap Am P M).1
  dsimp only
  refine ⟨D,ext_full_potential_chart_limit jl uy ?_ ?_ ?_ et py ?_ D h g atLab ay⟩
  · exact jv.neg.add_const _
  · exact (ny.div_const 2).sub tendsto_const_nhds
  · exact ew.const_mul (F.K:ℂ)
  · exact ny.const_mul 2

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
