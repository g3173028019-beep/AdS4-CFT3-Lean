import AdS4CFT3.HydroElectricRNFiniteKHotDyonicAnalyticCoefficients
/-!
# Complete hot all-angle physical response is holomorphic with true static/axis limits

Solve the potential-coordinate source system using the actual
holomorphic electric-representative response curves and their
nonvanishing determinant. All six output curves (original two
potentials, density, transverse current, energy and shear)
are holomorphic and closed-relative continuous. On that
entire closed domain each curve is identified exactly with
the previously proved actual covariant dyonic bulk solution
and its physical UV limits, including arbitrary metric drives.
Thus the zero-frequency limit of the whole potential matrix
holds along *any* causal complex path, not just the Euclidean ray.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex Real Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar ExtremalLab

def hotOrigAtCurve (F:PhysicalFamily) (c b:ℝ) (h g atLab ay:ℂ) (s:ℂ):ℂ:=
  extStaticOrigAt (F.μ*F.q) (hotLCurve F s) (hotUCurve F s) (hotVCurve F s) (hotZCurve F s) c b h g atLab ay
def hotOrigAyCurve (F:PhysicalFamily) (c b:ℝ) (h g atLab ay:ℂ) (s:ℂ):ℂ:=
  extStaticOrigAy (F.μ*F.q) (hotLCurve F s) (hotUCurve F s) (hotVCurve F s) (hotZCurve F s) c b h g atLab ay

theorem hot_original_potential_curves_regular (F:PhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1) (h g atLab ay:ℂ):
    ResponseCurveRegular (hotOrigAtCurve F c b h g atLab ay)∧ResponseCurveRegular (hotOrigAyCurve F c b h g atLab ay):=by
  obtain ⟨l,u,v,z,_,_,_,_⟩:=hot_physical_curves_regular F
  let q:=I*((F.μ*F.q:ℝ):ℂ)
  let X:=fun s=>atLab-(b:ℂ)*hotZCurve F s/q*g
  let Y:=fun s=>ay+(b:ℂ)*hotVCurve F s/q*h
  let A:=fun s=>(b:ℂ)*hotUCurve F s/q
  let B:=fun s=>(b:ℂ)*((F.μ*F.q)^2:ℝ)*hotLCurve F s/q
  have Xr:ResponseCurveRegular X:=(ResponseCurveRegular.const atLab).sub (((z.const_mul (b:ℂ)).div_const q).mul_const g)
  have Yr:ResponseCurveRegular Y:=(ResponseCurveRegular.const ay).add (((v.const_mul (b:ℂ)).div_const q).mul_const h)
  have Ar:ResponseCurveRegular A:=(u.const_mul (b:ℂ)).div_const q
  have Br:ResponseCurveRegular B:=(l.const_mul ((b:ℂ)*((F.μ*F.q)^2:ℝ))).div_const q
  have D:=hot_den_curve_regular F c b
  have N:∀s∈closedRight,hotDenCurve F c b s≠0:=fun s S=>hot_den_curve_nonzero F angle S
  exact ⟨((Xr.const_mul (c:ℂ)).sub (Ar.mul Yr)).div D N,
    ((Br.neg.mul Xr).add (Yr.const_mul (c:ℂ))).div D N⟩

structure HotLabCurveValue where
  origAt:ℂ
  origAy:ℂ
  density:ℂ
  current:ℂ
  energy:ℂ
  shear:ℂ

def hotLabPhysicalCurve (F:PhysicalFamily) (c b:ℝ) (h g atLab ay:ℂ) (s:ℂ):HotLabCurveValue:=
  let k:=F.μ*F.q
  let x:=hotOrigAtCurve F c b h g atLab ay s
  let y:=hotOrigAyCurve F c b h g atLab ay s
  ⟨x,y,
    (c:ℂ)*(-(k^2:ℝ)*hotLCurve F s*x+hotVCurve F s*h)+(b:ℂ)*I*(k:ℂ)*y,
    (c:ℂ)*(hotUCurve F s*y+hotZCurve F s*g)-(b:ℂ)*I*(k:ℂ)*x,
    hotWCurve F s*x+hotTCurve F s*h,hotMCurve F s*g+hotNCurve F s*y⟩

structure HotLabCurveRegular (G:ℂ→HotLabCurveValue):Prop where
  atC:ResponseCurveRegular (fun s=>(G s).origAt)
  ayC:ResponseCurveRegular (fun s=>(G s).origAy)
  densityC:ResponseCurveRegular (fun s=>(G s).density)
  currentC:ResponseCurveRegular (fun s=>(G s).current)
  energyC:ResponseCurveRegular (fun s=>(G s).energy)
  shearC:ResponseCurveRegular (fun s=>(G s).shear)

theorem hot_lab_physical_curve_regular (F:PhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1) (h g atLab ay:ℂ):
    HotLabCurveRegular (hotLabPhysicalCurve F c b h g atLab ay):=by
  let k:=F.μ*F.q
  obtain ⟨x,y⟩:=hot_original_potential_curves_regular F angle h g atLab ay
  obtain ⟨l,u,v,z,w,t,m,n⟩:=hot_physical_curves_regular F
  exact ⟨x,y,((((l.const_mul (-(k^2:ℝ):ℂ)).mul x).add (v.mul_const h)).const_mul (c:ℂ)).add
      (y.const_mul ((b:ℂ)*I*(k:ℂ))),
    (((u.mul y).add (z.mul_const g)).const_mul (c:ℂ)).sub (x.const_mul ((b:ℂ)*I*(k:ℂ))),
    (w.mul x).add (t.mul_const h),(m.mul_const g).add (n.mul y)⟩

/-- Exact identification with the genuine closed covariant magnetic
    bulk fields for every value of the actual analytic response curve,
    rather than an independent analytic continuation prescription. -/
theorem hot_lab_physical_curve_actual (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) {c b:ℝ} (angle:c^2+b^2=1)
    (h g atLab ay:ℂ):
    let R:=hotLabPhysicalCurve F c b h g atLab ay s
    ActualHotLabPotentialProfile F s S c b h g R.origAt R.origAy atLab ay R.density R.current R.energy R.shear:=by
  obtain ⟨l,u,v,z,w,t,m,n⟩:=hot_physical_curves_actual F S
  let k:=F.μ*F.q
  let L:=(F.densities S).densityElectric
  let U:=hotGAA F S
  let V:=hotDensityMetric F S
  let Z:=hotShearCurrent F S
  let W:=hotEnergyPotential F S
  let T:=(F.densities S).energyMetric
  let M:=hotGYY F S
  let N:=2*hotGYA F S
  have d:=hot_potential_den_nonzero F S angle
  obtain ⟨_,P,_⟩:=actual_hot_dyonic_full_potential_graph F S angle h g atLab ay
  obtain ⟨J,K,E,H⟩:=ext_static_dual_normal_readout (v:=V) (z:=Z) (w:=W) (t:=T) (m:=M) (n:=N)
    (mul_ne_zero F.μpos.ne' F.q0) d angle h g atLab ay
  unfold hotLabPhysicalCurve hotOrigAtCurve hotOrigAyCurve
  dsimp only
  rw [l,u,v,z,w,t,m,n]
  rw [J,K,E,H]
  exact P

/-- In the physical potential chart the complete actual UV and normal
    vector is continuous relative to the closed retarded half-plane.
    This includes s=0 approached along an arbitrary causal path. -/
theorem hot_lab_physical_limit (F:PhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1)
    (h g atLab ay:ℂ) {s₀:ℂ} (S:s₀∈closedRight) {α:Type*} {f:Filter α} {p:α→ℂ}
    (T:Tendsto p f (𝓝[closedRight]s₀)):
    let R:=hotLabPhysicalCurve F c b h g atLab ay
    Tendsto (fun x=>(R (p x)).origAt) f (𝓝 (R s₀).origAt)∧
    Tendsto (fun x=>(R (p x)).origAy) f (𝓝 (R s₀).origAy)∧
    Tendsto (fun x=>(R (p x)).density) f (𝓝 (R s₀).density)∧
    Tendsto (fun x=>(R (p x)).current) f (𝓝 (R s₀).current)∧
    Tendsto (fun x=>(R (p x)).energy) f (𝓝 (R s₀).energy)∧
    Tendsto (fun x=>(R (p x)).shear) f (𝓝 (R s₀).shear):=by
  obtain ⟨a,b',d,e,g',h'⟩:=hot_lab_physical_curve_regular F angle h g atLab ay
  exact ⟨(a.closed s₀ S).tendsto.comp T,(b'.closed s₀ S).tendsto.comp T,
    (d.closed s₀ S).tendsto.comp T,(e.closed s₀ S).tendsto.comp T,
    (g'.closed s₀ S).tendsto.comp T,(h'.closed s₀ S).tendsto.comp T⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
