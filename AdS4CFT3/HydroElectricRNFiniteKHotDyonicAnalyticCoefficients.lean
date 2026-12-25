import AdS4CFT3.HydroElectricRNFiniteKHotDyonicPhysicalGraph
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Holomorphic actual hot dyonic physical response coefficients

The full actual potential-coordinate matrix has no artificial
frequency divisions. Both axial Dirichlet and polar Robin
master Green functions are actual holomorphic curves in the
open retarded domain, continuous relative to the entire closed
causal half-plane. Retain the precise metric Ward and inverse
Maxwell displacement contacts in every coefficient before
inverting the true all-angle source matrix.
-/
noncomputable section
set_option maxHeartbeats 500000
open Set Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

structure ResponseCurveRegular (G:ℂ→ℂ):Prop where
  closed:ContinuousOn G closedRight
  hol:DifferentiableOn ℂ G openRight
lemma ResponseCurveRegular.const (c:ℂ):ResponseCurveRegular (fun _=>c):=⟨continuousOn_const,differentiableOn_const c⟩
lemma ResponseCurveRegular.add {G H:ℂ→ℂ} (g:ResponseCurveRegular G) (h:ResponseCurveRegular H):
    ResponseCurveRegular (fun s=>G s+H s):=⟨g.closed.add h.closed,g.hol.add h.hol⟩
lemma ResponseCurveRegular.sub {G H:ℂ→ℂ} (g:ResponseCurveRegular G) (h:ResponseCurveRegular H):
    ResponseCurveRegular (fun s=>G s-H s):=⟨g.closed.sub h.closed,g.hol.sub h.hol⟩
lemma ResponseCurveRegular.mul {G H:ℂ→ℂ} (g:ResponseCurveRegular G) (h:ResponseCurveRegular H):
    ResponseCurveRegular (fun s=>G s*H s):=⟨g.closed.mul h.closed,g.hol.mul h.hol⟩
lemma ResponseCurveRegular.neg {G:ℂ→ℂ} (g:ResponseCurveRegular G):ResponseCurveRegular (fun s=> -G s):=
  ⟨g.closed.neg,g.hol.neg⟩
lemma ResponseCurveRegular.const_mul {G:ℂ→ℂ} (g:ResponseCurveRegular G) (c:ℂ):ResponseCurveRegular (fun s=>c*G s):=
  (ResponseCurveRegular.const c).mul g
lemma ResponseCurveRegular.mul_const {G:ℂ→ℂ} (g:ResponseCurveRegular G) (c:ℂ):ResponseCurveRegular (fun s=>G s*c):=
  g.mul (ResponseCurveRegular.const c)
lemma ResponseCurveRegular.div_const {G:ℂ→ℂ} (g:ResponseCurveRegular G) (c:ℂ):ResponseCurveRegular (fun s=>G s/c):=
  ⟨g.closed.div_const c,g.hol.div_const c⟩
lemma ResponseCurveRegular.div {G H:ℂ→ℂ} (g:ResponseCurveRegular G) (h:ResponseCurveRegular H)
    (N:∀s∈closedRight,H s≠0):ResponseCurveRegular (fun s=>G s/H s):=
  ⟨g.closed.div h.closed N,g.hol.div h.hol (fun s S=>N s (open_closed S))⟩

def hotRCurve (F:PhysicalFamily) (s:ℂ):Readout:=densityCurve F.apos.le F.hot F.Kpos F.μ s
def hotAPCurve (F:PhysicalFamily) (s:ℂ):ℂ:=
  greenCurve F.a F.K (rootP F.a F.K) F.apos.le F.hot s
def hotAMCurve (F:PhysicalFamily) (s:ℂ):ℂ:=
  greenCurve F.a F.K (rootM F.a F.K) F.apos.le F.hot s
def hotYYCurve (F:PhysicalFamily) (s:ℂ):ℂ:=YY F.a F.K (hotAPCurve F s) (hotAMCurve F s)
def hotYACurve (F:PhysicalFamily) (s:ℂ):ℂ:=YA F.a F.K ((F.μ*F.q)*(2*F.μ)) (hotAPCurve F s) (hotAMCurve F s)
def hotAACurve (F:PhysicalFamily) (s:ℂ):ℂ:=AA F.a F.K (hotAPCurve F s) (hotAMCurve F s)

lemma hot_curve_actual (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):
    hotRCurve F s=F.densities S∧hotYYCurve F s=hotGYY F S∧hotYACurve F s=hotGYA F S∧hotAACurve F s=hotGAA F S:=by
  have R:=actual_density_curve F.apos.le F.hot F.Kpos F.μ S
  have P:hotAPCurve F s=plusResponse F.apos.le F.hot S:=actual_green F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).1 S
  have M:hotAMCurve F s=minusResponse F.apos.le F.hot S:=actual_green F.apos.le F.hot F.Kpos (roots F.apos.le F.Kpos.le).2 S
  exact ⟨R,by unfold hotYYCurve hotGYY;rw [P,M],by unfold hotYACurve hotGYA;rw [P,M],by unfold hotAACurve hotGAA;rw [P,M]⟩
lemma hot_curve_R_regular (F:PhysicalFamily):
    ResponseCurveRegular (fun s=>(hotRCurve F s).energyMetric)∧
    ResponseCurveRegular (fun s=>(hotRCurve F s).energyElectric)∧
    ResponseCurveRegular (fun s=>(hotRCurve F s).densityMetric)∧
    ResponseCurveRegular (fun s=>(hotRCurve F s).densityElectric):=by
  obtain ⟨a,b,c,d⟩:=density_entries_closed F.apos.le F.hot F.Kpos F.μ
  obtain ⟨e,f,g,h⟩:=density_entries_hol F.apos.le F.hot F.Kpos F.μ
  exact ⟨⟨a,e⟩,⟨b,f⟩,⟨c,g⟩,⟨d,h⟩⟩
lemma hot_curve_axial_regular (F:PhysicalFamily):ResponseCurveRegular (hotYYCurve F)∧
    ResponseCurveRegular (hotYACurve F)∧ResponseCurveRegular (hotAACurve F):=by
  obtain ⟨rp,rm⟩:=roots F.apos.le F.Kpos.le
  have p:ResponseCurveRegular (hotAPCurve F):=⟨true_green_closed F.apos.le F.hot F.Kpos rp,
    true_green_holomorphic F.apos.le F.hot F.Kpos rp⟩
  have m:ResponseCurveRegular (hotAMCurve F):=⟨true_green_closed F.apos.le F.hot F.Kpos rm,
    true_green_holomorphic F.apos.le F.hot F.Kpos rm⟩
  exact ⟨((p.const_mul _).sub (m.const_mul _)).div_const _,((p.sub m).const_mul _).div_const _,
    ((m.const_mul _).sub (p.const_mul _)).div_const _⟩

/-- The eight electric representative physical potential coefficients.
    No s^{-1} appears, so the static value is in the same chart. -/
def hotLCurve (F:PhysicalFamily) (s:ℂ):ℂ:=(hotRCurve F s).densityElectric
def hotUCurve (F:PhysicalFamily):ℂ→ℂ:=hotAACurve F
def hotVCurve (F:PhysicalFamily) (s:ℂ):ℂ:= -(hotRCurve F s).densityMetric+(F.a:ℂ)/(2*(F.μ:ℂ)*(F.K:ℂ))
def hotZCurve (F:PhysicalFamily) (s:ℂ):ℂ:=hotYACurve F s/2-(F.μ:ℂ)/((F.μ*F.q:ℝ):ℂ)
def hotWCurve (F:PhysicalFamily) (s:ℂ):ℂ:=(F.K:ℂ)*(hotRCurve F s).energyElectric
def hotTCurve (F:PhysicalFamily) (s:ℂ):ℂ:=(hotRCurve F s).energyMetric
def hotMCurve (F:PhysicalFamily):ℂ→ℂ:=hotYYCurve F
def hotNCurve (F:PhysicalFamily) (s:ℂ):ℂ:=2*hotYACurve F s

lemma hot_physical_curves_regular (F:PhysicalFamily):
    ResponseCurveRegular (hotLCurve F)∧ResponseCurveRegular (hotUCurve F)∧
    ResponseCurveRegular (hotVCurve F)∧ResponseCurveRegular (hotZCurve F)∧
    ResponseCurveRegular (hotWCurve F)∧ResponseCurveRegular (hotTCurve F)∧
    ResponseCurveRegular (hotMCurve F)∧ResponseCurveRegular (hotNCurve F):=by
  obtain ⟨t,w,v,l⟩:=hot_curve_R_regular F
  obtain ⟨m,g,u⟩:=hot_curve_axial_regular F
  exact ⟨l,u,v.neg.add (ResponseCurveRegular.const _),(g.div_const 2).sub (ResponseCurveRegular.const _),
    w.const_mul _,t,m,g.const_mul 2⟩

lemma hot_physical_curves_actual (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight):
    hotLCurve F s=(F.densities S).densityElectric∧hotUCurve F s=hotGAA F S∧hotVCurve F s=hotDensityMetric F S∧
    hotZCurve F s=hotShearCurrent F S∧hotWCurve F s=hotEnergyPotential F S∧hotTCurve F s=(F.densities S).energyMetric∧
    hotMCurve F s=hotGYY F S∧hotNCurve F s=2*hotGYA F S:=by
  obtain ⟨R,M,Z,U⟩:=hot_curve_actual F S
  unfold hotLCurve hotUCurve hotVCurve hotZCurve hotWCurve hotTCurve hotMCurve hotNCurve
    hotDensityMetric hotShearCurrent ExtremalAxial.scaledMetricCurrent hotEnergyPotential
  rw [R,M,Z,U]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def hotDenCurve (F:PhysicalFamily) (c b:ℝ) (s:ℂ):ℂ:=labDen (hotLCurve F s) (hotUCurve F s) c b
lemma hot_den_curve_regular (F:PhysicalFamily) (c b:ℝ):ResponseCurveRegular (hotDenCurve F c b):=by
  obtain ⟨l,u,_,_,_,_,_,_⟩:=hot_physical_curves_regular F
  exact (ResponseCurveRegular.const ((c:ℂ)^2)).add ((l.const_mul ((b:ℂ)^2)).mul u)
lemma hot_den_curve_nonzero (F:PhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1) {s:ℂ} (S:s∈closedRight):
    hotDenCurve F c b s≠0:=by
  obtain ⟨l,u,_,_,_,_,_,_⟩:=hot_physical_curves_actual F S
  unfold hotDenCurve
  rw [l,u]
  exact hot_potential_den_nonzero F S angle

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
