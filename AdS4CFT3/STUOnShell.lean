import AdS4CFT3.STURenormalized
/-! # Einstein trace, scalar equations and the genuine evaluated radial action
A'=(radial slope)/r and e^(2B)=L² warp. Quantities here are dimensionless
(L² times R, kinetic and potential). The scalar curvature is the ordinary
4D conformal-ball expression −6 H⁻¹(B''+3 B'/r+B'^2). -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology
def jy (p y:ℝ) := 2/(1-y)^2+4*p*y/d p (y^2)^2-2*p/d p y^2
def fy (p y:ℝ) := -(1+p)/(d p y)^2
def fyy (p y:ℝ) := 2*p*(1+p)/(d p y)^3
def scalarR (p y:ℝ) := -6*(2*y*jy p y+slope p y^2-1)/(warp p y*y)
def kin (p y:ℝ) := -3*p*(4*y*(fy p y)^2)/(warp p y*sig p y^2)
def pot (p y:ℝ) := 3-6/sig p y
def rawBulk (p y:ℝ) := y*warp p y^2/4*(-scalarR p y/2+kin p y+pot p y)
lemma J_split {p y:ℝ} (ha:d p y≠0) (hb:d p (y^2)≠0) :
    slope p y=baseJ y+2*p*y^2/d p (y^2)-2*p*y/d p y := by
  unfold slope jcorr baseJ
  have h:(1-y)*(-2*p*y/(d p y*d p (y^2)))=2*p*y^2/d p (y^2)-2*p*y/d p y:=by
    field_simp [ha,hb];unfold d;ring
  rw [h];ring
lemma slope_has {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0≤y) (hy':y<1) : HasDerivAt (slope p) (jy p y) y := by
  have ha:0<d p y:=d_pos hp hn hy'.le
  have hb:0<d p (y^2):=d_pos hp hn (pow_le_one₀ hy hy'.le)
  have ht:0<1-y:=sub_pos.mpr hy'
  have h:=hasDerivAt_id' y;have hh:=h.fun_pow 2
  have hA:=((h.const_add 1).div (h.const_sub 1) ht.ne')
  have hB:=(hh.const_mul (2*p)).div ((hh.const_mul p).const_add 1) hb.ne'
  have hD:=(h.const_mul (2*p)).div ((h.const_mul p).const_add 1) ha.ne'
  have H:=((hA.add hB).sub hD).congr_of_eventuallyEq (show slope p=ᶠ[𝓝 y] _ by
    have h₁:Continuous (d p):=by unfold d;fun_prop
    have h₂:Continuous (fun x=>d p (x^2)):=by unfold d;fun_prop
    filter_upwards [h₁.continuousAt.eventually_ne ha.ne',h₂.continuousAt.eventually_ne hb.ne'] with x hx hx'
    exact J_split hx hx')
  apply H.congr_deriv;unfold jy d at *;dsimp;field_simp [ha.ne',hb.ne',ht.ne'] <;> ring
lemma scalar_derivatives {p y:ℝ} (ha:d p y≠0) : HasDerivAt (f p) (fy p y) y ∧ HasDerivAt (fy p) (fyy p y) y := by
  have h:=hasDerivAt_id' y;have D:=(h.const_mul p).const_add 1
  constructor
  · apply ((h.const_sub 1).div D ha).congr_deriv;unfold fy d;ring
  · apply ((hasDerivAt_const y (-(1+p))).div (D.fun_pow 2) (pow_ne_zero 2 ha)).congr_deriv;unfold fyy d at *;try dsimp;field_simp <;> ring
lemma radial_equations {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0<y) (hy':y<1) :
    scalarR p y=2*kin p y+4*pot p y ∧
    4*y*fyy p y+2*fy p y+2*(2*slope p y+1)*fy p y
      -2*p*f p y*(4*y*fy p y^2)/sig p y+2*warp p y*f p y=0 := by
  have ha:0<d p y:=d_pos hp hn hy'.le
  have hb:0<d p (y^2):=d_pos hp hn (pow_le_one₀ hy.le hy'.le)
  have ht:0<1-y:=sub_pos.mpr hy';have hS:=sig_pos hp hn hy.le hy'.le
  have hW:0<warp p y:=by rw [warp_factor ha.ne'];positivity
  have SS:sig p y=(1+p)*d p (y^2)/(d p y)^2 := by unfold sig f;field_simp [ha.ne'];unfold d;ring
  have WW:warp p y=4*(1+p)*d p (y^2)/((1-y)^2*d p y^2):=rfl
  have JS:slope p y=((1+y)*d p y*d p (y^2)-2*p*y*(1-y)^2)/((1-y)*d p y*d p (y^2)) := by
    unfold slope jcorr;field_simp [ht.ne',ha.ne',hb.ne'] <;> ring
  have hp':0<1+p:=by linarith
  constructor
  · unfold scalarR kin pot;rw [JS,WW,SS];unfold jy fy
    field_simp [ha.ne',hb.ne',ht.ne',hp'.ne',hy.ne'];unfold d;ring
  · rw [JS,WW,SS];unfold f fy fyy
    field_simp [ha.ne',hb.ne',ht.ne',hp'.ne',hy.ne'];unfold d;ring

/-- The density actually integrated in the cutoff action agrees with
the Einstein–Hilbert plus nonlinear sigma-model Lagrangian on this solution. -/
theorem lagrangian_identity {p y:ℝ} (hp:-1<p) (hn:p≤0) (hy:0<y) (hy':y<1) : rawBulk p y=bulk p y := by
  unfold rawBulk bulk;rw [trace_on_shell (radial_equations hp hn hy hy').1];unfold pot;ring
end AdS4CFT3.STU
