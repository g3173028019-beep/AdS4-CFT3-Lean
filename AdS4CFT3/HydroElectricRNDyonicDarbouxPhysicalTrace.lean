import AdS4CFT3.HydroElectricRNDyonicCentralSeedMoment
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.LinearCombination
/-!
# From an actual regular axial solution to the two polar Robin traces

This Darboux calculation is specialized to Q²=3/5, the only charge
radius under discussion. Integration from the true future horizon gives
the UV invariant value and derivative even at the spectral collision.
No assumption is made that the continued axial Dirichlet source is the
polar energy-density source.
-/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DarbouxPhysical
open SeedMoment

def Fc (u:ℂ):ℂ:=1-(8/5:ℂ)*u^3+(3/5:ℂ)*u^4
def Fp (u:ℂ):ℂ:= -(24/5:ℂ)*u^2+(12/5:ℂ)*u^3
def V (K c u:ℂ):ℂ:=K-c*u+(12/5:ℂ)*u^2
def shift (K c u:ℂ):ℂ:=K+c*u
def raw (K c b s u Y P:ℂ):ℂ:=shift K c u*Fc u*P-
  ((s+b)*shift K c u+c*Fc u)*Y
def slope (K c b s u Y P:ℂ):ℂ:=(s-b)*(shift K c u*P-c*Y)

theorem fder (u:ℝ):HasDerivAt (fun t:ℝ=>Fc (t:ℂ)) (Fp (u:ℂ)) u:=by
  have c:HasDerivAt Fc (Fp (u:ℂ)) (u:ℂ):=by
    apply (((hasDerivAt_const (u:ℂ) (1:ℂ)).fun_sub ((hasDerivAt_pow 3 (u:ℂ)).const_mul (8/5:ℂ))).fun_add
      ((hasDerivAt_pow 4 (u:ℂ)).const_mul (3/5:ℂ))).congr_deriv
    unfold Fp;ring
  exact c.comp_ofReal
lemma shiftD (K c:ℂ) (u:ℝ):HasDerivAt (fun t:ℝ=>shift K c (t:ℂ)) c u:=by
  have d:HasDerivAt (shift K c) c (u:ℂ):=by
    apply ((hasDerivAt_id' (u:ℂ)).const_mul c).const_add K |>.congr_deriv;ring
  exact d.comp_ofReal

theorem derivative {K c b s:ℂ} {Y P:ℝ→ℂ} {u:ℝ} {z:ℂ}
    (e:c^2=(24/5:ℂ)*c+(12/5:ℂ)*K) (k:2*c*b=K^2)
    (y:HasDerivAt Y (P u) u) (p:HasDerivAt P z u)
    (ode:Fc u*z+(Fp u-2*s)*P u-V K c u*Y u=0):
    HasDerivAt (fun v:ℝ=>raw K c b s v (Y v) (P v))
      (slope K c b s u (Y u) (P u)) u:=by
  apply ((((shiftD K c u).fun_mul (fder u)).fun_mul p).fun_sub
    ((((shiftD K c u).const_mul (s+b)).fun_add ((fder u).const_mul c)).fun_mul y)).congr_deriv
  unfold slope Fc Fp shift V at *
  linear_combination (norm:=ring) (K+c*(u:ℂ))*ode-Y u*k-(u:ℂ)^2*Y u*e

theorem integrated {Y P:ℝ→ℂ} {K c b s:ℂ}
    (e:c^2=(24/5:ℂ)*c+(12/5:ℂ)*K) (k:2*c*b=K^2)
    (yc:ContinuousOn Y (Icc (0:ℝ) 1)) (pc:ContinuousOn P (Icc (0:ℝ) 1))
    (norm:Y 1=1)
    (strong:∀u∈Ioo (0:ℝ) 1,∃z:ℂ,HasDerivAt Y (P u) u ∧ HasDerivAt P z u ∧
      Fc u*z+(Fp u-2*s)*P u-V K c u*Y u=0):
    raw K c b s 0 (Y 0) (P 0)=
      -2*s*(K+c)+(s-b)*(K*Y 0+2*c*(∫v in (0:ℝ)..1,Y v)) ∧
    slope K c b s 0 (Y 0) (P 0)=(s-b)*(K*P 0-c*Y 0):=by
  let Q:=fun v:ℝ=>raw K c b s v (Y v) (P v)-(s-b)*shift K c v*Y v
  have cQ:ContinuousOn Q (Icc (0:ℝ) 1):=by
    have ff:Continuous (fun v:ℝ=>Fc (v:ℂ)):=continuous_iff_continuousAt.mpr (fun v=>(fder v).continuousAt)
    have dd:Continuous (fun v:ℝ=>shift K c (v:ℂ)):=continuous_iff_continuousAt.mpr (fun v=>(shiftD K c v).continuousAt)
    exact ((((dd.continuousOn.mul ff.continuousOn).mul pc).sub
      (((continuousOn_const.mul dd.continuousOn).add (continuousOn_const.mul ff.continuousOn)).mul yc)).sub
      ((continuousOn_const.mul dd.continuousOn).mul yc))
  have dQ (v:ℝ) (hv:v∈Ioo (0:ℝ) 1):HasDerivAt Q ((-2*c*(s-b))*Y v) v:=by
    obtain ⟨z,dy,dp,q⟩:=strong v hv
    apply ((derivative e k dy dp q).fun_sub (((shiftD K c v).const_mul (s-b)).fun_mul dy)).congr_deriv
    unfold slope;ring
  have cY:ContinuousOn (fun v=>(-2*c*(s-b))*Y v) (Icc (0:ℝ) 1):=continuousOn_const.mul yc
  have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cQ dQ (cY.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at I
  have q0:Q 0=raw K c b s 0 (Y 0) (P 0)-(s-b)*K*Y 0:=by simp [Q,shift]
  have q1:Q 1= -2*s*(K+c):=by dsimp [Q,raw,shift,Fc];rw [norm];norm_num;ring
  rw [q0,q1] at I
  refine ⟨?_,by unfold slope shift;ring⟩
  linear_combination (norm:=ring) I

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DarbouxPhysical
