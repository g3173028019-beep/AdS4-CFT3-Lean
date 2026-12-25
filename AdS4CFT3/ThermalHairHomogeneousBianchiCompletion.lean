import AdS4CFT3.ThermalHairHomogeneousTimeDependentArealGeometry
import Mathlib.Data.Complex.Basic

/-!
# The remaining homogeneous orbit-trace Einstein row is fixed by radial Bianchi

After the actual mixed tr equation, the difference of the orbit
mixed diagonals, and the angular equation hold, the linearized
trace-reversed Einstein residual has only a possible common
orbit-diagonal entry E. The corresponding Einstein-tensor residual
is zero on the whole orbit and -E times the identity on the two
angular directions. Its actual radial covariant divergence is
2 E/r, because the two physical warped Christoffels
Gamma^i_ir=1/r survive. Thus the contracted Bianchi identity together
with KG implies E=0; there is no missing dynamical metric equation.

The contracted Bianchi law itself is the standard geometric GR
identity (explicit divergence premise here). The scalar stress
divergence cancellation using the symmetric scalar Hessian is
verified separately below.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Finset Complex

def residualTraceReversed (e:ℂ):Coord→Coord→ℂ
  | .inl a,.inl b=>if a=b then e else 0
  | _,_=>0

def residualTrace (e:ℂ):ℂ:=∑ c:Coord,residualTraceReversed e c c

def residualEinstein (e:ℂ) (a b:Coord):ℂ:=
  residualTraceReversed e a b-(if a=b then residualTrace e/2 else 0)

theorem residual_trace_value (e:ℂ):residualTrace e=2*e:=by
  simp [residualTrace,Fintype.sum_sum_type,Fin.sum_univ_two,residualTraceReversed]

theorem residual_Einstein_blocks (e:ℂ) (a b:Coord):
    residualEinstein e a b=
      match a,b with
      | .inr i,.inr j=>if i=j then -e else 0
      | _,_=>0:=by
  cases a <;> cases b <;>
    simp [residualEinstein,residualTraceReversed,residual_trace_value] <;>
    split <;> simp_all <;> ring

theorem radial_residual_column_zero (e:ℂ) (c:Coord):
    residualEinstein e c (.inl 1)=0:=by
  rw [residual_Einstein_blocks]
  cases c <;> rfl

def radialResidualConnectionDivergence (r:ℝ) (J:OrbitMetricJet) (e:ℂ):ℂ:=
  ∑ c:Coord,∑ b:Coord,
    ((warpedConnection r J c c b:ℂ)*residualEinstein e b (.inl 1)-
      (warpedConnection r J b c (.inl 1):ℂ)*residualEinstein e c b)

theorem actual_radial_residual_divergence (r:ℝ) (rn:r≠0) (J:OrbitMetricJet) (e:ℂ):
    radialResidualConnectionDivergence r J e=2*e/(r:ℂ):=by
  simp [radialResidualConnectionDivergence,Fintype.sum_sum_type,Fin.sum_univ_two,
    radial_residual_column_zero,residual_Einstein_blocks,warpedConnection,diagonal]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rn] <;> ring

theorem nonstatic_remaining_orbit_trace_zero (r:ℝ) (rp:0<r) (J:OrbitMetricJet) (e:ℂ)
    (bianchi:radialResidualConnectionDivergence r J e=0):
    e=0:=by
  rw [actual_radial_residual_divergence r rp.ne' J] at bianchi
  have n:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have h:= (div_eq_zero_iff.mp bianchi).resolve_right n
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- In a metric-compatible local frame the scalar stress divergence
contains two gradient-Hessian terms. Symmetry of the scalar Hessian
cancels them exactly, yielding the scalar equation times the gradient. -/
theorem scalar_stress_divergence_cancellation (φUp φDown:Coord→ℂ)
    (Hess:Coord→Coord→ℂ) (laplacian force:ℂ) (j:Coord)
    (sym:∀i k,Hess i k=Hess k i):
    (laplacian-force)*φDown j+
        (∑ c:Coord,φUp c*Hess c j)-
        (∑ c:Coord,φUp c*Hess j c)=
      (laplacian-force)*φDown j:=by
  have eq:(∑ c:Coord,φUp c*Hess c j)=(∑ c:Coord,φUp c*Hess j c):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [sym i j]
  rw [eq]
  ring

#print axioms nonstatic_remaining_orbit_trace_zero
#print axioms scalar_stress_divergence_cancellation
end AdS4CFT3.Scalar.Thermal.Homogeneous
