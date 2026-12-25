import AdS4CFT3.VaidyaNullDustConservation

/-!
# The null congruences of AdS₄–Vaidya and the focusing equation

The outgoing null normal is k=∂v+(F/2)∂r and the ingoing null normal
is ℓ=−∂r, with g(k,ℓ)=−1. For plane sections of area r², calculate the
outgoing expansion and its actual directional derivative. Connection
acceleration fixes the nonaffinity κ=Fᵣ/2. The resulting null focusing
law has the *same* m'(v)/r² as the full nonlinear Einstein equation.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.VaidyaGeometry
open Axis

def outgoing (F : ℝ) : Axis→ℝ | time=>1 | radial=>F/2 | _=>0
def ingoing : Axis→ℝ | radial=> -1 | _=>0
def thetaPlus (m r : ℝ) := lapse m r/r
def thetaMinus (r : ℝ) := -2/r
def nonaffinity (m r : ℝ) := lapseR m r/2

theorem null_normal_frame (F r : ℝ) :
    pair (metric F r) (outgoing F) (outgoing F)=0 ∧
      pair (metric F r) ingoing ingoing=0 ∧ pair (metric F r) (outgoing F) ingoing= -1 := by
  simp [pair,contract,metric,ingoing,outgoing]; ring

theorem area_expansions {r : ℝ} (H : r≠0) (m : ℝ) :
    (deriv (fun ρ:ℝ=>ρ^2) r)*(outgoing (lapse m r) radial)/r^2=thetaPlus m r ∧
    (deriv (fun ρ:ℝ=>ρ^2) r)*ingoing radial/r^2=thetaMinus r := by
  simp [outgoing,ingoing,thetaPlus,thetaMinus]; constructor <;> field_simp [H] <;> ring

def derivativeAlong (a : Axis→ℝ) (p : ℝ→ℝ→ℝ) (v r : ℝ) :=
  contract (fun i=>a i*coordD p v r i)
def acceleration (m d : ℝ→ℝ) (v r : ℝ) (j : Axis) :=
  let k := outgoing (lapse (m v) r)
  derivativeAlong k (fun w ρ=>outgoing (lapse (m w) ρ) j) v r+
    contract (fun a=>contract (fun b=>connection m d v r j a b*k a*k b))

theorem null_acceleration {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) (j : Axis) :
    acceleration m d v r j=nonaffinity (m v) r*outgoing (lapse (m v) r) j := by
  have A := ((lapse_v_derivative D r).div_const 2).deriv
  have B := ((lapse_r_derivative (m v) H).div_const 2).deriv
  cases j <;> simp only [acceleration,derivativeAlong,contract,coordD,outgoing,nonaffinity,connection,coefficient,A,B,deriv_const] <;> ring

theorem ricci_along_outgoing {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) :
    pair (ricci m d v r) (outgoing (lapse (m v) r)) (outgoing (lapse (m v) r))=d v/r^2 := by
  have C (i j : Axis) : ricci m d v r i j=nullSource (d v) r i j-3*metric (lapse (m v) r) r i j :=
    eq_sub_of_add_eq (nonlinear_field_equation D H i j)
  simp [pair,contract,C,nullSource,metric,outgoing]; ring

theorem outgoing_raychaudhuri {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) :
    derivativeAlong (outgoing (lapse (m v) r)) (fun w ρ=>thetaPlus (m w) ρ) v r=
      nonaffinity (m v) r*thetaPlus (m v) r-(thetaPlus (m v) r)^2/2-
        pair (ricci m d v r) (outgoing (lapse (m v) r)) (outgoing (lapse (m v) r)) := by
  rw [ricci_along_outgoing D H]
  have V := ((lapse_v_derivative D r).div_const r).deriv
  have R := ((lapse_r_derivative (m v) H).fun_div (hasDerivAt_id' r) H).deriv
  simp only [derivativeAlong,contract,outgoing,coordD,thetaPlus,nonaffinity,V,R,deriv_const,zero_mul,one_mul,add_zero]
  unfold lapseV; field_simp [H]; ring

theorem expansion_sign {r : ℝ} (H : 0<r) (m : ℝ) :
    (thetaPlus m r<0 ↔ r^3<m) ∧ (thetaPlus m r=0 ↔ r^3=m) ∧ (0<thetaPlus m r ↔ m<r^3) := by
  have eq : thetaPlus m r=(r^3-m)/r^2 := by unfold thetaPlus lapse; field_simp [H.ne']
  rw [eq]; have p := sq_pos_of_pos H
  simp [div_lt_iff₀ p,div_pos_iff_of_pos_right p,div_eq_zero_iff,p.ne',sub_eq_zero,sub_neg,sub_pos]

#print axioms outgoing_raychaudhuri
#print axioms null_acceleration
end AdS4CFT3.VaidyaGeometry
