import AdS4CFT3.VaidyaEinsteinMetric

/-!
# Full nonlinear Vaidya Einstein equation in the EF chart

The Ricci tensor is evaluated from derivatives of the actual
Levi-Civita coefficients and both quadratic connection contractions.
No thin-shell distribution identity is needed: for a differentiable
mass profile the only Einstein source is m'(v) dv⊗dv/r². Its trace
vanishes and the cosmological scalar curvature is −12 in L=1 units.
The tensor result is pointwise valid outside r=0, including on F=0.
-/
noncomputable section
namespace AdS4CFT3.VaidyaGeometry
open Real Axis

def divergence (m d : ℝ→ℝ) (v r : ℝ) (i j : Axis) :=
  contract (fun k=>coordD (fun w ρ=>connection m d w ρ k i j) v r k)

def divTable (F fr frr r : ℝ) : Axis→Axis→ℝ
  | time,time => (fr^2+F*frr)/2
  | time,radial | radial,time => -frr/2
  | x,x | y,y => -fr*r-F
  | _,_ => 0

theorem connection_divergence {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) (i j : Axis) :
    divergence m d v r i j=divTable (lapse (m v) r) (lapseR (m v) r) (lapseRR (m v) r) r i j := by
  have A := lapse_r_derivative (m v) H
  have B := lapse_rr_derivative (m v) H
  have K := lapse_vr_derivative (d v) H
  have E := lapse_rv_derivative D r
  have V : deriv (fun w=>lapseR (m w) r/2) v=lapseVR (d v) r/2 := (E.div_const 2).deriv
  have C : deriv (fun ρ=>(lapse (m v) ρ*lapseR (m v) ρ-lapseV (d v) ρ)/2) r=
      (lapseR (m v) r*lapseR (m v) r+lapse (m v) r*lapseRR (m v) r-lapseVR (d v) r)/2 :=
    (((A.fun_mul B).fun_sub K).div_const 2).deriv
  have M : deriv (fun ρ=> -lapseR (m v) ρ/2) r= -lapseRR (m v) r/2 := (B.neg.div_const 2).deriv
  have T : deriv (fun ρ=> -lapse (m v) ρ*ρ) r= -lapseR (m v) r*r+-lapse (m v) r := by
    simpa using (A.neg.fun_mul (hasDerivAt_id' r)).deriv
  cases i <;> cases j <;>
    simp only [divergence,contract,coordD,connection,coefficient,divTable,V,C,M,T,deriv_const,zero_add,add_zero] <;> ring

def traceTerm (m d : ℝ→ℝ) (v r : ℝ) (j k : Axis) :=
  coordD (fun w ρ=>contract (fun i=>connection m d w ρ i j i)) v r k

theorem connection_trace (m d : ℝ→ℝ) (v r : ℝ) (j : Axis) :
    contract (fun i=>connection m d v r i j i)=(if j=radial then 2/r else 0) := by
  cases j <;> simp [contract,connection,coefficient] <;> ring

theorem trace_derivative (m d : ℝ→ℝ) (v : ℝ) {r : ℝ} (H : r≠0) (j k : Axis) :
    traceTerm m d v r j k=(if j=radial ∧ k=radial then -2/r^2 else 0) := by
  have T : deriv (fun ρ:ℝ=>2/ρ) r= -2/r^2 := by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_const r (2:ℝ)).fun_div (hasDerivAt_id' r) H).congr_deriv; ring
  unfold traceTerm; simp_rw [connection_trace]; cases j <;> cases k <;> simp [coordD,T]

def quadTerm (g : Axis→Axis→Axis→ℝ) (i j : Axis) :=
  contract (fun k=>contract (fun l=>g k k l*g l i j-g k j l*g l i k))

def quadTable (F fv fr r : ℝ) : Axis→Axis→ℝ
  | time,time => (F*fr-fv)/r-fr^2/2
  | time,radial | radial,time => -fr/r
  | radial,radial => -2/r^2
  | _,_ => 0

theorem quadratic_connection (F fv fr : ℝ) {r : ℝ} (H : r≠0) (i j : Axis) :
    quadTerm (coefficient F fv fr r) i j=quadTable F fv fr r i j := by
  cases i <;> cases j <;> simp [quadTerm,contract,coefficient,quadTable] <;> field_simp [H] <;> ring

def ricci (m d : ℝ→ℝ) (v r : ℝ) (i j : Axis) :=
  divergence m d v r i j-traceTerm m d v r i j+quadTerm (connection m d v r) i j

def nullSource (d r : ℝ) (i j : Axis) := if i=time ∧ j=time then d/r^2 else 0

theorem nonlinear_field_equation {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) (i j : Axis) :
    ricci m d v r i j+3*metric (lapse (m v) r) r i j=nullSource (d v) r i j := by
  unfold ricci
  rw [connection_divergence D H,trace_derivative m d v H,connection,quadratic_connection _ _ _ H]
  cases i <;> cases j <;> simp [divTable,quadTable,lapse,lapseV,lapseR,lapseRR,metric,nullSource] <;>
    field_simp [H] <;> ring

theorem null_trace (F d r : ℝ) : contract (fun i=>contract (fun j=>inverse F r i j*nullSource d r i j))=0 := by
  simp [contract,nullSource,inverse]

def curvatureScalar (m d : ℝ→ℝ) (v r : ℝ) :=
  contract (fun i=>contract (fun j=>inverse (lapse (m v) r) r i j*ricci m d v r i j))

theorem scalar_curvature {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) :
    curvatureScalar m d v r= -12 := by
  have K (i j : Axis) : ricci m d v r i j=nullSource (d v) r i j-3*metric (lapse (m v) r) r i j :=
    eq_sub_of_add_eq (nonlinear_field_equation D H i j)
  unfold curvatureScalar; simp_rw [K]
  simp [contract,inverse,metric,nullSource]; field_simp [H] <;> ring

#print axioms nonlinear_field_equation
#print axioms scalar_curvature
end AdS4CFT3.VaidyaGeometry
