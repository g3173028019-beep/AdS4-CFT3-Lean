import AdS4CFT3.VaidyaDiskEFMetric

/-!
# EF metric, actual derivatives and null-dust connection of AdS₄–Vaidya

Use areal radius r=1/z, advanced time v, and Cartesian planar axes.
In curvature units L=1 the metric is −F dv²+2dv dr+r²(dx²+dy²),
F(v,r)=r²−m(v)/r. All contractions run over the four coordinate labels;
the inverse, metric derivatives and Levi-Civita coefficients below are
derived from the metric, not declared as gravitational source data.
-/
noncomputable section
namespace AdS4CFT3.VaidyaGeometry
open Real AdS4CFT3.VaidyaDisk AdS4CFT3.AnnularHRT

inductive Axis | time | radial | x | y deriving DecidableEq, Fintype
open Axis

def contract (p : Axis→ℝ) := p time+p radial+p x+p y

theorem contract_eq_sum (p : Axis→ℝ) : contract p=∑ i,p i := by
  have E : (Finset.univ : Finset Axis)={time,radial,x,y} := by ext a; cases a <;> simp
  rw [E]; simp [contract]; ring

def lapse (m r : ℝ) := r^2-m/r
def lapseR (m r : ℝ) := 2*r+m/r^2
def lapseRR (m r : ℝ) := 2-2*m/r^3
def lapseV (d r : ℝ) := -d/r
def lapseVR (d r : ℝ) := d/r^2

def metric (F r : ℝ) : Axis→Axis→ℝ
  | time,time => -F
  | time,radial | radial,time => 1
  | x,x | y,y => r^2
  | _,_ => 0

def inverse (F r : ℝ) : Axis→Axis→ℝ
  | time,radial | radial,time => 1
  | radial,radial => F
  | x,x | y,y => 1/r^2
  | _,_ => 0

theorem true_inverse (F : ℝ) {r : ℝ} (H : r≠0) (i j : Axis) :
    contract (fun k=>inverse F r i k*metric F r k j)=(if i=j then 1 else 0) := by
  cases i <;> cases j <;> simp [contract,metric,inverse,H]

def coordD (p : ℝ→ℝ→ℝ) (v r : ℝ) : Axis→ℝ
  | time=>deriv (fun w=>p w r) v
  | radial=>deriv (p v) r
  | x | y=>deriv (fun _:ℝ=>p v r) 0

def metricJet (fv fr r : ℝ) : Axis→Axis→Axis→ℝ
  | time,time,time => -fv
  | radial,time,time => -fr
  | radial,x,x | radial,y,y => 2*r
  | _,_,_ => 0

theorem metric_derivatives {F : ℝ→ℝ→ℝ} {v r fv fr : ℝ}
    (Dv : HasDerivAt (fun s=>F s r) fv v) (Dr : HasDerivAt (F v) fr r) (a i j : Axis) :
    coordD (fun s q=>metric (F s q) q i j) v r a=metricJet fv fr r a i j := by
  have dr2 : deriv (fun q:ℝ=>q^2) r=2*r := by simpa using ((hasDerivAt_id' r).pow 2).deriv
  cases a <;> cases i <;> cases j <;> simp [coordD,metric,metricJet,dr2,Dv.neg.deriv,Dr.neg.deriv,Dr.deriv,Dv.deriv]

def coefficient (F fv fr r : ℝ) : Axis→Axis→Axis→ℝ
  | time,time,time => fr/2
  | time,x,x | time,y,y => -r
  | radial,time,time => (F*fr-fv)/2
  | radial,time,radial | radial,radial,time => -fr/2
  | radial,x,x | radial,y,y => -F*r
  | x,radial,x | x,x,radial | y,radial,y | y,y,radial => 1/r
  | _,_,_ => 0

def leviCivita (F r : ℝ) (D : Axis→Axis→Axis→ℝ) (i j k : Axis) :=
  contract (fun l=>inverse F r i l*(D j l k+D k l j-D l j k))/2

theorem connection_table (F fv fr : ℝ) {r : ℝ} (H : r≠0) (i j k : Axis) :
    leviCivita F r (metricJet fv fr r) i j k=coefficient F fv fr r i j k := by
  cases i <;> cases j <;> cases k <;> simp [coefficient,leviCivita,metricJet,inverse,contract] <;>
    field_simp [H] <;> ring

theorem lapse_r_derivative (m : ℝ) {r : ℝ} (H : r≠0) : HasDerivAt (lapse m) (lapseR m r) r := by
  apply (((hasDerivAt_id' r).pow 2).fun_sub ((hasDerivAt_const r m).fun_div (hasDerivAt_id' r) H)).congr_deriv
  unfold lapseR; field_simp [H]; ring

theorem lapse_rr_derivative (m : ℝ) {r : ℝ} (H : r≠0) : HasDerivAt (lapseR m) (lapseRR m r) r := by
  apply (((hasDerivAt_id' r).const_mul 2).fun_add ((hasDerivAt_const r m).fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 H))).congr_deriv
  unfold lapseRR; dsimp only [Pi.pow_apply]; field_simp [H]; ring

theorem lapse_v_derivative {m : ℝ→ℝ} {v d : ℝ} (D : HasDerivAt m d v) (r : ℝ) :
    HasDerivAt (fun s=>lapse (m s) r) (lapseV d r) v := by
  apply ((D.div_const r).const_sub (r^2)).congr_deriv; unfold lapseV; ring

theorem lapse_vr_derivative (d : ℝ) {r : ℝ} (H : r≠0) : HasDerivAt (lapseV d) (lapseVR d r) r := by
  apply ((hasDerivAt_const r (-d)).fun_div (hasDerivAt_id' r) H).congr_deriv
  unfold lapseVR; ring

theorem lapse_rv_derivative {m : ℝ→ℝ} {v d : ℝ} (D : HasDerivAt m d v) (r : ℝ) :
    HasDerivAt (fun s=>lapseR (m s) r) (lapseVR d r) v :=
  (D.div_const (r^2)).const_add (2*r)

def connection (m d : ℝ→ℝ) (v r : ℝ) := coefficient (lapse (m v) r) (lapseV (d v) r) (lapseR (m v) r) r

theorem physical_connection {m d : ℝ→ℝ} {v r : ℝ} (D : HasDerivAt m (d v) v) (H : r≠0) (i j k : Axis) :
    leviCivita (lapse (m v) r) r (fun a p q=>coordD (fun s ρ=>metric (lapse (m s) ρ) ρ p q) v r a) i j k=
      connection m d v r i j k := by
  have E : (fun a p q=>coordD (fun s ρ=>metric (lapse (m s) ρ) ρ p q) v r a)=
      metricJet (lapseV (d v) r) (lapseR (m v) r) r := by
    funext a p q; exact metric_derivatives (lapse_v_derivative D r) (lapse_r_derivative _ H) a p q
  rw [E]; exact connection_table _ _ _ H _ _ _

theorem radial_coordinate_metric {z : ℝ} (H : z≠0) (v : ℝ) (M : ℝ→ℝ) (η : ℝ) (a b X : Event)
    (V : X.time=v) (Z : X.spatial.z=z) :
    -lapse (η*M v) (1/z)*a.time*b.time+a.time*(-b.spatial.z/z^2)+(-a.spatial.z/z^2)*b.time+
      (1/z)^2*(a.spatial.x*b.spatial.x+a.spatial.y*b.spatial.y)=efInner M η X a b := by
  unfold efInner efBlackening lapse; rw [V,Z]; field_simp [H]; ring

#print axioms physical_connection
#print axioms radial_coordinate_metric
end AdS4CFT3.VaidyaGeometry
