import AdS4CFT3.AnnularEWCartesianProjection
import AdS4CFT3.AnnularEWSectionFiber

/-!
# The global plane projection is the normalized AdS bulk flux

This verifies dX∧dY in original Cartesian coordinates, rather than
extending a polar-chart Jacobian over its singular axis by assumption.
Twice the signed Jacobian equals the flux of the unit dilation
direction. Hence projected areas give lower bounds in unrestricted
spacelike tangent planes of the spatial slice.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def rateLin (a b c : ℝ) (v : UpperCoord) := a*v.x+b*v.y+c*v.z

theorem linear_jacobian {d : ℝ} (D : 0<d) (x y a b c : ℝ) (v w : UpperCoord) :
    2*(planeRate x v.x d (rateLin a b c v)*planeRate y w.y d (rateLin a b c w)-
       planeRate x w.x d (rateLin a b c w)*planeRate y v.y d (rateLin a b c v))=
       (x*c*(cross3 v w).x+y*c*(cross3 v w).y+(2*d-x*a-y*b)*(cross3 v w).z)/d^2 := by
  have J (r s : ℝ) : (r/sqrt d)*(s/sqrt d)=r*s/d := by
    rw [div_mul_div_comm,←sq,sq_sqrt D.le]
  unfold planeRate
  rw [J,J]; unfold rateLin cross3
  field_simp [D.ne']; ring

theorem global_flux_jacobian {p : UpperCoord} (Z : 0<p.z) (v w : UpperCoord) :
    2*(rateX p v*rateY p w-rateX p w*rateY p v)=coreFlux p v w := by
  let r:=euclidR p
  let a:=p.z*p.x/r
  let b:=p.z*p.y/r
  let c:=(r+p.z)^2/r
  have rp : 0<r := Z.trans_le (hadamard_radial Z)
  have rZ := add_pos rp Z
  have dform (k : UpperCoord) : denRate p k=rateLin a b c k := by
    dsimp [denRate,rateLin,a,b,c,r]; ring
  have normal : 2*planDen p-p.x*a-p.y*b=p.z*c := by
    have R : r^2=norm3 p := euclidR_sq p
    unfold norm3 dot3 at R
    change 2*(p.z*(r+p.z))-p.x*(p.z*p.x/r)-p.y*(p.z*p.y/r)=p.z*((r+p.z)^2/r)
    field_simp [rp.ne']
    linear_combination (norm:=ring_nf) R
  unfold rateX rateY
  simp only [dform]
  rw [linear_jacobian (planDen_positive Z),normal]
  change (p.x*c*(cross3 v w).x+p.y*c*(cross3 v w).y+p.z*c*(cross3 v w).z)/(p.z*(r+p.z))^2=
      dot3 p (cross3 v w)/(p.z^2*r)
  unfold dot3; dsimp only [c]
  field_simp [rp.ne',Z.ne',rZ.ne'] <;> ring

theorem projection_decreases_area {p : UpperCoord} (Z : 0<p.z) (v w : UpperCoord) :
    2*|rateX p v*rateY p w-rateX p w*rateY p v|≤areaGram p v w := by
  have H := core_comass Z v w
  rwa [←global_flux_jacobian Z,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H

theorem actual_polar_radius {t : ℝ} (T : t∈Ioc (0:ℝ) 1) (u φ : ℝ) :
    euclidR (polarPoint t u φ)=exp u := by
  apply (sq_eq_sq₀ (show 0≤euclidR (polarPoint t u φ) from sqrt_nonneg _) (exp_pos _).le).mp
  rw [euclidR_sq]
  change (rho t u*cos φ)*(rho t u*cos φ)+(rho t u*sin φ)*(rho t u*sin φ)+depth t u*depth t u=(exp u)^2
  have tri := sin_sq_add_cos_sq φ
  calc _ = (rho t u)^2+depth t u^2 := by linear_combination (norm:=ring_nf) (rho t u)^2*tri
       _ = _ := by
         unfold rho depth; rw [mul_pow,sq_sqrt (ang_nonneg (Ioc_subset_Icc_self T))]
         unfold ang; ring

theorem physical_shell_radius {t : ℝ} (T : t∈Ioc (0:ℝ) 1) (u φ : ℝ) :
    shellP (polarPoint t u φ)=1/t-1 := by
  rw [shellP,actual_polar_radius T]
  change _/(exp u*t)-1=1/t-1
  field_simp [(exp_pos u).ne',T.1.ne']

theorem tube_outside_core {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u φ : ℝ) {s : ℝ} (S : s∈Ioo (0:ℝ) π) :
    1/a-1≤shellP (polarPoint (zeta a s) (profile a u s) φ) := by
  have H := tube_height A.1 u S
  rw [physical_shell_radius (show zeta a s∈Ioc (0:ℝ) 1 from ⟨H.1,H.2.trans A.2.le⟩)]
  exact sub_le_sub_right (one_div_le_one_div_of_le H.1 H.2) _

#print axioms global_flux_jacobian
#print axioms projection_decreases_area
#print axioms tube_outside_core
end AdS4CFT3.AnnularRT.Wedge
