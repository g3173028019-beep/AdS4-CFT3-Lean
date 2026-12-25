import AdS4CFT3.HydroElectricRNPromotedSeed
/-!
# Stationary isobaric vector Einstein equation from the actual coordinate Ricci tensor

In ingoing (v,r) coordinates let δg_vx=H(r), δA_x=a(r).
Freeze dv=dt+dr/U. A radial spatial translation removes H dr dx/U,
and a constant shift x'=x+e c t, c=H(r₀)/r₀², makes δg_tx vanish
at the point r₀. Its first and second derivatives remain K−2H/r
and L−2H/r². This is precisely a zero-value off-diagonal jet, so the
nonlinear Ricci parameter-differentiation machinery applies. The mixed
t-x projection is invariant under the spatial translation.
-/
noncomputable section
set_option maxHeartbeats 750000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Bulk
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci Constraint

def gradN (nx:ℝ):Data:=⟨fun _=>0,fun i=>if i=2 then nx else 0,fun _ _=>0⟩
def tx (i j:I):Bool:=(i=1 ∧ j=2) ∨ (i=2 ∧ j=1)

def metricJet (r U P n nx H K L:ℝ):Off.H:=
  let b:=promoted r U P n (gradN nx)
  ⟨fun a i j=>b.d a i j+(if a=0 ∧ tx i j then K-2*H/r else 0),
   fun a c i j=>b.dd a c i j+(if a=0 ∧ c=0 ∧ tx i j then L-2*H/r^2 else 0)⟩

theorem flattened_jet {r H K L:ℝ} (rn:r≠0) {F D:ℝ→ℝ}
    (F0:F r=H) (F1:HasDerivAt F K r) (F2:HasDerivAt D L r):
    let f:=fun x=>F x-H/r^2*x^2
    f r=0 ∧ HasDerivAt f (K-2*H/r) r ∧
      HasDerivAt (fun x=>D x-H/r^2*(2*x)) (L-2*H/r^2) r := by
  refine ⟨?_,?_,?_⟩
  · dsimp only;rw [F0];field_simp [rn] <;> ring
  · apply (F1.fun_sub (((hasDerivAt_id' r).fun_pow 2).const_mul (H/r^2))).congr_deriv
    field_simp [rn];ring
  · apply (F2.fun_sub (((hasDerivAt_id' r).const_mul 2).const_mul (H/r^2))).congr_deriv;ring

theorem vector_curvature {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n nx H K L:ℝ):
    let g:=Base.metric r U P B
    inv g 1*Off.linearRicci g (metricJet r U P n nx H K L) 1 2=
      (L-2*H/r^2)/2-n*nx/(2*r^3*U) := by
  norm_num [Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
    di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,metricJet,gradN,tx,promoted,pulled,coefficient,Constraint.slope,
    shift,shiftSlope,dt,dtSlope,velocity,Source.tilt,Source.tiltSlope,Fin.sum_univ_four]
  field_simp [rn,un];ring

def electromagnetic (r U n nx ar e:ℝ) (i j:I):ℝ :=
  let A (k l:I):ℝ:=if k=0 ∧ l=1 then n/r^2 else
    if k=0 ∧ l=2 then e*(ar+nx/(U*r)) else if k=1 ∧ l=2 then e*nx/r else 0
  A i j-A j i

def maxwellProjection (r U P B n nx ar e:ℝ):ℝ:=
  let g:=Base.metric r U P B;let f:=electromagnetic r U n nx ar e
  ∑k,inv g 1*inv g k*f 1 k*f 2 k

theorem vector_matter {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n nx ar e:ℝ) :
    maxwellProjection r U P B n nx ar e=e*(-n/r^2*(ar+nx/(U*r))) := by
  norm_num [maxwellProjection,electromagnetic,inv,Base.metric,radial,Fin.sum_univ_four]
  field_simp [rn,un] <;>ring

def equation (r U P B n nx H K L ar e:ℝ):ℝ:=
  let g:=Base.metric r U P B;let h:=metricJet r U P n nx H K L
  inv g 1*Off.ricci g h e 1 2-maxwellProjection r U P B n nx ar e/2

/-- The chemical gradient terms in these two Schwarzschild projections
cancel. In terms of j=H/r² this is (r⁴j′)′+n a′=0. The result depends on
the true second radial derivative L; no vector master equation is assumed. -/
theorem actual_vector_einstein {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n nx H K L ar:ℝ):
    HasDerivAt (equation r U P B n nx H K L ar) ((r^2*L-2*H+n*ar)/(2*r^2)) 0 := by
  let g:=Base.metric r U P B;let h:=metricJet r U P n nx H K L
  have R:=(Off.actual_offdiagonal g h 1 2).const_mul (inv g 1)
  have M:HasDerivAt (maxwellProjection r U P B n nx ar) (-n/r^2*(ar+nx/(U*r))) 0:=by
    have J:HasDerivAt (fun e:ℝ=>e*(-n/r^2*(ar+nx/(U*r)))) (-n/r^2*(ar+nx/(U*r))) 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (-n/r^2*(ar+nx/(U*r)))
    apply J.congr_of_eventuallyEq
    filter_upwards with e;exact vector_matter rn un P B n nx ar e
  apply (R.fun_sub (M.div_const 2)).congr_deriv
  rw [show inv g 1*Off.linearRicci g h 1 2=_ from vector_curvature rn un P B n nx H K L]
  field_simp [un,rn];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Vector.Bulk
