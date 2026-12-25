import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkScaledPhysicalGraph
/-!
# Actual extremal dyonic response is strictly passive

At zero metric sources the physical power input is the real
Hermitian pairing of the two normalized electric fields with
their actual densitized Maxwell UV currents. It is invariant
under the real unit Hodge rotation, despite mixing fields
with currents. The strict positive-real extremal electric
representative therefore implies strict passivity in every
magnetic angle throughout the nonzero closed causal domain.
The existence theorem uses the same true covariant bulk
solution and not a separately postulated response matrix.
-/
noncomputable section
open Real Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open Polar Polar.Extremal ExtremalAxial ExtremalLab
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def physicalWork (x y p q:ℂ):ℝ:=x.re*p.re+x.im*p.im+(y.re*q.re+y.im*q.im)

lemma actual_hodge_power_identity {c b:ℝ} (angle:c^2+b^2=1) (x y p q:ℂ):
    physicalWork ((c:ℂ)*x+(b:ℂ)*q) ((c:ℂ)*y-(b:ℂ)*p)
      ((c:ℂ)*p+(b:ℂ)*y) ((c:ℂ)*q-(b:ℂ)*x)=physicalWork x y p q:=by
  unfold physicalWork
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,add_zero,zero_add]
  linear_combination (norm:=ring) ((x.re*p.re+x.im*p.im)+(y.re*q.re+y.im*q.im))*angle

lemma physical_work_diagonal (l u x y:ℂ):
    physicalWork x y (l*x) (u*y)=l.re*normSq x+u.re*normSq y:=by
  simp [physicalWork,Complex.mul_re,Complex.mul_im,normSq_apply];ring

lemma rotated_physical_power_pos {c b:ℝ} (angle:c^2+b^2=1) {l u:ℂ}
    (lp:0<l.re) (up:0<u.re) {x y ex ey jx jy:ℂ}
    (X:(c:ℂ)*x+(b:ℂ)*(u*y)=ex) (Y:(c:ℂ)*y-(b:ℂ)*(l*x)=ey)
    (P:(c:ℂ)*(l*x)+(b:ℂ)*y=jx) (Q:(c:ℂ)*(u*y)-(b:ℂ)*x=jy)
    (src:ex≠0∨ey≠0):0<physicalWork ex ey jx jy:=by
  have nz:x≠0∨y≠0:=by
    by_contra! H
    rw [H.1,H.2] at X Y
    have e:ex=0:=by simpa using X.symm
    have f:ey=0:=by simpa using Y.symm
    exact src.elim (fun h=>h e) (fun h=>h f)
  rw [←X,←Y,←P,←Q,actual_hodge_power_identity angle,physical_work_diagonal]
  rcases nz with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos lp (lt_of_le_of_ne (normSq_nonneg _) (fun e=>h (normSq_eq_zero.mp e.symm))))
      (mul_nonneg up.le (normSq_nonneg _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg lp.le (normSq_nonneg _))
      (mul_pos up (lt_of_le_of_ne (normSq_nonneg _) (fun e=>h (normSq_eq_zero.mp e.symm))))

/-- The actual full covariant extremal bulk with zero metric drives
    has a positive definite electromagnetic dissipative part. -/
theorem actual_extremal_full_dyonic_strict_passivity (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {c b:ℝ} (angle:c^2+b^2=1) {ex ey:ℂ} (src:ex≠0∨ey≠0):
    ∃R:Readout,∃U GYY GYA GAA:ℂ,
      let L:=longitudinalL s R
      let jx:=L/labDen L U c b*ex+labHall L U c b*ey
      let jy:=U/labDen L U c b*ey-labHall L U c b*ex
      ActualScaledDyonicLabProfile F s c b R GYY GYA GAA 0 0 ex ey jx jy∧
      0<physicalWork ex ey jx jy:=by
  obtain ⟨R,U,GYY,GYA,GAA,e,lp,up,E⟩:=actual_scaled_extremal_dual_metric F S s0
  obtain ⟨P,Q,det,X,Y,J,K,_,_,_⟩:=E c b angle 0 0 ex ey
  have H:=actual_scaled_bulk_profile_from_metric_fields F S s0 angle P Q
  rw [←e] at H
  dsimp only at H
  rw [X,Y,J,K] at H
  refine ⟨R,U,GYY,GYA,GAA,?_,?_⟩
  · simpa using H
  · simp only [mul_zero,add_zero,sub_zero] at X Y J K
    exact rotated_physical_power_pos angle lp up X Y J K src

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
