import AdS4CFT3.BulkBallHalfspaceGauss
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The actual volume Jacobian and covering of the off-center half-ball

The spherical chart on 0<r<R, 0<θ<π/2, 0<φ<2π is injective. The
omitted meridian and boundary plane are null for Cartesian volume.
The determinant is computed from the actual three derivative columns.
The cosmological curvature factors are not part of this coordinate Jacobian.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.BulkBallGravity

def ballChart (a b : ℝ) (p : Three) := location a b (p 0) (p 1) (p 2)
def parameterInterior (R : ℝ) := Set.pi univ (fun i : Fin 3=>Ioo (low i) (high R i))
def capRegion (a b R : ℝ) := {p : Three | 0<p 2 ∧ (p 0-a)^2+(p 1-b)^2+(p 2)^2<R^2}

theorem actual_column {F : Three→Three} {p : Three} (D : DifferentiableAt ℝ F p) (i : Fin 3) :
    HasDerivAt (fun t=>F (Function.update p i t)) (fderiv ℝ F p (Pi.single i 1)) (p i) := by
  exact D.hasFDerivAt.comp_hasDerivAt_of_eq (p i) (hasDerivAt_update p i (p i)) (by simp)

theorem ballJacobian (a b : ℝ) (p : Three) :
    (fderiv ℝ (ballChart a b) p).det=(p 0)^2*sin (p 1) := by
  have D : DifferentiableAt ℝ (ballChart a b) p := (smooth_location a b).differentiable one_ne_zero p
  have X : fderiv ℝ (ballChart a b) p (Pi.single 0 1)=rad (p 1) (p 2) := by
    apply (actual_column D 0).unique
    simpa [ballChart,Function.update_of_ne] using Jrad a b (p 0) (p 1) (p 2)
  have Y : fderiv ℝ (ballChart a b) p (Pi.single 1 1)=p 0 • mer (p 1) (p 2) := by
    apply (actual_column D 1).unique
    simpa [ballChart,Function.update_of_ne] using Jtheta a b (p 0) (p 1) (p 2)
  have Z : fderiv ℝ (ballChart a b) p (Pi.single 2 1)=(p 0*sin (p 1)) • az (p 2) := by
    apply (actual_column D 2).unique
    simpa [ballChart,Function.update_of_ne] using Jphi a b (p 0) (p 1) (p 2)
  have T : sin (p 1)^2=1-cos (p 1)^2 := by linarith only [sin_sq_add_cos_sq (p 1)]
  have P : sin (p 2)^2=1-cos (p 2)^2 := by linarith only [sin_sq_add_cos_sq (p 2)]
  change LinearMap.det (fderiv ℝ (ballChart a b) p).toLinearMap=_
  rw [←LinearMap.det_toMatrix',Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply,X,Y,Z,rad,mer,az,Pi.smul_apply,smul_eq_mul]
  ring_nf; simp only [P]; linear_combination (sin (p 1)*(p 0)^2)*(sin_sq_add_cos_sq (p 1))

theorem interior_axes {R : ℝ} {p : Three} : p∈parameterInterior R ↔
    p 0∈Ioo 0 R ∧ p 1∈Ioo 0 (π/2) ∧ p 2∈Ioo 0 (2*π) := by
  constructor
  · intro h; exact ⟨h 0 (mem_univ _),h 1 (mem_univ _),h 2 (mem_univ _)⟩
  · rintro ⟨U,V,W⟩ i _; fin_cases i <;> first | exact U | exact V | exact W

theorem spherical_inj (a b R : ℝ) : InjOn (ballChart a b) (parameterInterior R) := by
  intro p hp q hq eq
  obtain ⟨pr,pt,pp⟩:=interior_axes.mp hp; obtain ⟨qr,qt,qp⟩:=interior_axes.mp hq
  have coordinates (i:Fin 3) := congrFun eq i
  have X : p 0*(sin (p 1)*cos (p 2))=q 0*(sin (q 1)*cos (q 2)) := by simpa [ballChart,location,rad] using coordinates 0
  have Y : p 0*(sin (p 1)*sin (p 2))=q 0*(sin (q 1)*sin (q 2)) := by simpa [ballChart,location,rad] using coordinates 1
  have Z : p 0*cos (p 1)=q 0*cos (q 1) := by simpa [ballChart,location,rad] using coordinates 2
  have sph (u : Three) : (u 0*(sin (u 1)*cos (u 2)))^2+(u 0*(sin (u 1)*sin (u 2)))^2+(u 0*cos (u 1))^2=(u 0)^2 := by
    have H:=unit_radial (u 1) (u 2); simp [rad] at H; linear_combination (u 0)^2*H
  have RR : p 0=q 0 := by
    have e:=sph p; rw [X,Y,Z,sph q] at e; nlinarith only [pr.1,qr.1,e]
  rw [←RR] at Z X Y
  have TT : p 1=q 1 := injOn_cos ⟨pt.1.le,by linarith [pt.2,pi_pos]⟩
    ⟨qt.1.le,by linarith [qt.2,pi_pos]⟩ ((mul_right_inj' pr.1.ne').mp Z)
  have sp : 0<sin (p 1) := sin_pos_of_pos_of_lt_pi pt.1 (by linarith [pt.2,pi_pos])
  rw [←TT] at X Y
  have xc:=(mul_right_inj' sp.ne').mp ((mul_right_inj' pr.1.ne').mp X)
  have yc:=(mul_right_inj' sp.ne').mp ((mul_right_inj' pr.1.ne').mp Y)
  have ph (d : ℝ) (h : d∈Ioo 0 (2*π)) : ((1:ℝ),d-π)∈polarCoord.target := by
    change 0<(1:ℝ) ∧ -π<d-π ∧ d-π<π
    exact ⟨zero_lt_one,by linarith [h.1],by linarith [h.2]⟩
  have angles : ((1:ℝ),p 2-π)=((1:ℝ),q 2-π) := by
    apply polarCoord.symm.injOn (ph _ pp) (ph _ qp)
    ext <;> simp [polarCoord,Real.cos_sub,Real.sin_sub,xc,yc]
  have oo:=congrArg Prod.snd angles
  have OO : p 2=q 2 := by dsimp at oo; linarith
  ext i; fin_cases i <;> assumption

/-- Away from the single meridional plane every positive-depth interior
point is reached. Its azimuth is the polar angle of the opposite horizontal
vector plus π, so no angular branch ambiguity remains. -/
theorem chart_covers {a b R : ℝ} (rp : 0<R) {P : Three} (reg : P∈capRegion a b R) (seam : P 1≠b) :
    P∈ballChart a b '' parameterInterior R := by
  obtain ⟨zp,inside⟩:=reg
  let q : ℝ×ℝ := (a-P 0,b-P 1)
  have oq : q∈polarCoord.source := Or.inr (sub_ne_zero.mpr seam.symm)
  let s:=(polarCoord q).1; let ψ:=(polarCoord q).2
  have good:=polarCoord.map_source oq
  have S : 0<s := good.1
  have phase : ψ∈Ioo (-π) π := good.2
  have inv:=polarCoord.left_inv oq
  have X : s*cos ψ=a-P 0 := congrArg Prod.fst inv
  have Y : s*sin ψ=b-P 1 := congrArg Prod.snd inv
  let r:=sqrt (s^2+(P 2)^2)
  have rr : r^2=s^2+(P 2)^2 := sq_sqrt (by positivity)
  have r0 : 0<r := sqrt_pos.mpr (by positivity)
  have zlt : P 2<r := by nlinarith [sq_pos_of_pos S]
  have ss : (P 0-a)^2+(P 1-b)^2=s^2 := by
    rw [show P 0-a= -(s*cos ψ) by linarith only [X],show P 1-b= -(s*sin ψ) by linarith only [Y]]
    linear_combination s^2*(sin_sq_add_cos_sq ψ)
  have hR : r<R := by rw [ss] at inside; nlinarith only [rr,inside,r0,rp]
  let θ:=arccos ((P 2)/r)
  have v0:=div_pos zp r0
  have v1 : P 2/r<1 := (div_lt_one r0).mpr zlt
  have T : θ∈Ioo 0 (π/2) := ⟨arccos_pos.mpr v1,arccos_lt_pi_div_two.mpr v0⟩
  have ct : r*cos θ=P 2 := by dsimp [θ]; rw [cos_arccos (by linarith only [v0]) v1.le]; field_simp
  have st : r*sin θ=s := by
    have es:=sin_sq_add_cos_sq θ
    have ssq : (r*sin θ)^2=s^2 := by linear_combination r^2*es + rr - (r*cos θ+P 2)*ct
    have sp:=sin_pos_of_pos_of_lt_pi T.1 (by linarith [T.2,pi_pos])
    nlinarith only [ssq,mul_pos r0 sp,S]
  refine ⟨![r,θ,ψ+π],interior_axes.mpr ⟨⟨r0,hR⟩,T,by constructor <;> dsimp <;> linarith [phase.1,phase.2]⟩,?_⟩
  ext i; fin_cases i <;> simp [ballChart,location,rad,Real.cos_add,Real.sin_add]
  · linear_combination -X-(cos ψ)*st
  · linear_combination -Y-(sin ψ)*st
  · exact ct

#print axioms ballJacobian
#print axioms chart_covers
end AdS4CFT3.BulkBallGravity
