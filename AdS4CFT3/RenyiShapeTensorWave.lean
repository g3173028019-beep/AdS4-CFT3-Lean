import AdS4CFT3.RenyiShapeTensorJet
/-! # Linearized Einstein–Maxwell from the full tensor in the deformation channel
Rotated coordinates (r,τ,u,w) have ρ=u+w, y=u−w; the defect's off-diagonal
dρ dy perturbation becomes diagonal ±2 r² v(r) cos τ. We keep both angular
directions, the full Ricci contraction, every constraint, and the Maxwell stress.
The charge affects the result via the actual Reissner–Nordström lapse. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Tensor
open Graviton
def radial(x p b:ℝ):J:=⟨x,fun i=>if i=0 then p else 0,fun i j=>if i=0 ∧ j=0 then b else 0⟩
def hor(a b:J):J:=⟨a.x*b.x,fun i=>a.d i*b.x+a.x*b.d i,
  fun i j=>a.dd i j*b.x+a.d j*b.d i+a.d i*b.d j+a.x*b.dd i j⟩
def spread(x p b:ℝ):J:=⟨x,fun i=>if i=2 ∨ i=3 then p else 0,fun i j=>if (i=2 ∨ i=3) ∧ (j=2 ∨ j=3) then b else 0⟩
def time(x p b:ℝ):J:=⟨x,fun i=>if i=1 then p else 0,fun i j=>if i=1 ∧ j=1 then b else 0⟩
def times(s:ℝ)(a:J):J:=⟨s*a.x,fun i=>s*a.d i,fun i j=>s*a.dd i j⟩
def geom(R F P B ρ:ℝ)(i:I):J:=if i=0 then radial (1/F) (-P/F^2) (2*P^2/F^3-B/F^2)
  else if i=1 then radial F P B else hor (radial (2*R^2) (4*R) 4) (spread (1/ρ^2) (-2/ρ^3) (6/ρ^4))
def shear(R v v₁ v₂ c s:ℝ)(i:I):J:=times (if i=2 then 1 else if i=3 then -1 else 0)
  (hor (radial (2*R^2*v) (4*R*v+2*R^2*v₁) (4*v+8*R*v₁+2*R^2*v₂)) (time c (-s) (-c)))
def response(R F P v v₁ v₂:ℝ):=R^2*F*v₂+(2*R*F+R^2*P)*v₁-R^2/F*v
def orient(i:I):ℝ:=if i=2 then 1 else if i=3 then -1 else 0
def comp(i j:I):ℝ:=if i=j then orient i else 0
def matter(M Q R:ℝ)(g:I→J)(i j:I):ℝ:=
  -3*(if i=j then (g i).x else 0)+2*(∑l,electric Q R i l*electric Q R j l/(g l).x)-
  (if i=j then (g i).x else 0)*(2*Q^2/R^4)/2
def δsource(R F P v c:ℝ)(i j:I):=comp i j*(2*R^2*v*c)*((-1-F-R*P)/R^2)
set_option maxHeartbeats 3000000 in
theorem curvature {R F ρ:ℝ}(hR:R≠0)(hF:F≠0)(hρ:ρ≠0)(P B v v₁ v₂ c s:ℝ)(i j:I):
    δRic (geom R F P B ρ) (shear R v v₁ v₂ c s) i j=
      δsource R F P v c i j-comp i j*c*response R F P v v₁ v₂:=by
  fin_cases i <;> fin_cases j <;>
    norm_num [δRic,Fin.sum_univ_four,δDΓ,δΓ,Γ,lo,dlo,dg0,dg1,di,inv,geom,shear,hor,times,radial,spread,time,δsource,comp,orient,response] <;>
    field_simp [hR,hF,hρ] <;> ring
lemma nonzero {R F ρ:ℝ}(hR:R≠0)(hF:F≠0)(hρ:ρ≠0)(P B:ℝ)(i:I):(geom R F P B ρ i).x≠0:=by
  fin_cases i <;> norm_num [geom,radial,hor,spread,hR,hF,hρ]
lemma matterD{R F ρ:ℝ}(hR:R≠0)(hF:F≠0)(hρ:ρ≠0)(M Q P B v v₁ v₂ c s:ℝ)(i j:I):
    HasDerivAt (fun e=>matter M Q R (affine (geom R F P B ρ) (shear R v v₁ v₂ c s) e) i j)
       (comp i j*(2*R^2*v*c)*(-3-Q^2/R^4)) 0:=by
  have simpD:∀i j:I,∀e:ℝ,matter M Q R (affine (geom R F P B ρ) (shear R v v₁ v₂ c s) e) i j=
      matter M Q R (geom R F P B ρ) i j+e*(comp i j*(2*R^2*v*c)*(-3-Q^2/R^4)):=by
    intro i j e;fin_cases i <;> fin_cases j <;> norm_num [matter,affine,electric,Fin.sum_univ_four,geom,shear,hor,times,radial,spread,time,comp,orient] <;> ring
  simp_rw [simpD];apply lin
/-- Every coordinate component of the physical field equation: not a projection assumed to be master. -/
theorem einstein{M Q R ρ:ℝ}(hR:R≠0)(hF:f M Q R≠0)(hρ:ρ≠0)(v v₁ v₂ c s:ℝ)(i j:I):
    let g:=geom R (f M Q R) (fp M Q R) (fpp M Q R) ρ
    let h:=shear R v v₁ v₂ c s
    HasDerivAt (fun e=>Ric (affine g h e) i j-matter M Q R (affine g h e) i j)
      (-(comp i j*c*response R (f M Q R) (fp M Q R) v v₁ v₂)) 0:=by
  dsimp only;apply ((actual _ _ (nonzero hR hF hρ _ _) i j).fun_sub (matterD hR hF hρ M Q _ _ v v₁ v₂ c s i j)).congr_deriv
  rw [curvature hR hF hρ];unfold δsource;rw [(radial_angular M Q hR).2];ring
def residual(M Q R ρ v v₁ v₂ c s e:ℝ)(i j:I):ℝ:=
  let g:=affine (geom R (f M Q R) (fp M Q R) (fpp M Q R) ρ) (shear R v v₁ v₂ c s) e
  Ric g i j-matter M Q R g i j
/-- A single nonvanishing time slice already forces the radial master equation; the converse
    solves every linearized Einstein constraint at *all* Euclidean times. -/
theorem iff_wave{M Q R ρ:ℝ}(hR:R≠0)(hF:f M Q R≠0)(hρ:ρ≠0)(v v₁ v₂:ℝ):
    (∀τ:ℝ,∀i j:I,deriv (fun e=>residual M Q R ρ v v₁ v₂ (Real.cos τ) (Real.sin τ) e i j) 0=0) ↔
       response R (f M Q R) (fp M Q R) v v₁ v₂=0:=by
  unfold residual;constructor
  · intro h;have h0:=h 0 2 2;rw [(einstein hR hF hρ _ _ _ _ _ _ _).deriv] at h0;simpa [comp,orient] using h0
  · intro h τ i j;rw [(einstein hR hF hρ _ _ _ _ _ _ _).deriv,h];ring
end AdS4CFT3.Renyi.Shape.Tensor
