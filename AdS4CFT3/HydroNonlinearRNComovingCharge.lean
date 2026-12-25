import AdS4CFT3.HydroNonlinearRNIdealWard

/-!
# The ideal charge tag is advected, not independently compressed

Substituting the *horizon* charge Q and radius r into the nonlinear
charged conformal Ward system eliminates the mixed pressure and density
derivatives. The coefficient multiplying DQ is proportional to 3−Q²;
it never vanishes off extremality. The horizon area entropy then has a
conserved current for smooth solutions even at zero charge.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def combine (a : ℝ) (u : Covector) (b : ℝ) (v : Covector) : Covector :=
  (a*u.1+b*v.1,a*u.2+b*v.2)

def pressureGrad (Q r : ℝ) (dQ dr : Covector) :=
  combine (2*Q*r^3) dQ (3*(1+Q^2)*r^2) dr
def densityGrad (Q r : ℝ) (dQ dr : Covector) :=
  combine (2*r^2) dQ (4*Q*r) dr
def entropyGrad (r : ℝ) (dr : Covector) : Covector := (8*Real.pi*r*dr.1,8*Real.pi*r*dr.2)

theorem along_combine (y a b : ℝ) (u v : Covector) :
    along y (combine a u b v)=a*along y u+b*along y v := by unfold along combine; dsimp; ring

theorem across_combine (y a b : ℝ) (u v : Covector) :
    across y (combine a u b v)=a*across y u+b*across y v := by unfold across combine; dsimp; ring

theorem horizon_gradients {x : ℝ} {Q r : ℝ → ℝ} {q' r' : ℝ} (q : HasDerivAt Q q' x) (R : HasDerivAt r r' x) :
    HasDerivAt (fun u=>RN.pressure (Q u) (r u)) (2*Q x*r x^3*q'+3*(1+Q x^2)*r x^2*r') x ∧
    HasDerivAt (fun u=>RN.numberDensity (Q u) (r u)) (2*r x^2*q'+4*Q x*r x*r') x ∧
    HasDerivAt (fun u=>RN.entropyDensity (r u)) (8*Real.pi*r x*r') x := by
  refine ⟨?_,?_,?_⟩
  · apply (((q.fun_pow 2).const_add 1).fun_mul (R.fun_pow 3)).congr_deriv; simp; ring
  · apply ((q.const_mul 2).fun_mul (R.fun_pow 2)).congr_deriv; simp; ring
  · apply ((R.fun_pow 2).const_mul (4*Real.pi)).congr_deriv; simp; ring

theorem elimination {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) (y : ℝ) (dQ dr dy : Covector) :
    (2*along y (pressureGrad Q r dQ dr)+3*RN.pressure Q r*across y dy=0 ∧
     chargeWard (RN.numberDensity Q r) y (densityGrad Q r dQ dr) dy=0) ↔
    (along y dQ=0 ∧ 2*along y dr+r*across y dy=0) := by
  unfold pressureGrad densityGrad chargeWard RN.pressure RN.numberDensity
  rw [along_combine,along_combine]
  have nz:2*r^3*(3-Q^2)≠0 := by have :=sub_pos.mpr hot; positivity
  have b:3*(1+Q^2)*r^2≠0 := by positivity
  constructor
  · rintro ⟨E,N⟩
    have g:2*r^3*(3-Q^2)*along y dQ=0 := by linear_combination (norm:=ring) 3*(1+Q^2)*r*N-2*Q*E
    have q:along y dQ=0 := (mul_eq_zero.mp g).resolve_left nz
    refine ⟨q,?_⟩
    have h:3*(1+Q^2)*r^2*(2*along y dr+r*across y dy)=0 := by
      rw [q] at E; linear_combination (norm:=ring) E
    exact (mul_eq_zero.mp h).resolve_left b
  · rintro ⟨q,h⟩; rw [q]; constructor
    · linear_combination (norm:=ring) 3*(1+Q^2)*r^2*h
    · linear_combination (norm:=ring) 2*Q*r*h

theorem area_entropy_conserved {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) (y : ℝ) (dQ dr dy : Covector)
    (energy : 2*along y (pressureGrad Q r dQ dr)+3*RN.pressure Q r*across y dy=0)
    (density : chargeWard (RN.numberDensity Q r) y (densityGrad Q r dQ dr) dy=0) :
    chargeWard (RN.entropyDensity r) y (entropyGrad r dr) dy=0 := by
  have h:=((elimination rp hot y dQ dr dy).mp ⟨energy,density⟩).2
  unfold chargeWard entropyGrad RN.entropyDensity along at *; dsimp
  linear_combination (norm:=ring) (4*Real.pi*r)*h

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
