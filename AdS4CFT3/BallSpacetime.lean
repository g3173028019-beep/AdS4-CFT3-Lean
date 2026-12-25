import AdS4CFT3.BallEquation
import AdS4CFT3.BallBoost
import AdS4CFT3.BallRank

/-! # The canonical conformal orbit solves the spacetime Klein–Gordon equation
The Cartesian ball expression is related to the project's actual trigonometric
global-time/radial/sphere-rotation differential operator by a coordinate
calculation, valid in its nonsingular global patch. -/
namespace AdS4CFT3.BallSpacetime
open CartesianHarmonics BallGenerators BallPBW BallBoost BallEquation MvPolynomial SphereRotation
open Filter GlobalWave
open scoped BigOperators Topology
noncomputable section

def ballPoint (ρ : ℝ) (x : TwoSphere) : Y := fun j=>Real.sin ρ*x.val j
def evalR (p : CPoly) (ρ : ℝ) (x : TwoSphere) := atY p (ballPoint ρ x)

theorem norm_ballPoint (ρ : ℝ) (x : TwoSphere) : normSq (ballPoint ρ x)=(Real.sin ρ)^2 := by
  simp [normSq,ballPoint,mul_pow,←Finset.mul_sum,x.property]

def rad (Δ : ℝ) (p : CPoly) (ρ : ℝ) (x : TwoSphere) : ℂ :=
  (((Real.cos ρ)^Δ:ℝ):ℂ)*evalR p ρ x
def field (Δ k : ℝ) (p : CPoly) (t ρ : ℝ) (x : TwoSphere) := phase (Δ+k) t*rad Δ p ρ x

theorem field_eq_ball (Δ k : ℝ) (p : CPoly) (t ρ : ℝ) (hc : 0<Real.cos ρ) (x : TwoSphere) :
    field Δ k p t ρ x=BallBoost.mode Δ k p t (ballPoint ρ x) := by
  have h : 1-(Real.sin ρ)^2=(Real.cos ρ)^2 := by nlinarith [Real.sin_sq_add_cos_sq ρ]
  have he : ((Real.cos ρ)^2)^(Δ/2)= (Real.cos ρ)^Δ := by
    rw [←Real.rpow_two,←Real.rpow_mul hc.le]; congr 1;ring
  simp [field,rad,BallBoost.mode,norm_ballPoint,h,he,evalR,mul_assoc]

def A (ρ : ℝ) := Real.cos ρ/Real.sin ρ
def B (Δ ρ : ℝ) := -Δ*Real.sin ρ/Real.cos ρ

private theorem eval_jet (p : CPoly) (ρ : ℝ) (hs : 0<Real.sin ρ) (x : TwoSphere) :
    HasDerivAt (fun q=>evalR p q x) ((A ρ:ℂ)*evalR (E p) ρ x) ρ := by
  have h := SphereRotation.eval_curve_deriv p (fun j t=>((Real.sin t*x.val j:ℝ):ℂ))
    (fun j=>((Real.cos ρ*x.val j:ℝ):ℂ)) ρ
    (fun j=>((Real.hasDerivAt_sin ρ).mul_const (x.val j)).ofReal_comp)
  apply h.congr_deriv
  unfold A evalR atY E
  simp only [map_sum,map_mul,eval_X,ballPoint,Complex.ofReal_mul,Complex.ofReal_div,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  field_simp [show (Real.sin ρ:ℂ)≠0 by exact_mod_cast hs.ne']

private theorem radial_jet (Δ : ℝ) (p : CPoly) (ρ : ℝ) (hs : 0<Real.sin ρ) (hc : 0<Real.cos ρ)
    (x : TwoSphere) :
    HasDerivAt (fun q=>rad Δ p q x) ((B Δ ρ:ℂ)*rad Δ p ρ x+(A ρ:ℂ)*rad Δ (E p) ρ x) ρ := by
  have hW := ((Real.hasDerivAt_rpow_const (x:=Real.cos ρ) (p:=Δ) (Or.inl hc.ne')).comp ρ
    (Real.hasDerivAt_cos ρ)).ofReal_comp
  apply (hW.mul (eval_jet p ρ hs x)).congr_deriv
  simp only [Function.comp_apply,rad,B,Real.rpow_sub hc,Real.rpow_one]
  push_cast
  field_simp [show (Real.cos ρ:ℂ)≠0 by exact_mod_cast hc.ne']

private theorem A_jet (ρ : ℝ) (hs : 0<Real.sin ρ) : HasDerivAt A (-1/(Real.sin ρ)^2) ρ := by
  apply ((Real.hasDerivAt_cos ρ).div (Real.hasDerivAt_sin ρ) hs.ne').congr_deriv
  have h : -Real.sin ρ*Real.sin ρ-Real.cos ρ*Real.cos ρ= -1 := by nlinarith [Real.sin_sq_add_cos_sq ρ]
  rw [h]
private theorem B_jet (Δ ρ : ℝ) (hc : 0<Real.cos ρ) : HasDerivAt (B Δ) (-Δ/(Real.cos ρ)^2) ρ := by
  apply (((Real.hasDerivAt_sin ρ).const_mul (-Δ)).div (Real.hasDerivAt_cos ρ) hc.ne').congr_deriv
  congr 1
  linear_combination (-Δ)*(Real.sin_sq_add_cos_sq ρ)

private theorem radial_second (Δ : ℝ) (p : CPoly) (ρ : ℝ) (hs : 0<Real.sin ρ) (hc : 0<Real.cos ρ) (x : TwoSphere) :
    deriv (deriv (fun q=>rad Δ p q x)) ρ =
      ((-Δ/(Real.cos ρ)^2:ℝ):ℂ)*rad Δ p ρ x+(B Δ ρ:ℂ)*((B Δ ρ:ℂ)*rad Δ p ρ x+(A ρ:ℂ)*rad Δ (E p) ρ x)+
      ((-1/(Real.sin ρ)^2:ℝ):ℂ)*rad Δ (E p) ρ x+(A ρ:ℂ)*((B Δ ρ:ℂ)*rad Δ (E p) ρ x+(A ρ:ℂ)*rad Δ (E (E p)) ρ x) := by
  have h : deriv (fun q=>rad Δ p q x) =ᶠ[𝓝 ρ] fun q=>(B Δ q:ℂ)*rad Δ p q x+(A q:ℂ)*rad Δ (E p) q x := by
    filter_upwards [Real.continuous_sin.continuousAt.tendsto.eventually_const_lt hs,Real.continuous_cos.continuousAt.tendsto.eventually_const_lt hc] with q h1 h2
    exact (radial_jet Δ p q h1 h2 x).deriv
  have H := (((B_jet Δ ρ hc).ofReal_comp.mul (radial_jet Δ p ρ hs hc x)).add
    ((A_jet ρ hs).ofReal_comp.mul (radial_jet Δ (E p) ρ hs hc x))).deriv
  exact h.deriv_eq.trans (H.trans (by ring))

def dil (u : ℝ) : CPoly→ₐ[ℂ]CPoly := aeval (fun j=>C (u:ℂ)*X j)

private theorem eval_dil (p : CPoly) (ρ : ℝ) (x : TwoSphere) :
    restrictSphere (dil (Real.sin ρ) p) x=evalR p ρ x := by
  change aeval (fun j=>(x.val j:ℂ)) (aeval _ p)=aeval (fun j=>((Real.sin ρ*x.val j:ℝ):ℂ)) p
  rw [MvPolynomial.comp_aeval_apply]; simp

private theorem dil_D (u : ℝ) (p : CPoly) (i : Fin 3) : pderiv i (dil u p)=C (u:ℂ)*dil u (pderiv i p) := by
  unfold dil; rw [AdS4CFT3.ABJM.pderiv_aeval_rule]
  simp [pderiv_X,Pi.single_apply,mul_ite,ite_mul]

private theorem dil_J (u : ℝ) (p : CPoly) (i j : Fin 3) : J i j (dil u p)=dil u (J i j p) := by
  simp only [J,AngularCasimir.planeRotation,dil_D,map_sub,map_mul]
  simp [dil]; ring

private theorem dil_casimir (u : ℝ) (p : CPoly) :
    AngularCasimir.sphereCasimir (dil u p)=dil u (AngularCasimir.sphereCasimir p) := by
  unfold AngularCasimir.sphereCasimir
  change -(C (1/2:ℂ)*∑ i,∑ j,J i j (J i j (dil u p)))=_
  simp only [dil_J,map_neg,map_mul,map_sum]
  congr 2
  simp [dil]

private theorem sphere_jet (p : CPoly) (ρ : ℝ) (x : TwoSphere) :
    angularOperator (evalR p ρ) x=evalR (E (E p)) ρ x+evalR (E p) ρ x-
      (Real.sin ρ:ℂ)^2*evalR (lap p) ρ x := by
  rw [show evalR p ρ=restrictSphere (dil (Real.sin ρ) p) from funext fun z=>(eval_dil p ρ z).symm,
    sphere_rotation_casimir,dil_casimir,eval_dil,casimir_identity]
  have hr : evalR BoundaryFischer.radius ρ x=(Real.sin ρ:ℂ)^2 := by
    have h := norm_ballPoint ρ x
    simp only [normSq,Fin.sum_univ_three] at h
    simpa [evalR,atY,BoundaryFischer.radius] using congrArg Complex.ofReal h
  simp only [evalR,atY,map_add,map_sub,map_mul] at hr ⊢
  rw [hr]

#print axioms sphere_jet

private theorem coefficients (δ k s c : ℂ) (hs : s≠0) (hc : c≠0) (hcircle : s^2+c^2=1) :
    (c/s)^2-1/s^2= -1 ∧
    2*(-δ*s/c)*(c/s)-1/s^2+2/(s*c)*(c/s)-1/s^2= -2*δ ∧
    (-δ*s/c)^2-δ/c^2+2/(s*c)*(-δ*s/c)+(δ+k)^2-δ*(δ-3)/c^2=k*(2*δ+k) := by
  refine ⟨?_,?_,?_⟩
  · field_simp; linear_combination hcircle
  · field_simp; ring
  · have h : 2/(s*c)*(-δ*s/c)= -2*δ/c^2 := by field_simp
    rw [h]
    field_simp
    linear_combination δ^2*hcircle

private theorem scalar_identity (δ k s c w q q1 q2 tr : ℂ) (hs : s≠0) (hc : c≠0)
    (hcircle : s^2+c^2=1) :
    ((-δ/c^2)*(w*q)+(-δ*s/c)*((-δ*s/c)*(w*q)+(c/s)*(w*q1))+
    (-1/s^2)*(w*q1)+(c/s)*((-δ*s/c)*(w*q1)+(c/s)*(w*q2)))+
    (2/(s*c))*((-δ*s/c)*(w*q)+(c/s)*(w*q1))+(δ+k)^2*(w*q)-
      w*(q2+q1-s^2*tr)/s^2 -δ*(δ-3)/c^2*(w*q)=
      w*(tr-q2-2*δ*q1+k*(2*δ+k)*q) := by
  obtain ⟨h2,h1,h0⟩ := coefficients δ k s c hs hc hcircle
  have htr : s^2*(1/s^2)=1 := by field_simp
  linear_combination w*q2*h2+w*q1*h1+w*q*h0+w*tr*htr

/-- Exact equality of differential operators, not only their vanishing
on previously selected eigenfunctions. The φ/t derivatives and the
angular Casimir are the literal ones used in GlobalWave.normalizedKG. -/
theorem geometric_KG_identity (Δ k : ℝ) (p : CPoly) (t ρ : ℝ) (hs : 0<Real.sin ρ) (hc : 0<Real.cos ρ)
    (x : TwoSphere) : GlobalWave.normalizedKG (Δ*(Δ-3)) (field Δ k p) t ρ x=
    phase (Δ+k) t * (((Real.cos ρ)^Δ:ℝ):ℂ)*evalR (reduced (Δ:ℂ) (k:ℂ) p) ρ x := by
  have ht : deriv (deriv (fun q => field Δ k p q ρ x)) t= -((Δ+k:ℝ):ℂ)^2*field Δ k p t ρ x := by
    simp only [field,deriv_mul_const_field',deriv_mul_const_field,phase_second]; ring
  have hr1 : deriv (fun q=>field Δ k p t q x) ρ=phase (Δ+k) t*(
      (B Δ ρ:ℂ)*rad Δ p ρ x+(A ρ:ℂ)*rad Δ (E p) ρ x) := by
    simp only [field,deriv_const_mul_field,(radial_jet Δ p ρ hs hc x).deriv]
  have hr2 : deriv (deriv (fun q=>field Δ k p t q x)) ρ=
      phase (Δ+k) t * deriv (deriv (fun q=>rad Δ p q x)) ρ := by
    simp only [field,deriv_const_mul_field',deriv_const_mul_field]
  have ha : angularOperator (field Δ k p t ρ) x=
      phase (Δ+k) t*(((Real.cos ρ)^Δ:ℝ):ℂ)*
        (evalR (E (E p)) ρ x+evalR (E p) ρ x-(Real.sin ρ:ℂ)^2*evalR (lap p) ρ x) := by
    rw [show field Δ k p t ρ=(fun y=> (phase (Δ+k) t*(((Real.cos ρ)^Δ:ℝ):ℂ))*evalR p ρ y) by
      funext y; simp only [field,rad];ring,angular_const_mul,sphere_jet]
  have hcircle : (Real.sin ρ:ℂ)^2+(Real.cos ρ:ℂ)^2=1 := by exact_mod_cast Real.sin_sq_add_cos_sq ρ
  have h := scalar_identity (Δ:ℂ) (k:ℂ) (Real.sin ρ:ℂ) (Real.cos ρ:ℂ) (((Real.cos ρ)^Δ:ℝ):ℂ)
    (evalR p ρ x) (evalR (E p) ρ x) (evalR (E (E p)) ρ x) (evalR (lap p) ρ x)
    (by exact_mod_cast hs.ne') (by exact_mod_cast hc.ne') hcircle
  unfold normalizedKG
  rw [hr1,hr2,ht,ha,radial_second Δ p ρ hs hc x]
  have hred : evalR (reduced (Δ:ℂ) (k:ℂ) p) ρ x = evalR (lap p) ρ x-evalR (E (E p)) ρ x-
      (2*(Δ:ℂ))*evalR (E p) ρ x+((k:ℂ)*(2*(Δ:ℂ)+(k:ℂ)))*evalR p ρ x := by
    simp [reduced,evalR,atY]
  rw [hred]
  simp only [field,rad,A,B,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination phase (Δ+k) t*h

/-- Under the geometrically normalized full conformal map, *every*
polynomial descendant has KG-satisfying spacetime components. -/
theorem canonical_spacetime_KG (Δ : ℝ) (p : CPoly) (n : ℤ) (t ρ : ℝ)
    (hs : 0<Real.sin ρ) (hc : 0<Real.cos ρ) (x : TwoSphere) :
    normalizedKG (Δ*(Δ-3)) (field Δ (n:ℝ) (embed (Δ:ℂ) p n)) t ρ x=0 := by
  rw [geometric_KG_identity Δ (n:ℝ) _ t ρ hs hc x]
  simp only [Complex.ofReal_intCast,embed_on_shell]
  simp [evalR,atY]


/-- The boundary action and the *geometric* (not postulated) noncompact
bulk generator agree on every component, including all mixed-spin PBW
polynomials. No adjointness or exponentiated noncompact action is assumed. -/
theorem geometric_boundary_P (Δ : ℝ) (p : CPoly) (i : Fin 3) (n : ℤ) (t : ℝ) (y : Y) (hy : normSq y<1) :
    -boostCos i (BallBoost.mode Δ (n:ℝ) (embed (Δ:ℂ) p n)) t y+
    Complex.I*boostSin i (BallBoost.mode Δ (n:ℝ) (embed (Δ:ℂ) p n)) t y =
    BallBoost.mode Δ ((n+1:ℤ):ℝ) (embed (Δ:ℂ) (X i*p) (n+1)) t y := by
  rw [geometric_raise _ _ _ _ _ _ hy,embed_X]
  change _=BallBoost.mode Δ ((n+1:ℤ):ℝ) (raise (Δ:ℂ) ((n+1-1:ℤ):ℂ) i (embed (Δ:ℂ) p (n+1-1))) t y
  simp only [add_sub_cancel_right,Int.cast_add,Int.cast_one,Complex.ofReal_intCast]

theorem geometric_boundary_K (Δ : ℝ) (p : CPoly) (i : Fin 3) (n : ℤ) (t : ℝ) (y : Y) (hy : normSq y<1) :
    boostCos i (BallBoost.mode Δ (n:ℝ) (embed (Δ:ℂ) p n)) t y+
    Complex.I*boostSin i (BallBoost.mode Δ (n:ℝ) (embed (Δ:ℂ) p n)) t y =
    BallBoost.mode Δ ((n-1:ℤ):ℝ) (embed (Δ:ℂ) (bdK (Δ:ℂ) i p) (n-1)) t y := by
  rw [geometric_lower _ _ _ _ _ _ hy,←K_intertwine]
  change _=BallBoost.mode Δ ((n-1:ℤ):ℝ) (lower ((n-1+1:ℤ):ℂ) i (embed (Δ:ℂ) p (n-1+1))) t y
  simp only [sub_add_cancel,Int.cast_sub,Int.cast_one,Complex.ofReal_intCast]

#print axioms geometric_boundary_P
#print axioms geometric_boundary_K

#print axioms geometric_KG_identity
#print axioms canonical_spacetime_KG
end
end AdS4CFT3.BallSpacetime

