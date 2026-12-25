import AdS4CFT3.ThermalHairPolarConstraintJacobiLift
import AdS4CFT3.ThermalHairPolarAbelTransport

/-!
# The frequency-polynomial Einstein flow preserves its physical hyperplane

Differentiate the actual undivided ADM residual, including the
background Einstein/KG jets. The tangency law is stated also for
arbitrary radial histories: the only forcing is the original
constraint covector contracted against the error in the five radial
equations. This is the form needed both to propagate the constraint
on the Cauchy ray and to recover the missing lapse equation on the
incoming chart. No analyticity of an arbitrary off-shell wave is
assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
open Set Filter Complex
open scoped Topology

def transport (r d s Z p γ z : ℂ) :=(2*(d+s)/r^2-2*γ*p^2*s+2*z^2/s)/Z

theorem paired_jet {x : ℝ} {A w : ℝ→Cell} {a v : Cell} (J : ∀i,HasDerivAt (fun t=>A t i) (a i) x)
    (V : ∀i,HasDerivAt (fun t=>w t i) (v i) x) :
    HasDerivAt (fun t=>dot (A t) (w t)) (dot a (w x)+dot (A x) v) x :=by
  have t (i : Fin 5):=(J i).fun_mul (V i)
  apply (((((t 0).fun_add (t 1)).fun_add (t 2)).fun_add (t 3)).fun_add (t 4)).congr_deriv
  dsimp only [dot];ring

set_option maxHeartbeats 1500000 in
theorem polynomial_adjoint {x : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ} (G : GeometricJet x d s Z p b M γ)
    (rn : (x:ℂ)≠0) (sn : s x≠0) (zn : Z x≠0) (lam z : ℂ) (w : Cell) :
    let A:=rowCurve d s Z p b γ lam z x
    let v:=polynomialVelocity x (d x) (s x) (Z x) (p x) (b x) (M x) γ lam z w
    dot (fun i=>(rowJet G lam z i).normal) w+dot A v=transport x (d x) (s x) (Z x) (p x) γ z*dot A w :=by
  dsimp [dot,rowCurve,rowJet,cov,Jet.constant,radJet,Jet.plus,Jet.minus,Jet.times,polynomialVelocity,hamiltonLoad,pack,transport]
  field_simp [rn,sn,zn]
  ring

theorem residual_with_error {x : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ} (G : GeometricJet x d s Z p b M γ)
    (rn : (x:ℂ)≠0) (sn : s x≠0) (zn : Z x≠0) (lam z : ℂ) {w : ℝ→Cell} {v : Cell}
    (j : ∀i,HasDerivAt (fun t=>w t i) (v i) x) :
    let A:=rowCurve d s Z p b γ lam z
    let V:=polynomialVelocity x (d x) (s x) (Z x) (p x) (b x) (M x) γ lam z (w x)
    HasDerivAt (fun t=>dot (A t) (w t)) (transport x (d x) (s x) (Z x) (p x) γ z*dot (A x) (w x)+
      dot (A x) (fun i=>v i-V i)) x :=by
  obtain K:=polynomial_adjoint G rn sn zn lam z (w x)
  apply (paired_jet (rowJet_derivative G lam z) j).congr_deriv
  dsimp only at K ⊢
  dsimp only [dot] at K ⊢;linear_combination (norm:=ring) K

theorem preserves_exterior_kernel {R c : ℝ} (rc : R<c)
    {d s Z p b M : ℝ→ℂ} {γ lam z : ℂ} (geo : ∀r,R<r → GeometricJet r d s Z p b M γ)
    (regular : ∀r,R<r → (r:ℂ)≠0 ∧ s r≠0 ∧ Z r≠0) {w : ℝ→Cell}
    (flow : ∀r,R<r → HasDerivAt w (polynomialVelocity r (d r) (s r) (Z r) (p r) (b r) (M r) γ lam z (w r)) r)
    (init : residual c (d c) (s c) (Z c) (p c) (b c) γ lam z (w c)=0) :
    ∀r,R<r → residual r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0 :=by
  let A:=rowCurve d s Z p b γ lam z
  let F:=fun r=>dot (A r) (w r)
  let q:=fun r : ℝ=>transport r (d r) (s r) (Z r) (p r) γ z
  have J (r : ℝ) (er : R<r) : HasDerivAt F (q r*F r) r:=by
    obtain ⟨n,t,u⟩:=regular r er
    have k:=residual_with_error (geo r er) n t u lam z (hasDerivAt_pi.mp (flow r er))
    dsimp only [F,q,A];simpa only [sub_self,dot,mul_zero,add_zero] using k
  intro r rr
  let a:=(R+min r c)/2
  have left:R<a:=by dsimp [a];linarith [lt_min rr rc]
  have ar:a<r:=by dsimp [a];linarith [min_le_left r c]
  have ac:a<c:=by dsimp [a];linarith [min_le_right r c]
  have cont:ContinuousOn q (Ici a):=by
    intro x hx
    have h:=left.trans_le hx
    obtain ⟨n,t,u⟩:=regular x h
    have g:=geo x h
    have hd:=g.lapse.continuousAt;have hs:=g.speed.continuousAt;have hZ:=g.redshift.continuousAt;have hp:=g.profile.continuousAt
    apply ContinuousAt.continuousWithinAt;dsimp only [q,transport]
    fun_prop (disch:=first | assumption | exact pow_ne_zero _ n)
  have K:=Abel.normalized_transport cont (fun x h=>J x (left.trans h)) ac ar
  change F c=0 at init
  rw [init,mul_zero] at K;exact K

#print axioms polynomial_adjoint
#print axioms preserves_exterior_kernel
end AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
