import AdS4CFT3.SphereSpinLiftPlane
import AdS4CFT3.InternalKillingBracket

/-! Geometric even–odd action internally. The *active* spinorial Lie
derivative is the spin lift of the skew tangential derivative of a
Killing field minus its spin covariant derivative. It is the negative
of the usual infinitesimal pullback convention. Both terms here are
derived with the round Levi-Civita and compatible spin connections. -/
noncomputable section
namespace AdS4CFT3.LensKosmann
open HopfClifford SphereSpinConnection SphereSpinDerivatives BivectorLift LensUnitary
open SphereSpinLiftPlane InternalKillingBracket KillingSuperalgebra Orthosymplectic Matrix

def tangentPart (A : Map) (n : Vec) : Map := A-mix n (A n)

theorem tangent_vector (A : Map) (hA : Skew A) (n : Vec) : dot n (A n)=0 := by
  have h:=hA n n;rw [dot_rev (A n)] at h;linarith

theorem tangentPart_skew (A : Map) (hA : Skew A) (n : Vec) : Skew (tangentPart A n) := by
  rw [skew_iff] at hA ⊢;have hm:=(skew_iff _).mp (mix_skew n (A n))
  intro i j;simp only [tangentPart,LinearMap.sub_apply,Pi.sub_apply,hA i j,hm i j];ring

theorem tangentPart_normal (A : Map) (hA : Skew A) (n : Vec) (hn : dot n n=1) :
    tangentPart A n n=0 := by
  simp only [tangentPart,LinearMap.sub_apply,mix,LinearMap.coe_mk,AddHom.coe_mk,hn,
    dot_rev (A n) n,tangent_vector A hA,one_smul,zero_smul,sub_zero,sub_self]

/-- The tensor used to lift ∇K really is the projected covariant
derivative of K=R A n. -/
theorem tangentPart_derivative (R : ℝ) (hR : R≠0) (A : Map) (n x : Vec) (ht : dot n x=0) :
    tangentPart A n x=projectedDerivative R n x (R • A n) (A x) := by
  simp only [tangentPart,LinearMap.sub_apply,mix,LinearMap.coe_mk,AddHom.coe_mk,ht,zero_smul,zero_sub,
    sub_neg_eq_add,projectedDerivative,dot_scale,dot_rev x (A n),mul_div_cancel_left₀ _ hR]

theorem actual_K_derivative (R : ℝ) (hR : R≠0) (A : Map) {n : ℝ→Vec} {t : ℝ} {x : Vec}
    (hd : HasDerivAt n (R⁻¹ • x) t) : HasDerivAt (fun s=>R • A (n s)) (A x) t := by
  let F:Vec→L[ℝ]Vec := LinearMap.toContinuousLinearMap (R • A)
  have he:=F.hasFDerivAt.comp_hasDerivAt t hd
  change HasDerivAt (fun s=>R • A (n s)) (R • A (R⁻¹ • x)) t at he
  simpa only [map_smul,smul_smul,mul_inv_cancel₀ hR,one_smul] using he

private theorem deriv_rule (S N X : EndSpin) : S*(N*X)-(N*X)*S=(S*N-N*S)*X+N*(S*X-X*S) := by rw [sub_mul,mul_sub];simp only [mul_assoc];abel

theorem tangent_lift (A : Map) (hA : Skew A) (n x : Vec) (hn : dot n n=1) :
    lift (tangentPart A n)*intrinsic n x-intrinsic n x*lift (tangentPart A n)=
      intrinsic n (tangentPart A n x) := by
  let S:=lift (tangentPart A n)
  change S*(slash n*slash x)-(slash n*slash x)*S=_
  calc _=(S*slash n-slash n*S)*slash x+slash n*(S*slash x-slash x*S) := deriv_rule _ _ _
       _=_ := by
         rw [show S*slash n-slash n*S=slash (tangentPart A n n) from covers _ (tangentPart_skew A hA n) n,
           show S*slash x-slash x*S=slash (tangentPart A n x) from covers _ (tangentPart_skew A hA n) x,
           tangentPart_normal A hA n hn,show slash (0:Vec)=0 by simp [slash],zero_mul,zero_add];rfl

def active (R : ℝ) (n : Vec) (A : Map) (v vd : Spinor) := lift (tangentPart A n) v-nabla R n (R • A n) v vd

private theorem connection (R : ℝ) (hR : R≠0) (n y : Vec) :
    connectionTerm R n (R • y)=(1/2:ℂ) • intrinsic n y := by
  rw [connectionTerm,intrinsic,slash_smul,mul_smul_comm,smul_smul];congr 1
  field_simp [show (R:ℂ)≠0 by exact_mod_cast hR]

/-- The active Kosmann derivative in this ambient frame, allowing a
nonconstant spinor with arbitrary true derivative vd along the orbit.
For a constant-frame Killing spinor vd=0; the connection pieces cancel. -/
theorem active_formula (R : ℝ) (hR : R≠0) (n : Vec) (A : Map) (hA : Skew A) (v vd : Spinor) :
    active R n A v vd=lift A v-vd := by
  have hm : lift (tangentPart A n)=lift A-(-1/2:ℂ) • intrinsic n (A n) := by
    change liftMap (A-mix n (A n))=_
    rw [map_sub];change lift A-lift (mix n (A n))=_
    rw [tangent_plane _ _ (tangent_vector A hA n)]
  rw [active,hm,nabla,connection R hR,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smul_apply]
  funext s;simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring

theorem internal_even_odd {k q} (R : ℝ) (hR : R≠0) (n : Vec) (Q P : Odd (Label k q)) (w : RealSpin k q) :
    active R n (physical Q P) w.val 0=((coords k q).symm (ri Q P *ᵥ coords k q w)).val := by
  rw [active_formula R hR n _ (is_Killing Q P),sub_zero,internal_Dirac_bracket]

end AdS4CFT3.LensKosmann
#print axioms AdS4CFT3.LensKosmann.internal_even_odd
#print axioms AdS4CFT3.LensKosmann.actual_K_derivative
