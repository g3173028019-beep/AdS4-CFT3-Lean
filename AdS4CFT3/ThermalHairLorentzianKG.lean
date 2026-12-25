import AdS4CFT3.ThermalHairIngoingReal
import AdS4CFT3.ThermalHairOnShellRobin

/-!
# Laplace-frequency separation of the scalar in the real black-hole geometry

The time term of the KG equation is −r²/F ∂²_t after densitization.
The resulting shift at real exponential growth rate s is +s² r²/F,
not a negative angular mass. The real-frequency scattering problem
has the opposite sign. We work with the actual Schwarzschild lapse,
the BF mass −9/4 in AdS units, and an eigenfunction of −Δ_Σ.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qSchwTimeWeight (R r : ℝ) := r^2/qSchwF R r

def qSchwLaplaceShift (R lam s r : ℝ) := lam+s^2*qSchwTimeWeight R r

def qSchwLaplaceResidual (R lam s : ℝ) (u : ℝ→ℝ) (r : ℝ) :=
  deriv (fun z=>z^2*qSchwF R z*deriv u z) r-
    (qSchwPotential r+qSchwLaplaceShift R lam s r)*u r

def qSchwLaplaceKG {X : Type*} (R s : ℝ) (u : ℝ→ℝ) (Y ΔY : X→ℝ) (t r : ℝ) (x : X) :=
  Real.exp (s*t)*qSchwProductResidual R u Y ΔY r x-
    qSchwTimeWeight R r*deriv (fun t' =>deriv (fun b=>Real.exp (s*b)*(u r*Y x)) t') t

lemma qKGExp_jet (s t : ℝ) : HasDerivAt (fun x=>Real.exp (s*x)) (Real.exp (s*t)*s) t := by
  simpa using ((hasDerivAt_id' t).const_mul s).exp

lemma qKGExp_second (s c t : ℝ) : deriv (fun x=>deriv (fun y=>Real.exp (s*y)*c) x) t=Real.exp (s*t)*s^2*c := by
  have e : (fun x=>deriv (fun y=>Real.exp (s*y)*c) x)=(fun x=>Real.exp (s*x)*s*c) :=
    funext fun x=>((qKGExp_jet s x).mul_const c).deriv
  rw [e,(((qKGExp_jet s t).mul_const s).mul_const c).deriv]; ring

theorem bald_lorentzian_KG_factorization {X : Type*} {lam : ℝ} (R s : ℝ) (u : ℝ→ℝ) {Y ΔY : X→ℝ}
    (H : ∀ x, ΔY x= -lam*Y x) (t r : ℝ) (x : X) :
    qSchwLaplaceKG R s u Y ΔY t r x=Real.exp (s*t)*qSchwLaplaceResidual R lam s u r*Y x := by
  unfold qSchwLaplaceKG; rw [qKGExp_second,bald_angular_KG_factorization R u H]
  unfold qSchwLaplaceResidual qSchwAngularResidual qSchwAngularPotential qSchwLaplaceShift; ring

theorem bald_lorentzian_KG_separates {X : Type*} {lam : ℝ} (R s : ℝ) (u : ℝ→ℝ) {Y ΔY : X→ℝ}
    (H : ∀ x, ΔY x= -lam*Y x) (N : ∃ x, Y x≠0) (r : ℝ) :
    (∀ t x, qSchwLaplaceKG R s u Y ΔY t r x=0) ↔ qSchwLaplaceResidual R lam s u r=0 := by
  constructor
  · intro A
    obtain ⟨x,n⟩:=N
    have e:=A 0 x
    rw [bald_lorentzian_KG_factorization R s u H,mul_zero,Real.exp_zero,one_mul] at e
    exact (mul_eq_zero.mp e).resolve_right n
  · intro A t x
    rw [bald_lorentzian_KG_factorization R s u H,A,mul_zero,zero_mul]

def QSchwLaplaceMode (R lam s : ℝ) (u : ℝ→ℝ) :=
  QBFLoadedMode R (fun _=>1) (qSchwF R) (fun r=>(qSchwPotential r+qSchwLaplaceShift R lam s r)*u r) u

lemma qSchwMomentum_real (R : ℝ) (u : ℝ→ℝ) :
    qBFRadialMomentum (fun _=>1) (qSchwF R) u=(fun x=>x^2*qSchwF R x*deriv u x) := by
  funext x; simp [qBFRadialMomentum]

theorem qSchwLaplaceMode_residual {R lam s : ℝ} {u : ℝ→ℝ} (M : QSchwLaplaceMode R lam s u)
    {r : ℝ} (p : R<r) : qSchwLaplaceResidual R lam s u r=0 := by
  unfold qSchwLaplaceResidual
  have J:=(M.equation r p).deriv
  rw [qSchwMomentum_real] at J; exact sub_eq_zero.mpr J

theorem qSchwLaplaceMode_of_local_KG {R lam s : ℝ} {u : ℝ→ℝ} (D : ∀ r, R<r → DifferentiableAt ℝ u r)
    (P : ∀ r, R<r → DifferentiableAt ℝ (fun x=>x^2*qSchwF R x*deriv u x) r)
    (J : ∀ r, R<r → qSchwLaplaceResidual R lam s u r=0) : QSchwLaplaceMode R lam s u := by
  refine ⟨D,fun r p=>?_⟩
  have h:=(P r p).hasDerivAt.congr_deriv (sub_eq_zero.mp (J r p))
  rw [qSchwMomentum_real]; exact h

lemma qSchwTimeWeight_cont {R : ℝ} (P : 0<R) (N : 1<3*R^2) : ContinuousOn (qSchwTimeWeight R) (Ioi R) :=
  (continuousOn_id.pow 2).div (fun _ p=>(qSchwF_cont (P.trans p).ne').continuousWithinAt)
    (fun _ p=>(qSchwF_pos P N p).ne')

lemma qSchwTimeWeight_pos {R r : ℝ} (P : 0<R) (N : 1<3*R^2) (U : R<r) : 0<qSchwTimeWeight R r :=
  div_pos (sq_pos_of_pos (P.trans U)) (qSchwF_pos P N U)

lemma qSchwLaplaceShift_cont {R : ℝ} (lam s : ℝ) (P : 0<R) (N : 1<3*R^2) :
    ContinuousOn (qSchwLaplaceShift R lam s) (Ioi R) :=
  continuousOn_const.add (continuousOn_const.mul (qSchwTimeWeight_cont P N))

lemma qSchwLaplaceShift_pos {R lam s r : ℝ} (P : 0<R) (N : 1<3*R^2)
    (L : 0≤lam) (S : s≠0) (U : R<r) : 0<qSchwLaplaceShift R lam s r :=
  add_pos_of_nonneg_of_pos L (mul_pos (sq_pos_of_ne_zero S) (qSchwTimeWeight_pos P N U))

/-- Exterior C¹ regularity of a mode follows from the equation on the
physical momentum, even though its tip derivative need not exist. -/
lemma qSchwLoaded_deriv_cont {R : ℝ} {h u : ℝ→ℝ} (P : 0<R) (N : 1<3*R^2)
    (M : QBFLoadedMode R (fun _=>1) (qSchwF R) h u) : ContinuousOn (deriv u) (Ioi R) := by
  have C : ContinuousOn (qBFRadialMomentum (fun _=>1) (qSchwF R) u) (Ioi R) :=
    fun r p=>(M.equation r p).continuousAt.continuousWithinAt
  have A : ContinuousOn (fun r=>r^2*qSchwF R r) (Ioi R) :=
    (continuousOn_id.pow 2).mul (fun _ p=>(qSchwF_cont (P.trans p).ne').continuousWithinAt)
  have J r (p : r∈Ioi R) : r^2*qSchwF R r≠0:=(mul_pos (sq_pos_of_pos (P.trans p)) (qSchwF_pos P N p)).ne'
  apply (C.div A J).congr
  intro r p
  change deriv u r=1*r^2*qSchwF R r*deriv u r/(r^2*qSchwF R r)
  rw [one_mul,mul_div_cancel_left₀ _ (J r p)]

#print axioms bald_lorentzian_KG_factorization
#print axioms qSchwLaplaceMode_of_local_KG
end
end AdS4CFT3.Scalar.Thermal
