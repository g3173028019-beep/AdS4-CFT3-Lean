import AdS4CFT3.ThermalHairPolarFluxConservation

/-!
# Scalar-type gravitational S-deformation directly from the physical constraints

For an arbitrary vacuum hyperbolic Schwarzschild–AdS mass, define
L=λ+r f′−2f and X=rC−fJ/(2z). The algebra is organized without dividing
by f′, which is especially useful for negative mass. The deformed
momentum is Q=f X′/L². The off-shell difference from a positive
canonical system is an explicit multiple of the genuine Hamiltonian
constraint. The two vacuum identities are r f′=L−λ+2f and
r L′=λ+2−L; no ODE for an auxiliary reference function is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex
open scoped Topology

def X (r s z : ℂ) (w : Cell) :=r*w 2-s*w 1/(2*z)
def P (r s L lam z : ℂ) (w : Cell) :=L*w 2/2-lam*X r s z w/(2*r)
def Q (r s L lam z : ℂ) (w : Cell) :=P r s L lam z w/L^2

def load (r s L lam z : ℂ) :=(z^2/s+lam*(lam+2)/(r^2*L))/L^2

theorem deformed_first {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0) (L lam γ M : ℂ) (w : Cell) :
    let Z:=(L-lam+2*s)/r
    w 2+r*velocity r 1 s Z 0 0 M γ lam z w 2-
      (Z*w 1+s*velocity r 1 s Z 0 0 M γ lam z w 1)/(2*z)=P r s L lam z w/s := by
  dsimp [P,X,velocity,offSlope,pack];field_simp [rn,sn,zn] <;> ring

/-- The radial derivative of L²Q before differentiating L⁻². Keeping
P and X as symbolic slots avoids any assumed master equation. -/
def Pjet (r s L lam z : ℂ) (w : Cell) (cp : ℂ) :=
  (lam+2-L)/r*w 2/2+L*cp/2-(lam/2)*(P r s L lam z w/s*r-X r s z w)/r^2

theorem deformed_residual {r s L z : ℂ} (rn : r≠0) (sn : s≠0) (lnz : L≠0) (zn : z≠0) (lam γ M : ℂ) (w : Cell) :
    let Z:=(L-lam+2*s)/r;let lp:=(lam+2-L)/r
    (Pjet r s L lam z w (velocity r 1 s Z 0 0 M γ lam z w 2)*L^2-P r s L lam z w*(2*L*lp))/(L^2)^2-
      load r s L lam z*X r s z w=r/(2*L^2)*diagonal r 1 s Z 0 0 γ lam z w := by
  dsimp [Pjet,P,X,load,velocity,offSlope,diagonal,hamiltonLoad,pack]
  field_simp [rn,sn,lnz,zn] <;> ring

theorem no_null_chart {r s L z : ℂ} (rn : r≠0) (sn : s≠0) (lnz : L≠0) (zn : z≠0) (lam γ : ℂ) (w : Cell)
    (diag : diagonal r 1 s ((L-lam+2*s)/r) 0 0 γ lam z w=0)
    (u : X r s z w=0) (v : Q r s L lam z w=0) : w 0=0 ∧ w 1=0 ∧ w 2=0 := by
  have p:P r s L lam z w=0:=(div_eq_zero_iff.mp v).resolve_right (pow_ne_zero _ lnz)
  unfold P at p;rw [u] at p
  have c:w 2=0:=by
    have t:L*w 2/2=0:=by simpa using p
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp t).resolve_right (by norm_num))).resolve_left lnz
  have j:w 1=0:=by
    unfold X at u;rw [c] at u
    have t:s*w 1=0:=by field_simp [zn] at u;linear_combination -u
    exact (mul_eq_zero.mp t).resolve_left sn
  have t:(L/(2*r^2))*w 0=diagonal r 1 s ((L-lam+2*s)/r) 0 0 γ lam z w:=by
    dsimp [diagonal,offSlope,hamiltonLoad];rw [c,j];field_simp [rn,sn,zn] <;> ring
  exact ⟨(mul_eq_zero.mp (t.trans diag)).resolve_left (div_ne_zero lnz (mul_ne_zero (by norm_num) (pow_ne_zero _ rn))),j,c⟩

structure VacuumProfile (R lam : ℝ) (s d L : ℝ→ℝ) : Prop where
  radius : 0<R
  speed : ∀r,R<r → 0<s r
  angular : ∀r,R<r → 0<L r
  metricJet : ∀r,R<r → HasDerivAt s (d r) r
  massIdentity : ∀r,R<r → d r=(L r-lam+2*s r)/r
  deformationJet : ∀r,R<r → HasDerivAt L ((lam+2-L r)/r) r

def master (s : ℝ→ℝ) (z : ℂ) (w : ℝ→Cell) (r : ℝ) :=X r (s r) z (w r)
def impulse (s L : ℝ→ℝ) (lam : ℝ) (z : ℂ) (w : ℝ→Cell) (r : ℝ) :=Q r (s r) (L r) lam z (w r)

structure Propagates (R lam : ℝ) (s L : ℝ→ℝ) (z : ℂ) (u p : ℝ→ℂ) : Prop where
  scalar : ∀r : ℝ,R<r → HasDerivAt u (((L r:ℂ)^2/(s r))*p r) r
  normal : ∀r : ℝ,R<r → HasDerivAt p (load r (s r) (L r) lam z*u r) r

abbrev Einstein (R : ℝ) (s d : ℝ→ℝ) (M : ℝ→ℂ) (γ : ℂ) (lam : ℝ) (z : ℂ) (w : ℝ→Cell) :=
  OnShell R (fun _=>1) (fun r=>(s r:ℂ)) (fun r=>(d r:ℂ)) (fun _=>0) (fun _=>0) M γ lam z w

theorem real_master {R lam : ℝ} {s d L : ℝ→ℝ} (G : VacuumProfile R lam s d L)
    {γ z : ℂ} {M : ℝ→ℂ} {w : ℝ→Cell} (E : Einstein R s d M γ lam z w) (zn : z≠0) :
    Propagates R lam s L z (master s z w) (impulse s L lam z w) := by
  have rr (r : ℝ) : HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have ir (r : ℝ) (e : R<r) : (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne'
  have is (r : ℝ) (e : R<r) : (s r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.speed r e).ne'
  have il (r : ℝ) (e : R<r) : (L r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (G.angular r e).ne'
  have D (r : ℝ) (e : R<r) : (d r:ℂ)=((L r:ℂ)-(lam:ℂ)+2*(s r:ℂ))/(r:ℂ):=by exact_mod_cast G.massIdentity r e
  have uj (r : ℝ) (e : R<r) : HasDerivAt (master s z w) (P r (s r) (L r) lam z (w r)/(s r:ℂ)) r:=by
    apply (((rr r).fun_mul (E.wave r e 2)).fun_sub ((((G.metricJet r e).ofReal_comp).fun_mul (E.wave r e 1)).div_const (2*z))).congr_deriv
    rw [D r e];simpa only [one_mul] using deformed_first (ir r e) (is r e) zn (L r) lam γ (M r) (w r)
  constructor
  · intro r e;apply (uj r e).congr_deriv
    dsimp [impulse,Q];field_simp [il r e,is r e]
  · intro r e
    have lj:HasDerivAt (fun r : ℝ=>(L r:ℂ)) (((lam:ℂ)+2-(L r:ℂ))/(r:ℂ)) r:=by
      simpa only [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ofNat] using (G.deformationJet r e).ofReal_comp
    have pj:HasDerivAt (fun r : ℝ=>P r (s r) (L r) lam z (w r)) (Pjet r (s r) (L r) lam z (w r) (velocity r 1 (s r) (d r) 0 0 (M r) γ lam z (w r) 2)) r:=by
      have A:=(lj.fun_mul (E.wave r e 2)).div_const 2
      have B:=((uj r e).fun_div (rr r) (ir r e)).const_mul ((lam:ℂ)/2)
      convert A.fun_sub B using 1
      · funext t;dsimp [P,master];ring
      · dsimp [Pjet,master];ring
    apply (pj.fun_div (lj.fun_pow 2) (pow_ne_zero _ (il r e))).congr_deriv
    have h:=E.hamiltonian r e;rw [D r e] at h ⊢
    have eq:=deformed_residual (ir r e) (is r e) (il r e) zn lam γ (M r) (w r)
    dsimp only at eq
    rw [h,mul_zero,sub_eq_zero] at eq
    simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat,master] using eq

#print axioms real_master
#print axioms no_null_chart
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
