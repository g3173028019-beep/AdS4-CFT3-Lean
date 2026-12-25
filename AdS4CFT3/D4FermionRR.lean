import AdS4CFT3.D4FermionClifford

/-! RR flux in the kappa-fixed quadratic Dirac operator, for the flux-cancelled static
D4 on CP² with calibrated orientation. We use the standard IIA quadratic brane
action of Martucci--Rosseel--Van den Bleeken--Van Proeyen, hep-th/0504041,
eqs. (3),(4),(82); H=0 and the dilaton is constant. In units of the CP³ radius
the two gamma slashes are 2(K₁+K₂+K₃) and 6Γ^{0123}. The AdS radius is half
the CP³ radius. This file evaluates the action's Clifford contractions, not the
worldvolume path integral or an assumed uniform Dirac mass. -/
noncomputable section
namespace AdS4CFT3.D4FermionRR
open D4FermionClifford

def col : Fin 4 → Row := ![comp k1 ch,comp k2 ch,comp k3 ch,vol]
def sgn (a : Fin 5) (j : Fin 4) : Bool := match j.val with
 | 0 => a=1 || a=2
 | 1 => a=3 || a=4
 | 2 => false
 | _ => a≠0

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
theorem conj_rows : ∀ a j, comp (up (tangent a)) (comp (col j) (gam (tangent a)))=
    if sgn a j then col j else shift 2 (col j) := by decide

/-- The worldvolume Clifford trace (raised left, lowered right). -/
def tr (M : End) : End := ∑ a,act (up (tangent a))*(M*act (gam (tangent a)))
theorem tr_add (M N:End) : tr (M+N)=tr M+tr N := by
  simp [tr,add_mul,mul_add,Finset.sum_add_distrib]
theorem tr_smul (z:ℂ) (M:End) : tr (z • M)=z • tr M := by
  simp [tr,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Finset.smul_sum]
theorem tr_basis (j:Fin 4) : tr (act (col j))=∑ a:Fin 5,if sgn a j then act (col j) else -act (col j) := by
  unfold tr;apply Finset.sum_congr rfl;intro a _
  rw [←act_comp,←act_comp,conj_rows];split <;> simp_all [act_neg]
theorem trace_weights :
    tr (act (col 0))= -(act (col 0)) ∧ tr (act (col 1))= -(act (col 1)) ∧
    tr (act (col 2))= (-5:ℂ) • act (col 2) ∧ tr (act (col 3))=(3:ℂ) • act (col 3) := by
  simp only [tr_basis,Fin.sum_univ_succ,Fin.isValue]
  norm_num [sgn] <;> constructor <;> module

def F2ch : End := act (col 0)+act (col 1)+act (col 2)
def F4 : End := act (col 3)
/-- R(ΓᵃWₐ−Δ); both the covariant derivative's gravitino term and the
dilatino subtraction are kept. R is the internal string-frame radius. -/
def mass : End := (-1/8:ℂ) •
  (tr ((2:ℂ) • F2ch+(6:ℂ) • F4)+(6:ℂ) • F2ch-(6:ℂ) • F4)
theorem rr_contract : mass = (-1/2:ℂ) • (act (col 0)+act (col 1)-act (col 2))
    -(3/2:ℂ) • act (col 3) := by
  rcases trace_weights with ⟨a,b,c,d⟩
  simp only [mass,F2ch,F4,tr_add,tr_smul,a,b,c,d]
  module

def triple := comp k1 (comp k2 k3)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1500000 in
theorem time_rows :
    comp (gam 0) (col 0) = shift 2 (comp k2 kap) ∧
    comp (gam 0) (col 1) = shift 2 (comp k1 kap) ∧
    comp (gam 0) (col 2) = comp triple kap ∧
    comp (gam 0) (col 3) = comp k3 kap := by decide

/-- The global-time RR Hamiltonian includes R_AdS/R=1/2. -/
def ham : End := (-Complex.I/2:ℂ) • (act (gam 0)*mass)
theorem ham_reduced :
    ham = (-Complex.I/4:ℂ) • ((act k1+act k2+act triple-(3:ℂ) • act k3)*act kap) := by
  simp only [ham,rr_contract,mul_sub,mul_add,Algebra.mul_smul_comm,←act_comp,
    time_rows.1,time_rows.2.1,time_rows.2.2.1,time_rows.2.2.2,act_neg]
  simp only [sub_mul,add_mul,Algebra.smul_mul_assoc,act_comp]
  module

theorem biv_apply (j:Fin 5) (v:Spin) (s:State) : act (bivRow j) v s=
    (if (bits s).getLsbD j then -Complex.I else Complex.I)*v s := by
  change unitPhase (phaseAt (bivRow j) s)*v (atState (bivRow j) s)=_
  rw [biv_state,biv_phase];cases h : (bits s).getLsbD j <;> simp [unitPhase]

/-- Twice the grade-resolved effective RR mass. On positive normal chirality,
grades 0,1,2 give −1,−1,−3; on negative chirality they give 3,1,1. -/
def gradeMass (a b c:Bool):ℤ :=
  if c then (if !a && !b then 3 else 1) else (if a && b then -3 else -1)
def twiceMass (s:State) : ℤ := gradeMass ((bits s).getLsbD 2) ((bits s).getLsbD 3) ((bits s).getLsbD 4)
def eig (b:Bool):ℂ:=if b then -Complex.I else Complex.I
private theorem eval_mass (a b c:Bool) (k t:ℂ) :
  (-Complex.I/4)*(k*((eig a*t+eig b*t+eig a*(eig b*(eig c*t)))-3*(eig c*t)))=
  k*(gradeMass a b c:ℂ)/2*t := by
  have I4:Complex.I^4=1:=by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq];norm_num
  cases a <;> cases b <;> cases c <;> norm_num [eig,gradeMass] <;> ring_nf <;> norm_num [Complex.I_sq,I4] <;> ring

theorem rr_on_kappa (k:ℂ) (v:Spin) (hv:act kap v=k • v) (s:State) :
    ham v s=k*(twiceMass s:ℂ)/2*v s := by
  rw [ham_reduced]
  simp only [LinearMap.smul_apply,Module.End.mul_apply,hv,map_smul,LinearMap.sub_apply,
    LinearMap.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul,triple,act_comp,
    kahler_rows.1,kahler_rows.2.1,kahler_rows.2.2,biv_apply]
  exact eval_mass _ _ _ k (v s)

#print axioms rr_contract
#print axioms rr_on_kappa
end AdS4CFT3.D4FermionRR
