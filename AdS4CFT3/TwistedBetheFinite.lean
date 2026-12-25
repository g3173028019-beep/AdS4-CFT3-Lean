import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! # Rank-one Bethe localization with the actual logarithmic holonomy Jacobian
Bobev--Hong--Reys arXiv:2203.14981v4 (9)--(12). The rational Cartan
Bethe equations are an input of localization; their solution, elementary
factorization at any CS level, Jacobian, and genus-three exact residue are proved. -/
noncomputable section
namespace AdS4CFT3.Twisted.FiniteBethe
open Complex
def F (D:ℂ→ℂ)(k:ℕ)(x y:ℂ):ℂ:=x^k*D (y/x)
def H (D:ℂ→ℂ)(k:ℕ)(x y:ℂ):ℂ:=y^k*D (y/x)
def IsRoot (D:ℂ→ℂ)(k:ℕ)(x y:ℂ):Prop:=F D k x y=1 ∧ H D k x y=1
theorem diagonal_factorization (D:ℂ→ℂ)(k:ℕ){x y:ℂ}(hx:x≠0):
    IsRoot D k x y ↔ F D k x y=1 ∧ (y/x)^k=1:=by
  unfold IsRoot F H;rw [div_pow]
  constructor
  · rintro ⟨ha,hb⟩;refine ⟨ha,(div_eq_iff (pow_ne_zero k hx)).2 ?_⟩
    have hd:D (y/x)≠0:=by intro h;simp [h] at ha
    rw [one_mul];exact mul_right_cancel₀ hd (hb.trans ha.symm)
  · rintro ⟨ha,hb⟩;refine ⟨ha,?_⟩
    rw [div_eq_iff (pow_ne_zero k hx),one_mul] at hb;simpa [hb] using ha
def hyper (z:ℂ):ℂ:=(1-I*z)^2/(1+I*z)^2
private theorem denom: (1+I:ℂ)≠0:=by intro h;have:=congrArg Complex.re h;norm_num at this
private theorem numer: (1-I:ℂ)≠0:=by intro h;have:=congrArg Complex.re h;norm_num at this
theorem hyper_one:hyper 1= -1:=by
  unfold hyper;simp only [mul_one];rw [div_eq_iff (pow_ne_zero _ denom)]
  linear_combination 2*Complex.I_sq
theorem genus3_root (x y:ℂ):IsRoot hyper 1 x y ↔ x= -1 ∧ y= -1:=by
  constructor
  · intro h
    have hx:x≠0:=by intro h';have:=h.1;simp [F,h'] at this
    obtain ⟨hu,hz⟩:=(diagonal_factorization _ _ hx).1 h
    rw [pow_one,div_eq_one_iff_eq hx] at hz
    rw [←hz,F,pow_one,div_self (hz ▸ hx),hyper_one] at hu
    have hy:y= -1:=by linear_combination -hu
    exact ⟨hz ▸ hy,hy⟩
  · rintro ⟨rfl,rfl⟩
    simp [IsRoot,F,H,hyper_one]
def wiggle (a b s:ℂ):ℂ:=a*Complex.exp (s*b)
@[simp] private theorem wzero (a b:ℂ):wiggle a b 0=a:=by simp [wiggle]
private theorem dwiggle (a b:ℂ):HasDerivAt (wiggle a b) (a*b) 0:=by
  have h:HasDerivAt (fun z:ℂ=>z*b) b 0:=by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℂ)).mul_const b
  have h':HasDerivAt (fun z:ℂ=>Complex.exp (z*b)) b 0:=by
    simpa only [zero_mul,Complex.exp_zero,one_mul] using h.cexp
  exact h'.const_mul a
private theorem dquot {x y v w:ℂ}(hx:x≠0):
    HasDerivAt (fun s:ℂ=>wiggle y w s/wiggle x v s) (y/x*(w-v)) 0:=by
  refine ((dwiggle y w).div (dwiggle x v) (by simpa only [wzero] using hx)).congr_deriv ?_
  rw [wzero,wzero];field_simp [hx] <;>ring
private theorem dpow (a b:ℂ)(k:ℕ):HasDerivAt (fun s:ℂ=>(wiggle a b s)^k) (k*a^k*b) 0:=by
  cases k with
  | zero=>simpa only [pow_zero,Nat.cast_zero,zero_mul] using hasDerivAt_const (0:ℂ) (1:ℂ)
  | succ n=>
    apply ((dwiggle a b).pow (n+1)).congr_deriv
    simp only [wzero,Nat.add_sub_cancel, pow_succ];ring
/-- Actual differentiation along x↦x exp(sv), y↦y exp(sw) in the logarithmic
coordinates of (11); the use of total complex division at the poles is excluded. -/
theorem log_directions {D:ℂ→ℂ}{d x y:ℂ}(hx:x≠0)(hD:HasDerivAt D d (y/x))
    (k:ℕ)(v w:ℂ):
    HasDerivAt (fun s:ℂ=>F D k (wiggle x v s) (wiggle y w s))
      (k*x^k*v*D (y/x)+x^k*d*(y/x)*(w-v)) 0 ∧
    HasDerivAt (fun s:ℂ=>H D k (wiggle x v s) (wiggle y w s))
      (k*y^k*w*D (y/x)+y^k*d*(y/x)*(w-v)) 0:=by
  have hd':HasDerivAt D d (wiggle y w 0/wiggle x v 0):=by simpa only [wzero] using hD
  have dz:HasDerivAt (fun s:ℂ=>D (wiggle y w s/wiggle x v s)) (d*(y/x*(w-v))) 0:=
    HasDerivAt.comp (h:=fun s:ℂ=>wiggle y w s / wiggle x v s) 0 hd' (dquot (x:=x) (y:=y) (v:=v) (w:=w) hx)
  have hx':=(dpow x v k).mul dz
  have hy':=(dpow y w k).mul dz
  refine ⟨hx'.congr_deriv ?_,hy'.congr_deriv ?_⟩ <;>simp only [wzero] <;>ring
def block (k G:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=!![k-G,G;-G,k+G]
theorem det_block (k G:ℂ):(block k G).det=k^2:=by rw [Matrix.det_fin_two];simp [block];ring
theorem bethe_jacobian {D:ℂ→ℂ}{d x y:ℂ}{k:ℕ}(hx:x≠0)(hD:HasDerivAt D d (y/x))
    (h:IsRoot D k x y)(v w:ℂ):
    let G:=d*(y/x)/D (y/x)
    HasDerivAt (fun s:ℂ=>F D k (wiggle x v s) (wiggle y w s)) ((k-G)*v+G*w) 0 ∧
    HasDerivAt (fun s:ℂ=>H D k (wiggle x v s) (wiggle y w s)) (-G*v+(k+G)*w) 0:=by
  dsimp only;obtain ⟨hu,hv⟩:=h
  unfold F at hu;unfold H at hv
  have hne:D (y/x)≠0:=by intro H;rw [H,mul_zero] at hu;exact zero_ne_one hu
  have hx':x^k=1/D (y/x):=(eq_div_iff hne).2 hu
  have hy':y^k=1/D (y/x):=(eq_div_iff hne).2 hv
  obtain ⟨h1,h2⟩:=log_directions hx hD k v w
  constructor
  · apply h1.congr_deriv;rw [hx'];field_simp [hx,hne] <;>ring
  · apply h2.congr_deriv;rw [hy'];field_simp [hx,hne] <;>ring
/-- Prefactor ∏ y_a^(1/2) and the four identical square roots of each
matter factor. The result is independent of the two square-root choices.
All Vandermonde factors are empty products at rank one. -/
def genus3Weight (u m x y J:ℂ):ℂ:=u^4*((x*y/(J*m^4))⁻¹)^2
theorem genus3_finite_exact {u m x y:ℂ}(hf:u^2=I)(hm:m^2= -1+I)
    (root:IsRoot hyper 1 x y)(G:ℂ):
    genus3Weight u m x y (block 1 G).det=4:=by
  obtain ⟨rfl,rfl⟩:=(genus3_root _ _).1 root
  rw [det_block];unfold genus3Weight
  rw [show u^4=(u^2)^2 by ring,show m^4=(m^2)^2 by ring,hf,hm,Complex.I_sq]
  norm_num;ring_nf <;>norm_num [Complex.I_sq] <;>ring
#print axioms bethe_jacobian
#print axioms genus3_finite_exact
end AdS4CFT3.Twisted.FiniteBethe

