import AdS4CFT3.TwistedChamberEdge
/-! # True global injectivity for each Bethe branch in a convex angle chamber
This is a secant argument on the full complex log-holonomy space, not a
linearization or just an assertion for the explicit continuum trial. The
averaged scattering is a strictly dissipative complex Laplacian; ker=0
for nonzero real Chern-Simons level. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Finset
def dif {N:ℕ}(w:Point N)(i j:Fin N):ℂ:=w (high j)-w (low i)
def chamber {N:ℕ}(w:Point N):Prop:=∀i j,InStrip (dif w i j)
def logged {N:ℕ}(k:ℝ)(w:Point N)(u:Cartan N):ℂ:=k*w u+(match u with
  | .inl i=>∑j,L (dif w i j)
  | .inr j=>∑i,L (dif w i j))
def conductance {N:ℕ}(a b:Point N)(i j:Fin N):ℂ:=avg (dif a i j) (dif b i j)
theorem finite_secant {N:ℕ}(k:ℝ){a b:Point N}(ha:chamber a)(hb:chamber b):
    logged k b-logged k a=(jMatrix k (conductance a b)).mulVec (b-a):=by
  have e(i j:Fin N):conductance a b i j*((b-a) (high j)-(b-a) (low i))=
      L (dif b i j)-L (dif a i j):=by
    have d:(b-a) (high j)-(b-a) (low i)=dif b i j-dif a i j:=by unfold dif;simp only [Pi.sub_apply];ring
    rw [d];exact (averaged_dissipative (ha i j) (hb i j)).1.symm
  funext u;rw [jac_action];cases u <;>simp only [Pi.sub_apply,logged,tangent] <;>
    change _=_ <;>simp_rw [show ∀i j,conductance a b i j*((b (high j)-a (high j))-(b (low i)-a (low i)))=
      L (dif b i j)-L (dif a i j) from e,Finset.sum_sub_distrib] <;>ring
theorem branch_injective {N:ℕ}{k:ℝ}(hk:k≠0):Set.InjOn (logged (N:=N) k) {w|chamber w}:=by
  intro a ha b hb H
  have J:=det_ne_zero_dissipative (g:=conductance a b) hk (fun i j=>(averaged_dissipative (ha i j) (hb i j)).2)
  have inj:Function.Injective (jMatrix k (conductance a b)).mulVec:=
    Matrix.mulVec_injective_iff_isUnit.mpr ((jMatrix k _).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr J))
  have Eq:=finite_secant k ha hb;rw [H,sub_self] at Eq
  exact (sub_eq_zero.mp (inj (Eq.symm.trans (Matrix.mulVec_zero _).symm))).symm
theorem exp_L {s:ℂ}(hs:InStrip s):Complex.exp (L s)=FiniteBethe.hyper (Complex.exp s):=by
  obtain ⟨h1,h2⟩:=right_regular (inside hs)
  unfold L FiniteBethe.hyper
  rw [two_mul,Complex.exp_add,Complex.exp_sub,Complex.exp_log h1,Complex.exp_log h2,←pow_two,div_pow]
def hol {N:ℕ}(w:Point N):Point N:=fun i=>Complex.exp (w i)
theorem exp_logged {N:ℕ}(k:ℕ){w:Point N}(h:chamber w)(u:Cartan N):
  Complex.exp (logged k w u)=multiplicative k (hol w) u:=by
  have e(i j:Fin N):Complex.exp (L (dif w i j))=FiniteBethe.hyper (hol w (high j)/hol w (low i)):=by
    rw [exp_L (h i j),dif,Complex.exp_sub];rfl
  cases u <;>simp only [logged,multiplicative,Complex.exp_add,Complex.exp_sum,Complex.ofReal_natCast,
    Complex.exp_natCast_mul,e,hol,low,high]
def label {N:ℕ}(k:ℕ)(w:Point N)(n:Cartan N→ℤ):Prop:=∀u,logged k w u=(n u:ℂ)*(2*(Real.pi:ℂ)*I)
theorem exponentiation_iff {N:ℕ}(k:ℕ){w:Point N}(h:chamber w):hol w∈solutionSet N k ↔ ∃n,label k w n:=by
  classical
  constructor
  · intro sol;have e(u:Cartan N):∃n:ℤ,logged k w u=(n:ℂ)*(2*(Real.pi:ℂ)*I):=
      Complex.exp_eq_one_iff.mp ((exp_logged k h u).trans (sol u))
    choose n hn using e;exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩ u;rw [←exp_logged k h u];exact Complex.exp_eq_one_iff.mpr ⟨n u,hn u⟩
theorem unique_with_label {N k:ℕ}(hk:0<k){n:Cartan N→ℤ}{a b:Point N}(ha:chamber a)(hb:chamber b)(la:label k a n)(lb:label k b n):
    a=b:=branch_injective (by exact_mod_cast hk.ne':(k:ℝ)≠0) ha hb (funext fun u=>(la u).trans (lb u).symm)
#print axioms branch_injective
#print axioms exponentiation_iff
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber
