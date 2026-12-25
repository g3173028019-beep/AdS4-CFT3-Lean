import AdS4CFT3.MellinProtectedTaylorGammaShift
import AdS4CFT3.MellinProtectedR4SemishortAmputation
import AdS4CFT3.MellinProtectedScalarBarnesMoments
import AdS4CFT3.MellinProtectedMixedPrimaryResidues
/-!
# All coefficient probes of the measured R⁴ short pole, from the unfit Gamma trace

At order n the lightcone test multiplies the original kernel by (y)_n/n!.
The shifted Ward tensor and the six polynomial/Gamma factors are not
replaced by the CLPY prediction at any stage of the integral.
-/
namespace AdS4CFT3.MellinProtectedAllTaylorBarnes
open Real MeasureTheory
open MellinContactSphereBetaTriangle (pair vertical)
open MellinProtectedScalarBarnesMoments (y weight shifted shifted_abs shifted_value)
open MellinProtectedMixedPrimaryResidues (Channel angularCharge shape)
open MellinProtectedR4SemishortAmputation (quadratic wave)
noncomputable section

export MellinProtectedTaylorGammaShift (line_re recur)

/-- Quadratic insertion in the shifted Gamma basis at arbitrary Taylor order. -/
theorem three_terms (n:ℕ) (ξ:ℝ):weight (y ξ)*shifted n ξ=
    3*shifted (n+2) ξ-6*((n:ℂ)+1)*shifted (n+1) ξ+
      (3*(n:ℂ)^2+3*n+2)*shifted n ξ:=by
  rw [show n+2=n+1+1 by omega,recur (n+1),recur n]
  unfold weight;push_cast;ring

def integrand (s:Channel) (n:ℕ) (ξ:ℝ):ℂ:=shape s (y ξ)*shifted n ξ
def value (s:Channel) (n:ℕ):ℂ:=(∫ξ,integrand s n ξ)/(n.factorial:ℂ)

theorem quadratic_int (n:ℕ):
    Integrable (fun ξ=>weight (y ξ)*shifted n ξ) ∧
    (∫ξ,weight (y ξ)*shifted n ξ)=
      3*(∫ξ,shifted (n+2) ξ)-6*((n:ℂ)+1)*(∫ξ,shifted (n+1) ξ)+
        (3*(n:ℂ)^2+3*n+2)*(∫ξ,shifted n ξ):=by
  have A:Integrable (fun ξ=>(3:ℂ)*shifted (n+2) ξ):=(shifted_abs _).const_mul _
  have B:Integrable (fun ξ=>6*((n:ℂ)+1)*shifted (n+1) ξ):=(shifted_abs _).const_mul _
  have C:Integrable (fun ξ=>(3*(n:ℂ)^2+3*n+2)*shifted n ξ):=(shifted_abs _).const_mul _
  simp_rw [three_terms]
  refine ⟨(A.sub B).add C,?_⟩
  rw [integral_add (f:=fun ξ=>3*shifted (n+2) ξ-6*((n:ℂ)+1)*shifted (n+1) ξ)
    (g:=fun ξ=>(3*(n:ℂ)^2+3*n+2)*shifted n ξ) (A.sub B) C,
    integral_sub (f:=fun ξ=>3*shifted (n+2) ξ)
      (g:=fun ξ=>6*((n:ℂ)+1)*shifted (n+1) ξ) A B]
  simp_rw [integral_const_mul]

theorem absolute (s:Channel) (n:ℕ):Integrable (integrand s n):=by
  cases s
  · change Integrable (fun ξ=>(1:ℂ)*shifted n ξ)
    simpa only [one_mul] using shifted_abs n
  · exact (quadratic_int n).1

theorem plus (n:ℕ):value .plus n=(wave 0 n:ℂ):=by
  simp only [value,integrand,shape,one_mul,shifted_value,wave,if_pos (Nat.zero_le _),
    Nat.sub_zero,MellinProtectedR4SemishortAmputation.hyper0]
  push_cast
  have F:(n.factorial:ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  field_simp [F]

theorem two (n:ℕ):value .two n=(quadratic n:ℂ):=by
  change (∫ξ,weight (y ξ)*shifted n ξ)/(n.factorial:ℂ)=_
  rw [(quadratic_int n).2,shifted_value,shifted_value,shifted_value]
  simp only [show n+2=n+1+1 by omega,Nat.factorial_succ]
  unfold quadratic;push_cast
  have F:(n.factorial:ℂ)≠0:=by exact_mod_cast n.factorial_ne_zero
  have A:(n:ℂ)+1≠0:=by exact_mod_cast (show (n:ℝ)+1≠0 by positivity)
  have B:(n:ℂ)+2≠0:=by exact_mod_cast (show (n:ℝ)+2≠0 by positivity)
  have C:(n:ℂ)+3≠0:=by exact_mod_cast (show (n:ℝ)+3≠0 by positivity)
  have E:(n:ℂ)+1+1+1=(n:ℂ)+3:=by ring
  have E':(n:ℂ)+1+1=(n:ℂ)+2:=by ring
  rw [E,E']
  field_simp [F,A,B,C] <;> ring

/-- The two measured columns give the CFT extraction from all of the
finite Gamma moments, not simply from a candidate position function.
The established conformal/OPE dictionary supplies the decomposition of
the measured collinear coefficients. No semishort is set to zero in
those inputs, and the B,2 spin-two angular term is retained. -/
theorem all_products (p:ℕ) (hp:2≤p) {u t:ℝ} {a b:ℕ→ℝ}
    (P:∀n,MellinProtectedR4SemishortAmputation.predicted22 u a n=
      angularCharge .plus p*(value .plus n).re)
    (T:∀n,MellinProtectedR4SemishortAmputation.predicted20 t a b n=
      angularCharge .two p*(value .two n).re):
    u=(4096/3)*(p:ℝ)*(p^2-1) ∧ t=(8192/3)*((p:ℝ)^2-1)*(p+3) ∧
      (∀k,a k=0) ∧ (∀k,b k=0):=by
  have pole (s:Channel) (ξ:ℝ):=MellinProtectedMixedPrimaryResidues.all_charges s
    (by exact_mod_cast hp:2≤(p:ℝ)) (y ξ)
  have A:=MellinProtectedR4SemishortAmputation.resolve
    (plus:=angularCharge .plus p) (two:=angularCharge .two p)
    (fun n=>by simpa only [plus,Complex.ofReal_re] using P n)
    (fun n=>by simpa only [two,Complex.ofReal_re] using T n)
  refine ⟨?_,?_,A.2.2⟩
  · rw [A.1];unfold angularCharge;ring
  · rw [A.2.1];unfold angularCharge;ring

#print axioms two
#print axioms all_products
end
end AdS4CFT3.MellinProtectedAllTaylorBarnes
