import AdS4CFT3.TwistedFlavorPhysical
import AdS4CFT3.TwistedFiniteOrbitSum
/-! # Baryonic/topological covariance of actual finite Bethe spectra
Shift all first-node matter fugacities by q, the other two by 1/q,
and all second holonomies by q. The written relative topological row
fugacity changes to tau/q^k. The original complex genus-three handle
is unchanged, even off shell (where ordinary row factors cannot be
dropped). This is a weight-preserving bijection on the complete genuine
vacuum sets and respects Weyl equivalence. At fixed tau, the surviving
symmetry is the group of kth roots of unity. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
open Complex Finset Filter Abelian
def dress (q:ℂ)(Y:Four):Four:=![q*Y 0,q*Y 1,Y 2/q,Y 3/q]
def move {N:ℕ}(q:ℂ)(z:Point N):Point N:=Sum.elim (fun i=>z (low i)) (fun j=>q*z (high j))
theorem dress_mass (s a b:ℂ):dress (Complex.exp s) (fug (raw 0 a b))=fug (raw s a b):=by
  funext i;fin_cases i <;>simp [dress,fug,raw,fourth,sub_eq_add_neg,Complex.exp_add,Complex.exp_neg] <;>field_simp [Complex.exp_ne_zero] <;>ring
theorem move_inverse {q:ℂ}(hq:q≠0){N:ℕ}(z:Point N):move q⁻¹ (move q z)=z:=by
  funext i;cases i <;>simp [move,low,high,←mul_assoc,hq]
theorem move_act {N:ℕ}(q:ℂ)(g:Weyl N)(z:Point N):move q (act g z)=act g (move q z):=by
  funext u;cases u <;>rfl
theorem move_orbit {N:ℕ}(q:ℂ)(z:Point N):(move q) '' (orbit z)=orbit (move q z):=by
  ext x;constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩;exact ⟨g,(move_act q g z).symm⟩
  · rintro ⟨g,rfl⟩;exact ⟨act g z,⟨g,rfl⟩,move_act q g z⟩
private theorem scal {q:ℂ}(hq:q≠0)(a r:ℂ):(a/q)*(q*r)=a*r:=by field_simp
theorem shifted_num {q:ℂ}(hq:q≠0)(Y:Four)(r:ℂ):numer (dress q Y) (q*r)=numer Y r:=by
  change (1-Y 2/q*(q*r))*(1-Y 3/q*(q*r))=_;rw [scal hq,scal hq];rfl
theorem shifted_den (q:ℂ)(Y:Four)(r:ℂ):denom (dress q Y) (q*r)=q^2*denom Y r:=by
  change (q*Y 0-q*r)*(q*Y 1-q*r)=q^2*((Y 0-r)*(Y 1-r));ring
theorem shifted_scat {q:ℂ}(hq:q≠0)(Y:Four)(r:ℂ):scattering (dress q Y) (q*r)=scattering Y r:=by
  unfold scattering;rw [shifted_num hq,shifted_den]
  change ((q*Y 0)*(q*Y 1))*(numer Y r/(q^2*denom Y r))=_
  rw [←mul_div_assoc,show q*Y 0*(q*Y 1)*numer Y r=q^2*((Y 0*Y 1)*numer Y r) by ring,mul_div_mul_left _ _ (pow_ne_zero _ hq),mul_div_assoc]
theorem shifted_score {q:ℂ}(hq:q≠0)(Y:Four)(r:ℂ):score (dress q Y) (q*r)=score Y r:=by
  have eq:logPrime (dress q Y) (q*r)=logPrime Y r/q:=by
    change -(Y 2/q)/(1-Y 2/q*(q*r))-(Y 3/q)/(1-Y 3/q*(q*r))+1/(q*Y 0-q*r)+1/(q*Y 1-q*r)=_
    rw [scal hq,scal hq,←mul_sub,←mul_sub]
    simp only [logPrime,div_eq_mul_inv,mul_inv];ring
  rw [score,score,eq];field_simp
theorem shifted_rows {q:ℂ}(hq:q≠0){N k:ℕ}(τ:ℂ)(Y:Four)(z:Point N):
    fourRows k (τ/q^k) (dress q Y) (move q z)=fourRows k τ Y z:=by
  have p(i j:Fin N):scattering (dress q Y) (move q z (high j)/move q z (low i))=scattering Y (z (high j)/z (low i)):=by
    change scattering _ ((q*z (high j))/z (low i))=_;rw [mul_div_assoc,shifted_scat hq]
  funext u;cases u with
  | inl i=>change z (low i)^k*(∏j,scattering _ (_/_))=_;simp_rw [p];rfl
  | inr j=>change (τ/q^k)*((q*z (high j))^k*(∏i,scattering _ (_/_)))=_;simp_rw [p];rw [mul_pow];unfold fourRows;field_simp
theorem shifted_jac {q:ℂ}(hq:q≠0){N k:ℕ}(τ:ℂ)(Y:Four)(z:Point N):
    ordinaryFour k (τ/q^k) (dress q Y) (move q z)=ordinaryFour k τ Y z:=by
  have e:pairScore (dress q Y) (move q z)=pairScore Y z:=by
    funext i j;change score _ ((q*z (high j))/z (low i))=_;rw [mul_div_assoc,shifted_score hq];rfl
  unfold ordinaryFour;rw [shifted_rows hq,e]
theorem shifted_matter {q:ℂ}(hq:q≠0){N:ℕ}(Y:Four)(z:Point N)(i j:Fin N):
    fourMatter (dress q Y) (move q z) i j=q^2*fourMatter Y z i j:=by
  change (q*z (high j)-q*Y 0*z (low i))*(q*z (high j)-q*Y 1*z (low i))*(z (low i)-Y 2/q*(q*z (high j)))*(z (low i)-Y 3/q*(q*z (high j)))=_
  rw [scal hq,scal hq];unfold fourMatter;ring
private theorem shifted_cartan {q:ℂ}{N:ℕ}(z:Point N):cartanAt (move q z)=q^(N^2)*cartanAt z:=by
  have e(i:Fin N):(move q z (low i)*move q z (high i))^N=q^N*(z (low i)*z (high i))^N:=by
    change (z (low i)*(q*z (high i)))^N=_;rw [←mul_pow];ring
  unfold cartanAt;simp_rw [e];rw [Finset.prod_mul_distrib];simp [←pow_mul,pow_two]
private theorem shifted_vector {q:ℂ}(hq:q≠0){N:ℕ}(z:Point N)(i j:Fin N):vectorAt (move q z) i j=vectorAt z i j:=by
  by_cases h:i=j
  · simp [vectorAt,h]
  · change (if i=j then 1 else (1-z (low j)/z (low i))*(1-(q*z (high j))/(q*z (high i))))=_
    simp [vectorAt,h,mul_div_mul_left _ _ hq]
theorem shifted_handle {q:ℂ}(hq:q≠0){N k:ℕ}(τ:ℂ)(Y:Four)(z:Point N):
    fourHandle k (τ/q^k) (dress q Y) (move q z)=fourHandle k τ Y z:=by
  have d:denominator (move q z)=q^(N^2)*denominator z:=by unfold denominator;rw [shifted_cartan];simp_rw [shifted_vector hq];ring
  have m:(∏i,∏j,fourMatter (dress q Y) (move q z) i j)=(q^(N^2))^2*(∏i,∏j,fourMatter Y z i j):=by
    simp_rw [shifted_matter hq,Finset.prod_mul_distrib]
    simp only [prod_const,card_univ,Fintype.card_fin,←pow_mul];rw [show 2*N*N=N^2*2 by ring]
  unfold fourHandle;rw [d,m,shifted_jac hq,mul_pow]
  rw [show ∀a b c:ℂ,a*(b*c)=b*(a*c) by intros;ring,mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ hq))]
def ActiveFour {N:ℕ}(k:ℕ)(τ:ℂ)(Y:Four)(z:Point N):Prop:=(∀u,fourRows k τ Y z u=1) ∧ fourHandle k τ Y z≠0
theorem active_move_iff {q:ℂ}(hq:q≠0){N k:ℕ}(τ:ℂ)(Y:Four)(z:Point N):
    ActiveFour k (τ/q^k) (dress q Y) (move q z)↔ActiveFour k τ Y z:=by unfold ActiveFour;rw [shifted_rows hq,shifted_handle hq]
def weightedSpectrumEquiv {q:ℂ}(hq:q≠0)(N k:ℕ)(τ:ℂ)(Y:Four):
    {z:Point N//ActiveFour k τ Y z}≃{w:Point N//ActiveFour k (τ/q^k) (dress q Y) w} where
  toFun z:=⟨move q z.val,(active_move_iff hq τ Y z.val).2 z.property⟩
  invFun w:=⟨move q⁻¹ w.val,(active_move_iff hq τ Y _).1 (by rw [show move q (move q⁻¹ w.val)=w.val by simpa using move_inverse (inv_ne_zero hq) w.val];exact w.property)⟩
  left_inv z:=Subtype.ext (move_inverse hq z.val)
  right_inv w:=Subtype.ext (by simpa using move_inverse (inv_ne_zero hq) w.val)
theorem discrete_spectrum {q:ℂ}{N k:ℕ}(hq:q≠0)(fixed:q^k=1)(τ:ℂ)(Y:Four)(z:Point N):
    (ActiveFour k τ (dress q Y) (move q z)↔ActiveFour k τ Y z) ∧ fourHandle k τ (dress q Y) (move q z)=fourHandle k τ Y z:=by
  simpa [fixed] using And.intro (active_move_iff hq (k:=k) τ Y z) (shifted_handle hq (k:=k) τ Y z)
#print axioms weightedSpectrumEquiv
#print axioms shifted_handle
#print axioms discrete_spectrum
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.Physical
