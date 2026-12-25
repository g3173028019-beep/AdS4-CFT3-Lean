import AdS4CFT3.HorizonComplexSlice
import AdS4CFT3.HorizonHolomorphicNormal
/-! # Exact nonzero complex Jacobian of the energy-density UV normal form
In coordinates (K,x), ∂_K A=−3 and B=xM with M_*≠0; the otherwise
unneeded derivative ∂_x A cancels in the determinant. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hor.UV
open Joint
def da:E→L[ℂ]ℂ:=fderiv ℂ A centre
def beta:ℂ:=da e₂
def jac:E→L[ℂ]E:=((9:ℂ) • da).prod (M centre • ContinuousLinearMap.snd ℂ ℂ ℂ-(3/2:ℂ) • da)
lemma da_apply(p:E):da p= -3*p.1+beta*p.2:=by
  have e:p=p.1 • e₁+p.2 • e₂:=by apply Prod.ext <;> simp [e₁,e₂]
  have h:da e₁= -3:=derivative_along_axis
  calc da p=da (p.1 • e₁+p.2 • e₂):=congrArg da e
       _=_:=by rw[map_add,map_smul,map_smul,h];change p.1*(-3)+p.2*beta= _;ring
lemma jac_eval(p:E):jac p=(9* (-3*p.1+beta*p.2),M centre*p.2-(3/2)*(-3*p.1+beta*p.2)):=by
  change (9*da p,M centre*p.2-(3/2)*da p)=_;rw[da_apply]
lemma jac_der:HasStrictFDerivAt map jac centre:=by
  have a:strong A centre:=(jets central_close).2.2.2.1
  have m:strong M centre:=(jets central_close).2.2.1
  have k:strong (fun p:E=>p.1^2) centre:=by simpa only [pow_two] using (s1 centre).mul (s1 centre)
  have n:HasStrictFDerivAt N ((9:ℂ) • da) centre:=by
    apply (k.der.fun_mul a.der).congr_fderiv
    apply ContinuousLinearMap.ext;intro z
    change centre.1^2*da z+A centre*((fderiv ℂ (fun p:E=>p.1^2) centre) z)=9*da z
    rw[centre_A,zero_mul,add_zero];norm_num [centre]
  have b:HasStrictFDerivAt B (M centre • ContinuousLinearMap.snd ℂ ℂ ℂ) centre:=by
    have ds:HasStrictFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ ℂ ℂ) centre:=hasStrictFDerivAt_snd
    apply (ds.fun_mul m.der).congr_fderiv
    apply ContinuousLinearMap.ext;intro z
    change centre.2*((fderiv ℂ M centre) z)+M centre*z.2=M centre*z.2
    simp only [centre,zero_mul,zero_add]
  have f:HasStrictFDerivAt (fun p=>freq p*A p) ((3/2:ℂ) • da) centre:=by
    apply ((sf centre).der.fun_mul a.der).congr_fderiv
    apply ContinuousLinearMap.ext;intro z
    change freq centre*da z+A centre*((fderiv ℂ freq centre) z)=(3/2)*da z
    rw[centre_A,zero_mul,add_zero];norm_num [freq,centre]
  exact n.prodMk (b.fun_sub f)
def undo(z:E):E:=( ((z.1/9)-beta*((z.2+(3/2)*(z.1/9))/M centre))/(-3),(z.2+(3/2)*(z.1/9))/M centre )
lemma left(z:E):undo (jac z)=z:=by rw[jac_eval];apply Prod.ext <;> change _=_ <;> simp only [undo,Prod.fst,Prod.snd] <;> field_simp [centre_M_ne] <;> ring
lemma right(z:E):jac (undo z)=z:=by rw[jac_eval];apply Prod.ext <;> change _=_ <;> simp only [undo,Prod.fst,Prod.snd] <;> field_simp [centre_M_ne] <;> ring
def equiv:E≃L[ℂ]E:=ContinuousLinearEquiv.ofBijective jac (LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective left)) (LinearMap.range_eq_top.mpr (Function.RightInverse.surjective right))
lemma equiv_der:HasStrictFDerivAt map (equiv:E→L[ℂ]E) centre:=jac_der
theorem determinant_identity:(9*(-3:ℂ))*(M centre-(3/2)*beta)-(9*beta)*(-(3/2)*(-3:ℂ))= -27*M centre ∧ (-27:ℂ)*M centre≠0:=⟨by ring,mul_ne_zero (by norm_num) centre_M_ne⟩
end AdS4CFT3.Planar.Hor.UV
