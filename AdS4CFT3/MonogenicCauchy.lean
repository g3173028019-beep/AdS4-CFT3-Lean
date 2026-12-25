import AdS4CFT3.LensSpinorSections
/-! Finite polynomial Cauchy recursion for the real eight-dimensional
Euclidean Dirac operator. It constructs a primitive of every homogeneous
spinor and also allows independent polynomial data at x₀=0. -/
noncomputable section
namespace AdS4CFT3.MonogenicCauchy
open MvPolynomial HopfClifford SevenSpinPolynomials LensSpinorSections SpinorFischerSplit
abbrev Ex:=Axis→₀ℕ
abbrev Deg (d:ℕ):={e:Ex // e.degree=d}
instance (d:ℕ):Fintype (Deg d):=Fintype.ofEquiv (Sym Axis d) (Sym.equivNatSum Axis d)
def first:Axis:=(0,false)
def δ (i:Axis):Ex:=Finsupp.single i 1

def coeffV (F:SevenSpinPolynomials.Field) (e:Ex):Spinor:=fun s=>(F s).coeff e
def build (d:ℕ) (c:Ex→Spinor):SevenSpinPolynomials.Field:=fun s=>∑e:Deg d,monomial e.val (c e.val s)
theorem build_hom (d:ℕ) (c:Ex→Spinor):Hom d (build d c):=by
  intro s;apply IsHomogeneous.sum;intro i _;exact isHomogeneous_monomial _ i.property
theorem build_coeff (d:ℕ) (c:Ex→Spinor) (e:Ex) (he:e.degree=d):coeffV (build d c) e=c e:=by
  classical
  funext s;change (∑j:Deg d,monomial j.val _).coeff e=_
  rw [coeff_sum,Finset.sum_eq_single (⟨e,he⟩:Deg d)]
  · simp
  · intro j _ h;rw [coeff_monomial,if_neg];intro eq;apply h;apply Subtype.ext;simpa [eq_comm] using eq
  · simp
theorem coeff_D (F:SevenSpinPolynomials.Field) (e:Ex):coeffV (dirac F) e=
    ∑ i:Axis,((e i:ℂ)+1) • gamma i (coeffV F (e+δ i)):=by
  funext s;simp only [coeffV,dirac,Finset.sum_apply,cliff,diff,coeff_sum,coeff_C_mul,coeff_pderiv,gamma,Pi.smul_apply,smul_eq_mul,δ]
  apply Finset.sum_congr rfl;intro i _;dsimp [coeffV];ring

def cauchy (base:Ex→Spinor) (rhs:SevenSpinPolynomials.Field):ℕ→Ex→Spinor
  | 0,e=>base e
  | n+1,e=>((n:ℂ)+1)⁻¹ • gamma first (coeffV rhs (e-δ first)-
      ∑ j∈(Finset.univ.erase first),(((e-δ first:Ex) j:ℂ)+1) • gamma j (cauchy base rhs n (e-δ first+δ j)))

def solve (d:ℕ) (base:Ex→Spinor) (rhs:SevenSpinPolynomials.Field):SevenSpinPolynomials.Field:=
  build (d+1) (fun e=>cauchy base rhs (e first) e)
theorem plane (d:ℕ) (base:Ex→Spinor) (rhs:SevenSpinPolynomials.Field) (e:Ex) (he:e.degree=d+1) (h:e first=0):
    coeffV (solve d base rhs) e=base e:=by rw [solve,build_coeff _ _ e he,h,cauchy]

theorem removes (d:ℕ) (base:Ex→Spinor) (G:SevenSpinPolynomials.Field) (e:Ex) (he:e.degree=d):coeffV (dirac (solve d base G)) e=coeffV G e:=by
  classical
  have inc (i:Axis):(e+δ i).degree=d+1:=by rw [map_add,δ,Finsupp.degree_single,he]
  have ec (i:Axis):coeffV (solve d base G) (e+δ i)=cauchy base G ((e+δ i:Ex) first) (e+δ i):=build_coeff _ _ _ (inc i)
  rw [coeff_D,←Finset.add_sum_erase _ _ (Finset.mem_univ first),ec,show (e+δ first:Ex) first=e first+1 by simp [δ],cauchy,add_tsub_cancel_right,
    map_smul,gamma_square,smul_smul,mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero (e first)),one_smul]
  have rest : (∑jj∈Finset.univ.erase first,((e jj:ℂ)+1) • gamma jj (coeffV (solve d base G) (e+δ jj)))=
      ∑jj∈Finset.univ.erase first,((e jj:ℂ)+1) • gamma jj (cauchy base G (e first) (e+δ jj)):=by
    apply Finset.sum_congr rfl;intro j hj;have hj':j≠first:=Finset.ne_of_mem_erase hj
    rw [ec,show (e+δ j:Ex) first=e first by simp [δ,Finsupp.single_apply,hj',Ne.symm hj']]
  rw [rest,sub_add_cancel]

theorem right_inverse (d:ℕ) (base:Ex→Spinor) (G:SevenSpinPolynomials.Field) (h:Hom d G):dirac (solve d base G)=G:=by
  funext s;ext e;by_cases eq:e.degree=d
  · exact congrFun (removes d base G e eq) s
  · have hs:Hom d (dirac (solve d base G)):=hom_dirac (build_hom (d+1) _)
    rw [(hs s).coeff_eq_zero eq,(h s).coeff_eq_zero eq]

/-- The construction respects the exchange of the two actual ambient
Weyl representations; no unwanted factor of two occurs. -/
def FiberChiral (b:Bool) (v:Spinor):Prop:=∀s,bit s≠b→v s=0
theorem spin_flip (b:Bool) {v:Spinor} (h:FiberChiral b v) (i:Axis):FiberChiral (!b) (gamma i v):=by
  have e:∀(a:Fin 4)(s:State),bit (toggle a s)= !(bit s):=by decide
  intro s hs;simp [gamma,h (toggle i.1 s) (by rw [e];cases z:bit s <;> cases b <;> simp_all)]
theorem spin_smul (b:Bool) {v:Spinor} (h:FiberChiral b v) (c:ℂ):FiberChiral b (c • v):=by intro s hs;simp [h s hs]
theorem spin_sub (b:Bool) {v w:Spinor} (h:FiberChiral b v) (g:FiberChiral b w):FiberChiral b (v-w):=by intro s hs;simp [h s hs,g s hs]
theorem spin_sum {ι:Type*} (b:Bool) (t:Finset ι) (f:ι→Spinor) (h:∀j∈t,FiberChiral b (f j)):FiberChiral b (∑j∈t,f j):=by
  intro s hs;rw [Finset.sum_apply];exact Finset.sum_eq_zero fun j hj=>h j hj s hs
theorem cauchy_chiral (b:Bool) (base:Ex→Spinor) (G:SevenSpinPolynomials.Field) (h:Chiral b G) (hb:∀e,FiberChiral (!b) (base e)):
    ∀ n e,FiberChiral (!b) (cauchy base G n e):=by
  intro n;induction n with
  | zero=>exact hb
  | succ n ih=>
    intro e;rw [cauchy];apply spin_smul;apply spin_flip;apply spin_sub
    · intro s hs;rw [coeffV,h s hs];simp
    · apply spin_sum;intro j _;apply spin_smul;simpa using spin_flip (!b) (ih (e-δ first+δ j)) j
theorem solve_chiral (b:Bool) (d:ℕ) (base:Ex→Spinor) (G:SevenSpinPolynomials.Field) (h:Chiral b G) (hb:∀e,FiberChiral (!b) (base e)):
    Chiral (!b) (solve d base G):=by
  intro s hs;change (∑e:Deg (d+1),monomial e.val _)=0;apply Finset.sum_eq_zero;intro e _
  change monomial e.val (cauchy base G (e.val first) e.val s)=0
  rw [cauchy_chiral b base G h hb _ _ s hs,monomial_zero]

end AdS4CFT3.MonogenicCauchy
#print axioms AdS4CFT3.MonogenicCauchy.right_inverse

