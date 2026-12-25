import AdS4CFT3.D4FluxTwoFlavorOperatorSpace
import AdS4CFT3.D4FluxCoincidentFlavorWeights

/-! # Fully equal rank-two monopoles: Cartan character of their color polynomials

Weights of the three independent binary-pencil coefficients are +2,0,−2.
Degree-p monomials in them correspond exactly to unordered pairs of
weights of the single-color degree-p symmetric doublet. This is the
microscopic reason for the symmetric square, rather than a tensor
square, in the last branch of arXiv:1007.4560 (2.23). -/
noncomputable section
namespace AdS4CFT3.D4FluxTwoFlavorPlethysm
open Matrix Complex Finset
open D4FluxTwoFlavorColorLaw (val P)
open D4FluxTwoFlavorDeterminantPencil (M coefficients mixed)
open D4FluxTwoFlavorOperatorSpace (pull pull_eval)
open D4FluxRankTwoGroundCharacter (chi)
open D4FluxCoincidentFlavorWeights (w eigenweights)
abbrev Ex (p:ℕ):={e:Fin 3→₀ℕ // e.degree=p}
abbrev PairW (p:ℕ):={q:Fin (p+1)×Fin (p+1)//q.1≤q.2}
def triple (a b c:ℕ):Fin 3→₀ℕ:=Finsupp.equivFunOnFinite.symm ![a,b,c]
theorem degrees (e:Fin 3→₀ℕ):e.degree=e 0+e 1+e 2:=by simp [Finsupp.degree_eq_sum,Fin.sum_univ_three]
def pairs (p:ℕ):Ex p≃PairW p where
  toFun e:=by
    have q:=(degrees e.val).symm.trans e.property
    exact ⟨(⟨e.val 0,by omega⟩,⟨e.val 0+e.val 1,by omega⟩),by change e.val 0≤e.val 0+e.val 1;omega⟩
  invFun x:=by
    let i:=x.val.1.val;let j:=x.val.2.val
    have h:i≤j:=x.property;have m:j≤p:=by change x.val.2.val≤p;omega
    exact ⟨triple i (j-i) (p-j),by rw [degrees];change i+(j-i)+(p-j)=p;omega⟩
  left_inv e:=by
    apply Subtype.ext;ext i
    have d:=(degrees e.val).symm.trans e.property
    fin_cases i <;>change _=_ <;>simp [triple] <;>omega
  right_inv x:=by
    apply Subtype.ext;apply Prod.ext <;>apply Fin.ext
    · rfl
    · change x.val.1.val+(x.val.2.val-x.val.1.val)=x.val.2.val
      have h:x.val.1.val≤x.val.2.val:=x.property;omega
theorem flavor_action (A B:M) {r:ℂ} (nz:r≠0):
    coefficients (r•A) (r⁻¹•B)=![r^2*coefficients A B 0,coefficients A B 1,r⁻¹^2*coefficients A B 2] := by
  ext j;fin_cases j <;>simp [coefficients,Matrix.det_fin_two,Matrix.smul_apply,mixed] <;>field_simp <;>ring
def op (e:Fin 3→₀ℕ):P 2:=pull (MvPolynomial.monomial e 1)
theorem op_eval (e:Fin 3→₀ℕ) (A B:M):val (op e) A B=∏j,(coefficients A B j)^(e j):=by
  simp [op,pull_eval,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
theorem eigenvalue {p:ℕ} (e:Ex p) {r:ℂ} (nz:r≠0) (A B:M):
    val (op e.val) (r•A) (r⁻¹•B)=w p ((pairs p e).val.1.val) r*w p ((pairs p e).val.2.val) r*
      val (op e.val) A B := by
  rw [op_eval,op_eval,flavor_action A B nz]
  let i:=e.val 0;let j:=e.val 1;let k:=e.val 2
  have hp:i+j+k=p:=(degrees e.val).symm.trans e.property
  have phase:(r^2)^i*(r⁻¹^2)^k=w p i r*w p (i+j) r:=by
    rw [w,w,←zpow_add₀ nz,←pow_mul,←pow_mul,inv_pow,←zpow_natCast,←zpow_natCast,←_root_.zpow_neg,←zpow_add₀ nz]
    congr 1;push_cast;omega
  change (∏j,![r^2*coefficients A B 0,coefficients A B 1,r⁻¹^2*coefficients A B 2] j^(e.val j))=
    w p i r*w p (i+j) r*(∏j,(coefficients A B j)^(e.val j))
  rw [←phase];simp [Fin.prod_univ_three,mul_pow,i,j,k];ring
def symmetricTrace (p:ℕ) (r:ℂ):ℂ:=
  ∑i∈Finset.range (p+1),∑j∈Finset.range (p+1),if i ≤ j then w p i r*w p j r else 0
theorem exchange (p:ℕ) (r:ℂ):
    (∑i∈Finset.range (p+1),∑j∈Finset.range (p+1),if j ≤ i then w p i r*w p j r else 0)=
    symmetricTrace p r := by
  unfold symmetricTrace;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [mul_comm (w p j r)]
theorem symmetric_square (p:ℕ) {r:ℂ} (nz:r≠0):
    symmetricTrace p r=(chi p r^2+chi p (r^2))/2 := by
  have W (i:ℕ):w p i r*w p i r=w p i (r^2):=by
    unfold w
    rw [←sq,←zpow_natCast (r^_) 2,←_root_.zpow_mul,←zpow_natCast r 2,←_root_.zpow_mul]
    congr 1;ring
  let L:=Finset.range (p+1)
  let f (i j:ℕ):=w p i r*w p j r
  have side (i j:ℕ):
      (if i ≤ j then f i j else 0)+(if j ≤ i then f i j else 0)=
      f i j+(if j=i then f i j else 0):=by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h.le,not_le.mpr h,ne_of_gt h]
    · simp
    · simp [h.le,not_le.mpr h,ne_of_lt h]
  have e:2*symmetricTrace p r=(∑i∈L,w p i r)^2+(∑i∈L,w p i (r^2)):=calc
    2*symmetricTrace p r= symmetricTrace p r+
        (∑i∈L,∑j∈L,if j ≤ i then f i j else 0):=by rw [two_mul];rw [show (∑i∈L,∑j∈L,if j ≤ i then f i j else 0)=symmetricTrace p r from exchange p r]
    _=∑i∈L,∑j∈L,(f i j+(if j=i then f i j else 0)):=by
      change (∑i∈L,∑j∈L,if i ≤ j then f i j else 0)+_=_
      simp_rw [←Finset.sum_add_distrib,side]
    _=(∑i∈L,w p i r)^2+(∑i∈L,w p i (r^2)):=by
      simp_rw [Finset.sum_add_distrib];rw [sq,Finset.sum_mul]
      congr 1
      · apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum]
      · apply Finset.sum_congr rfl;intro i hi;simp [hi,f,W]
  change 2*symmetricTrace p r=(∑i∈Finset.range (p+1),w p i r)^2+(∑i∈Finset.range (p+1),w p i (r^2)) at e
  rw [←eigenweights _ nz,←eigenweights _ (pow_ne_zero _ nz)] at e;linear_combination e/2
end AdS4CFT3.D4FluxTwoFlavorPlethysm
#print axioms AdS4CFT3.D4FluxTwoFlavorPlethysm.symmetric_square
