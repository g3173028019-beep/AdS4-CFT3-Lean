import AdS4CFT3.M2TraceRadical
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-! # Restoring the free center of mass at two M2 branes
At fixed spectral gap, the orthonormal diagonal center is Gaussian and independent
of the interacting traceless three-colour block. Its polarized propagator is
antisymmetric in the spinors at fixed order, hence elementary insertions have a
twisted rather than ordinary cyclic trace. -/
namespace AdS4CFT3.M2CenterFactor
noncomputable section
open GaussianWickQuadratic MvPolynomial Matrix Finset
open scoped BigOperators
section Independence
variable {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def blocks (U:Matrix I I ℝ) (V:Matrix J J ℝ) : Matrix (I⊕J) (I⊕J) ℝ:=Matrix.fromBlocks U 0 0 V
lemma block_sym {U:Matrix I I ℝ} {V:Matrix J J ℝ} (hU:U.IsSymm) (hV:V.IsSymm):
    (blocks U V).IsSymm:=Matrix.IsSymm.fromBlocks hU (by simp) hV
abbrev L : P I→ₐ[ℝ]P (I⊕J):=rename Sum.inl
abbrev R : P J→ₐ[ℝ]P (I⊕J):=rename Sum.inr
lemma partial_lr (i:I) (q:P J):pderiv (.inl i) (R q)=0:=by
  induction q using MvPolynomial.induction_on with
  | C a=>simp [R]
  | add x y hx hy=>simp [hx,hy]
  | mul_X p j ih=>simp [R,Derivation.leibniz,pderiv_X_of_ne,ih]
lemma dLR (U:Matrix I I ℝ) (V:Matrix J J ℝ) (i:I) (q:P J):
    dir (blocks U V) (.inl i) (R q)=0:=by
  simp [dir_apply,Fintype.sum_sum_type,blocks,partial_lr]
lemma dRR (U:Matrix I I ℝ) (V:Matrix J J ℝ) (i:J) (q:P J):
    dir (blocks U V) (.inr i) (R q)=R (dir V i q):=by
  simp [dir_apply,Fintype.sum_sum_type,blocks,R,pderiv_rename Sum.inr_injective]
lemma dLL (U:Matrix I I ℝ) (V:Matrix J J ℝ) (i:I) (q:P I):
    dir (blocks U V) (.inl i) (L q)=L (dir U i q):=by
  simp [dir_apply,Fintype.sum_sum_type,blocks,L,pderiv_rename Sum.inl_injective]
lemma lap_R (U:Matrix I I ℝ) (V:Matrix J J ℝ) (q:P J):lap (blocks U V) (R q)=R (lap V q):=by
  simp only [lap_apply,Fintype.sum_sum_type,dLR,dRR,map_zero,Finset.sum_const_zero,zero_add,map_sum,
    R,pderiv_rename Sum.inr_injective]
lemma wick_R (U:Matrix I I ℝ) (V:Matrix J J ℝ) (d:ℕ) (q:P J):
    wick (blocks U V) d (R q)=wick V d q:=by
  have heat_r (k:ℕ):heat (blocks U V) k (R q)=R (heat V k q):=by
    induction k with | zero=>rfl | succ k ih=>rw [heat_succ,ih,lap_R,←heat_succ]
  rw [wick_apply,wick_apply,heat_r];congr 1;exact aeval_rename _ _ _
lemma removeLen {A:Type*} (l:List A) {r:A×List A} (hr:r∈removeOne l):r.2.length+1=l.length:=by
  induction l generalizing r with
  | nil=>simp [removeOne] at hr
  | cons a l ih=>
    simp only [removeOne,List.mem_cons,List.mem_map] at hr
    rcases hr with rfl|⟨s,hs,rfl⟩
    · rfl
    · simp [ih hs]
lemma sum_times {A B:Type*} [CommSemiring B] (l:List A) (v:A→B) (a:B):
    (l.map v).sum*a=(l.map (fun i=>v i*a)).sum:=by induction l <;> simp [*,add_mul]
set_option maxHeartbeats 700000 in
theorem wick_independent (U:Matrix I I ℝ) (V:Matrix J J ℝ) (hu:U.IsSymm) (hv:V.IsSymm)
    (s d:ℕ) (w:List I) (hw:w.length=2*s) (q:P J):
    wick (blocks U V) (s+d) (L (word w)*R q)=labeledMoment U s w*wick V d q:=by
  induction s generalizing w with
  | zero=>
    have he:w=[]:=List.length_eq_zero_iff.mp (by simpa using hw)
    subst w;simp [word,labeledMoment,wick_R]
  | succ s ih=>
    cases w with
    | nil=>simp at hw
    | cons a w=>
      have eq: L (J:=J) (word (a::w))=X (.inl a)*L (word w):=by
        change L (X a*word w)=_;simp [L]
      rw [Nat.succ_add,eq,mul_assoc,ibp _ (block_sym hu hv),dir_mul,dLR,mul_zero,add_zero,dLL,dir_word,labeledMoment]
      let F:P I→ₗ[ℝ]ℝ:=(wick (blocks U V) (s+d)).comp ((LinearMap.mulRight ℝ (R q)).comp L.toLinearMap)
      change F ((List.map _ (removeOne w)).sum)=_
      rw [map_list_sum,List.map_map,sum_times]
      apply congrArg List.sum
      apply List.map_congr_left;intro r hr
      simp only [Function.comp_apply,F,LinearMap.comp_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply]
      rw [map_mul (L (I:=I) (J:=J)) (C (U a r.1)) (word r.2),show L (J:=J) (C (U a r.1))=C (U a r.1) by simp [L],mul_assoc,wick_Cmul]
      have jj:=removeLen w hr
      rw [ih r.2 (by simp only [List.length_cons] at hw;omega)]
      ring
end Independence

open MesonPolarization (Spinor)
open M2OrderedTransfer (Site off cov)
open M2OrderedChannels (site obs)
open M2RankTwoWick (average)
open M2RankTwoMoments (density H)
variable {n:ℕ}
def centerCov (p:Fin n→Spinor):Matrix (Fin n) (Fin n) ℝ:=off p 0
theorem center_sym (p:Fin n→Spinor):(centerCov p).IsSymm:=by
  apply Matrix.ext;intro i j;change off p 0 j i=off p 0 i j;simpa using M2OrderedTransfer.off_flip p 0 i j
def fullCov (p:Fin n→Spinor) (h:ℝ):=blocks (centerCov p) (cov p h)
def centerMoment (p:Fin n→Spinor) (w:List (Fin n)):ℝ:=
  if w.length%2=0 then labeledMoment (centerCov p) (w.length/2) w else 0
def normalized (V:Matrix (Fin n⊕Site n) (Fin n⊕Site n) ℝ) (d:ℕ) (q:P (Fin n⊕Site n)):ℝ:=
  if d%2=0 then wick V (d/2) q else 0
def separated (w r:List (Fin n)):P (Fin n⊕Site n):=L (word w)*R ((r.map site).prod)
theorem fixed_factor (p:Fin n→Spinor) (h:ℝ) (w r:List (Fin n)):
    normalized (fullCov p h) (w.length+2*r.length) (separated w r)=
      centerMoment p w*wick (cov p h) r.length (r.map site).prod:=by
  unfold normalized centerMoment separated fullCov
  by_cases he:w.length%2=0
  · rw [if_pos (by omega),if_pos he,show (w.length+2*r.length)/2=w.length/2+r.length by omega]
    exact wick_independent _ _ (center_sym p) (M2OrderedTransfer.sym_cov p h) _ _ _ (by omega) _
  · rw [if_neg (by omega),if_neg he,zero_mul]
def mixed (p:Fin n→Spinor) (w r:List (Fin n)):ℝ:=
  average (fun h=>normalized (fullCov p h) (w.length+2*r.length) (separated w r))
lemma avg_cmul (c:ℝ) (f:ℝ→ℝ):average (fun h=>c*f h)=c*average f:=by
  unfold average
  simp_rw [show ∀z:ℝ×ℝ,density z*(c*f (H (z.1-z.2)))=c*(density z*f (H (z.1-z.2))) by intro z;ring]
  rw [MeasureTheory.integral_const_mul];ring
theorem mixed_factor (p:Fin n→Spinor) (w r:List (Fin n)):
    mixed p w r=centerMoment p w*obs p r:=by
  unfold mixed obs;simp_rw [fixed_factor];rw [avg_cmul]
theorem mixed_algebra (p:Fin n→Spinor) (w:List (Fin n)) (e:M2OrderedChannels.Exp n):
    mixed p w (M2OrderedChannels.lab e)=centerMoment p w*4^(M2OrderedChannels.deg e)*
      MesonExtremalOPE.tr 0 (MesonPolarization.ordered 0 ((M2OrderedChannels.lab e).map p)):=by
  rw [mixed_factor]
  have hh:=M2OrderedChannels.all_ordered_correlators p e
  field_simp at hh
  rw [hh];ring

def inventory : List (Fin n)→M2OrderedChannels.Exp n
  | []=>0 | a::l=>Finsupp.single a 1+inventory l
lemma deg_inventory (w:List (Fin n)): M2OrderedChannels.deg (inventory w)=w.length:=by
  induction w with
  | nil=>simp [inventory,M2OrderedChannels.deg]
  | cons a l ih=>
    simp only [inventory,M2OrderedChannels.deg,Finsupp.add_apply,sum_add_distrib,List.length_cons] at *
    rw [ih];simp [Finsupp.single_apply,add_comm]
lemma inventory_prod {A:Type*} [CommMonoid A] (w:List (Fin n)) (f:Fin n→A) :
    ((M2OrderedChannels.lab (inventory w)).map f).prod=(w.map f).prod:=by
  rw [M2OrderedChannels.lab_prod]
  induction w with
  | nil=>simp [inventory]
  | cons a l ih=>
    simp only [inventory,Finsupp.add_apply,pow_add,prod_mul_distrib,List.map_cons,List.prod_cons]
    rw [ih];simp [Finsupp.single_apply,apply_ite]
theorem obs_algebra (p:Fin n→Spinor) (r:List (Fin n)):
    obs p r=4^r.length*MesonExtremalOPE.tr 0 (MesonPolarization.ordered 0
      ((M2OrderedChannels.lab (inventory r)).map p)):=by
  have hh:=M2OrderedChannels.all_ordered_correlators p (inventory r)
  unfold obs at *
  rw [M2OrderedChannels.lab_len,deg_inventory,inventory_prod] at hh
  field_simp at hh;rw [hh] <;> ring
lemma rel_integrable (p:Fin n→Spinor) (r:List (Fin n)):
    M2RankTwoNonextremal.integrably (fun h=>wick (cov p h) r.length (r.map site).prod):=by
  simp_rw [←M2OrderedChannels.fixed_dif]
  exact (M2RankTwoChannels.avg_dif _ _ (fun t=>M2OrderedChannels.eval_int p t r.length) _).1
#print axioms wick_independent
#print axioms mixed_algebra
#print axioms obs_algebra
end
end AdS4CFT3.M2CenterFactor
