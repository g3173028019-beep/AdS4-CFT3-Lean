import AdS4CFT3.D4FluxActualKillingSpinorRaritaDiagonal
import AdS4CFT3.D4FluxFockHermitianClifford

/-! # The genuine lowest transverse RS projector is Hermitian

Use the actual Hermiticity of the Fock Clifford matrices.
The skew Clifford insertion is the adjoint of the true
gamma contraction under the ordinary finite positive
Fock inner products on spinor-valued rotation and vector
coefficients. This is checked by reducing to one coordinate
rotation and then summing the exact rotation expansion.

The correction of the existing actual transverse
projector is such a skew insertion. Thus every transverse
mode is actually orthogonal to every correction; the
genuine projection is the orthogonal transverse projection,
not just an arbitrary right-inverse splitting. Combining
its exact diagonal 5/7 with this orthogonality shows that
each nonzero individual rotation × constant spin polarization
retains exactly 5/7 of its squared finite coefficient norm
in the rank-160 physical transverse coefficient kernel.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualRaritaProjectionHermitian
open scoped InnerProductSpace
open D4FluxChiralRaritaTwoFormRank (Axis Pair wedge adjust contraction expand)
open D4FluxEightCliffordChiralRealization (Ket S gamma G)
open D4FluxActualKillingSpinorRaritaProjection (TwoSpin TraceSpin projected projected_apply projected_fixed projected_mem correct correction_apply Transverse rotation_expansion)
open D4FluxActualKillingSpinorRaritaDiagonal (localized localized_trace projected_diagonal)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

def spinPair (u v:S):ℂ:=∑s:Ket,inner ℂ (u s) (v s)
def spinNormSq (u:S):ℝ:=∑s:Ket,‖u s‖^2
def arrayPair {I:Type*} [Fintype I] (u v:I→S):ℂ:=∑i:I,spinPair (u i) (v i)
def arrayNormSq {I:Type*} [Fintype I] (u:I→S):ℝ:=∑i:I,spinNormSq (u i)

theorem spin_zero_left (v:S):spinPair 0 v=0:=by simp [spinPair]
theorem spin_zero_right (v:S):spinPair v 0=0:=by simp [spinPair]
theorem spin_sub_left (u v w:S):spinPair (u-v) w=spinPair u w-spinPair v w:=by
  simp only [spinPair,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib]
theorem spin_sub_right (u v w:S):spinPair u (v-w)=spinPair u v-spinPair u w:=by
  simp only [spinPair,Pi.sub_apply,inner_sub_right,Finset.sum_sub_distrib]
theorem spin_swap (u v:S):star (spinPair u v)=spinPair v u:=by
  unfold spinPair
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact inner_conj_symm (v s) (u s)
theorem spin_smul_left (r:ℂ) (u v:S):spinPair (r • u) v=star r*spinPair u v:=by
  simp only [spinPair,Pi.smul_apply,inner_smul_left,Finset.mul_sum]
  rfl
theorem spin_sum_left {J:Type*} [Fintype J] (u:J→S) (v:S):
    spinPair (∑j,u j) v=∑j,spinPair (u j) v:=by
  unfold spinPair
  simp only [Finset.sum_apply,sum_inner]
  exact Finset.sum_comm
theorem spin_self (u:S):spinPair u u=(spinNormSq u:ℂ):=by
  unfold spinPair spinNormSq
  push_cast
  simp [inner_self_eq_norm_sq_to_K]

theorem array_zero_left {I:Type*} [Fintype I] (v:I→S):arrayPair 0 v=0:=by
  simp [arrayPair,spin_zero_left]
theorem array_sub_left {I:Type*} [Fintype I] (u v w:I→S):
    arrayPair (u-v) w=arrayPair u w-arrayPair v w:=by
  simp [arrayPair,spin_sub_left,Finset.sum_sub_distrib]
theorem array_sub_right {I:Type*} [Fintype I] (u v w:I→S):
    arrayPair u (v-w)=arrayPair u v-arrayPair u w:=by
  simp [arrayPair,spin_sub_right,Finset.sum_sub_distrib]
theorem array_swap {I:Type*} [Fintype I] (u v:I→S):
    star (arrayPair u v)=arrayPair v u:=by
  simp [arrayPair,map_sum,spin_swap]
theorem array_sum_left {I J:Type*} [Fintype I] [Fintype J] (u:J→I→S) (v:I→S):
    arrayPair (∑j,u j) v=∑j,arrayPair (u j) v:=by
  unfold arrayPair
  simp only [Finset.sum_apply,spin_sum_left]
  exact Finset.sum_comm
theorem array_self {I:Type*} [Fintype I] (u:I→S):
    arrayPair u u=(arrayNormSq u:ℂ):=by
  unfold arrayPair arrayNormSq
  push_cast
  simp only [spin_self]

def embed (b:Bool) (u:S):D4FluxFockHermitianClifford.Spin ℂ:=fun s=>if s.1=b then u s.2 else 0
theorem embed_pair (b:Bool) (u v:S):D4FluxFockHermitianClifford.pair (embed b u) (embed b v)=spinPair u v:=by
  unfold D4FluxFockHermitianClifford.pair spinPair
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;>simp [embed]
theorem embed_gamma (b:Bool) (i:Axis) (u:S):
    D4FluxFockHermitianClifford.gamma i (embed b u)=embed (!b) (G (!b) i u):=by
  funext s
  rcases s with ⟨c,k⟩
  by_cases H:c= !b
  · subst c
    simp [D4FluxFockHermitianClifford.gamma,D4FluxFockHermitianClifford.alpha,D4FluxFockHermitianClifford.toggle,embed,G,smul_eq_mul]
  · have K:(!c)≠b:=by intro E;apply H;simpa using congrArg Bool.not E
    simp [D4FluxFockHermitianClifford.gamma,D4FluxFockHermitianClifford.alpha,D4FluxFockHermitianClifford.toggle,embed,H,K]

theorem chiral_adjoint (c:Bool) (i:Axis) (u v:S):
    spinPair ((gamma (!c)).p i u) v=spinPair u ((gamma (!c)).m i v):=by
  have H:=D4FluxFockHermitianClifford.gamma_hermitian i (embed c u) (embed (!c) v)
  rw [embed_gamma,embed_gamma,Bool.not_not,embed_pair,embed_pair] at H
  cases c <;>exact H

def insert {I:Type*} [DecidableEq I] (a:I) (u:S):I→S:=fun i=>if i=a then u else 0
theorem insert_left {I:Type*} [Fintype I] [DecidableEq I] (a:I) (u:S) (v:I→S):
    arrayPair (insert a u) v=spinPair u (v a):=by
  unfold arrayPair
  rw [Finset.sum_eq_single a]
  · simp [insert]
  · intro i _ H
    rw [show insert a u i=0 by simp [insert,H],spin_zero_left]
  · simp
theorem insert_right {I:Type*} [Fintype I] [DecidableEq I] (a:I) (u:I→S) (v:S):
    arrayPair u (insert a v)=spinPair (u a) v:=by
  have E:=array_swap (insert a v) u
  rw [insert_left,spin_swap] at E
  exact E.symm
theorem localized_insert (a:Pair) (η:S):localized a η=insert a η:=by
  funext p
  by_cases H:p=a <;>simp [localized,D4FluxActualKillingSpinorRaritaProjection.product,
    D4FluxActualKillingSpinorRaritaProjection.individualRotation,insert,H]

theorem localized_adjoint (c:Bool) (a:Pair) (η:S) (v:TraceSpin):
    arrayPair (contraction (gamma (!c)) (localized a η)) v=
      arrayPair (localized a η) (wedge (gamma (!c)) v):=by
  have E:contraction (gamma (!c)) (localized a η)=
      insert a.1.2 ((gamma (!c)).p a.1.1 η)-insert a.1.1 ((gamma (!c)).p a.1.2 η):=by
    funext j
    exact localized_trace c a η j
  rw [E,array_sub_left,insert_left,insert_left,localized_insert,insert_left,
    chiral_adjoint,chiral_adjoint]
  exact (spin_sub_right η _ _).symm

theorem contraction_adjoint (c:Bool) (t:TwoSpin) (v:TraceSpin):
    arrayPair (contraction (gamma (!c)) t) v=arrayPair t (wedge (gamma (!c)) v):=by
  have E:(∑a:Pair,localized a (t a))=t:=rotation_expansion t
  calc
    _=∑a:Pair,arrayPair (contraction (gamma (!c)) (localized a (t a))) v:=by
      rw [←array_sum_left,←map_sum,E]
    _=∑a:Pair,arrayPair (localized a (t a)) (wedge (gamma (!c)) v):=by
      apply Finset.sum_congr rfl
      intro a _
      exact localized_adjoint c a (t a) v
    _=_:=by rw [←array_sum_left,E]

theorem correction_orthogonal (c:Bool) {t:TwoSpin} (ht:t∈Transverse c) (s:TwoSpin):
    arrayPair t (correct c (contraction (gamma (!c)) s))=0:=by
  change contraction (gamma (!c)) t=0 at ht
  change arrayPair t (wedge (gamma (!c)) (adjust (gamma (!c)) (contraction (gamma (!c)) s)))=0
  rw [←contraction_adjoint,ht,array_zero_left]

theorem residual_orthogonal (c:Bool) (t s:TwoSpin):
    arrayPair (projected c t) (s-projected c s)=0:=by
  have E:s-projected c s=correct c (contraction (gamma (!c)) s):=by rw [projected_apply];abel
  rw [E]
  exact correction_orthogonal c (projected_mem c t) s

theorem projection_hermitian (c:Bool) (t s:TwoSpin):
    arrayPair (projected c t) s=arrayPair t (projected c s):=by
  have A:=residual_orthogonal c t s
  rw [array_sub_right,sub_eq_zero] at A
  have B:=residual_orthogonal c s t
  have C:=congrArg star B
  rw [array_swap,star_zero,array_sub_left,sub_eq_zero] at C
  exact A.trans C.symm

theorem exact_squared_norm_fraction (c:Bool) (a:Pair) (η:S):
    arrayNormSq (projected c (localized a η))=(5/7:ℝ)*spinNormSq η:=by
  let t:=localized a η
  have E:=residual_orthogonal c t t
  rw [array_sub_right,sub_eq_zero,array_self] at E
  have F:arrayPair (projected c t) t=(5/7:ℂ)*spinPair η η:=by
    change arrayPair (projected c (localized a η)) (localized a η)=_
    conv_lhs=>arg 2;rw [localized_insert a η]
    rw [insert_right,projected_diagonal,spin_smul_left]
    norm_num
  rw [F,spin_self] at E
  change (5/7:ℂ)*(spinNormSq η:ℂ)=(arrayNormSq (projected c t):ℂ) at E
  apply Complex.ofReal_injective
  push_cast
  exact E.symm

end D4FluxActualRaritaProjectionHermitian
#print axioms AdS4CFT3.D4FluxActualRaritaProjectionHermitian.projection_hermitian
#print axioms AdS4CFT3.D4FluxActualRaritaProjectionHermitian.exact_squared_norm_fraction
