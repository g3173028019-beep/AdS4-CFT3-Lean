import AdS4CFT3.SingletonOddGram
import AdS4CFT3.ExactBPS
/-! The full real supercharge annihilator of the concrete free
multi-constituent highest tensor.  No abstract covariance, presumed
orthogonality, representation-existence or shortening hypothesis. -/
noncomputable section
namespace AdS4CFT3.SingletonTensorGram
open SuperchargeBasis FlavorCartans BPSSquares Orthosymplectic GravitinoClifford
open SingletonKets SingletonBosons SingletonFermions SingletonRealization SingletonGeometric
open GradedKetModel KetUnitary KetTensor SingletonTensorStates SingletonParity SingletonOddGram
open ProtectedFractions InternalKillingBracket
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
local instance ip (xs:List Bool) : InnerProductSpace ℝ (Space (Labels xs)):=InnerProductSpace.rclikeToReal ℂ _

private theorem ket_eval {K:Type*} [DecidableEq K] (i:K) (z:Ket K) : pair (ket i) z=z i := by
  simp [SingletonKets.pair,lp.inner_single_left]

theorem pair_pure {I J:Type*} [DecidableEq I] [DecidableEq J] (x z:Ket I) (y w:Ket J) :
    pair (pure x y) (pure z w)=pair x z*pair y w := by
  have h (k:I) (l:J):pair (pure (ket k) (ket l)) (pure z w)=pair (ket k) z*pair (ket l) w:=by
    rw [pure_ket,ket_eval,ket_eval,ket_eval,coordinate]
  have h₁ (k:I) (v:Ket J) : pair (pure (ket k) v) (pure z w)=pair (ket k) z*pair v w := by
    induction v using Finsupp.induction_linear with
    | zero=>simp
    | add f g hf hg=>simp [hf,hg,mul_add]
    | single l c=>rw [single_as,pure_smul_r,pair_smul_left,pair_smul_left,h];ring
  induction x using Finsupp.induction_linear with
  | zero=>simp
  | add f g hf hg=>simp [hf,hg,add_mul]
  | single k c=>rw [single_as,pure_smul_l,pair_smul_left,pair_smul_left,h₁];ring

def site (b:Bool) (i:Idx) : E S:=OscillatorAction.odd model (asR (prototypeZ i)) (vacuum (component b))
def image (xs:List Bool) (i:Idx) : Ket (Labels xs):=(composite xs).odd (asR (prototypeZ i)) (ket (idx xs))

theorem image_cons (b:Bool) (xs:List Bool) (i:Idx) : image (b::xs) i =
    pure (site b i) (ket (idx xs))+sg (component b) • pure (vacuum (component b)) (image xs i) := by
  change (both (graded.odd _) (1:Op (Labels xs))+both parity ((composite xs).odd _)) (ket ((0,0,component b),idx xs))=_
  rw [←pure_ket,LinearMap.add_apply,both_pure,both_pure,Module.End.one_apply,on_ket,pure_smul_l];rfl

private theorem overlapL (b:Bool) (i:Idx) : pair (vacuum (component b)) (site b i)=0 := overlap i _
private theorem overlapR (b:Bool) (i:Idx) : pair (site b i) (vacuum (component b))=0 := by
  have he:conj (pair (vacuum (component b)) (site b i))=pair (site b i) (vacuum (component b)):=inner_conj_symm _ _
  rw [←he,overlapL,map_zero]

/-- With normalized constituents, the complex Gram of the total odd
images is the sum of their one-site Grams, not the product of them. -/
theorem add_gram (b:Bool) (xs:List Bool) (i j:Idx) :
    pair (image (b::xs) i) (image (b::xs) j)=pair (site b i) (site b j)+pair (image xs i) (image xs j) := by
  rw [image_cons,image_cons]
  change @SingletonKets.pair (L S×Labels xs) _ _ _=_
  simp only [pair_add_left,pair_add_right,pair_smul_left,pair_smul_right,pair_pure,overlapL,overlapR,zero_mul,
    mul_zero,add_zero,zero_add,sg_conj,pair_ket,if_true,mul_one]
  have hv:pair (vacuum (component b)) (vacuum (component b))=1:=by simp [vacuum]
  rw [hv,one_mul,←mul_assoc,sg_sq,one_mul]

theorem orthogonal_tensor (xs:List Bool) (i j:Idx) (hi:i≠j) : (pair (image xs i) (image xs j)).re=0 := by
  induction xs with
  | nil=>change (pair ((0:Op Unit) (ket ())) ((0:Op Unit) (ket ()))).re=0;simp
  | cons b xs ih=>rw [add_gram,Complex.add_re,show (pair (site b i) (site b j)).re=0 from orthogonal _ _ hi _,ih,add_zero]

theorem orthogonal_geometric (k p q:ℕ) (hk:2<k) (i j:Idx) (hi:i≠j) :
    inner ℝ ((representation k p q hk).odd (member k i) (state p q)) ((representation k p q hk).odd (member k j) (state p q))=0 := by
  change inner ℝ (act ((composite _).odd (eo k (member k i))) (toDomain _ (ket (idx (word p q)))))
    (act ((composite _).odd (eo k (member k j))) (toDomain _ (ket (idx (word p q)))))=0
  rw [transport,transport,KetUnitary.act_apply,KetUnitary.act_apply,real_inner_eq_re_inner ℂ,inner_image]
  exact orthogonal_tensor _ i j hi

theorem full_kernel (k p q:ℕ) (hk:2<k) (hd:0<p+q) :
    LinearMap.ker (evaluation k (representation k p q hk) (state p q))=killSpan k p q :=
  ExactBPS.kernel_eq_of_orthogonal k p q hk hd _ _ (state_nonzero p q) (physical_weights k p q hk) (orthogonal_geometric k p q hk)

/-- Exactly 8 of 24 real supercharges in the mixed branch and exactly
12 of 24 on either pure edge annihilate the concrete state, including
all arbitrary real linear combinations. -/
theorem exact_free_shortening (k p q:ℕ) (hk:2<k) (hd:0<p+q) :
    Module.finrank ℝ (LinearMap.ker (evaluation k (representation k p q hk) (state p q)))=(if p=0∨q=0 then 12 else 8) ∧
    Module.finrank ℝ (LinearMap.range (evaluation k (representation k p q hk) (state p q)))=(if p=0∨q=0 then 12 else 16) := by
  have he:Module.finrank ℝ (LinearMap.ker (evaluation k (representation k p q hk) (state p q)))=(if p=0∨q=0 then 12 else 8):=by
    rw [full_kernel k p q hk hd,killSpan_rank k p q hd]
  have hn:Module.finrank ℝ (Odd (Label k 0))=24:=by rw [Module.finrank_eq_card_basis (ExactBPS.chargeBasis k hk)];decide
  refine ⟨he,?_⟩;have h:=(evaluation k (representation k p q hk) (state p q)).finrank_range_add_finrank_ker
  rw [he,hn] at h;split_ifs at h ⊢ <;> omega

end AdS4CFT3.SingletonTensorGram
#print axioms AdS4CFT3.SingletonTensorGram.exact_free_shortening
