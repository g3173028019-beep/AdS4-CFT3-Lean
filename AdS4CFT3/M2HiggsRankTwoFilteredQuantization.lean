import AdS4CFT3.M2HiggsRankTwoGradedQuotient
import AdS4CFT3.M2HiggsRankTwoCommutatorSymbol
/-! # Poisson correspondence for complete physical filtered layers
Not only individual moments or monomials: *all* real linear
combinations in two arbitrary word filtrations have measured
commutator principal symbol equal to the independently defined
Higgs Poisson bracket of their measured symbols. -/
noncomputable section
namespace AdS4CFT3.M2HiggsRankTwoPBW
open MesonShiftTrace M2HiggsMixedTrace M2HiggsRankTwo

theorem lower_to_strict (l:ℝ)(k n:ℕ)(lt:k<n):filtered l k ≤ strictlyFiltered l n:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨w,h,rfl⟩;exact Submodule.subset_span ⟨w,h.trans_lt lt,rfl⟩

theorem below_symbol_zero (l:ℝ)(k n:ℕ)(lt:k<n){T:Ops}(mem:T∈filtered l k):realPrincipal n T=0:=by
  have z:layer n T=0:=lower_is_killed l n (lower_to_strict l k n lt mem)
  change geometricLayer n (layer n T)=0
  rw [z,map_zero]

theorem zero_poisson_left (P:Functions 2):poisson 0 P=0:=by simp [poisson,braneBracket,halfBracket]
theorem zero_poisson_right (P:Functions 2):poisson P 0=0:=by simp [poisson,braneBracket,halfBracket]
theorem scalar_poisson_right (c:ℝ)(P Q:Functions 2):poisson P (c • Q)=c • poisson P Q:=by
  rw [scalar_actions_agree,scalar_actions_agree,poisson,flow_mul,flow_constant,mul_zero,add_zero]
theorem scalar_poisson_left (c:ℝ)(P Q:Functions 2):poisson (c • P) Q=c • poisson P Q:=by
  rw [scalar_actions_agree,scalar_actions_agree,poisson,flow_mul_left,flow_constant_left,mul_zero,add_zero]

theorem add_comm_left_general {S:Type*}[Ring S](x y z:S):comm (x+y) z=comm x z+comm y z:=by unfold comm;noncomm_ring
theorem add_comm_right_general {S:Type*}[Ring S](x y z:S):comm x (y+z)=comm x y+comm x z:=by unfold comm;noncomm_ring

theorem scalar_comm_left {S:Type*}[Ring S][Algebra ℝ S](c:ℝ)(P Q:S):comm (c • P) Q=c • comm P Q:=by
  simp only [comm,smul_mul_assoc,mul_smul_comm,smul_sub]
theorem scalar_comm_right {S:Type*}[Ring S][Algebra ℝ S](c:ℝ)(P Q:S):comm P (c • Q)=c • comm P Q:=by
  simp only [comm,smul_mul_assoc,mul_smul_comm,smul_sub]

theorem bounded_word_bracket (l:ℝ)(m n:ℕ)(u v:List Letter)(hu:u.length≤m)(hv:v.length≤n):
    realPrincipal (m+n-1) (comm (opWord l u) (opWord l v))=
      poisson (realPrincipal m (opWord l u)) (realPrincipal n (opWord l v)):=by
  rw [word_symbol_at_bound l m u hu,word_symbol_at_bound l n v hv]
  by_cases length:u.length+v.length=m+n
  · have a:u.length=m:=by omega
    have b:v.length=n:=by omega
    rw [if_pos a,if_pos b,←length,physical_word_commutator_symbol]
  · have rh:poisson (if u.length=m then clWord u else 0) (if v.length=n then clWord v else 0)=0:=by
      by_cases a:u.length=m
      · have b:v.length≠n:=by omega
        rw [if_neg b,zero_poisson_right]
      · rw [if_neg a,zero_poisson_left]
    rw [rh]
    by_cases empty:u.length+v.length=0
    · have eu:u=[]:=List.length_eq_zero_iff.mp (by omega)
      have ev:v=[]:=List.length_eq_zero_iff.mp (by omega)
      subst u;subst v;rw [comm_self,map_zero]
    · exact below_symbol_zero l _ _ (by omega) (commutator_word_bound l u v)

theorem symbol_of_any_commutator (l:ℝ)(m n:ℕ){A B:Ops}(a:A∈filtered l m)(b:B∈filtered l n):
    realPrincipal (m+n-1) (comm A B)=poisson (realPrincipal m A) (realPrincipal n B):=by
  refine Submodule.span_induction₂ (p:=fun x y _ _=>realPrincipal (m+n-1) (comm x y)=
    poisson (realPrincipal m x) (realPrincipal n y)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩;exact bounded_word_bracket l m n u v hu hv
  · intro _ _;simp [comm,zero_poisson_left]
  · intro _ _;simp [comm,zero_poisson_right]
  · intro x y z _ _ _ p q
    have eq:=add_comm_left_general x y z
    rw [eq,map_add,map_add,p,q];exact (flow_add_left _ _ _ _ _).symm
  · intro x y z _ _ _ p q
    have eq:=add_comm_right_general x y z
    rw [eq,map_add,map_add,p,q];exact (flow_add _ _ _ _ _).symm
  · intro c x y _ _ p;rw [scalar_comm_left,map_smul,map_smul,scalar_poisson_left,p]
  · intro c x y _ _ p;rw [scalar_comm_right,map_smul,map_smul,scalar_poisson_right,p]

#print axioms bounded_word_bracket
#print axioms symbol_of_any_commutator
end AdS4CFT3.M2HiggsRankTwoPBW

