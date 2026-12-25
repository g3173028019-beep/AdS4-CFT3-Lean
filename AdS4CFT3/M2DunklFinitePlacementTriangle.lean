import AdS4CFT3.M2DunklFiniteTwoMomentumOrdering
/-! # Triangular census of actual two-momentum orderings
Write q=b+k for the distance of the second cut from the right, and
k for its innermost gap. This parametrizes precisely 0≤k≤q≤n.
The factorial normalization becomes (n+1)(n+2)/2, with no independent
finite-rank assumption on the trace generators. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
abbrev Triangle (n:ℕ):=Σ q:Fin (n+1),Fin (q.val+1)
def toTriangle {n:ℕ}(p:Places n):Triangle n:=
  ⟨⟨n-front p,by omega⟩,⟨back p,by have h:front p+back p≤n:=p.2;change back p<(n-front p)+1;omega⟩⟩
def fromTriangle {n:ℕ}(t:Triangle n):Places n:=
  ⟨(⟨n-t.1.val,by omega⟩,⟨t.2.val,by have q:=t.1.isLt;have k:=t.2.isLt;omega⟩),by
    change (n-t.1.val)+t.2.val≤n;have q:=t.1.isLt;have k:=t.2.isLt;omega⟩

def triangle_equiv (n:ℕ):Places n ≃ Triangle n where
  toFun:=toTriangle
  invFun:=fromTriangle
  left_inv p:=by
    apply Subtype.ext;apply Prod.ext <;>apply Fin.ext
    · change n-(n-front p)=front p;have h:=p.val.1.isLt;unfold front;omega
    · rfl
  right_inv t:=by
    rcases t with ⟨⟨q,hq⟩,⟨k,hk⟩⟩
    apply Sigma.ext
    · apply Fin.ext;change n-(n-q)=q;omega
    · apply (Fin.heq_ext_iff (by change (n-(n-q))+1=q+1;omega)).mpr;rfl

theorem triangle_place_formula {n:ℕ}(q:Fin (n+1))(k:Fin (q.val+1)):
    front (fromTriangle ⟨q,k⟩)=n-q.val ∧ middle (fromTriangle ⟨q,k⟩)=q.val-k.val ∧
      back (fromTriangle ⟨q,k⟩)=k.val:=by
  refine ⟨rfl,?_,rfl⟩
  change n-(n-q.val)-k.val=q.val-k.val;have h:=q.isLt;omega

def triangleSum {R:Type*}[AddCommMonoid R](n:ℕ)(f:ℕ→ℕ→R):R:=
  ∑q∈range (n+1),∑k∈range (q+1),f q k

theorem true_gap_census {R:Type*}[AddCommMonoid R](n:ℕ)(f:ℕ→ℕ→ℕ→R):
    (∑p:Places n,f (front p) (middle p) (back p))=
      triangleSum n (fun q k=>f (n-q) (q-k) k):=by
  have eq:=Equiv.sum_comp (triangle_equiv n).symm (fun p:Places n=>f (front p) (middle p) (back p))
  rw [←eq]
  change (∑t:Triangle n,f (front (fromTriangle t)) (middle (fromTriangle t)) (back (fromTriangle t)))=_
  rw [Fintype.sum_sigma]
  simp only [(triangle_place_formula _ _).1,(triangle_place_formula _ _).2.1,(triangle_place_formula _ _).2.2,
    triangleSum]
  have inner(q:Fin (n+1)):(∑k:Fin (q.val+1),f (n-q.val) (q.val-k.val) k.val)=
      ∑k∈range (q.val+1),f (n-q.val) (q.val-k) k:=
    Fin.sum_univ_eq_sum_range (fun k=>f (n-q.val) (q.val-k) k) (q.val+1)
  simp only [inner]
  exact Fin.sum_univ_eq_sum_range (fun q=>∑k∈range (q+1),f (n-q) (q-k) k) (n+1)

theorem twice_triangle (n:ℕ):2*(∑q∈range (n+1),(q+1))=(n+1)*(n+2):=by
  induction n with
  | zero=>decide
  | succ n ih=>rw [Finset.sum_range_succ];nlinarith

theorem exact_number_of_placements (n:ℕ):2*Fintype.card (Places n)=(n+1)*(n+2):=by
  have eq:=true_gap_census n (fun _ _ _=>(1:ℕ))
  simp only [triangleSum,Finset.sum_const,Finset.card_univ,Finset.card_range,nsmul_eq_mul,mul_one] at eq
  have natural:Fintype.card (Places n)=∑q∈range (n+1),(q+1):=by simpa using eq
  rw [natural,twice_triangle]

#print axioms true_gap_census
#print axioms exact_number_of_placements
end AdS4CFT3.M2DunklFinite
