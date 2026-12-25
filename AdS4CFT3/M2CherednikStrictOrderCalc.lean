import AdS4CFT3.M2CherednikSphericalConvolution
/-! # Strict order for finite-rank lifting, including the bottom layer
Order <0 means the zero operator, not a second copy of order zero.
This matters for an actual generation result: a pure position expression
must lift exactly, since it has no smaller symbol available for repair. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (averaged)
variable {N:ℕ}

def uniformLinear (N:ℕ):Phase N→ₗ[ℂ]Coefficients N where
  toFun:=uniform
  map_add':=(uniformAdd N).map_add
  map_smul' z P:=by
    apply Finsupp.ext;intro u
    change (z • P).coeff u.2=z • P.coeff u.2
    exact MvPolynomial.coeff_smul _ _ _

def normalizedMap (N:ℕ)(c:ℂ):Phase N→ₗ[ℂ]Op N:=
  (Fintype.card (Group N):ℂ)⁻¹ • ((normalAction N c).comp (uniformLinear N))

theorem normalized_is_linear (c:ℂ)(P:Phase N):normalizedMap N c P=normalizeQuantize c P:=rfl

theorem normalized_unit (c:ℂ):normalizeQuantize c (1:Phase N)=averaged N:=by
  change (Fintype.card (Group N):ℂ)⁻¹ • normalAction N c (uniform (1:Phase N))=
    (Fintype.card (Group N):ℂ)⁻¹ • ∑g:Group N,permOp g
  congr 1
  have e:(1:Phase N)=monomial (0:Exponent N) (1:State N):=rfl
  rw [e,uniform_monomial,map_sum]
  simp only [one_label,zeroth_entry,pos_one,one_mul]

def strictlyBelow (N:ℕ)(c:ℂ):ℕ→Submodule ℂ (Op N)
  | 0=>⊥
  | d+1=>ofOrder N c d

theorem below_within (c:ℂ)(d:ℕ):strictlyBelow N c d≤ofOrder N c d:=by
  cases d with
  | zero=>exact bot_le
  | succ d=>exact order_increases c (Nat.le_succ d)

theorem below_times_within (c:ℂ){a b:ℕ}{U V:Op N}
    (small:U∈strictlyBelow N c a)(bounded:V∈ofOrder N c b):U*V∈strictlyBelow N c (a+b):=by
  cases a with
  | zero=>have h:U=0:=small;rw [h,zero_mul]
          exact (strictlyBelow N c _).zero_mem
  | succ k=>simpa only [Nat.succ_add,strictlyBelow] using actual_filtered_product c k b small bounded

theorem within_times_below (c:ℂ){a b:ℕ}{U V:Op N}
    (bounded:U∈ofOrder N c a)(small:V∈strictlyBelow N c b):U*V∈strictlyBelow N c (a+b):=by
  cases b with
  | zero=>have h:V=0:=small;rw [h,mul_zero]
          exact (strictlyBelow N c _).zero_mem
  | succ k=>change U*V∈ofOrder N c (a+k);exact actual_filtered_product c a k bounded small

theorem normalized_order (c:ℂ)(P:Phase N){d:ℕ}(h:momentumBound P d):
    normalizeQuantize c P∈ofOrder N c d:=
  (ofOrder N c d).smul_mem _ ⟨uniform P,order_of_uniform P d h,rfl⟩

theorem bottom_product_exact (c:ℂ)(P Q:Phase N)(pa:momentumBound P 0)(inv:phaseInvariant Q):
    normalizeQuantize c P*normalizeQuantize c Q=normalizeQuantize c (P*Q):=by
  have raw:=convolution_in_zero_order c (uniform P) (uniform Q) (order_of_uniform P 0 pa)
  rw [classical_sphere_multiplication P Q inv,map_nsmul,←Nat.cast_smul_eq_nsmul ℂ] at raw
  unfold normalizeQuantize phaseQuantize
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,raw,smul_smul]
  congr 1;field_simp [M2DunklFinite.cardinal_unit (N:=N)]

theorem strict_principal_product (c:ℂ)(P Q:Phase N){a b:ℕ}
    (pa:momentumBound P a)(qb:momentumBound Q b)(inv:phaseInvariant Q):
    normalizeQuantize c P*normalizeQuantize c Q-normalizeQuantize c (P*Q)
      ∈strictlyBelow N c (a+b):=by
  cases e:a+b with
  | zero=>
    have ha:a=0:=by omega
    rw [ha] at pa;rw [bottom_product_exact c P Q pa inv,sub_self];exact (strictlyBelow N c _).zero_mem
  | succ d=>
    have h:=true_spherical_principal_product c P Q pa qb inv
    rw [e,Nat.add_sub_cancel] at h;exact h

#print axioms normalized_unit
#print axioms strict_principal_product
end AdS4CFT3.M2CherednikPBW
