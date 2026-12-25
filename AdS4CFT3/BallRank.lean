import AdS4CFT3.BallPBW

/-! # Normalization and faithfulness of the scalar compact-picture map
At any grade k its highest ball-polynomial symbol is 2ᵏ(Δ)ₖ times
the original degree-k boundary polynomial; lower-degree trace terms
cannot cancel it. This also proves absence of spurious negative grades.
No Hilbert, endpoint null-quotient or norm claim follows from this
purely algebraic rank statement. -/
namespace AdS4CFT3.BallRank
open MvPolynomial CartesianHarmonics BallGenerators BallPBW
open scoped BigOperators
noncomputable section

def topFactor (Δ : ℂ) : ℕ→ℂ
  | 0 => 1
  | n+1 => (2*(Δ+(n:ℂ)))*topFactor Δ n

theorem topFactor_ne {Δ : ℝ} (hΔ : 0<Δ) (k : ℕ) : topFactor (Δ:ℂ) k≠0 := by
  induction k with
  | zero => simp [topFactor]
  | succ n ih =>
    have h : (Δ:ℂ)+(n:ℂ)≠0 := by exact_mod_cast (show Δ+(n:ℝ)≠0 by positivity)
    exact mul_ne_zero (mul_ne_zero (by norm_num) h) ih

theorem no_negative (Δ : ℂ) (p : CPoly) {n : ℤ} (hn : n<0) : embed Δ p n=0 := by
  induction p using MvPolynomial.induction_on generalizing n with
  | C c => simp [embed_C,vacuum,hn.ne]
  | add p q hp hq => simp [map_add,hp hn,hq hn]
  | mul_X p d hp =>
    rw [mul_comm p,embed_X]
    change raise Δ ((n-1:ℤ):ℂ) d (embed Δ p (n-1))=0
    rw [hp (by omega)]; simp [raise,E]

theorem E_coeff (p : CPoly) (e : Fin 3→₀ℕ) : (E p).coeff e=(e.degree:ℂ)*p.coeff e := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [E_add,AddMonoidAlgebra.coeff_add,add_apply,hp,hq,mul_add]
  | monomial d c =>
    have h : E (monomial d c)=d.degree • (monomial d c:CPoly) :=
      (isHomogeneous_monomial c rfl).sum_X_mul_pderiv
    by_cases he : d=e
    · subst d; simp [h,smul_monomial]
    · simp [h,smul_monomial,coeff_monomial,Ne.symm he]

/-- All coefficients above their physical grade vanish. The coefficients
at the top degree are exact and retain the original complex PBW data. -/
theorem top_symbol (Δ : ℂ) (p : CPoly) (k : ℕ) (e : Fin 3→₀ℕ) (hk : k≤e.degree) :
    (embed Δ p (k:ℤ)).coeff e=if e.degree=k then topFactor Δ k*p.coeff e else 0 := by
  induction p using MvPolynomial.induction_on generalizing k e with
  | C c =>
    by_cases he : e=0
    · subst e
      have hk0 : k=0 := by simpa using hk
      subst k; simp [embed_C,vacuum,topFactor,Algebra.smul_def]
    · cases k with
      | zero =>
        simp [embed_C,vacuum,Pi.smul_apply,coeff_one,he,Finsupp.degree_eq_zero_iff]
      | succ k =>
        have hn : (k:ℤ)+1≠0 := by omega
        simp [embed_C,vacuum,Pi.smul_apply,coeff_C,he,hn]
  | add p q hp hq =>
    simp only [map_add,Pi.add_apply,AddMonoidAlgebra.coeff_add,add_apply,hp _ _ hk,hq _ _ hk]
    split_ifs <;> ring
  | mul_X p i ih =>
    rw [mul_comm p,embed_X]
    cases k with
    | zero =>
      change (raise Δ ((0-1:ℤ):ℂ) i (embed Δ p (0-1:ℤ))).coeff e=_
      rw [no_negative Δ p (by decide : (0-1:ℤ)<0)]
      simp [raise,E,topFactor,Finsupp.degree_eq_zero_iff,coeff_X_mul']
      by_cases h : e=0 <;> simp [h]
    | succ k =>
      change (raise Δ ((((k+1:ℕ):ℤ)-1:ℤ):ℂ) i (embed Δ p (((k+1:ℕ):ℤ)-1))).coeff e=_
      have hc : ((k+1:ℕ):ℤ)-1=(k:ℤ) := by push_cast;ring
      rw [hc]; simp only [Int.cast_natCast]
      let q := embed Δ p (k:ℤ)
      have he' : (e+Finsupp.single i 1).degree=e.degree+1 := by simp
      have hx := ih k (e+Finsupp.single i 1) (by omega)
      have hD : (pderiv i q).coeff e=0 := by
        have hn : (e+Finsupp.single i 1).degree≠k := by omega
        rw [coeff_pderiv]; change (embed Δ p (k:ℤ)).coeff _*_=0
        rw [hx,ite_eq_right hn,zero_mul]
      change (raise Δ (k:ℂ) i q).coeff e=_
      rw [raise,AddMonoidAlgebra.coeff_sub,sub_apply,hD,sub_zero,coeff_X_mul',coeff_X_mul']
      by_cases hm : i∈e.support
      · have hle : Finsupp.single i 1≤e := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hm))
        let d := e-Finsupp.single i 1
        have hdeg : d.degree+1=e.degree := by
          have h := congrArg (fun u : Fin 3→₀ℕ => u.degree) (tsub_add_cancel_of_le hle)
          simpa [d] using h
        simp only [hm,↓reduceIte,AddMonoidAlgebra.coeff_add,add_apply,coeff_C_mul,E_coeff]
        change (2*Δ+(k:ℂ))*q.coeff d+(d.degree:ℂ)*q.coeff d=_
        have hq : q.coeff d=if d.degree=k then topFactor Δ k*p.coeff d else 0 := ih k d (by omega)
        by_cases hd : d.degree=k
        · have heq : e.degree=k+1 := by omega
          rw [hq,ite_eq_left hd,ite_eq_left heq,topFactor,hd]; ring
        · have heq : e.degree≠k+1 := by omega
          simp [hq,hd,heq]
      · simp [hm]

/-- The algebraic PBW polynomial map is injective for every positive
real Δ, in particular throughout the unitary long scalar window Δ>1/2.
At the shortening value this is *not* a claim about its unitary quotient. -/
theorem embed_injective {Δ : ℝ} (hΔ : 0<Δ) : Function.Injective (embed (Δ:ℂ)) := by
  intro p q h
  apply MvPolynomial.ext
  intro e
  have he := congrArg (fun f : G => (f (e.degree:ℤ)).coeff e) h
  simp only [top_symbol _ _ _ _ (le_refl _),↓reduceIte] at he
  exact mul_left_cancel₀ (topFactor_ne hΔ e.degree) he

theorem only_grade {Δ : ℂ} {p : CPoly} {k : ℕ} (hp : p.IsHomogeneous k)
    (n : ℤ) (hn : n≠(k:ℤ)) : embed Δ p n=0 := by
  have hE : E p=k • p := hp.sum_X_mul_pderiv
  have hd : bdD Δ p=C (Δ+(k:ℂ))*p := by
    rw [bdD,hE,nsmul_eq_mul,map_add,map_natCast]; ring
  have h := congrFun (D_intertwine Δ p) n
  rw [hd,embed_C_mul] at h
  change C (Δ+(n:ℂ))*embed Δ p n=(Δ+(k:ℂ)) • embed Δ p n at h
  rw [Algebra.smul_def] at h
  have hne : C (Δ+(n:ℂ))≠(C (Δ+(k:ℂ)):CPoly) := by
    intro h'; have hz := add_left_cancel (MvPolynomial.C_injective _ _ h')
    exact hn (by exact_mod_cast hz)
  exact (mul_eq_mul_right_iff.mp h).resolve_left hne

#print axioms top_symbol
#print axioms embed_injective
#print axioms only_grade
end
end AdS4CFT3.BallRank

