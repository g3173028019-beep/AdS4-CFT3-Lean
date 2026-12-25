import AdS4CFT3.LensRRank

/-! Match both inclusions at the *geometric vector-field* level:
Spin(8) for k≤2, the complete SU(4) traceless algebra for k>2.
The previously exhibited Hopf circle then supplies exactly the one
additional commuting ambient linear geometric generator. -/
noncomputable section
namespace AdS4CFT3.LensRSymmetry
open HopfClifford BivectorLift TrialityTable LensUnitary LensTraceSplit InternalKillingBracket
open Orthosymplectic LensRRank Matrix
open scoped ComplexConjugate

def skewFields : Submodule ℝ Map where
  carrier := {A | Skew A}
  zero_mem' := by change Skew (0:Map);rw [skew_iff];simp
  add_mem' := by intro A B hA hB;simp only [Set.mem_setOf_eq] at hA hB ⊢;rw [skew_iff] at hA hB ⊢;intro i j
                 simp only [LinearMap.add_apply,Pi.add_apply,hA i j,hB i j];ring
  smul_mem' := by intro t A hA;simp only [Set.mem_setOf_eq] at hA ⊢;rw [skew_iff] at hA ⊢;intro i j
                  simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,hA i j];ring

def soCoords : skewFields→ₗ[ℝ](Plane→ℝ) where
  toFun A p := A.val (unit (a p)) (b p)
  map_add' A B := rfl
  map_smul' t A := rfl

theorem injective_so : Function.Injective soCoords := by
  intro A B h;apply Subtype.ext
  rw [←decompose A.val A.property,←decompose B.val B.property]
  apply Finset.sum_congr rfl;intro p _;rw [show A.val (unit (a p)) (b p)=B.val (unit (a p)) (b p) from congrFun h p]

theorem core_le_so (k : ℕ) (q : ℤ) : core k q≤skewFields := by
  apply Submodule.span_le.mpr;rintro _ ⟨⟨Q,P⟩,rfl⟩;exact is_Killing Q P

theorem enhanced (k : ℕ) [NeZero k] (hk : k≤2) : core k 0=skewFields := by
  have hu : Module.finrank ℝ skewFields≤28 := by
    simpa using soCoords.finrank_le_finrank_of_injective injective_so
  exact Submodule.eq_of_le_of_finrank_le (core_le_so k 0) (hu.trans (rank8 k hk))

def su : Submodule ℝ CMat where
  carrier := {Z | Z.conjTranspose= -Z ∧ Z.trace=0}
  zero_mem' := by simp
  add_mem' := by rintro Z T ⟨hs,ht⟩ ⟨hs',ht'⟩
                 simp only [Set.mem_setOf_eq,Matrix.conjTranspose_add,hs,hs',Matrix.trace_add,ht,ht',zero_add,and_true];abel
  smul_mem' := by rintro t Z ⟨hs,ht⟩
                  simp [hs,ht,smul_neg]

def suCoords : su→ₗ[ℝ]((Pairs 4→ℂ) × (Fin 3→ℝ)) where
  toFun Z := (fun p=>Z.val p.val.1 p.val.2,fun i=>(Z.val i.castSucc i.castSucc).im)
  map_add' Z T := by apply Prod.ext <;> rfl
  map_smul' t Z := by
    apply Prod.ext
    · rfl
    · funext i;change (t • Z.val i.castSucc i.castSucc).im=t*(Z.val i.castSucc i.castSucc).im
      simp [Complex.real_smul,Complex.mul_im]

private theorem suCoords_zero (Z : su) (h : suCoords Z=0) : Z=0 := by
  have hz (i j : Slot) : conj (Z.val j i)= -Z.val i j := congrFun (congrFun Z.property.1 i) j
  have up (i j : Slot) (hij : i<j) : Z.val i j=0 := congrFun (congrArg Prod.fst h) ⟨(i,j),hij⟩
  have hd (i : Fin 3) : (Z.val i.castSucc i.castSucc).im=0 := congrFun (congrArg Prod.snd h) i
  have hr (i : Slot) : (Z.val i i).re=0 := by have e:=congrArg Complex.re (hz i i);simp only [Complex.conj_re,Complex.neg_re] at e;linarith
  have d0 : (Z.val 0 0).im=0 := hd 0
  have d1 : (Z.val 1 1).im=0 := hd 1
  have d2 : (Z.val 2 2).im=0 := hd 2
  have d3 : (Z.val 3 3).im=0 := by
    have ht:=congrArg Complex.im Z.property.2
    simpa [Matrix.trace,Fin.sum_univ_four,d0,d1,d2] using ht
  apply Subtype.ext;ext i j
  rcases lt_trichotomy i j with hij|rfl|hji
  · exact up i j hij
  · apply Complex.ext
    · exact hr i
    · fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3
  · have e:=hz i j;rw [up j i hji,map_zero] at e;exact neg_eq_zero.mp e.symm

theorem injective_su : Function.Injective suCoords := by
  intro X Y h;apply sub_eq_zero.mp;apply suCoords_zero;rw [map_sub,h,sub_self]

theorem su_upper : Module.finrank ℝ su ≤ 15 := by
  have h:=suCoords.finrank_le_finrank_of_injective injective_su
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi] at h
  simpa [show Fintype.card (Pairs 4)=6 by decide] using h

def tracelessFields : Submodule ℝ Map := su.map embed

theorem core_le_su {k : ℕ} (hk : 2<k) : core k 0≤tracelessFields := by
  apply Submodule.span_le.mpr;rintro _ ⟨⟨Q,P⟩,rfl⟩
  let A:=physical Q P
  have hs : Skew A:=is_Killing Q P
  have hc : ComplexLinear A:=(deck_iff hk A).mp (InternalKillingBracket.descends Q P)
  have he:=realify_coeff A hc
  exact ⟨coeff A,⟨(skew_hermitian _).mp (he.symm ▸ hs),traceless_current hk Q P⟩,he⟩

theorem unenhanced {k : ℕ} (hk : 2<k) : core k 0=tracelessFields := by
  have he := (Submodule.equivMapOfInjective embed (show Function.Injective embed from realify_injective) su).finrank_eq
  have hu : Module.finrank ℝ tracelessFields≤15 := he.symm.le.trans su_upper
  exact Submodule.eq_of_le_of_finrank_le (core_le_su hk) (hu.trans (rank6 hk))

end AdS4CFT3.LensRSymmetry
#print axioms AdS4CFT3.LensRSymmetry.enhanced
#print axioms AdS4CFT3.LensRSymmetry.unenhanced
