import AdS4CFT3.FullGram

/-! # Vacuum-defined boundary Shapovalov pairing
This constructs the boundary Gram form independently as evaluation at
zero of p̄(K)q. The K operators are the actual commuting differential
operators derived from the conformal module, not bulk Gram matrices. -/
namespace AdS4CFT3.CanonicalShapovalov
open MvPolynomial CartesianHarmonics BallGenerators BallPBW BallRank BallEquation
open RadialNormDictionary FullGram
open scoped BigOperators
noncomputable section

theorem LK_commute {Δ : ℝ} (hΔ : 0<Δ) (i j : Fin 3) :
    Commute (SingletonAction.KE (Δ:ℂ) i) (SingletonAction.KE (Δ:ℂ) j) := by
  apply LinearMap.ext;intro p
  apply embed_injective hΔ
  change embed _ (bdK _ i (bdK _ j p))=embed _ (bdK _ j (bdK _ i p))
  simp only [←K_intertwine]
  funext n
  let f := embed (Δ:ℂ) p
  change lower ((n+1:ℤ):ℂ) i (lower ((n+1+1:ℤ):ℂ) j (f (n+1+1)))=
      lower ((n+1:ℤ):ℂ) j (lower ((n+1+1:ℤ):ℂ) i (f (n+1+1)))
  have h := lowering_commute ((n+1+1:ℤ):ℂ) i j (f (n+1+1))
  rw [show ((n+1+1:ℤ):ℂ)-1=((n+1:ℤ):ℂ) by push_cast;ring] at h
  exact h

private abbrev subAlg (Δ : ℝ) := Algebra.adjoin ℂ (Set.range (SingletonAction.KE (Δ:ℂ)))
private abbrev commAlg {Δ : ℝ} (hΔ : 0<Δ) : CommRing (subAlg Δ) :=
  { (inferInstance : Ring (subAlg Δ)) with
    mul_comm := fun x y => by
      let H := Algebra.isMulCommutative_adjoin ℂ (s:=Set.range (SingletonAction.KE (Δ:ℂ)))
        (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _;exact LK_commute hΔ i j)
      exact H.is_comm.comm x y }

def kAction {Δ : ℝ} (hΔ : 0<Δ) : CPoly →ₐ[ℂ] Module.End ℂ CPoly := by
  letI := commAlg hΔ
  let v : Fin 3→subAlg Δ := fun i=>⟨SingletonAction.KE (Δ:ℂ) i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  exact (subAlg Δ).val.comp (aeval (R:=ℂ) v)

theorem action_X {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) : kAction hΔ (X i)=SingletonAction.KE (Δ:ℂ) i := by
  unfold kAction;simp

def at0 : CPoly →ₐ[ℂ] ℂ := aeval (fun _ : Fin 3 => (0:ℂ))
def anti : CPoly →ₛₗ[starRingEnd ℂ] CPoly where
  toFun := MvPolynomial.map (starRingEnd ℂ)
  map_add' := map_add _
  map_smul' c p := by rw [←C_mul',map_mul,map_C,C_mul']

def raw {Δ : ℝ} (hΔ : 0<Δ) : CPoly →ₗ[ℂ] (CPoly →ₗ[ℂ] ℂ) where
  toFun p := at0.toLinearMap.comp (kAction hΔ p)
  map_add' p q := by ext r;simp
  map_smul' c p := by ext r;simp

def B {Δ : ℝ} (hΔ : 0<Δ) : Form := (raw hΔ).comp anti

theorem value {Δ : ℝ} (hΔ : 0<Δ) (p q : CPoly) :
    B hΔ p q=at0 (kAction hΔ (MvPolynomial.map (starRingEnd ℂ) p) q) := rfl

theorem adj {Δ : ℝ} (hΔ : 0<Δ) : Adjoint Δ (B hΔ) := by
  intro i p q
  rw [value,value,mul_comm (X i) p,map_mul,MvPolynomial.map_X,map_mul,action_X]
  rfl

theorem mom_adj {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) (p q : CPoly) :
    B hΔ (X i*p) q=B hΔ p (bdK (Δ:ℂ) i q) := adj hΔ i p q

theorem vacuum {Δ : ℝ} (hΔ : 0<Δ) (q : CPoly) : B hΔ 1 q=at0 q := by simp [value]
theorem normalized {Δ : ℝ} (hΔ : 0<Δ) : B hΔ 1 1=1 := by rw [vacuum,map_one]
theorem first_C {Δ : ℝ} (hΔ : 0<Δ) (c : ℂ) (q : CPoly) : B hΔ (C c) q=star c*at0 q := by
  rw [show (C c:CPoly)=c • 1 by rw [←C_mul',mul_one],map_smulₛₗ,LinearMap.smul_apply,vacuum,smul_eq_mul]
  rfl


private theorem Lapp (i : Fin 3) (f : G) (n : ℤ) : L i f n=lower ((n+1:ℤ):ℂ) i (f (n+1)) := rfl
private theorem Eapp (Δ : ℂ) (f : G) (n : ℤ) : energy Δ f n=C (Δ+(n:ℂ))*f n := rfl
private theorem Japp (i j : Fin 3) (f : G) (n : ℤ) : rotation i j f n=J i j (f n) := rfl

theorem k_energy {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) (q : CPoly) :
    bdK (Δ:ℂ) i (bdD (Δ:ℂ) q)=bdD (Δ:ℂ) (bdK (Δ:ℂ) i q)+bdK (Δ:ℂ) i q := by
  apply embed_injective hΔ
  simp only [map_add,←K_intertwine,←D_intertwine]
  funext n
  simp only [Lapp,Eapp,Pi.add_apply,lower_C]
  push_cast;simp only [map_add,map_one];ring

theorem J_K {Δ : ℝ} (hΔ : 0<Δ) (i j d : Fin 3) (q : CPoly) :
    J i j (bdK (Δ:ℂ) d q)=bdK (Δ:ℂ) d (J i j q)+(if j=d then bdK (Δ:ℂ) i q else 0)-
      (if i=d then bdK (Δ:ℂ) j q else 0) := by
  apply embed_injective hΔ
  by_cases hj : j=d <;> by_cases hi : i=d <;> simp only [hi,hj,ite_true,ite_false,map_zero,map_add,map_sub,
    ←K_intertwine,←J_intertwine] <;> funext n <;>
    simpa only [BallGenerators.delta,hj,hi,ite_true,ite_false,one_mul,zero_mul,Pi.zero_apply,Pi.add_apply,Pi.sub_apply,Lapp,Japp]
      using rotation_lower ((n+1:ℤ):ℂ) i j d (embed (Δ:ℂ) q (n+1))

theorem D_at0 (Δ : ℝ) (p : CPoly) : at0 (bdD (Δ:ℂ) p)=(Δ:ℂ)*at0 p := by simp [bdD,E,at0]
theorem J_at0 (i j : Fin 3) (p : CPoly) : at0 (J i j p)=0 := by simp [J,AngularCasimir.planeRotation,at0]
theorem Jself (i : Fin 3) (p : CPoly) : J i i p=0 := sub_self _
theorem J_antisym (i j : Fin 3) (p : CPoly) : J j i p= -J i j p := by simp [J,AngularCasimir.planeRotation]
theorem Kzero (Δ : ℝ) (i : Fin 3) (c : ℂ) : bdK (Δ:ℂ) i (C c)=0 := by simp [bdK,E,AngularCasimir.flatLaplacian]
theorem D_C (Δ : ℝ) (c : ℂ) : bdD (Δ:ℂ) (C c)=C ((Δ:ℂ)*c) := by simp [bdD,E]
theorem D_add (Δ : ℝ) (p q : CPoly) : bdD (Δ:ℂ) (p+q)=bdD (Δ:ℂ) p+bdD (Δ:ℂ) q :=
  (SingletonAction.DE (Δ:ℂ)).map_add p q
theorem K_add (Δ : ℝ) (i : Fin 3) (p q : CPoly) : bdK (Δ:ℂ) i (p+q)=bdK (Δ:ℂ) i p+bdK (Δ:ℂ) i q :=
  (SingletonAction.KE (Δ:ℂ) i).map_add p q

theorem D_adj {Δ : ℝ} (hΔ : 0<Δ) (p q : CPoly) :
    B hΔ (bdD (Δ:ℂ) p) q=B hΔ p (bdD (Δ:ℂ) q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => rw [D_C,first_C,first_C,D_at0];simp [mul_assoc,mul_left_comm]
  | add p r hp hr => simp only [D_add,map_add,LinearMap.add_apply,hp,hr]
  | mul_X p d ih =>
    rw [mul_comm p (X d),bdD_X,map_add,LinearMap.add_apply,adj hΔ,adj hΔ,adj hΔ,ih,k_energy hΔ,map_add]

theorem J_skew {Δ : ℝ} (hΔ : 0<Δ) (i j : Fin 3) (p q : CPoly) :
    B hΔ (J i j p) q= -B hΔ p (J i j q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    rw [show J i j (C c)=0 by simp [J,AngularCasimir.planeRotation],map_zero,LinearMap.zero_apply,first_C,J_at0];ring
  | add p r hp hr => rw [J_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hp,hr];ring
  | mul_X p d ih =>
    rw [mul_comm p (X d),bdJ_X,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,
      adj hΔ,ih,J_K hΔ,map_sub,map_add,adj hΔ]
    by_cases hj : j=d <;> by_cases hi : i=d <;>
      simp only [hi,hj,ite_true,ite_false,mom_adj,map_zero,LinearMap.zero_apply] <;> ring

theorem K_adj {Δ : ℝ} (hΔ : 0<Δ) (i : Fin 3) (p q : CPoly) :
    B hΔ (bdK (Δ:ℂ) i p) q=B hΔ p (X i*q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C c => rw [Kzero,map_zero,LinearMap.zero_apply,first_C];simp [at0]
  | add p r hp hr => simp only [K_add,map_add,LinearMap.add_apply,hp,hr]
  | mul_X p d ih =>
    rw [mul_comm p (X d),bdK_X,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,adj hΔ,ih,adj hΔ,bdK_X]
    by_cases hi : i=d <;>
      simp only [hi,eq_comm (a:=d) (b:=i),ite_true,ite_false,two_mul,map_add,map_sub,LinearMap.add_apply,
        LinearMap.sub_apply,map_zero,LinearMap.zero_apply,D_adj hΔ,J_skew hΔ,Jself,J_antisym i d q,map_neg] <;> ring

theorem right_vac {Δ : ℝ} (hΔ : 0<Δ) (p : CPoly) : B hΔ p 1=star (at0 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [first_C,at0]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i _ =>
    rw [mul_comm p (X i),adj hΔ,show (1:CPoly)=C (1:ℂ) by simp,Kzero,map_zero];simp [at0]

theorem herm {Δ : ℝ} (hΔ : 0<Δ) : Hermitian (B hΔ) := by
  intro p q
  induction p using MvPolynomial.induction_on generalizing q with
  | C c =>
    rw [first_C,show (C c:CPoly)=c • 1 by rw [←C_mul',mul_one],map_smul,smul_eq_mul,right_vac]
    simp
  | add p r hp hr => simp only [map_add,LinearMap.add_apply,star_add,hp,hr]
  | mul_X p i ih => rw [mul_comm p (X i),adj hΔ,ih,K_adj]


/-- No inner product hypotheses: the pairing is the explicit polynomial
p̄(K)q at zero, the right side is the independently computed mode KG current. -/
theorem canonical_finite {Δ : ℝ} (hΔ : 1/2<Δ)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ) (u : ι→ModeSeed) (v : κ→ModeSeed)
    (a : ι→ℂ) (b : κ→ℂ) :
    ((kg Δ 0 0:ℂ)*SphereHilbertCasimir.pair (1:CPoly) 1)*
        B (by linarith : 0<Δ) (∑ i∈s,a i • src (u i)) (∑ j∈t,b j • src (v j))=
      ∑ i∈s,∑ j∈t,star (a i)*b j*kernel Δ (u i) (v j) := by
  have hd : 0<Δ := by linarith
  simpa only [normalized,mul_one] using finite_gram hΔ (adj hd) (herm hd) s t u v a b

#print axioms canonical_finite

#print axioms normalized
#print axioms herm
end
end AdS4CFT3.CanonicalShapovalov

