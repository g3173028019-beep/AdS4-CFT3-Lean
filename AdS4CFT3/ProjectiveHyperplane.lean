import AdS4CFT3.ToricVolume
/-! The CP² cycle used below is the actual projective hyperplane
z₃=0 inside the CP³ from S⁷/μₖ, with exactly the induced metric. -/
noncomputable section
namespace AdS4CFT3.ProjectiveHyperplane
open ToricProjective ToricLift Gravity HopfReduction HopfMetric Complex
open scoped LinearAlgebra.Projectivization BigOperators
def append {n:ℕ} (x:E n):E (n+1):=WithLp.toLp 2 (Fin.lastCases 0 x.ofLp)
@[simp] theorem cast_coord {n:ℕ} (x:E n) (i:Fin (n+1)):append x i.castSucc=x i:=by change Fin.lastCases (motive:=fun _=>ℂ) 0 x.ofLp i.castSucc=_;rw [Fin.lastCases_castSucc]
@[simp] theorem last_coord {n:ℕ} (x:E n):append x (Fin.last (n+1))=0:=by change Fin.lastCases (motive:=fun _=>ℂ) 0 x.ofLp (Fin.last (n+1))=0;rw [Fin.lastCases_last]
def inclusion (n:ℕ):E n→ₗ[ℂ]E (n+1) where
  toFun:=append
  map_add' x y:=by
    apply PiLp.ext;intro i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [PiLp.add_apply]
  map_smul' a x:=by
    apply PiLp.ext;intro i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [PiLp.smul_apply]
theorem injective (n:ℕ):Function.Injective (inclusion n):=by
  intro x y h;apply PiLp.ext;intro i
  change append x=append y at h;simpa only [cast_coord] using congrArg (fun q:E (n+1)=>q i.castSucc) h
theorem inner_preserved {n:ℕ} (x y:E n):inner ℂ (append x) (append y)=inner ℂ x y:=by
  simp only [PiLp.inner_apply,Fin.sum_univ_castSucc (fun j=>inner ℂ (append x j) (append y j)),cast_coord,last_coord,inner_zero_left,add_zero]
theorem norm_preserved {n:ℕ} (x:E n):‖append x‖=‖x‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc]
  simp
def embed (n:ℕ):P n→P (n+1):=Projectivization.map _ (injective n)
theorem emb_injective (n:ℕ):Function.Injective (embed n):=Projectivization.map_injective _ (injective n)
theorem emb_continuous (n:ℕ):Continuous (embed n):=Projectivization.continuous_map _ ((inclusion n).continuous_of_finiteDimensional)
theorem is_hyperplane (n:ℕ) (x:P (n+1)):x∈Set.range (embed n) ↔ x.rep (Fin.last (n+1))=0:=by
  constructor
  · rintro ⟨y,hy⟩
    have M:Projectivization.mk ℂ x.rep x.rep_ne_zero=embed n (Projectivization.mk ℂ y.rep y.rep_ne_zero):=by simpa only [Projectivization.mk_rep] using hy.symm
    obtain ⟨a,h⟩:=(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 M
    have H:=congrArg (fun v:E (n+1)=>v (Fin.last (n+1))) h
    change a*append y.rep (Fin.last (n+1))=_ at H
    rw [last_coord,mul_zero] at H;exact H.symm
  · intro h
    let v:E n:=WithLp.toLp 2 (fun i=>x.rep i.castSucc)
    have full:append v=x.rep:=by apply PiLp.ext;intro i;refine Fin.lastCases (by rw [last_coord,h]) (fun j=>by rw [cast_coord]) i
    have hv:v≠0:=by intro eq;apply x.rep_ne_zero;rw [←full,eq];exact (inclusion n).map_zero
    refine ⟨Projectivization.mk ℂ v hv,?_⟩
    conv_rhs=>rw [←x.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    exact ⟨1,by rw [one_smul];exact full.symm⟩
theorem pullback_FS (t p a b:ToricGram.Vec 2) (ht:∀i,0<t i) (h0:0<ToricGram.head t):
    fs (append (z t p)) (append (dz t p a b))=
      dotProduct (Sum.elim a b) ((ToricGram.metric t).mulVec (Sum.elim a b)):=by
  rw [fs,norm_preserved,norm_preserved,inner_preserved,sphere t p (fun i=>(ht i).le) h0.le,ToricVolume.block_form]
  simpa using metric t p a b ht h0
end AdS4CFT3.ProjectiveHyperplane
#print axioms AdS4CFT3.ProjectiveHyperplane.is_hyperplane
#print axioms AdS4CFT3.ProjectiveHyperplane.pullback_FS
