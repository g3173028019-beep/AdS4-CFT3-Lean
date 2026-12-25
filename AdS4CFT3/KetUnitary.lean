import AdS4CFT3.GradedKetModel
/-! Canonical dense-domain real Hilbert representation associated to any
of the constructive graded ket models (in particular, arbitrary finite
graded tensor products). -/
noncomputable section
namespace AdS4CFT3.KetUnitary
open SingletonKets GradedKetModel UnitaryBPS Orthosymplectic Module
variable {ι I:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq I]
abbrev Space (I:Type*) [DecidableEq I] := (domain I)
local instance ip : InnerProductSpace ℝ (Space I):=InnerProductSpace.rclikeToReal ℂ (Space I)

def act : Op I→ₗ[ℝ]Module.End ℝ (Space I) where
  toFun A:=((toDomain I).conj A).restrictScalars ℝ
  map_add' A B:=by apply LinearMap.ext;intro x;change toDomain I ((A+B) ((toDomain I).symm x))=_
                   rw [LinearMap.add_apply,map_add];rfl
  map_smul' c A:=by
    apply LinearMap.ext;intro x;change toDomain I (c • A ((toDomain I).symm x))=c • toDomain I (A ((toDomain I).symm x))
    rw [←Complex.coe_smul,←Complex.coe_smul,map_smul]

theorem act_apply (A:Op I) (x:Ket I) : act A (toDomain I x)=toDomain I (A x) := by
  change toDomain I (A ((toDomain I).symm (toDomain I x)))=_;rw [LinearEquiv.symm_apply_apply]

theorem act_mul (A B:Op I) : act (A*B)=act A*act B := by
  apply LinearMap.ext;intro x;obtain ⟨y,rfl⟩:=(toDomain I).surjective x
  change act (A*B) (toDomain I y)=act A (act B (toDomain I y));rw [act_apply,act_apply,act_apply];rfl

theorem inner_image (x y:Ket I) : inner ℂ (toDomain I x) (toDomain I y)=pair x y := rfl

def hilbert (A:Model ι I) : Core ι (Space I) where
  even:=act.comp A.even
  odd:=act.comp A.odd
  symmetric:=by
    intro Q x y;obtain ⟨f,rfl⟩:=(toDomain I).surjective x;obtain ⟨g,rfl⟩:=(toDomain I).surjective y
    change inner ℝ (act (A.odd Q) (toDomain I f)) (toDomain I g)=inner ℝ (toDomain I f) (act (A.odd Q) (toDomain I g))
    rw [act_apply,act_apply,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,inner_image,inner_image,A.sym]
  square:=by intro Q;change act (A.even (ri Q Q,ad Q Q))=(2:ℝ) • _;rw [A.square,map_smul,act_mul];rfl

theorem eigen {A:Op I} {x:Ket I} {c:ℝ} (h:A x=(c:ℂ) • x) :
    act A (toDomain I x)=c • toDomain I x := by rw [act_apply,h,map_smul,Complex.coe_smul]

theorem ket_ne_zero (i:I) : toDomain I (ket i)≠0 := by
  intro h;have he:=(toDomain I).injective (h.trans (map_zero _).symm)
  have hn:=congrArg (fun f:Ket I=>f i) he;simpa [ket] using hn

end AdS4CFT3.KetUnitary
#print axioms AdS4CFT3.KetUnitary.hilbert
