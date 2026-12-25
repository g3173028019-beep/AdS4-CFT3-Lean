import AdS4CFT3.LensDiracCharacter
import AdS4CFT3.RPSevenMellinSum
/-! Sharp-in-order absolute growth bound for every free lens Dirac
twist. Distinct equivariant monogenics inject into the ambient Weyl
kernel, whose dimension is already known without character counting. -/
noncomputable section
namespace AdS4CFT3.LensDiracGrowth
open SevenSpinPolynomials LensSpinorSections SpinorChargedPrimitive LensDiracCharacter LensDiracBasis

def forget (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):SpinorChargedPrimitive.modes k t d b→ₗ[ℂ]MonogenicMultiplicity.modes d b where
  toFun F:=⟨⟨F.val.val,F.val.property.1⟩,F.property⟩
  map_add' F G:=rfl
  map_smul' z F:=rfl

theorem injective (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Function.Injective (forget k t d b):=by
  intro F G h;apply Subtype.ext;apply Subtype.ext;exact congrArg (fun f:MonogenicMultiplicity.modes d b=>f.val.val) h

theorem bound (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ) (b:Bool):count k t (d,b)≤8*(d+6).choose 6:=by
  have e:=LinearMap.finrank_le_finrank_of_injective (injective k t d b);rwa [MonogenicMultiplicity.multiplicity] at e

theorem absolute (k:ℕ) [NeZero k] (t:ℤ) (d:ℕ):‖imbalance k t d‖≤|RPSevenMellinSum.coefficient d|:=by
  have he:|RPSevenMellinSum.coefficient d|=(8:ℝ)*(d+6).choose 6:=by
    unfold RPSevenMellinSum.coefficient;rw [RPSevenDirac.standard];push_cast;simp [abs_mul,abs_pow]
  rw [he]
  have e:imbalance k t d=(((count k t (d,false):ℝ)-(count k t (d,true):ℝ):ℝ):ℂ):=by simp [imbalance]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_le];push_cast
  have hf:(count k t (d,false):ℝ)≤(8:ℝ)*(d+6).choose 6:=by exact_mod_cast bound k t d false
  have ht:(count k t (d,true):ℝ)≤(8:ℝ)*(d+6).choose 6:=by exact_mod_cast bound k t d true
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (count k t (d,false)),Nat.cast_nonneg (α:=ℝ) (count k t (d,true))]

end AdS4CFT3.LensDiracGrowth
#print axioms AdS4CFT3.LensDiracGrowth.absolute
