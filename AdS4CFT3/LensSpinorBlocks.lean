import AdS4CFT3.SpinPolarSymmetry
/-! Finite smooth eigensection blocks in the independently realized
equivariant spinor Hilbert space, with exact ranks and genuine L²
orthogonality between all different signed levels. -/
noncomputable section
namespace AdS4CFT3.LensSpinorBlocks
open Gravity ABJM HopfClifford SevenSpinPolynomials SpinorFischerSplit LensSpinorSections
open SpinAngularRotation SpinPolarSymmetry MonogenicRestriction SpinorEigenDensity LensSpinorL2
open MeasureTheory L2HopfProjection
open scoped InnerProductSpace
local instance : IsFiniteMeasure sphereAngular:=inferInstanceAs (IsFiniteMeasure (volume:Measure Transverse).toSphere)
local instance : sphereAngular.IsOpenPosMeasure:=inferInstanceAs ((volume:Measure Transverse).toSphere.IsOpenPosMeasure)
abbrev W:=SevenSpinPolynomials.Field
abbrev Label:=ℕ×Bool
abbrev E (k:ℕ) (t:ℤ):=equivariant k t
instance (k:ℕ) (t:ℤ):CompleteSpace (E k t):=(closed_equiv k t).completeSpace_coe

def representativeL (b:Bool):W→ₗ[ℂ]W where
  toFun:=representative b
  map_add' F G:=by
    apply SevenSpinPolynomials.ext;intro n;rw [rep_value,value_add,rep_value,rep_value]
    cases b <;> simp [rep,value_add]
  map_smul' c F:=by
    apply SevenSpinPolynomials.ext;intro n;rw [rep_value,value_smul,rep_value]
    cases b <;> simp [rep,value_smul]

theorem chir {k:ℕ} {t:ℤ} {d:ℕ} {b:Bool} (F:Modes k t d b):Chiral true (representative b F.val.val):=by
  have h:=F.val.property.1.2;cases b;exact chiral_X h;exact h

def polyMap (k:ℕ) (t:ℤ) (d:ℕ) (b:Bool):Modes k t d b→ₗ[ℂ]V:=
  coords.comp ((representativeL b).comp ((SpinorChargedPrimitive.allowedShell k t d b).subtype.comp (Modes k t d b).subtype))

def place (k:ℕ) (t:ℤ) (l:Label):Modes k t l.1 l.2→ₗ[ℂ]E k t:=
  (lift.toLinearMap.comp (polyMap k t l.1 l.2)).codRestrict _ (E_mem k t l.1 l.2)
def block (k:ℕ) (t:ℤ) (l:Label):Submodule ℂ (E k t):=LinearMap.range (place k t l)

theorem place_inj (k:ℕ) (t:ℤ) (l:Label):Function.Injective (place k t l):=by
  intro F G h
  have eq (w:SpinState):eigen k t l.1 l.2 F w=eigen k t l.1 l.2 G w:=by
    apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℂ) sphereAngular;exact congrArg (fun x:E k t=>x.val w) h
  apply realizes_faithfully k t l.1 l.2;funext u s
  change rep l.2 (LensKillingSpinors.normal u) F.val.val s=rep l.2 (LensKillingSpinors.normal u) G.val.val s
  rw [←rep_value,←rep_value]
  by_cases e:bit s=true
  · have a:=congrArg (fun f:HopfWeightedDensity.SFun=>f u) (eq ⟨s,e⟩)
    change polys ((representative l.2 F.val.val) s) u=polys ((representative l.2 G.val.val) s) u at a
    change scalar (LensKillingSpinors.normal u) ((representative l.2 F.val.val) s)=scalar (LensKillingSpinors.normal u) ((representative l.2 G.val.val) s)
    simpa only [polys_at] using a
  · change scalar _ ((representative l.2 F.val.val) s)=scalar _ ((representative l.2 G.val.val) s)
    rw [chir F s e,chir G s e]

theorem rank (k:ℕ) (t:ℤ) (l:Label):Module.finrank ℂ (block k t l)=Module.finrank ℂ (Modes k t l.1 l.2):=
  LinearMap.finrank_range_of_inj (place_inj k t l)
instance (k:ℕ) [NeZero k] (t:ℤ) (l:Label):Module.Finite ℂ (block k t l):=Module.Finite.of_surjective
  (place k t l).rangeRestrict (by rintro ⟨_,F,h⟩;exact ⟨F,Subtype.ext h⟩)

theorem physical_pair (F G:W) (h:Chiral true F):inner ℂ (lift (coords F)) (lift (coords G))=spair F G:=by
  let f:=fun s:State=>inner ℂ (embed (polys (F s))) (embed (polys (G s)))
  rw [PiLp.inner_apply,spair,PiLp.inner_apply]
  change (∑w:SpinState,f w.val)=∑s:State,f s
  have h₀ (v:{s:State // ¬bit s=true}):f v.val=0:=by simp [f,h v.val v.property]
  have e:=Fintype.sum_subtype_add_sum_subtype (fun s:State=>bit s=true) f
  simpa only [Finset.sum_eq_zero (fun v _=>h₀ v),add_zero] using e

def rawFreq (l:Label):ℝ:=if l.2 then -2*(l.1:ℝ) else 2*((l.1:ℝ)+7)
theorem freq_inj:Function.Injective rawFreq:=by
  have hp (d:ℕ):0<rawFreq (d,false):=by change 0<2*((d:ℝ)+7);positivity
  have hn (d:ℕ):rawFreq (d,true)≤0:=by change -2*(d:ℝ)≤0;exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  rintro ⟨d,b⟩ ⟨e,c⟩ h;cases b <;> cases c
  · change 2*((d:ℝ)+7)=2*((e:ℝ)+7) at h
    have q:d=e:=by exact_mod_cast (show (d:ℝ)=(e:ℝ) by linarith)
    subst e;rfl
  · exact False.elim ((lt_of_le_of_lt (hn e) (hp d)).ne' h)
  · exact False.elim ((lt_of_le_of_lt (hn d) (hp e)).ne h)
  · change -2*(d:ℝ)= -2*(e:ℝ) at h
    have q:d=e:=by exact_mod_cast (show (d:ℝ)=(e:ℝ) by linarith)
    subst e;rfl

theorem acts {k:ℕ} {t:ℤ} {l:Label} (F:Modes k t l.1 l.2):
  raw (representative l.2 F.val.val)=(rawFreq l:ℂ) • representative l.2 F.val.val:=by
  have h:=polynomial_ladder F.val.property.1.1 (show dirac F.val.val=0 from F.property)
  rcases l with ⟨d,b⟩;cases b <;> simp only [rawFreq,representative,Bool.false_eq_true,if_false,if_true] <;> push_cast
  · exact h.2
  · exact h.1

theorem orthogonal {k:ℕ} {t:ℤ} {l m:Label} (hl:l≠m) {v w:E k t} (hv:v∈block k t l) (hw:w∈block k t m):inner ℂ v w=0:=by
  obtain ⟨F,rfl⟩:=hv;obtain ⟨G,rfl⟩:=hw
  change inner ℂ (lift (coords (representative l.2 F.val.val))) (lift (coords (representative m.2 G.val.val)))=0
  rw [physical_pair _ _ (chir F)]
  have hh:=symmetric (representative l.2 F.val.val) (representative m.2 G.val.val)
  rw [acts,acts] at hh;simp only [spair,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at hh
  have hd:(rawFreq l:ℂ)≠(rawFreq m:ℂ):=by exact_mod_cast (fun h=>hl (freq_inj h))
  have e:((rawFreq l:ℂ)-(rawFreq m:ℂ))*spair (representative l.2 F.val.val) (representative m.2 G.val.val)=0:=by unfold spair;linear_combination hh
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hd)

end AdS4CFT3.LensSpinorBlocks
#print axioms AdS4CFT3.LensSpinorBlocks.orthogonal
