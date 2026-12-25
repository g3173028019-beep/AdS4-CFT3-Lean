import AdS4CFT3.D4FluxMagneticBlockInterpolation
import AdS4CFT3.D4FluxTwoBlockDressingDictionary

/-! # Peeling a compact magnetic color factor from an arbitrary residual sector

Unlike a tensor-product ansatz, the definition demands only that
each fixed-field slice transform as a true two-matrix color
covariant, and that the other slices lie in the specified spectator
sector. Finite diagonal interpolation then *proves* a direct sum of
spectator wavefunctions indexed by physical occupations. The right
sector can itself consist of arbitrarily many other flux factors. -/
noncomputable section
namespace AdS4CFT3.D4FluxIndependentBlockSeparation
open Module MvPolynomial
open D4FluxTwoFlavorColorLaw (Ind)
open D4FluxAnyRankWeylCoefficientSpace (space States amp)
open D4FluxTwoBlockDressingDictionary (basis coefficient)
open D4FluxMagneticBlockInterpolation (readout weights sampleField)
abbrev Field (n:ℕ):=Ind n→ℂ
def tabulate (n p:ℕ):space n p→ₗ[ℂ](Field n→ℂ) where
  toFun F:=fun x=>eval x F.val
  map_add' _ _:=by funext x;simp
  map_smul' a F:=by funext x;simp [MvPolynomial.smul_eq_C_mul]
def wave {n p:ℕ} (s:States n p) (x:Field n):ℂ:=tabulate n p (basis n p s) x
theorem wave_expansion {n p:ℕ} (F:space n p) (x:Field n):
    (∑s,amp F s*wave s x)=tabulate n p F x := by
  have q:=congrFun (congrArg (tabulate n p) ((basis n p).sum_repr F)) x
  simpa [map_sum,Finset.sum_apply,coefficient,wave] using q
variable {β:Type*}
def joined (n p:ℕ) (H:Submodule ℂ (β→ℂ)):Submodule ℂ (Field n×β→ℂ) where
  carrier:={f|(∀y,(fun x=>f (x,y))∈LinearMap.range (tabulate n p)) ∧ ∀x,(fun y=>f (x,y))∈H}
  zero_mem':=⟨fun _=>(tabulate n p).range.zero_mem,fun _=>H.zero_mem⟩
  add_mem':=by intro f g a b;exact ⟨fun y=>(tabulate n p).range.add_mem (a.1 y) (b.1 y),fun x=>H.add_mem (a.2 x) (b.2 x)⟩
  smul_mem':=by intro a f h;exact ⟨fun y=>(tabulate n p).range.smul_mem a (h.1 y),fun x=>H.smul_mem a (h.2 x)⟩
def assemble {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (G:States n p→H) (z:Field n×β):ℂ:=
  ∑s,wave s z.1*(G s).val z.2
def liftSlice {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (G:States n p→H) (y:β):space n p:=
  ∑s,(G s).val y • basis n p s
theorem lifted {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (G:States n p→H) (x:Field n) (y:β):
    tabulate n p (liftSlice G y) x=assemble G (x,y) := by
  simp [liftSlice,map_sum,Finset.sum_apply,assemble,wave,mul_comm]
theorem good {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (G:States n p→H):assemble G∈joined n p H := by
  constructor
  · intro y;exact ⟨liftSlice G y,funext (fun x=>lifted G x y)⟩
  · intro x
    have eq:(fun y=>assemble G (x,y))=∑s,wave s x • (G s).val:=by funext y;simp [assemble,Finset.sum_apply]
    rw [eq];exact H.sum_mem (fun s _=>H.smul_mem _ (G s).property)
def distribute (n p:ℕ) (H:Submodule ℂ (β→ℂ)):(States n p→H)→ₗ[ℂ]joined n p H where
  toFun G:=⟨assemble G,good G⟩
  map_add' f g:=by apply Subtype.ext;funext z;simp [assemble,mul_add,Finset.sum_add_distrib]
  map_smul' a f:=by apply Subtype.ext;funext z;simp [assemble,Finset.mul_sum,mul_left_comm]
def extract {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (f:joined n p H) (s:States n p):H:=
  ∑y∈(weights n p s).support,weights n p s y • (⟨fun t=>f.val (sampleField y,t),f.property.2 _⟩:H)
theorem extract_slice {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (f:joined n p H) (s:States n p) (y:β) (F:space n p)
    (ev:tabulate n p F=fun x=>f.val (x,y)):(extract f s).val y=amp F s := by
  rw [←readout]
  simp only [extract,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro u _;exact congrArg (_*·) (congrFun ev (sampleField u)).symm
theorem right_inverse {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (f:joined n p H):distribute n p H (extract f)=f := by
  apply Subtype.ext;funext z;rcases z with ⟨x,y⟩
  obtain ⟨F,h⟩:=f.property.1 y
  change ∑s,wave s x*(extract f s).val y=f.val (x,y)
  simp_rw [extract_slice f _ y F h,mul_comm (wave _ x)]
  exact (wave_expansion F x).trans (congrFun h x)
theorem left_inverse {n p:ℕ} {H:Submodule ℂ (β→ℂ)} (G:States n p→H):extract (distribute n p H G)=G := by
  funext s;apply Subtype.ext;funext y
  rw [extract_slice _ _ y (liftSlice G y) (funext fun x=>lifted G x y),←coefficient]
  simp [liftSlice,Finsupp.single_apply]
def separates (n p:ℕ) (H:Submodule ℂ (β→ℂ)):(States n p→H)≃ₗ[ℂ]joined n p H:=
  LinearEquiv.ofBijective (distribute n p H)
    ⟨Function.LeftInverse.injective (left_inverse (n:=n) (p:=p) (H:=H)),
      Function.RightInverse.surjective (right_inverse (n:=n) (p:=p) (H:=H))⟩
end AdS4CFT3.D4FluxIndependentBlockSeparation
#print axioms AdS4CFT3.D4FluxIndependentBlockSeparation.separates
