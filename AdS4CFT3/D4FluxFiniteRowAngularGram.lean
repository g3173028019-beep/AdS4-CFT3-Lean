import AdS4CFT3.D4FluxFiniteRankVacuumLensAlgebra

/-! # Independent row patterns and the complete angular Fourier monomials

Each brane can carry any of the four-letter Gauss-admissible
monomials, at any homogeneous degree and any signed Hopf momentum.
The exact lens-product Gram formula holds before Weyl symmetrizing.
No total-degree cutoff is required. This supplies concrete dual
angular probes for every coefficient of an invariant polynomial. -/
noncomputable section
namespace AdS4CFT3.D4FluxFiniteRowAngularGram
open MeasureTheory ABJM Gravity
open scoped ComplexConjugate
open ABJM.Hilbert (Exp Slot row physicalChiralCoords chiralCoords chiralCharge)
open D4FluxDressedLensAlgebra (AllowedRows word basis basis_gram integrable)
open D4FluxPolarizedAngularFusion (size)
open D4FluxTorusLensRestriction (values)
abbrev Rows (n k:ℕ):=Fin n→AllowedRows k
def exponent {n k:ℕ} (u:Rows n k):Exp n:=Finsupp.equivFunOnFinite.symm (fun x=>(u x.1).val x.2)
theorem exponent_at {n k:ℕ} (u:Rows n k) (x:Slot n):exponent u x=(u x.1).val x.2:=rfl
theorem exponent_injective {n k:ℕ}:Function.Injective (exponent (n:=n) (k:=k)) := by
  intro u v h;funext i;apply Subtype.ext;funext j;exact DFunLike.congr_fun h (i,j)
def admissible {n:ℕ} (k:ℕ) (e:Exp n):Prop:=∀i,(k:ℤ)∣chiralCharge (row e i)
def unpack {n k:ℕ} (e:Exp n) (h:admissible k e):Rows n k:=fun i=>⟨row e i,h i⟩
theorem recover {n k:ℕ} (e:Exp n) (h:admissible k e):exponent (unpack e h)=e := by ext x;rfl
def measure (k n:ℕ):Measure (Fin n→Lens k):=Measure.pi (fun _=>HarmonicNorm.lensProbability k)
def monomial {n k:ℕ} [NeZero k] (u:Rows n k) (x:Fin n→Lens k):ℂ:=∏i,basis (u i) (x i)
def normSq {n k:ℕ} (u:Rows n k):ℂ:=∏i,(size (word (u i).val):ℂ)
theorem nonzero {n k:ℕ} (u:Rows n k):normSq u≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>by exact_mod_cast (D4FluxPolarizedAngularFusion.pos_size (word (u i).val)).ne')
theorem on_points {n k:ℕ} [NeZero k] (u:Rows n k) (x:Fin n→SevenSphere):
    monomial u (fun i=>Quotient.mk'' (x i))=∏i:Slot n,(values x i)^exponent u i := by
  rw [Fintype.prod_prod_type];apply Finset.prod_congr rfl;intro i _
  change mixedEval (fun j=>(x i).val j) (D4FluxPolarizedLensRing.P (word (u i).val))=
    ∏j:Fin 4,chiralCoords (fun t=>(x i).val t) j ^(u i).val j
  rw [D4FluxPolarizedLensRing.eval_P,Fin.prod_univ_four];simp [word,chiralCoords,Complex.star_def]
theorem factor {n k:ℕ} [NeZero k] (u v:Rows n k) (x:Fin n→Lens k):
    monomial u x*conj (monomial v x)=∏i,basis (u i) (x i)*conj (basis (v i) (x i)) := by
  simp only [monomial,map_prod,Finset.prod_mul_distrib]
theorem kernel_integrable {n k:ℕ} [NeZero k] (u v:Rows n k):
    Integrable (fun x=>monomial u x*conj (monomial v x)) (measure k n) := by
  simp only [factor,measure]
  exact Integrable.fin_nat_prod (E:=fun _:Fin n=>Lens k) (μ:=fun _:Fin n=>HarmonicNorm.lensProbability k)
    (f:=fun i y=>basis (u i) y*conj (basis (v i) y)) (fun i=>integrable (u i) (v i))
theorem orthogonal {n k:ℕ} [NeZero k] (u v:Rows n k):
    (∫x,monomial u x*conj (monomial v x) ∂measure k n)=if u=v then normSq u else 0 := by
  simp only [factor,measure]
  rw [integral_fin_nat_prod_eq_prod (E:=fun _:Fin n=>Lens k) (μ:=fun _:Fin n=>HarmonicNorm.lensProbability k)
    (fun i y=>basis (u i) y*conj (basis (v i) y))]
  simp_rw [basis_gram]
  by_cases h:u=v
  · subst v;simp [normSq]
  · rw [if_neg h];obtain ⟨i,e⟩:=Function.ne_iff.mp h;exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg e)
end AdS4CFT3.D4FluxFiniteRowAngularGram
#print axioms AdS4CFT3.D4FluxFiniteRowAngularGram.orthogonal
