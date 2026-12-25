import AdS4CFT3.D4FluxHalfBPSLaguerreMeasure
import AdS4CFT3.D4FluxHalfBPSSlaterSpectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.Pi

/-! # Actual N-particle norm of the protected radial monopole fermions

For two sorted fermion Fermi-sea packets compute the radius-space product
integral of their Slater determinants. Fubini reduces it to the exact
one-orbital overlaps. Antisymmetry and the uniqueness of chamber ordering
then give N!/2^N on the diagonal and zero for distinct GNO states.
This makes the full many-particle differential eigenfunctions nontrivial
and orthogonal, without importing their linear independence as a QFT axiom. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSManyParticleNorm
open MeasureTheory Set
open D4FluxHalfBPSRadialLaguerre (wave)
open D4FluxHalfBPSFermiSea (Occupation GNO fill)
open D4FluxHalfBPSSlaterSpectrum (Perm sign V slater atom)
open D4FluxHalfBPSLaguerreMeasure (overlap weighted)
abbrev μ:Measure ℝ:=volume.restrict (Ioi 0)
def density (a b:ℕ) (r:ℝ):ℝ:=r*wave a r*wave b r
theorem integrable_density (a b:ℕ):Integrable (density a b) μ := by
  have H:=(integrableOn_Ioi_comp_rpow_iff (weighted a b) (by norm_num : (2:ℝ)≠0)).2
    (D4FluxHalfBPSLaguerreMeasure.integrable a b)
  have C:=H.const_mul (1/2:ℝ)
  change Integrable _ μ at C
  convert C using 1;funext r
  norm_num [density,Real.rpow_two,D4FluxHalfBPSLaguerreMeasure.square_substitution,smul_eq_mul];ring
def pair {N:ℕ} (a b:Occupation N) (σ τ:Perm N):ℝ:=∏i,overlap (a.val (σ i)) (b.val (τ i))
theorem matching {N:ℕ} (a b:Occupation N) (σ τ:Perm N)
    (H:∀i,a.val (σ i)=b.val (τ i)):a=b ∧σ=τ := by
  let π:=σ.symm.trans τ
  have E:a.val=b.val ∘π:=by funext i;simpa [π] using H (σ.symm i)
  have M:Monotone (b.val ∘π):=E▸a.property.monotone
  have B:b.val ∘π=b.val:=Tuple.unique_monotone (τ:=Equiv.refl _) M b.property.monotone
  have A:a=b:=Subtype.ext (E.trans B)
  subst b;refine ⟨rfl,?_⟩;apply Equiv.ext;intro i;exact a.property.injective (H i)
theorem contraction {N:ℕ} (a b:Occupation N) (σ τ:Perm N):
    pair a b σ τ=if a=b ∧σ=τ then (1/2:ℝ)^N else 0 := by
  classical
  by_cases H:a=b ∧σ=τ
  · rcases H with ⟨rfl,rfl⟩;simp [pair,D4FluxHalfBPSLaguerreMeasure.radial]
  · rw [if_neg H];by_contra Q
    have L:∀i,a.val (σ i)=b.val (τ i):=by
      intro i;by_contra F
      have T:=Finset.prod_ne_zero_iff.mp (show (∏j,overlap (a.val (σ j)) (b.val (τ j)))≠0 from Q) i (Finset.mem_univ _)
      rw [D4FluxHalfBPSLaguerreMeasure.radial,if_neg F] at T;contradiction
    exact H (matching a b σ τ L)
theorem sign_sq {N:ℕ} (σ:Perm N):sign σ*sign σ=1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with E|E <;>simp [sign,E]
def μN (N:ℕ):Measure (V N):=Measure.pi (fun _:Fin N=>μ)
def measured {N:ℕ} (a b:Occupation N):ℝ:=
  ∫x:V N,(∏i,x i)*slater a.val x*slater b.val x ∂(μN N)
def summand {N:ℕ} (a b:Occupation N) (σ τ:Perm N) (x:V N):ℝ:=
  (sign σ*sign τ)*∏i,density (a.val (σ i)) (b.val (τ i)) (x i)
theorem product_expansion {N:ℕ} (a b:Occupation N) (x:V N):
    (∏i,x i)*slater a.val x*slater b.val x=∑σ:Perm N,∑τ:Perm N,summand a b σ τ x := by
  rw [mul_assoc,D4FluxHalfBPSSlaterSpectrum.expansion,D4FluxHalfBPSSlaterSpectrum.expansion]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro τ _
  simp only [summand,density,atom,Finset.prod_mul_distrib];ring
theorem exists_integral {N:ℕ} (a b:Occupation N) (σ τ:Perm N):Integrable (summand a b σ τ) (μN N) := by
  apply Integrable.const_mul
  exact MeasureTheory.Integrable.fintype_prod_dep (fun i=>integrable_density (a.val (σ i)) (b.val (τ i)))
theorem factor {N:ℕ} (a b:Occupation N) (σ τ:Perm N):
    (∫x,summand a b σ τ x ∂(μN N))=sign σ*sign τ*pair a b σ τ := by
  change (∫x:V N,(sign σ*sign τ)*(∏i,density (a.val (σ i)) (b.val (τ i)) (x i)) ∂(Measure.pi (fun _:Fin N=>μ)))=_
  rw [integral_const_mul]
  have e:=integral_fintype_prod_eq_prod (μ:=fun _:Fin N=>μ) (fun i:Fin N=>density (a.val (σ i)) (b.val (τ i)))
  rw [e];rfl
theorem norm {N:ℕ} (a b:Occupation N):
    measured a b=if a=b then (N.factorial:ℝ)*(1/2:ℝ)^N else 0 := by
  classical
  simp_rw [measured,product_expansion]
  rw [integral_finsetSum _ (fun σ _=>integrable_finsetSum _ (fun τ _=>exists_integral a b σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _=>exists_integral a b _ τ),factor,contraction]
  by_cases H:a=b
  · subst b
    simp [sign_sq,Fintype.card_perm,eq_comm]
  · simp [H]
theorem nonzero {N:ℕ} (a:Occupation N):slater a.val≠0 := by
  intro Z;have A:=norm a a
  simp [measured,Z] at A
  exact Nat.factorial_ne_zero _ A
theorem physical_orthogonality {N:ℕ} (m p:GNO N):measured (fill m) (fill p)=
    if m=p then (N.factorial:ℝ)*(1/2:ℝ)^N else 0 := by
  by_cases E:m=p
  · subst p;simp [norm]
  · have h:fill m≠fill p:=fun z=>E ((D4FluxHalfBPSFermiSea.states N).injective z)
    simp [norm,h,E]
end AdS4CFT3.D4FluxHalfBPSManyParticleNorm
#print axioms AdS4CFT3.D4FluxHalfBPSManyParticleNorm.physical_orthogonality
