import AdS4CFT3.TwistedFlavorShortHandleFormula
import AdS4CFT3.TwistedFlavorPairMass
/-!
# Independent radial integral of the physical four-flavor handle kernel

The Fourier content is four vector units minus the four distinct chiral
phases. Integrating their common damped radial variable fixes the full
off-diagonal local kernel mass, including unequal neighboring gauge
angles (the cusp at zero vector phase). This is a continuum *kernel*
identity, not an exchange of the genuine microscopic and continuum
limits. Geometric control of the short-distance sum remains distinct.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter MeasureTheory Chamber Chamber.Homotopy Independent RadialBethe

def handleMode (p:Region) (q d:ℝ) (n:ℕ) : ℝ :=
  4*cos (n*d)-cos (n*aMinus p q)-cos (n*aPlus p q)-cos (n*cPlus p q)-cos (n*cMinus p q)

def handleMass (p:Region) (q d:ℝ) : ℝ :=
  3*Real.pi^2/4-q^2-(p.α^2+p.β^2)/2-2*Real.pi*|d|+d^2

theorem mode_abs_bound (p:Region) (q d:ℝ) (n:ℕ) : |handleMode p q d n|≤8 := by
  let C:=fun θ:ℝ=>cos (n*θ)
  have B(θ:ℝ): -1≤C θ ∧ C θ≤1 := abs_le.mp (Real.abs_cos_le_one _)
  change |4*C d-C (aMinus p q)-C (aPlus p q)-C (cPlus p q)-C (cMinus p q)|≤8
  obtain ⟨A,a⟩:=B d;obtain ⟨X,b⟩:=B (aMinus p q);obtain ⟨E,e⟩:=B (aPlus p q)
  obtain ⟨F,f⟩:=abs_le.mp (Real.abs_cos_le_one (n*cPlus p q))
  obtain ⟨G,g⟩:=abs_le.mp (Real.abs_cos_le_one (n*cMinus p q))
  change -1≤C (cPlus p q) at F;change C (cPlus p q)≤1 at f
  change -1≤C (cMinus p q) at G;change C (cMinus p q)≤1 at g
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem disk_kernel_modes (p:Region) (q d:ℝ) {s:ℝ} (hs:0<s) :
    HasSum (fun n:ℕ=>handleMode p q d n/(n:ℝ)*Real.exp (-(n:ℝ)*s)) (pairDiskKernel p q d s) := by
  let W:=fun θ (n:ℕ)=>cos ((n:ℝ)*θ)/(n:ℝ)*Real.exp (n*(-s))
  have E (θ:ℝ) : HasSum (W θ) (realLog θ (-s)) := real_log_series (neg_lt_zero.mpr hs)
  have H := (((((E d).mul_left 4).sub (E (aMinus p q))).sub (E (aPlus p q))).sub (E (cPlus p q))).sub (E (cMinus p q))
  convert H using 1
  · funext n;dsimp [W,handleMode];rw [neg_mul,mul_neg];ring
  · dsimp [pairDiskKernel,chiralLog,realLog];ring

theorem cos_abs_mode (d:ℝ) (n:ℕ) : Real.cos (n*|d|)=Real.cos (n*d) := by
  rcases le_total 0 d with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,mul_neg,Real.cos_neg]

theorem integrated_modes {p:Region} {q d:ℝ} (hq:q∈Icc (lower p) (upper p)) (hd:|d|≤2*Real.pi) :
    HasSum (fun n:ℕ=>handleMode p q d n/(n:ℝ)^2) (handleMass p q d) := by
  obtain ⟨a,b,c,e⟩ := closed_phases hq
  have E (θ:ℝ) (h:θ∈Icc 0 (2*Real.pi)) := di_fourier h.1 h.2
  have vec := E |d| ⟨abs_nonneg _,hd⟩
  simp only [cos_abs_mode] at vec
  have H := ((((vec.mul_left 4).sub (E _ c)).sub (E _ e)).sub (E _ a)).sub (E _ b)
  convert H using 1
  · funext n;dsimp [handleMode];ring
  · simp only [gp,cPlus,cMinus,aPlus,aMinus,handleMass,sq_abs];ring

theorem physical_kernel_mass {p:Region} {q d:ℝ} (hq:q∈Icc (lower p) (upper p)) (hd:|d|≤2*Real.pi) :
    (∫ s:ℝ in Ioi 0,pairDiskKernel p q d s)=handleMass p q d := by
  let F := fun n=>handleMode p q d n/8
  have bound (n:ℕ) : |F n|≤1 := by
    dsimp [F];rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤8)]
    exact (div_le_one (by norm_num)).mpr (mode_abs_bound p q d n)
  have AE : (fun s:ℝ=>pairDiskKernel p q d s)=ᵐ[volume.restrict (Ioi 0)]
      fun s=>8*damped 1 F s := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
    have h := ((disk_kernel_modes p q d hs).div_const 8).tsum_eq
    have z : damped 1 F s=pairDiskKernel p q d s/8 := by
      rw [←h];unfold damped;apply tsum_congr;intro n;dsimp [F,dampTerm];ring
    rw [z];ring
  rw [integral_congr_ae AE,integral_const_mul,integrated_series (by norm_num : 0<1) F bound]
  have h := ((integrated_modes hq hd).div_const 8).tsum_eq
  have z : (∑' n:ℕ,F n/(n:ℝ)^(1+1))=handleMass p q d/8 := by
    rw [←h];apply tsum_congr;intro n;dsimp [F];ring
  rw [z];ring

#print axioms physical_kernel_mass
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
