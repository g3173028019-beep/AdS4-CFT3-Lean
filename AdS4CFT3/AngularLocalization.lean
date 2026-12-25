import AdS4CFT3.VectorDeterminant
import AdS4CFT3.ChiralPolynomial
import AdS4CFT3.OneLoopLimit
/-! # From raw angular Hessian determinants to the leading renormalized bulk action
The chiral factors use unreduced angular differential matrices. The vector
factor uses the positive coexact root-pair determinant with the physical
Dirac/coexact multiplicities, prior to the shell cancellation. Zeta anchors,
Weyl factor, and the order of the limits are visible. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Angular
open Filter AdS4CFT3.OneLoop AdS4CFT3.Oscillatory AdS4CFT3.QuantumGas
open scoped Topology
/-- One complex chiral in the unpaired product basis, computed from the
scalar and spinor Hessians including the second-index spectator. -/
def angularChiral (u : ℝ) (l : ℕ) : ℂ :=
  ((productSpinOrbit l (-2) (1-(1/2:ℂ)) (-1-(u:ℂ)*Complex.I)).det /
    (bosonTotal l (1/2) u).det)^(l+1)
def angularMatterCut (u : ℝ) (M : ℕ) : ℝ :=
  (∏ l ∈ Finset.range M,angularChiral u l*angularChiral (-u) l).re
def angularVectorCut (u : ℝ) (M : ℕ) : ℝ :=
  ∏ l ∈ Finset.range M,Real.sqrt (physicalRootPair u l)
theorem angularMatterCut_eq (u : ℝ) (M : ℕ) : angularMatterCut u M=chiralCut u M := by
  have hh (l : ℕ) : angularChiral u l*angularChiral (-u) l=(chiralShell u l:ℂ) := by
    have hp : angularChiral u l=chiralFactorC ((u:ℂ)*Complex.I) l := product_basis_chiral_shell u l
    have hn : angularChiral (-u) l=chiralFactorC (((-u:ℝ):ℂ)*Complex.I) l := product_basis_chiral_shell (-u) l
    rw [hp,hn,Complex.ofReal_neg,neg_mul]
    exact chiral_shell_pair u l
  unfold angularMatterCut chiralCut
  have hp : (∏ l ∈ Finset.range M, angularChiral u l*angularChiral (-u) l)=
      ((∏ l ∈ Finset.range M, chiralShell u l:ℝ):ℂ) := by
    rw [Complex.ofReal_prod];exact Finset.prod_congr rfl fun l _ => hh l
  rw [hp,Complex.ofReal_re]
theorem angularVectorCut_eq (u : ℝ) (M : ℕ) : angularVectorCut u M=vectorCut u M := by
  simp [angularVectorCut,vectorCut,physical_root_shell]
def angularMatterFactor (x : ℝ) (M : ℕ) : ℝ :=
  chiralZero*(angularMatterCut (x/(2*Real.pi)) M/angularMatterCut 0 M)
def angularRootFactor (x : ℝ) (M : ℕ) : ℝ :=
  (x/(2*Real.pi))*vectorZero*(angularVectorCut (x/(2*Real.pi)) M/angularVectorCut 0 M)
def angularDensity {n : ℕ} (z : DVec n) (M : ℕ) : ℝ :=
  (pairProd (fun i j => angularRootFactor (z.1 j-z.1 i) M)*
   pairProd (fun i j => angularRootFactor (z.2 j-z.2 i) M)*
   ∏i,∏j,angularMatterFactor (z.1 i-z.2 j) M)^2
def angularPartition (k n M : ℕ) (ε : ℝ) : ℂ :=
  originalPref n*∫ z : DVec n,posW (csLevel k) ε z*(angularDensity z M:ℂ)
theorem angularPartition_eq (k n M : ℕ) (ε : ℝ) :
    angularPartition k n M ε=cutoffPartition k n M ε := by
  simp only [angularPartition,cutoffPartition,angularDensity,abjmModeDensity,
    angularRootFactor,rootEigen,vectorWeylReg,angularVectorCut_eq,angularMatterFactor,chiralEigen,
    chiralReg,angularMatterCut_eq]
def angularAbel (k n : ℕ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => limUnder atTop (fun M : ℕ => angularPartition k n M ε))
theorem angularAbel_eq {k : ℕ} (hk : 0<k) (n : ℕ) : angularAbel k n=(reducedPartition k n:ℂ) := by
  simpa only [angularAbel,angularPartition_eq,modeAbelPartition] using modeAbelPartition_eq hk n
theorem angular_to_bulk_ratio {k : ℕ} (hk : 0<k) (R ell : ℕ → ℝ)
    (hR : ∀ n, 0<n → 0<R n) (he : ∀ n, 0<n → 0<ell n)
    (hflux : ∀ n, 0<n → (6/R n)*((R n)^7*AdS4CFT3.Gravity.unitLensVolume k)=
      (2*Real.pi*ell n)^6*(n:ℝ)) :
    Tendsto (fun n : ℕ => -Real.log (angularAbel k n).re/
      (Real.pi*(R n/2)^2/(2*AdS4CFT3.Gravity.reducedNewton (ell n) (R n) k))) atTop (𝓝 1) := by
  simpa only [angularAbel_eq hk,modeAbelPartition_eq hk] using mode_to_bulk_ratio hk R ell hR he hflux
#print axioms angularAbel_eq
#print axioms angular_to_bulk_ratio
end AdS4CFT3.OneLoop.Angular
