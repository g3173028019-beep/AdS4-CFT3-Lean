import AdS4CFT3.TwistedRadialNeighborGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# A determinant criterion at the N^(3/2) scale

Combine the one-site radial pinning lower bound with an angular floor
and an off-diagonal graph upper envelope. The estimates bound the
whole genuine Schur spectrum when the block energies are identified;
no independent lower-bound hypothesis on the radial determinant or
its eigenvalues is needed. A polynomial envelope on the resulting
explicit constants costs only O(N log N) in the log determinant.
-/
noncomputable section
namespace AdS4CFT3.Twisted.RadialPinning
open Matrix Finset Filter
open scoped Matrix Topology

theorem sqMass_pos {ι : Type*} [Fintype ι] {v : ι→ℝ} (hn : v≠0) : 0<sqMass v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

theorem energy_eigenvector {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (sym : S.IsHermitian) (i : Fin N) :
    let v := (sym.eigenvectorBasis i : Fin N→ℝ)
    energy S v = sym.eigenvalues i * sqMass v := by
  dsimp only
  rw [energy,sym.mulVec_eigenvectorBasis,dotProduct_smul]
  simp only [smul_eq_mul,dotProduct,sqMass,pow_two]

theorem spectral_window {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    (sym : S.IsHermitian) {lo hi : ℝ}
    (hlo : ∀ v,lo*sqMass v≤energy S v) (hhi : ∀ v,energy S v≤hi*sqMass v) :
    ∀ i,lo≤sym.eigenvalues i ∧ sym.eigenvalues i≤hi := by
  intro i
  let v := (sym.eigenvectorBasis i : Fin N→ℝ)
  have nz : v≠0 := (WithLp.ofLp_eq_zero 2).ne.2 (sym.eigenvectorBasis.orthonormal.ne_zero i)
  have pos := sqMass_pos nz
  have e : energy S v = sym.eigenvalues i*sqMass v := energy_eigenvector S sym i
  exact ⟨le_of_mul_le_mul_right (by rw [←e];exact hlo v) pos,
    le_of_mul_le_mul_right (by rw [←e];exact hhi v) pos⟩

theorem det_window {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (sym : S.IsHermitian)
    {lo hi : ℝ} (lo0 : 0≤lo) (hlo : ∀ v,lo*sqMass v≤energy S v)
    (hhi : ∀ v,energy S v≤hi*sqMass v) : lo^N≤S.det ∧ S.det≤hi^N := by
  have w := spectral_window S sym hlo hhi
  rw [sym.det_eq_prod_eigenvalues]
  constructor
  · have h := prod_le_prod₀ (s:=univ) (f:=fun _ : Fin N => lo)
      (g:=fun i => sym.eigenvalues i) (fun _ _ => lo0) (fun i _ => (w i).1)
    simpa using h
  · have h := prod_le_prod₀ (s:=univ) (f:=fun i => sym.eigenvalues i)
      (g:=fun _ : Fin N => hi) (fun i _ => lo0.trans (w i).1) (fun i _ => (w i).2)
    simpa using h

/-- Explicit finite-rank sandwich. A single angular diagonal suffices
in the lower constant. The large angular diagonal values elsewhere do
not appear in either bound. -/
theorem graph_schur_det {n : ℕ} (L B A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hA : A.PosDef) (Ssym : (schur L B A).IsHermitian)
    (Y : Fin (n+1)→Fin (n+1)→ℝ) (Y0 : ∀ i j,0≤Y i j)
    (graph : ∀ x,energy L x=graphEnergy Y x)
    (b : Fin (n+1)) {k η M u : ℝ} (hk : k≠0) (hη : 0<η) (hM : 0≤M) (hu : 0<u)
    (charge : ∑ j,B j b=k) (chain : ∀ r : Fin n,η≤Y r.castSucc r.succ)
    (off : ∀ i j,i≠j → Y i j≤M) (floor : ∀ z,u*sqMass z≤energy A z) :
    let C := 2*(n+1:ℕ)*(n:ℝ)/η
    let D := pinningCost (n+1) k C (A b b) (columnMass B b)
    let U := 2*(n+1:ℕ)*M + (∑ j,columnMass B j)/u
    D⁻¹^(n+1) ≤ (schur L B A).det ∧ (schur L B A).det ≤ U^(n+1) := by
  let C : ℝ := 2*(n+1:ℕ)*(n:ℝ)/η
  let D := pinningCost (n+1) k C (A b b) (columnMass B b)
  have C0 : 0≤C := by dsimp [C];positivity
  have col0 : 0≤columnMass B b := sum_nonneg (fun _ _ => sq_nonneg _)
  have bb : 0<A b b := hA.diag_pos
  have D0 : 0<D := by
    dsimp only [D,pinningCost]
    have : 0<A b b+columnMass B b*C := add_pos_of_pos_of_nonneg bb (mul_nonneg col0 C0)
    positivity
  apply det_window _ Ssym (inv_nonneg.mpr D0.le)
  · intro v
    have Z := one_site_coercivity L B A hA 0 b hk C0 charge
      (fun x => (graph x).symm ▸ graphEnergy_nonneg Y Y0 x)
      (fun x => (graph x).symm ▸ neighbor_pinning_gap Y hη Y0 chain x) v
    simp only [Fintype.card_fin] at Z
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ D0).mpr (by simpa [mul_comm,D] using Z)
  · apply schur_upper L B A hA hu floor
    intro x; rw [graph x];exact graphEnergy_upper Y hM off x

/-- If the explicit lower cost and upper energy scale are bounded by
a fixed power of the rank, the complete radial determinant is subleading.
An eventual bound is sufficient and avoids exceptional small ranks. -/
theorem subleading_of_power_window (f : ℕ→ℝ) {C : ℝ} (hC : 0<C) (a : ℕ)
    (bounds : ∀ᶠ n : ℕ in atTop,
      ((C*(n:ℝ)^a)⁻¹)^n ≤ f n ∧ f n ≤ (C*(n:ℝ)^a)^n) :
    Tendsto (fun n : ℕ => Real.log (f n)/((n:ℝ)*Real.sqrt n)) atTop (𝓝 0) := by
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ss : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp cast
  have logarithm : Tendsto (fun n : ℕ => Real.log (n:ℝ)/Real.sqrt n) atTop (𝓝 0) := by
    have lim : Tendsto (fun t : ℝ => Real.log t/Real.sqrt t) atTop (𝓝 0) := by
      simpa only [Real.sqrt_eq_rpow] using
        (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).tendsto_div_nhds_zero
    exact lim.comp cast
  let G : ℕ→ℝ := fun n => Real.log C/Real.sqrt n+(a:ℝ)*(Real.log n/Real.sqrt n)
  have envelope : Tendsto G atTop (𝓝 0) := by
    have c : Tendsto (fun n : ℕ => Real.log C/Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ss
    simpa [G] using c.add (logarithm.const_mul (a:ℝ))
  have h : ∀ᶠ n : ℕ in atTop, -G n ≤ Real.log (f n)/((n:ℝ)*Real.sqrt n) ∧
      Real.log (f n)/((n:ℝ)*Real.sqrt n) ≤ G n := by
    filter_upwards [bounds,eventually_gt_atTop 0] with n w hn
    have nr : 0<(n:ℝ) := by exact_mod_cast hn
    have p : 0<C*(n:ℝ)^a := by positivity
    have lo := Real.log_le_log (pow_pos (inv_pos.mpr p) n) w.1
    have up := Real.log_le_log ((pow_pos (inv_pos.mpr p) n).trans_le w.1) w.2
    rw [Real.log_pow,Real.log_inv,Real.log_mul hC.ne' (pow_ne_zero _ nr.ne'),Real.log_pow] at lo
    rw [Real.log_pow,Real.log_mul hC.ne' (pow_ne_zero _ nr.ne'),Real.log_pow] at up
    have root : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr nr
    constructor
    · apply (le_div_iff₀ (mul_pos nr root)).2
      convert lo using 1 <;> dsimp [G] <;> field_simp <;> ring
    · apply (div_le_iff₀ (mul_pos nr root)).2
      convert up using 1 <;> dsimp [G] <;> field_simp <;> ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using envelope.neg) envelope
    (h.mono fun n z => z.1) (h.mono fun n z => z.2)

#print axioms graph_schur_det
#print axioms subleading_of_power_window
end AdS4CFT3.Twisted.RadialPinning
