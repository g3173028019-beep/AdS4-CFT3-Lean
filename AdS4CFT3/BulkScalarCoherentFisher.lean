import AdS4CFT3.BulkScalarPacketQuadratic
import AdS4CFT3.BulkScalarWeylRelative

/-!
# Bulk coherent relative entropy and its Fisher form in a disk wedge

Finite reference spectra and their unitary displacements are honest
density matrices. The only continuum QFT dictionary input is that the
vacuum-subtracted modular Hamiltonian converges to the *regulated true
Killing stress* (including the necessary BF improvement), up to an
error vanishing in the common cutoff. Relative entropy, its limit, its
positivity, and the Fisher bilinear form are consequences, not inputs.
This is the free coherent sector; it is not an all-orders gravitational
JLMS theorem or an assumption of type-I factorization in the continuum.
-/
noncomputable section
open Real Set MeasureTheory Filter Matrix
open scoped Topology
namespace AdS4CFT3.ScalarPacket
open WeylRelative

def improvedCut (U : CauchyData) (L R d a b ε : ℝ) :=
  regulatedCurrent U L R d a b ε+endpointEnergy U L R d a b

theorem improved_convergence (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R)
    (D : 3/2≤d) (a b : ℝ) :
    Tendsto (improvedCut U L R d a b) (𝓝[>] 0) (𝓝 (squareEnergy U L R d a b)) := by
  have K:=(full_cutoff_limit U lp rp D a b).add_const (endpointEnergy U L R d a b)
  rwa [sub_add_cancel] at K

structure WeylCuts (U : CauchyData) (L R d a b : ℝ) where
  dim : ℝ→ℕ
  values : (ε:ℝ)→Fin (dim ε)→ℝ
  faithful : ∀ε i,0<values ε i
  normalized : ∀ε,∑i,values ε i=1
  displacement : (ε:ℝ)→Matrix (Fin (dim ε)) (Fin (dim ε)) ℂ
  unitary : ∀ε,(displacement ε).conjTranspose*displacement ε=1
  modularGenerator : Tendsto (fun ε=>modularShift (values ε) (displacement ε)-improvedCut U L R d a b ε)
    (𝓝[>] 0) (𝓝 0)

def WeylCuts.relative {U : CauchyData} {L R d a b : ℝ} (F : WeylCuts U L R d a b) (ε : ℝ) :=
  traceRelative (F.values ε) (F.displacement ε)

theorem true_relative_limit {U : CauchyData} {L R d a b : ℝ}
    (F : WeylCuts U L R d a b) (lp : 0<L) (rp : 0<R) (D : 3/2≤d) :
    Tendsto F.relative (𝓝[>] 0) (𝓝 (squareEnergy U L R d a b)) := by
  have T:=F.modularGenerator.add (improved_convergence U lp rp D a b)
  rw [zero_add] at T; apply T.congr; intro ε
  unfold WeylCuts.relative; rw [exact_modular_shift _ _ (F.unitary ε)]; ring

theorem nonzero_observable {U : CauchyData} {L R d a b E : ℝ}
    (F : WeylCuts U L R d a b) (lp : 0<L) (rp : 0<R) (D : 3/2≤d)
    (lim : Tendsto F.relative (𝓝[>] 0) (𝓝 E)) :
    0<E ↔ ∃p∈openWedge a b R,U.amp p≠0 ∨ U.vel p≠0 := by
  rw [tendsto_nhds_unique lim (true_relative_limit F lp rp D)]
  constructor
  · intro h; by_contra! quiet
    have N : ∀p∈openWedge a b R,U.amp p=0 ∧ U.vel p=0 := quiet
    exact h.ne' ((faithful_iff U lp rp D a b).mpr N)
  · rintro ⟨p,h,exc⟩; exact detectable_packet U lp rp D a b h exc

theorem coherent_line (U : CauchyData) {L R d a b : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2≤d)
    {S : ℝ→ℝ} (F : ∀t,WeylCuts (U.mix U t 0) L R d a b)
    (limitS : ∀t,Tendsto (F t).relative (𝓝[>] 0) (𝓝 (S t))) :
    S=fun t=>t^2*squareEnergy U L R d a b := by
  funext t; rw [tendsto_nhds_unique (limitS t) (true_relative_limit (F t) lp rp D),scale_energy U (by linarith only [D])]

theorem physical_fisher_norm (U : CauchyData) {L R d a b : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2≤d)
    {S : ℝ→ℝ} (F : ∀t,WeylCuts (U.mix U t 0) L R d a b)
    (limitS : ∀t,Tendsto (F t).relative (𝓝[>] 0) (𝓝 (S t))) :
    deriv S 0=0 ∧ deriv (deriv S) 0=2*squareEnergy U L R d a b := by
  rw [coherent_line U lp rp D F limitS]
  let e:=squareEnergy U L R d a b
  have H (t:ℝ) : deriv (fun a:ℝ=>a^2*e) t=2*t*e := by
    convert (((hasDerivAt_id' t).fun_pow 2).mul_const e).deriv using 1 <;> ring
  have eq : deriv (fun a:ℝ=>a^2*e)=fun t=>2*t*e := funext H
  rw [eq]; constructor
  · ring
  · convert (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const e).deriv using 1 <;> ring

theorem two_mode_relative (U V : CauchyData) {L R d a b : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2≤d)
    {S : ℝ→ℝ→ℝ} (F : ∀x y,WeylCuts (U.mix V x y) L R d a b)
    (limitS : ∀x y,Tendsto (F x y).relative (𝓝[>] 0) (𝓝 (S x y))) (x y : ℝ) :
    S x y=x^2*squareEnergy U L R d a b+2*x*y*crossEnergy U V L R d a b+y^2*squareEnergy V L R d a b := by
  rw [tendsto_nhds_unique (limitS x y) (true_relative_limit (F x y) lp rp D),energy_polarized U V (by linarith only [D])]

theorem mixed_fisher (U V : CauchyData) {L R d a b : ℝ} (lp : 0<L) (rp : 0<R) (D : 3/2≤d)
    {S : ℝ→ℝ→ℝ} (F : ∀x y,WeylCuts (U.mix V x y) L R d a b)
    (limitS : ∀x y,Tendsto (F x y).relative (𝓝[>] 0) (𝓝 (S x y))) :
    deriv (fun x=>deriv (S x) 0) 0=2*crossEnergy U V L R d a b := by
  let q:=crossEnergy U V L R d a b
  have first (x:ℝ) : deriv (S x) 0=2*x*q := by
    have E:=funext (two_mode_relative U V lp rp D F limitS x)
    rw [E]
    have Y:=hasDerivAt_id' (0:ℝ)
    have linear:=((Y.const_mul (2*x)).mul_const q).const_add (x^2*squareEnergy U L R d a b)
    convert (linear.fun_add ((Y.fun_pow 2).mul_const (squareEnergy V L R d a b))).deriv using 1 <;> ring
  simp_rw [first]
  convert (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const q).deriv using 1 <;> ring

#print axioms true_relative_limit
#print axioms mixed_fisher
end AdS4CFT3.ScalarPacket
