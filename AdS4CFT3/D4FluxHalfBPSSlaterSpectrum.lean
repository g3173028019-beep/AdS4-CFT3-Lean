import AdS4CFT3.D4FluxHalfBPSRadialLaguerre
import AdS4CFT3.D4FluxHalfBPSFermiSea
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Actual finite-N antisymmetric radial wave and the BPS Hamiltonian

A determinant of distinct Laguerre radial orbitals gives the fermion
wave. We act at a positive radial configuration by the sum of the actual
second-order differential operators, taking each partial derivative by
varying only one coordinate. Column coalescence forces a node. Integrating
over the radial measure concerns normalization and is independent of
this pointwise spectral calculation. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSSlaterSpectrum
open D4FluxHalfBPSRadialLaguerre (wave velocity acceleration radialHamiltonian)
open D4FluxHalfBPSFermiSea (GNO Occupation fill raw ground RCharge)
abbrev V (N:ℕ):=Fin N→ℝ
abbrev Perm (N:ℕ):=Equiv.Perm (Fin N)
def mat {N:ℕ} (a:Fin N→ℕ) (x:V N):Matrix (Fin N) (Fin N) ℝ:=fun j i=>wave (a j) (x i)
def slater {N:ℕ} (a:Fin N→ℕ) (x:V N):ℝ:=(mat a x).det
def sign {N:ℕ} (σ:Perm N):ℝ:=((Equiv.Perm.sign σ:ℤ):ℝ)
def atom {N:ℕ} (a:Fin N→ℕ) (σ:Perm N) (x:V N):ℝ:=∏i,wave (a (σ i)) (x i)
theorem expansion {N:ℕ} (a:Fin N→ℕ) (x:V N):slater a x=∑σ:Perm N,sign σ*atom a σ x := Matrix.det_apply' _
def spectator {N:ℕ} (a:Fin N→ℕ) (σ:Perm N) (x:V N) (i:Fin N):ℝ:=
  ∏j∈Finset.univ.erase i,wave (a (σ j)) (x j)
theorem split_col {N:ℕ} (a:Fin N→ℕ) (σ:Perm N) (x:V N) (i:Fin N) (t:ℝ):
    atom a σ (Function.update x i t)=spectator a σ x i*wave (a (σ i)) t := by
  rw [atom,←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl;intro j J
  rw [Function.update_of_ne (Finset.ne_of_mem_erase J)]
theorem replace {N:ℕ} (a:Fin N→ℕ) (σ:Perm N) (x:V N) (i:Fin N):
    spectator a σ x i*wave (a (σ i)) (x i)=atom a σ x := by simpa using (split_col a σ x i (x i)).symm
def along {N:ℕ} (a:Fin N→ℕ) (x:V N) (i:Fin N) (t:ℝ):ℝ:=slater a (Function.update x i t)
def d₁ {N:ℕ} (a:Fin N→ℕ) (x:V N) (i:Fin N) (t:ℝ):ℝ:=
  ∑σ:Perm N,(sign σ*spectator a σ x i)*velocity (a (σ i)) t
def d₂ {N:ℕ} (a:Fin N→ℕ) (x:V N) (i:Fin N) (t:ℝ):ℝ:=
  ∑σ:Perm N,(sign σ*spectator a σ x i)*acceleration (a (σ i)) t
theorem first {N:ℕ} (a:Fin N→ℕ) (x:V N) (i:Fin N) (t:ℝ):HasDerivAt (along a x i) (d₁ a x i t) t := by
  have E:along a x i=fun s=>∑σ:Perm N,(sign σ*spectator a σ x i)*wave (a (σ i)) s:=by
    funext s;simp only [along,expansion,split_col,mul_assoc]
  rw [E,d₁];apply HasDerivAt.fun_sum;intro σ _
  exact (D4FluxHalfBPSRadialLaguerre.first _ _).const_mul _
theorem second {N:ℕ} (a:Fin N→ℕ) (x:V N) (i:Fin N) (t:ℝ):HasDerivAt (d₁ a x i) (d₂ a x i t) t := by
  unfold d₁ d₂;apply HasDerivAt.fun_sum;intro σ _
  exact (D4FluxHalfBPSRadialLaguerre.second _ _).const_mul _
def Hamiltonian {N:ℕ} (f:V N→ℝ) (x:V N):ℝ:=∑i,radialHamiltonian (fun t=>f (Function.update x i t)) (x i)
theorem partial_energy {N:ℕ} (a:Fin N→ℕ) (x:V N) (i:Fin N) (X:0<x i):
    radialHamiltonian (along a x i) (x i)=∑σ:Perm N,(sign σ*atom a σ x)*(4*a (σ i)+2) := by
  have G:deriv (along a x i)=d₁ a x i:=funext (fun t=>(first a x i t).deriv)
  rw [radialHamiltonian,G,(second a x i (x i)).deriv,along,Function.update_eq_self,expansion]
  simp only [d₂,d₁,←Finset.sum_neg_distrib,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro σ _
  have F:deriv (wave (a (σ i)))=velocity (a (σ i)):=funext (fun t=>(D4FluxHalfBPSRadialLaguerre.first _ _).deriv)
  have E:=D4FluxHalfBPSRadialLaguerre.eigenmode (a (σ i)) _ X
  rw [radialHamiltonian,F,(D4FluxHalfBPSRadialLaguerre.second _ _).deriv] at E
  rw [←replace a σ x i]
  linear_combination sign σ*spectator a σ x i*E
theorem eigenstate {N:ℕ} (a:Fin N→ℕ) (x:V N) (X:∀i,0<x i):
    Hamiltonian (slater a) x=(∑j:Fin N,(4*(a j:ℝ)+2))*slater a x := by
  change (∑i,radialHamiltonian (along a x i) (x i))=_
  simp_rw [partial_energy _ _ _ (X _)]
  rw [Finset.sum_comm,expansion,Finset.mul_sum];apply Finset.sum_congr rfl;intro σ _
  rw [←Finset.mul_sum,Equiv.sum_comp σ (fun i=>4*(a i:ℝ)+2)];ring
theorem collision {N:ℕ} (a:Fin N→ℕ) (x:V N) {i j:Fin N} (H:i≠j) (E:x i=x j):slater a x=0 := by
  apply Matrix.det_zero_of_column_eq H;intro s;change wave (a s) (x i)=wave (a s) (x j);rw [E]
theorem pauli {N:ℕ} (a:Fin N→ℕ) (x:V N) {i j:Fin N} (H:i≠j) (E:a i=a j):slater a x=0 := by
  apply Matrix.det_zero_of_row_eq H;funext s;change wave (a i) (x s)=wave (a j) (x s);rw [E]
theorem physical {N:ℕ} (k:ℕ) (m:GNO N) (x:V N) (X:∀i,0<x i):
    (k:ℝ)/8*Hamiltonian (slater (fill m).val) x-(raw k (ground N):ℝ)*slater (fill m).val x=
    (RCharge k m:ℝ)/2*slater (fill m).val x := by
  rw [eigenstate _ _ X]
  have E:=congrArg (fun q:ℚ=>(q:ℝ)) (D4FluxHalfBPSFermiSea.BPS k m)
  simp only [D4FluxHalfBPSFermiSea.delta,raw,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add] at E ⊢
  linear_combination slater (fill m).val x*E
end AdS4CFT3.D4FluxHalfBPSSlaterSpectrum
#print axioms AdS4CFT3.D4FluxHalfBPSSlaterSpectrum.physical
