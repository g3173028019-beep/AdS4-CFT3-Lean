import AdS4CFT3.DistantDiskFLMMaxwellFieldCorrelator

/-!
# Alternate-quantized Maxwell current from actual curl images

For absolute (magnetic/Neumann) boundary conditions the tangential
potential is even. The boundary topological current is the curl of
this gauge potential, with unit-charge BF normalization. In the
Euclidean source functional the BF coupling carries i; the two
current insertions therefore give minus the raw curl correlator
divided by (2π)². Keeping this sign gives positive C_{J,S} and
C_J C_{J,S}=π⁻⁶, in the same separated tensor convention.
See Witten hep-th/0307041 for the S operation; this takes the Gaussian
image propagator as the standard free-QFT input.
-/
noncomputable section
open Real
open scoped BigOperators
namespace AdS4CFT3.DistantDiskFLM.MaxwellImage

def eps (i j k : Fin 3) : ℝ :=
  if (i=0∧j=1∧k=2) ∨ (i=1∧j=2∧k=0) ∨ (i=2∧j=0∧k=1) then 1
  else if (i=0∧j=2∧k=1) ∨ (i=2∧j=1∧k=0) ∨ (i=1∧j=0∧k=2) then -1 else 0

def evenTang (r : V) (z a : ℝ) (i j : Fin 3) :=
  tangMixed r z a 1 i j+tangMixed r z a (-1) i j

def curlContract (H : Fin 3→Fin 3→ℝ) (i j : Fin 3) :=
  ∑k:Fin 3,∑l:Fin 3,∑b:Fin 3,eps i k b*eps j l b*H k l

def magneticFieldKernel (g2 : ℝ) (r : V) (z a : ℝ) (i j : Fin 3) :=
  g2/(4*π^2)*curlContract (evenTang r z a) i j
def topologicalKernel (g2 : ℝ) (r : V) (z a : ℝ) (i j : Fin 3) :=
  -magneticFieldKernel g2 r z a i j/(2*π)^2

theorem curl_contraction (H : Fin 3→Fin 3→ℝ) (i j : Fin 3) :
    curlContract H i j=δ i j*(∑k:Fin 3,H k k)-H j i := by
  fin_cases i <;> fin_cases j <;> norm_num [curlContract,eps,δ,Fin.sum_univ_three] <;> ring

theorem boundary_even_tangent (r : V) (P : 0<normSq r) (i j : Fin 3) :
    evenTang r 0 0 i j=4*δ i j/(normSq r)^2-16*r i*r j/(normSq r)^3 := by
  unfold evenTang tangMixed den; simp; ring

theorem tangent_trace (r : V) (P : 0<normSq r) :
    (∑k:Fin 3,evenTang r 0 0 k k)= -4/(normSq r)^2 := by
  simp_rw [boundary_even_tangent r P]
  have H : r 0^2+r 1^2+r 2^2=normSq r := by unfold normSq; simp [Fin.sum_univ_three,add_assoc]
  simp [Fin.sum_univ_three,δ]; field_simp [P.ne']
  linear_combination (norm:=ring_nf) -16*H

theorem raw_magnetic_boundary (g2 : ℝ) (r : V) (P : 0<normSq r) (i j : Fin 3) :
    magneticFieldKernel g2 r 0 0 i j= -(2*g2/π^2)*(δ i j-2*r i*r j/normSq r)/(normSq r)^2 := by
  unfold magneticFieldKernel; rw [curl_contraction,tangent_trace r P,boundary_even_tangent r P]
  have E : δ j i=δ i j:=by simp [δ,eq_comm]
  rw [E]; field_simp [pi_ne_zero,P.ne'] <;> ring

theorem positive_current_boundary (g2 : ℝ) (r : V) (P : 0<normSq r) (i j : Fin 3) :
    topologicalKernel g2 r 0 0 i j=g2/(2*π^4)*(δ i j-2*r i*r j/normSq r)/(normSq r)^2 := by
  unfold topologicalKernel; rw [raw_magnetic_boundary g2 r P]; field_simp [pi_ne_zero,P.ne'] <;> ring

theorem S_two_point_product {g2 : ℝ} (G : 0<g2) :
    (2/(π^2*g2))*(g2/(2*π^4))=1/π^6 := by field_simp [pi_ne_zero,G.ne'] <;> ring

#print axioms curl_contraction
#print axioms positive_current_boundary
#print axioms S_two_point_product
end AdS4CFT3.DistantDiskFLM.MaxwellImage
