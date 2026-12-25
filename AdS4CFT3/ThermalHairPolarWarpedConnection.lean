import AdS4CFT3.ThermalHairPolarGaugeVariation

/-!
# Four-dimensional linearized connection of the coupled even channel

The explicitly attained Regge–Wheeler variables h_ab=A_ab Y,
h_ai=0 and h_ij=2r² C γ_ijY determine all six blocks of δΓ.
This is a fresh metric variation, not the previous axial metric pencil:
in particular its volume variation no longer vanishes. The full trace
is [tr(A)/2+2C] dY and its orbit derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry

abbrev Three := I→I→I→ℝ
structure EvenJet where
  A : V2
  DA : Three
  C0 : ℝ
  dC : V1
  Y : ℝ
  dY : V1

def evenMetric (r : ℝ) (e : EvenJet) : C→C→ℝ
  | .inl a,.inl b=> e.A a b*e.Y
  | .inr i,.inr j=> 2*r^2*e.C0*delta i j*e.Y
  | _,_=>0

def evenPartial (r : ℝ) (dr : V1) (e : EvenJet) : C→C→C→ℝ
  | .inl a,.inl b,.inl c=>e.DA a b c*e.Y
  | .inr i,.inl b,.inl c=>e.A b c*e.dY i
  | .inl a,.inr i,.inr j=>(4*r*dr a*e.C0+2*r^2*e.dC a)*delta i j*e.Y
  | .inr k,.inr i,.inr j=>2*r^2*e.C0*delta i j*e.dY k
  | _,_,_=>0

def evenGamma (r : ℝ) (dr : V1) (e : EvenJet) (p a b : C) :=
  inv r p/2*koszul (evenPartial r dr e) p a b-
    inv r p*∑ l:C,evenMetric r e p l*gamma r dr l a b

def orbitL (e : EvenJet) (c a b : I) :=
  signO c/2*(e.DA a b c+e.DA b a c-e.DA c a b)

def angularUpper (r : ℝ) (dr : V1) (e : EvenJet) (a : I) :=
  r*signO a*innerO dr (e.A a)-2*r*signO a*dr a*e.C0-r^2*signO a*e.dC a

def traceA (e : EvenJet) := ∑ a:I,signO a*e.A a a
def traceDerivative (e : EvenJet) (b : I) := ∑ a:I,signO a*e.DA b a a

def traceVolume (e : EvenJet) := traceA e/2+2*e.C0
def traceVolumeD (e : EvenJet) (b : I) := traceDerivative e b/2+2*e.dC b

/-- Tensorial formulas in intrinsic orbit and fiber normal frames. -/
def evenBlocks (r : ℝ) (dr : V1) (e : EvenJet) : C→C→C→ℝ
  | .inl c,.inl a,.inl b => orbitL e c a b*e.Y
  | .inl c,.inl a,.inr i => signO c/2*e.A a c*e.dY i
  | .inl c,.inr i,.inl a => signO c/2*e.A a c*e.dY i
  | .inr i,.inl a,.inl b => -e.A a b/(2*r^2)*e.dY i
  | .inl a,.inr i,.inr j => angularUpper r dr e a*delta i j*e.Y
  | .inr i,.inl a,.inr j => e.dC a*delta i j*e.Y
  | .inr i,.inr j,.inl a => e.dC a*delta i j*e.Y
  | .inr i,.inr j,.inr k => e.C0*(delta i k*e.dY j+delta i j*e.dY k-delta j k*e.dY i)

/-- All 4³ connection components, including both orders of the lower
mixed slots. The partial derivative and inverse-metric pieces are both
computed; e.g. the term +r A^{ab}∂_b r is from the varied inverse. -/
theorem even_connection {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet)
    (sy : ∀ a b,e.A a b=e.A b a) (p a b : C) :
    evenGamma r dr e p a b=evenBlocks r dr e p a b := by
  cases p with
  | inl p =>
    cases a with
    | inl a =>
      cases b with
      | inl b=>simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
          evenBlocks,orbitL,Fintype.sum_sum_type] <;> ring
      | inr j=>simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
          evenBlocks,Fintype.sum_sum_type] <;> ring
    | inr i =>
      cases b with
      | inl b=>simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
          evenBlocks,Fintype.sum_sum_type] <;> ring
      | inr j=>simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
          evenBlocks,angularUpper,innerO,Fintype.sum_sum_type,Fin.sum_univ_two] <;> ring
  | inr p =>
    cases a with
    | inl a =>
      cases b with
      | inl b=>simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
          evenBlocks,Fintype.sum_sum_type] <;> field_simp <;> ring
      | inr j=>
        fin_cases p <;> fin_cases j <;>
          simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
            evenBlocks,Fintype.sum_sum_type,Fin.sum_univ_two,delta] <;> field_simp <;> ring
    | inr i =>
      cases b with
      | inl b=>
        fin_cases p <;> fin_cases i <;>
          simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
            evenBlocks,Fintype.sum_sum_type,Fin.sum_univ_two,delta] <;> field_simp <;> ring
      | inr j=>
        simp [evenGamma,inv,koszul,evenPartial,evenMetric,warp_gamma_eq dr hr,warpGamma,
          evenBlocks,Fintype.sum_sum_type,delta,eq_comm] <;> split_ifs <;> field_simp <;> ring

theorem volume_trace_base {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (a : I)
    (sy : ∀ i j,e.A i j=e.A j i) (sd : ∀ i j k,e.DA i j k=e.DA i k j) :
    (∑ p:C,evenGamma r dr e p (.inl a) p)=traceVolumeD e a*e.Y := by
  simp only [even_connection hr dr e sy,Fintype.sum_sum_type,evenBlocks,traceVolumeD,
    traceDerivative,Fin.sum_univ_two,orbitL,delta,if_true]
  rw [sd 0 a 0,sd 1 a 1]
  ring

theorem volume_trace_fiber {r : ℝ} (hr : r≠0) (dr : V1) (e : EvenJet) (i : I)
    (sy : ∀ a b,e.A a b=e.A b a) :
    (∑ p:C,evenGamma r dr e p (.inr i) p)=traceVolume e*e.dY i := by
  simp only [even_connection hr dr e sy,Fintype.sum_sum_type,evenBlocks,traceVolume,traceA,Fin.sum_univ_two]
  fin_cases i <;> simp [delta] <;> ring

#print axioms even_connection
#print axioms volume_trace_fiber
end AdS4CFT3.Scalar.Thermal.Polar
