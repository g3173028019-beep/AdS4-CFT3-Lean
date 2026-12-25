import AdS4CFT3.ThermalHairShearWarpedConnection

/-!
# Palatini divergence for the full mixed metric ansatz

The connection variation is a (1,2)-tensor, trace-free on its first
and last slots. Thus δRic_MN=∇_P δΓᴾ_MN. Here the actual four-dimensional
connection terms in that divergence are explicitly contracted. In
particular the n−2 terms in the angular tensor projection vanish in
two angular dimensions; omitting cross Christoffels would not give the
correct radial weight. The remaining intrinsic derivatives may be taken
after this tensorial normal-frame computation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.AxialGeometry
variable {r : ℝ} (dr B V : V1) (DB DV : V2)

def warpGamma (r : ℝ) (dr : V1) : C→C→C→ℝ
  | .inl a,.inr i,.inr j => -r*signO a*dr a*delta i j
  | .inr i,.inl a,.inr j => dr a/r*delta i j
  | .inr i,.inr j,.inl a => dr a/r*delta i j
  | _,_,_ => 0

theorem warp_gamma_eq (hr : r≠0) (p a b : C) : gamma r dr p a b=warpGamma r dr p a b := by
  cases p <;> cases a <;> cases b <;> simp [gamma,warpGamma,koszul,dg,inv,delta,eq_comm] <;>
    split_ifs <;> field_simp <;> ring

def blocks (r : ℝ) (dr B V : V1) (DB DV : V2) : C→C→C→ℝ
  | .inl _,.inl _,.inl _ => 0
  | .inl b,.inl a,.inr i => mixedC r dr B DB a b*V i
  | .inl b,.inr i,.inl a => mixedC r dr B DB a b*V i
  | .inr i,.inl a,.inl b => mixedP r dr B DB a b*V i
  | .inl a,.inr i,.inr j => r^2/2*signO a*B a*(DV i j+DV j i)
  | .inr i,.inl a,.inr j => B a/2*(DV j i-DV i j)
  | .inr i,.inr j,.inl a => B a/2*(DV j i-DV i j)
  | .inr i,.inr j,.inr k => r*innerO dr B*delta j k*V i

theorem block_eq (hr : r≠0) (p a b : C) : dGamma r dr B V DB DV p a b=blocks r dr B V DB DV p a b := by
  cases p with
  | inl p =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact connection_orbit dr B V DB DV p a b
      | inr j => exact connection_orbit_mixed dr B V DB DV hr p a j
    | inr i =>
      cases b with
      | inl b => rw [dGamma_symmetric]; exact connection_orbit_mixed dr B V DB DV hr p b i
      | inr j => exact connection_orbit_angular dr B V DB DV hr p i j
  | inr i =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact connection_angular_orbit dr B V DB DV hr i a b
      | inr j => exact connection_angular_mixed dr B V DB DV hr i a j
    | inr j =>
      cases b with
      | inl b => rw [dGamma_symmetric]; exact connection_angular_mixed dr B V DB DV hr i b j
      | inr k => exact connection_angular dr B V DB DV hr i j k

/-- ∇_p times a (1,2)-tensor, less its partial divergence. -/
def divergenceCorrection (g d : C→C→C→ℝ) (a b : C) :=
  ∑ p:C,∑ l:C,(g p p l*d l a b-g l p a*d p l b-g l p b*d p a l)

def correction (r : ℝ) (dr B V : V1) (DB DV : V2) (a b : C) :=
  divergenceCorrection (gamma r dr) (dGamma r dr B V DB DV) a b

theorem correction_blocks (hr : r≠0) (a b : C) :
    correction r dr B V DB DV a b=
    divergenceCorrection (warpGamma r dr) (blocks r dr B V DB DV) a b := by
  have g:gamma r dr=warpGamma r dr:=funext (fun p=>funext (fun a=>funext (warp_gamma_eq dr hr p a)))
  have d:dGamma r dr B V DB DV=blocks r dr B V DB DV:=
    funext (fun p=>funext (fun a=>funext (block_eq dr B V DB DV hr p a)))
  rw [correction,g,d]

/-- The orbit-orbit projection has no warp-connection force. -/
theorem correction_base (hr : r≠0) (a b : I) :
    correction r dr B V DB DV (.inl a) (.inl b)=0 := by
  rw [correction_blocks dr B V DB DV hr]
  simp [divergenceCorrection,Fintype.sum_sum_type,warpGamma,blocks,Fin.sum_univ_two,delta] <;> ring

/-- The angular correction vanishes precisely in two dimensions, including
the antisymmetric dV terms from each lower connection index. -/
theorem correction_fiber (hr : r≠0) (i j : I) :
    correction r dr B V DB DV (.inr i) (.inr j)=0 := by
  rw [correction_blocks dr B V DB DV hr]
  fin_cases i <;> fin_cases j <;>
    simp [divergenceCorrection,Fintype.sum_sum_type,warpGamma,blocks,Fin.sum_univ_two,delta,innerO] <;>
    field_simp <;> ring

/-- The surviving radial correction is the sum of the vector-density
term, the lower orbit-index contraction and the lower fiber-index term. -/
theorem correction_mixed (hr : r≠0) (a i : I) :
    correction r dr B V DB DV (.inl a) (.inr i)=
     (((∑ b:I,dr b*mixedC r dr B DB a b)/r)-dr a*innerO dr B+
      r*(∑ b:I,signO b*dr b*mixedP r dr B DB a b))*V i := by
  rw [correction_blocks dr B V DB DV hr]
  fin_cases i <;>
    simp [divergenceCorrection,Fintype.sum_sum_type,warpGamma,blocks,Fin.sum_univ_two,delta,innerO] <;>
    field_simp <;> ring

/-- The angular Laplacian contribution in δRic_ai is δdV/2.
At the normal-frame point, Δ_H V=dδV+δdV. -/
def mixedRicci (r : ℝ) (dr B V : V1) (DB DV : V2) (divC deltaDV : V1) (a i : I) :=
  divC a*V i+B a/2*deltaDV i+correction r dr B V DB DV (.inl a) (.inr i)

/-- Intrinsic derivatives of the computed Christoffel blocks in the
other two tensor sectors. No horizon eigenvalue enters either expression. -/
def baseRicci (r : ℝ) (dr B V : V1) (DB DV : V2) (divV : ℝ) (a b : I) :=
  mixedP r dr B DB a b*divV+correction r dr B V DB DV (.inl a) (.inl b)

def fiberRicci (r : ℝ) (dr B V : V1) (DB DV : V2) (divV densDiv : ℝ) (i j : I) :=
  densDiv/2*(DV i j+DV j i)+r*innerO dr B*delta i j*divV+
    correction r dr B V DB DV (.inr i) (.inr j)

theorem even_blocks_vanish (hr : r≠0) (divV densDiv : ℝ)
    (hv : divV=0) (hb : densDiv=0) (a b i j : I) :
    baseRicci r dr B V DB DV divV a b=0 ∧ fiberRicci r dr B V DB DV divV densDiv i j=0 := by
  simp [baseRicci,fiberRicci,hv,hb,correction_base dr B V DB DV hr,correction_fiber dr B V DB DV hr]

#print axioms correction_mixed
#print axioms even_blocks_vanish
end AdS4CFT3.Scalar.Thermal.AxialGeometry
