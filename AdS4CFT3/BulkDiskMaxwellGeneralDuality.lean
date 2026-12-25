import AdS4CFT3.BulkDiskMaxwellMode

/-!
# Full six-component AdS₄ Maxwell stress and duality

No special electric-only rank-one ansatz enters this identity.
The local Lorentzian invariant and stress are computed from a general
two-form. Hodge duality sends (E,B)→(B,−E) and leaves every component
of T invariant. In particular it preserves local Poynting flux.
The quadratic normalization is 1/g₄² in the electric description.
-/
noncomputable section
open Real Set Filter
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.Maxwell.TwoForm

structure Components where
  ex : ℝ
  ey : ℝ
  ez : ℝ
  bx : ℝ
  byy : ℝ
  bz : ℝ

def dual (F : Components) : Components := ⟨F.bx,F.byy,F.bz,-F.ex,-F.ey,-F.ez⟩
def neg (F : Components) : Components := ⟨-F.ex,-F.ey,-F.ez,-F.bx,-F.byy,-F.bz⟩
def Es (F : Components) := F.ex^2+F.ey^2+F.ez^2
def Bs (F : Components) := F.bx^2+F.byy^2+F.bz^2
def invariant (F : Components) := Bs F-Es F
def tensor (F : Components) (U V : Vec) :=
  F.ex*(U 0*V 1-U 1*V 0)+F.ey*(U 0*V 2-U 2*V 0)+F.ez*(U 0*V 3-U 3*V 0)+
  F.bx*(U 2*V 3-U 3*V 2)+F.byy*(U 3*V 1-U 1*V 3)+F.bz*(U 1*V 2-U 2*V 1)
def fiber (F : Components) (U : Vec) : Vec := fun j=>tensor F U (frame j)
def contraction (F : Components) := ∑i:Fin 4,∑j:Fin 4,sign i*sign j*(tensor F (frame i) (frame j))^2
def flatStress (F : Components) (U V : Vec) :=
  mink (fiber F U) (fiber F V)-mink U V/4*contraction F

theorem hodge_square (F : Components) : dual (dual F)=neg F := by cases F; simp [dual,neg]

theorem actual_invariant (F : Components) : contraction F=2*invariant F := by
  simp [contraction,Fin.sum_univ_four,sign,tensor,frame,invariant,Es,Bs]; ring

theorem dual_invariant (F : Components) : invariant (dual F)= -invariant F := by unfold invariant Es Bs dual; dsimp; ring

theorem dual_contracted (F : Components) (U V : Vec) :
    mink (fiber (dual F) U) (fiber (dual F) V)-mink (fiber F U) (fiber F V)= -invariant F*mink U V := by
  simp [mink,fiber,tensor,dual,frame,invariant,Es,Bs]; ring

theorem stress_invariant (F : Components) (U V : Vec) :
    flatStress (dual F) U V=flatStress F U V := by
  unfold flatStress; rw [actual_invariant,actual_invariant,dual_invariant]
  linear_combination (norm:=ring_nf) dual_contracted F U V

def physicalStress (L g2 z : ℝ) (F : Components) (U V : Vec) :=
  (1/g2)*(z^2/L^2*mink (fiber F U) (fiber F V)-
    (L^2/z^2*mink U V)/4*(z^2/L^2)^2*contraction F)

theorem conformal_stress {L z : ℝ} (LP : 0<L) (Z : 0<z) (g2 : ℝ) (F : Components) (U V : Vec) :
    physicalStress L g2 z F U V=(z^2/(g2*L^2))*flatStress F U V := by
  unfold physicalStress flatStress; by_cases G:g2=0
  · simp [G]
  · field_simp [LP.ne',Z.ne',G] <;> ring

theorem physical_duality {L z : ℝ} (LP : 0<L) (Z : 0<z) (g2 : ℝ) (F : Components) (U V : Vec) :
    physicalStress L g2 z (dual F) U V=physicalStress L g2 z F U V := by rw [conformal_stress LP Z,conformal_stress LP Z,stress_invariant]

theorem flat_energy (F : Components) : flatStress F (frame 0) (frame 0)=(Es F+Bs F)/2 := by
  unfold flatStress; rw [actual_invariant]; simp [mink,fiber,tensor,frame,invariant,Es,Bs]; ring

theorem stress_trace (F : Components) : (∑i:Fin 4,sign i*flatStress F (frame i) (frame i))=0 := by
  simp only [flatStress,actual_invariant]; simp [Fin.sum_univ_four,sign,mink,fiber,tensor,frame,invariant,Es,Bs]; ring

def flowX (F : Components) := F.ey*F.bz-F.ez*F.byy
def flowY (F : Components) := F.ez*F.bx-F.ex*F.bz
def flowZ (F : Components) := F.ex*F.byy-F.ey*F.bx

theorem measured_flux (F : Components) :
    flatStress F (frame 0) (frame 1)=flowX F ∧ flatStress F (frame 0) (frame 2)=flowY F ∧
    flatStress F (frame 0) (frame 3)=flowZ F := by
  simp [flatStress,actual_invariant,mink,fiber,tensor,frame,flowX,flowY,flowZ]; constructor <;> first | constructor <;> ring | ring

def dot (F : Components) := F.ex*F.bx+F.ey*F.byy+F.ez*F.bz

theorem flux_bound_identity (F : Components) :
    ((Es F+Bs F)/2)^2-(flowX F^2+flowY F^2+flowZ F^2)=(invariant F/2)^2+dot F^2 := by
  unfold invariant Es Bs flowX flowY flowZ dot; ring

theorem causal_flux_bound (F : Components) :
    flowX F^2+flowY F^2+flowZ F^2≤(flatStress F (frame 0) (frame 0))^2 := by
  rw [flat_energy]; have H:=flux_bound_identity F; nlinarith only [H,sq_nonneg (invariant F/2),sq_nonneg (dot F)]

#print axioms stress_invariant
#print axioms physical_duality
#print axioms causal_flux_bound
end AdS4CFT3.BulkDiskModular.Maxwell.TwoForm
