import AdS4CFT3.ThermalHairTensorModuliDescent
import AdS4CFT3.ThermalHairTensorModuliPalatini

/-!
# Intrinsic linearized Ricci on the actual transverse sections

The two-dimensional Codazzi identity holds at *all* chart points. We
may therefore replace δΓᵏᵢⱼ by ∇ᵏTᵢⱼ before taking its divergence:
there is no additional pointwise hypothesis about an independent array
of second derivatives of the angular harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open AxialGeometry HorizonVector

def entry (s : Sym2) (i j : I) : ℝ :=
  if i=0 then if j=0 then s.yy else s.yx else if j=0 then s.yx else s.xx

def unitSlot (L : ℝ) (i : I) : ℝ := if i=0 then 1 else L⁻¹
def ortho (L : ℝ) (v : Pair) (i j : I) :=
  unitSlot L i*unitSlot L j*entry (tensor L v) i j

def chartTensorJet (L : ℝ) (u : Jet) (h : ℝ) (dh : V1) : TensorJet :=
  ⟨ortho L u.v,fun a i j=>unitSlot L a*ortho L (if a=0 then covY u.v u.y else covX L u.v u.x) i j,h,dh⟩

theorem true_transverse_jet {L : ℝ} (l : L≠0) (u : Jet) (h : ℝ) (dh : V1)
    (V : divergence L u=(0,0)) : TransverseJet (chartTensorJet L u h dh) := by
  have a:=congrArg Prod.fst V;have b:=congrArg Prod.snd V
  change u.y.1+2*u.v.1+u.x.2/L^2=0 at a
  change u.y.2+u.v.2-u.x.1=0 at b
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j;fin_cases i <;> fin_cases j <;> simp [chartTensorJet,ortho,unitSlot,entry,tensor,mul_comm]
  · intro k i j;fin_cases i <;> fin_cases j <;> simp [chartTensorJet,ortho,unitSlot,entry,tensor,mul_comm]
  · simp [chartTensorJet,ortho,unitSlot,entry,tensor];field_simp [l] <;> ring
  · intro k;fin_cases k <;> simp [chartTensorJet,ortho,unitSlot,entry,tensor] <;> field_simp [l] <;> ring
  · intro i;fin_cases i <;> simp [chartTensorJet,ortho,unitSlot,entry,tensor,covX,covY]
    · linear_combination (norm:=field_simp [l] <;> ring) a
    · linear_combination (norm:=field_simp [l] <;> ring) b/L

def covT (L : ℝ) (u : Jet) (a i j : I) :=
  entry (tensor L (if a=0 then covY u.v u.y else covX L u.v u.x)) i j

def invSlot (L : ℝ) (a : I) : ℝ := if a=0 then 1 else (L^2)⁻¹
def intrinsicGamma (L : ℝ) (u : Jet) (a i j : I) :=
  invSlot L a*(covT L u i j a+covT L u j i a-covT L u a i j)
def raisedCovT (L : ℝ) (u : Jet) (a i j : I) := invSlot L a*covT L u a i j

theorem codazzi_connection {L : ℝ} (l : L≠0) (u : Jet)
    (C : codazzi L u=(0,0)) (a i j : I) :
    intrinsicGamma L u a i j=raisedCovT L u a i j := by
  have x:=congrArg Prod.fst C;have y:=congrArg Prod.snd C
  change (covY u.v u.y).2-(covX L u.v u.x).1=0 at x
  change -L^2*(covY u.v u.y).1-(covX L u.v u.x).2=0 at y
  have ex:=(sub_eq_zero.mp x);have ey:=(sub_eq_zero.mp y).symm
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [intrinsicGamma,covT,entry,tensor,raisedCovT,invSlot,l,ex,ey] <;> ring

def gammaHor (L : ℝ) (a i j : I) : ℝ :=
  if a=0 then if i=1 ∧ j=1 then -L^2 else 0
  else if (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) then 1 else 0

/-- Coordinate divergence correction Γᵃ_ab Cᵇ_ij−Γᵇ_ai Cᵃ_bj−Γᵇ_aj Cᵃ_ib. -/
def intrinsicCorrection (L : ℝ) (c : I→I→I→ℝ) (i j : I) :=
  ∑ a:I,∑ b:I,(gammaHor L a a b*c b i j-gammaHor L b a i*c a b j-gammaHor L b a j*c a i b)

def dRaisedY (L : ℝ) (u : Jet) : Sym2 :=
  let v:=covY u.v u.y
  let d:Pair:=(u.yy.1,u.yy.2-u.y.2)
  ⟨d.1,d.2,-L^2*(2*v.1+d.1)⟩
def dRaisedX (L : ℝ) (u : Jet) : Sym2 :=
  tensor L (u.xx.1-2*u.x.2,u.xx.2+2*L^2*u.x.1)

lemma raised_y_derivative (F : Form) (y x : ℝ) (i j : I) :
    HasDerivAt (fun t=>raisedCovT (Real.exp t) (F.jet t x) 0 i j)
      (entry (dRaisedY (Real.exp y) (F.jet y x)) i j) y := by
  fin_cases i <;> fin_cases j <;> simp [raisedCovT,invSlot,covT,entry,tensor,covY,dRaisedY,Form.jet]
  · exact F.eta.yY y x
  · exact (F.xi.yY y x).fun_sub (F.xi.valY y x)
  · exact (F.xi.yY y x).fun_sub (F.xi.valY y x)
  · apply (((Real.hasDerivAt_exp y).fun_pow 2).fun_mul (F.eta.yY y x)).neg.congr_deriv
    ring

lemma raised_x_derivative (F : Form) (y x : ℝ) (i j : I) :
    HasDerivAt (fun t=>raisedCovT (Real.exp y) (F.jet y t) 1 i j)
      (((Real.exp y)^2)⁻¹*entry (dRaisedX (Real.exp y) (F.jet y x)) i j) x := by
  fin_cases i <;> fin_cases j <;> simp [raisedCovT,invSlot,covT,entry,tensor,covX,dRaisedX,Form.jet]
  · exact ((F.eta.xX y x).fun_sub ((F.xi.valX y x).const_mul 2)).const_mul _
  · exact ((F.xi.xX y x).fun_add ((F.eta.valX y x).const_mul _)).const_mul _
  · exact ((F.xi.xX y x).fun_add ((F.eta.valX y x).const_mul _)).const_mul _
  · exact ((F.xi.valX y x).const_mul 2).fun_sub (F.eta.xX y x)

def intrinsicRicci (F : Form) (y x : ℝ) (i j : I) :=
  deriv (fun t=>intrinsicGamma (Real.exp t) (F.jet t x) 0 i j) y+
  deriv (fun t=>intrinsicGamma (Real.exp y) (F.jet y t) 1 i j) x+
  intrinsicCorrection (Real.exp y) (intrinsicGamma (Real.exp y) (F.jet y x)) i j

theorem actual_intrinsic_ricci {Γ : Type*} {T : Γ→DeckMap} {F : Form} (M : Mode T F)
    (y x : ℝ) (i j : I) :
    intrinsicRicci F y x i j= -2*entry (sectionTensor F y x) i j := by
  have q (s t : ℝ) :
      intrinsicGamma (Real.exp s) (F.jet s t)=raisedCovT (Real.exp s) (F.jet s t):=
    funext fun a=>funext fun i=>funext (codazzi_connection (Real.exp_ne_zero s) _ (M.curvature s t).1 a i)
  simp only [intrinsicRicci,q,(raised_y_derivative F y x i j).deriv,(raised_x_derivative F y x i j).deriv]
  let L:=Real.exp y;let u:=F.jet y x
  have l:L≠0:=Real.exp_ne_zero _
  change entry (dRaisedY L u) i j+(L^2)⁻¹*entry (dRaisedX L u) i j+
    intrinsicCorrection L (raisedCovT L u) i j= -2*entry (tensor L u.v) i j
  calc
    _=entry (tensor L (rough L u)) i j := by
      fin_cases i <;> fin_cases j <;> simp [dRaisedY,dRaisedX,intrinsicCorrection,Fin.sum_univ_two,
        raisedCovT,invSlot,covT,entry,tensor,gammaHor,covX,covY,rough] <;> field_simp [l] <;> ring
    _=_ := by
      rw [(M.curvature y x).2.1]
      fin_cases i <;> fin_cases j <;> simp [entry,tensor,mulPair] <;> ring

#print axioms actual_intrinsic_ricci
end AdS4CFT3.Scalar.Thermal.TensorModuli
