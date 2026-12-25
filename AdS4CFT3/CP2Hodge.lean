import AdS4CFT3.CP2FormChart
/-! Real Hodge versus complex Dolbeault Laplacian, verified on arbitrary
one-form jets in the affine CP² metric. Mixed partials of a smooth form
commute. Factors two come from the real line element |dz|², not from
assigning a spectral value to a harmonic by definition. -/
noncomputable section
namespace AdS4CFT3.CP2Hodge
open CP2FormChart
abbrev I2:=Fin 2
def kr (a b:I2):ℂ:=if a=b then 1 else 0
def gi (x y:A) (a b:I2):ℂ:=r x y*(kr a b+x a*y b)
def metric (x y:A) (a b:I2):ℂ:=(r x y*kr a b-y a*x b)/(r x y)^2
def gx (x y:A) (k a b:I2):ℂ:=y k*(kr a b+x a*y b)+r x y*kr k a*y b
def gy (x y:A) (k a b:I2):ℂ:=x k*(kr a b+x a*y b)+r x y*x a*kr k b
def Γ (x y:A) (k a s:I2):ℂ:= -(kr s k*y a+kr s a*y k)/r x y
def barΓ (x y:A) (k b s:I2):ℂ:= -(kr s k*x b+kr s b*x k)/r x y
theorem inverse (x y:A) (h:r x y≠0) (a c:I2):
 (∑b,gi x y a b*metric x y c b)=kr a c:=by
 fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_two,gi,metric,kr] <;> field_simp [h] <;> simp [r] <;> ring <;> simp
theorem compatible (x y:A) (h:r x y≠0) (c a b:I2):
 gx x y c a b= -∑s,Γ x y c s a*gi x y s b ∧
 gy x y c a b= -∑s,barΓ x y c s b*gi x y a s:=by
 fin_cases c <;> fin_cases a <;> fin_cases b <;> constructor <;>
  simp [gx,gy,Γ,barΓ,gi,kr,Fin.sum_univ_two] <;> field_simp [h] <;> simp [r] <;> ring <;> simp
abbrev OneJet:=I2→I2→ℂ
abbrev Hess:=I2→OneJet
/-- Uᵦₐ=∂_bar(b) vₐ, Hₐᵦ꜀=∂ₐ∂_bar(b) v꜀. -/
def xδ (x y:A) (U:OneJet) (H:Hess) (k:I2):ℂ:=
 -2*∑a,∑b,(gx x y k a b*U b a+gi x y a b*H k b a)
def δx (x y:A) (H:Hess) (k:I2):ℂ:=
 -2*∑a,∑b,gi x y a b*(H a b k-H k b a)
def mixedX (x y:A) (U:OneJet) (H:Hess) (k:I2):ℂ:=
 -2*∑a,∑b,gi x y a b*(H a b k-∑s,Γ x y a k s*U b s)
def yδ (x y:A) (U:OneJet) (H:Hess) (k:I2):ℂ:=
 -2*∑a,∑b,(gy x y k a b*U b a+gi x y a b*H k b a)
def mixedY (x y:A) (U:OneJet) (H:Hess) (k:I2):ℂ:=
 2*∑a,∑b,gi x y a b*(H b k a-∑s,barΓ x y b k s*U s a)
/-- On every (1,0)-form the (1,0) component of (dδ+δd) is
2(∂δ+δ∂) and its (0,1) component is zero. The (0,1) statement is
obtained by complex conjugation on the real slice. -/
theorem hodge (x y:A) (h:r x y≠0) (U:OneJet) (H K:Hess) (hs:∀a b c,K a b c=K b a c) (k:I2):
 (xδ x y U H k+δx x y H k+mixedX x y U H k=2*(xδ x y U H k+δx x y H k)) ∧
 (yδ x y U K k+mixedY x y U K k=0):=by
 have o (a b:I2):gx x y k a b= -∑s,Γ x y k s a*gi x y s b:= (compatible x y h k a b).1
 have p (a b:I2):gy x y k a b= -∑s,barΓ x y k s b*gi x y a s:= (compatible x y h k a b).2
 have swap (a b:I2):Γ x y a k b=Γ x y k a b:=by simp [Γ,add_comm]
 have swap' (a b:I2):barΓ x y a k b=barΓ x y k a b:=by simp [barΓ,add_comm]
 constructor
 · simp only [xδ,δx,mixedX,o,swap,Fin.sum_univ_two];ring
 · simp only [yδ,mixedY,p,swap',hs _ k,Fin.sum_univ_two];ring
end AdS4CFT3.CP2Hodge
#print axioms AdS4CFT3.CP2Hodge.hodge
