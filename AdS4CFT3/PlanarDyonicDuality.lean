import AdS4CFT3.PlanarChargeMixing
/-! # Lorentzian electric–magnetic rotation from both *actual* Maxwell two-forms
F carries lower indices and J=√−g F raised indices. The density-level Hodge
formula is independent of coordinates. The six slots are ordered (vu,vx,vy,
xy,yu,ux), with orientation (v,u,x,y). The opposite sign on the raised dual
is the Lorentzian sign. All statements extend to complex linearized amplitudes. -/
noncomputable section
namespace AdS4CFT3.Planar.Dyon
open Complex
structure Two where
  vu:ℂ
  vx:ℂ
  vy:ℂ
  xy:ℂ
  yu:ℂ
  ux:ℂ
def entry(P:Two)(i j:I4):ℂ:=
  if i=0 then (if j=1 then P.vu else if j=2 then P.vx else if j=3 then P.vy else 0)
  else if i=1 then (if j=0 then -P.vu else if j=2 then P.ux else if j=3 then -P.yu else 0)
  else if i=2 then (if j=0 then -P.vx else if j=1 then -P.ux else if j=3 then P.xy else 0)
  else (if j=0 then -P.vy else if j=1 then P.yu else if j=2 then -P.xy else 0)
def swap(P:Two):Two:=⟨P.xy,P.yu,P.ux,P.vu,P.vx,P.vy⟩
def lin(c s:ℂ)(P Q:Two):Two:=⟨c*P.vu+s*Q.vu,c*P.vx+s*Q.vx,c*P.vy+s*Q.vy,c*P.xy+s*Q.xy,c*P.yu+s*Q.yu,c*P.ux+s*Q.ux⟩
lemma entry_lin(c s:ℂ)(P Q:Two)(i j:I4):entry (lin c s P Q) i j=c*entry P i j+s*entry Q i j:=by
  fin_cases i <;> fin_cases j <;> norm_num [entry,lin] <;> ring
/-- Vandermonde form of the normalized totally antisymmetric symbol, ε₀₁₂₃=1. -/
def eps(a b c d:I4):ℂ:=
  (((b.val:ℂ)-a.val)*((c.val:ℂ)-a.val)*((d.val:ℂ)-a.val)*((c.val:ℂ)-b.val)*((d.val:ℂ)-b.val)*((d.val:ℂ)-c.val))/12
theorem hodge(P:Two)(i j:I4):entry (swap P) i j=(∑a:I4,∑b:I4,eps i j a b*entry P a b)/2:=by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four,eps,entry,swap] <;> ring
structure Pair where
  F:Two
  J:Two
def rotate(c s:ℂ)(x:Pair):Pair:=⟨lin c (-s) x.F (swap x.J),lin c s x.J (swap x.F)⟩
def stress(x:Pair)(i j:I4):ℂ:= (∑k:I4,entry x.J i k*entry x.F j k)-
  (if i=j then (∑k:I4,∑l:I4,entry x.J k l*entry x.F k l)/4 else 0)
set_option maxHeartbeats 1400000 in
theorem stress_rotation(c s:ℂ)(x:Pair)(i j:I4):stress (rotate c s x) i j=(c^2+s^2)*stress x i j:=by
  fin_cases i <;> fin_cases j <;> norm_num [stress,rotate,Fin.sum_univ_four,entry,lin,swap] <;> ring
theorem unchanged{c s:ℂ}(h:c^2+s^2=1)(x:Pair)(i j:I4):stress (rotate c s x) i j=stress x i j:=by rw [stress_rotation,h,one_mul]
/-- The conformally stripped inverse of a regular EF metric with both transverse shears. -/
def up(f X Y:ℂ)(i j:I4):ℂ:=if i=1 ∧ j=1 then f+X^2+Y^2 else if Mix.sym i j 0 1 then -1 else if Mix.sym i j 1 2 then X
  else if Mix.sym i j 1 3 then Y else if i=j ∧ (i=2 ∨ i=3) then 1 else 0
def down(f X Y:ℂ)(i j:I4):ℂ:=if i=0 ∧ j=0 then -f else if Mix.sym i j 0 1 then -1 else if Mix.sym i j 0 2 then X
  else if Mix.sym i j 0 3 then Y else if i=j ∧ (i=2 ∨ i=3) then 1 else 0
theorem inverse(f X Y:ℂ)(i j:I4):(∑k:I4,up f X Y i k*down f X Y k j)=if i=j then 1 else 0:=by
  fin_cases i <;> fin_cases j <;> norm_num [up,down,Mix.sym,Fin.sum_univ_four] <;> ring
def lift2(f X Y:ℂ)(P:Two)(i j:I4):ℂ:=∑a:I4,∑b:I4,up f X Y i a*up f X Y j b*entry P a b
def raise(f X Y:ℂ)(P:Two):Two:=⟨lift2 f X Y P 0 1,lift2 f X Y P 0 2,lift2 f X Y P 0 3,
  lift2 f X Y P 2 3,lift2 f X Y P 3 1,lift2 f X Y P 1 2⟩
def metricPair(f X Y:ℂ)(P:Two):Pair:=⟨P,raise f X Y P⟩
lemma Hodge_coeffs(f X Y:ℂ)(P:Two):raise f X Y P=
  ⟨-P.vu-X*P.ux+Y*P.yu,-P.ux,P.yu,P.xy+X*(-P.yu)-Y*P.ux,
   P.vy+P.vu*Y+(f+X^2)*P.yu+X*Y*P.ux-X*P.xy,
   -P.vx-X*P.vu+(f+Y^2)*P.ux+X*Y*P.yu-Y*P.xy⟩:=by
  simp only [raise];congr 1 <;> norm_num [lift2,up,Mix.sym,Fin.sum_univ_four,entry] <;> ring
/-- Rotating a true field and density gives a true field and density in the *same*
metric, including the variation of inverse metric under both possible shears. -/
theorem metric_compatible(c s f X Y:ℂ)(P:Two):
    rotate c s (metricPair f X Y P)=metricPair f X Y (lin c (-s) P (swap (raise f X Y P))):=by
  simp only [rotate,metricPair];congr 1;simp only [Hodge_coeffs,swap,lin];congr 1 <;> ring
def rho(p:Pair):ℂ:= -p.J.vu
def magnetic(p:Pair):ℂ:=p.F.xy
def Ex(p:Pair):ℂ:= -p.F.vx
def Ey(p:Pair):ℂ:= -p.F.vy
def Jx(p:Pair):ℂ:=p.J.ux
def Jy(p:Pair):ℂ:= -p.J.yu
theorem boundary_rotation(c s:ℂ)(x:Pair):
    rho (rotate c s x)=c*rho x-s*magnetic x ∧ magnetic (rotate c s x)=c*magnetic x+s*rho x ∧
    Ex (rotate c s x)=c*Ex x-s*Jy x ∧ Ey (rotate c s x)=c*Ey x+s*Jx x ∧
    Jx (rotate c s x)=c*Jx x-s*Ey x ∧ Jy (rotate c s x)=c*Jy x+s*Ex x:=by
  simp only [rho,magnetic,Ex,Ey,Jx,Jy,rotate,lin,swap];exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
end AdS4CFT3.Planar.Dyon
