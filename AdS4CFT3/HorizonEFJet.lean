import AdS4CFT3.HorizonDifferential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! # Regular sound-channel metric jets at a planar Eddington–Finkelstein horizon
Order (v,r,x,y); g_vr=1, g_vv=−F(r), g_xx=g_yy=r² at r=1. The
perturbations h_vv,h_vx,h_xx,h_yy have arbitrary second radial jets and
depend on v,x via exp(sv+qx). No division by the vanishing lapse occurs. -/
noncomputable section
namespace AdS4CFT3.Planar.Hor
structure RJ where
  v:ℂ
  d:ℂ
  dd:ℂ
deriving Inhabited
def zeroJ:RJ:=⟨0,0,0⟩
structure Sound where
  s:ℂ
  q:ℂ
  p:ℂ
  b:ℂ
  h:RJ
  x:RJ
  t:RJ
  u:RJ
def back(A:Sound)(i k:Idx):RJ:=
  if i=0 ∧ k=0 then ⟨0,-A.p,-A.b⟩
  else if (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) then ⟨1,0,0⟩
  else if i=k ∧ (i=2 ∨ i=3) then ⟨1,2,2⟩ else zeroJ
def amp(A:Sound)(i k:Idx):RJ:=
  if i=0 ∧ k=0 then A.h else if (i=0 ∧ k=2) ∨ (i=2 ∧ k=0) then A.x
  else if i=2 ∧ k=2 then A.t else if i=3 ∧ k=3 then A.u else zeroJ
/-- Inverse components in the regular chart. The rr component has derivative F′(1). -/
def iback(A:Sound)(i k:Idx):RJ:=
  if i=1 ∧ k=1 then ⟨0,A.p,A.b⟩
  else if (i=0 ∧ k=1) ∨ (i=1 ∧ k=0) then ⟨1,0,0⟩
  else if i=k ∧ (i=2 ∨ i=3) then ⟨1,-2,6⟩ else zeroJ
/-- Linearized inverse: δgʳʳ=−H, δgʳˣ=−X/r², δgˣˣ=−T/r⁴, δgʸʸ=−U/r⁴.
Only values and first derivatives of the inverse are used by curvature. -/
def iamp(A:Sound)(i k:Idx):RJ:=
  if i=1 ∧ k=1 then ⟨-A.h.v,-A.h.d,0⟩
  else if (i=1 ∧ k=2) ∨ (i=2 ∧ k=1) then ⟨-A.x.v,2*A.x.v-A.x.d,0⟩
  else if i=2 ∧ k=2 then ⟨-A.t.v,4*A.t.v-A.t.d,0⟩
  else if i=3 ∧ k=3 then ⟨-A.u.v,4*A.u.v-A.u.d,0⟩ else zeroJ
def wave(A:Sound)(a:Idx):ℂ:=if a=0 then A.s else if a=2 then A.q else 0
def dR(Z:RJ)(a:Idx):ℂ:=if a=1 then Z.d else 0
def ddR(Z:RJ)(a b:Idx):ℂ:=if a=1 ∧ b=1 then Z.dd else 0
def dW(A:Sound)(Z:RJ)(a:Idx):ℂ:=if a=1 then Z.d else wave A a*Z.v
def ddW(A:Sound)(Z:RJ)(a b:Idx):ℂ:=
  if a=1 then (if b=1 then Z.dd else wave A b*Z.d)
  else if b=1 then wave A a*Z.d else wave A a*wave A b*Z.v
def tensor(A:Sound):Frame D:=
  ⟨fun i k=>j (back A i k).v (amp A i k).v,
   fun i k=>j (iback A i k).v (iamp A i k).v,
   fun a i k=>j (dR (back A i k) a) (dW A (amp A i k) a),
   fun a i k=>j (dR (iback A i k) a) (dW A (iamp A i k) a),
   fun a b i k=>j (ddR (back A i k) a b) (ddW A (amp A i k) a b)⟩
/-- Honest complex-analytic representatives for every second radial jet.
The physical real chart is their restriction to real coordinates. -/
def radial(Z:RJ)(r:ℂ):=Z.v+Z.d*r+Z.dd*r^2/2
def radialD(Z:RJ)(r:ℂ):=Z.d+Z.dd*r
lemma radD(Z:RJ)(r:ℂ):HasDerivAt (radial Z) (radialD Z r) r:=by
  unfold radial radialD
  convert (((hasDerivAt_const r Z.v).fun_add ((hasDerivAt_id' r).const_mul Z.d)).fun_add
    (((hasDerivAt_id' r).fun_pow 2).const_mul Z.dd |>.div_const 2)) using 1 <;> ring
lemma radDD(Z:RJ)(r:ℂ):HasDerivAt (radialD Z) Z.dd r:=by
  unfold radialD
  convert (hasDerivAt_const r Z.d).fun_add ((hasDerivAt_id' r).const_mul Z.dd) using 1 <;> ring
def rd(a:Idx):ℂ:=if a=1 then 1 else 0
def line(A:Sound)(Z:RJ)(a:Idx)(v:ℂ):=radial Z (rd a*v)*Complex.exp (wave A a*v)
def firstLine(A:Sound)(Z:RJ)(b a:Idx)(v:ℂ):=
  (if b=1 then radialD Z (rd a*v) else wave A b*radial Z (rd a*v))*Complex.exp (wave A a*v)
lemma lineD(A:Sound)(Z:RJ)(a:Idx):
    HasDerivAt (line A Z a) (dW A Z a) 0:=by
  have g:HasDerivAt (fun v:ℂ=>rd a*v) (rd a) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (rd a)
  have e:HasDerivAt (fun v:ℂ=>wave A a*v) (wave A a) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (wave A a)
  apply (((radD Z _).comp 0 g).fun_mul ((Complex.hasDerivAt_exp _).comp 0 e)).congr_deriv
  fin_cases a <;> simp [dW,wave,rd,radialD,radial] <;> ring
lemma firstLineD(A:Sound)(Z:RJ)(a b:Idx):
    HasDerivAt (firstLine A Z b a) (ddW A Z a b) 0:=by
  have g:HasDerivAt (fun v:ℂ=>rd a*v) (rd a) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (rd a)
  have e:HasDerivAt (fun v:ℂ=>wave A a*v) (wave A a) 0:=by simpa using (hasDerivAt_id' (0:ℂ)).const_mul (wave A a)
  change HasDerivAt (fun v:ℂ=>(if b=1 then radialD Z (rd a*v) else wave A b*radial Z (rd a*v))*Complex.exp (wave A a*v)) _ 0
  by_cases hb:b=1
  · simp only [hb,ite_true]
    apply (((radDD Z _).comp 0 g).fun_mul ((Complex.hasDerivAt_exp _).comp 0 e)).congr_deriv
    fin_cases a <;> simp [ddW,hb,rd,wave,radialD] <;> ring
  · simp only [hb,ite_false]
    apply ((((radD Z _).comp 0 g).const_mul (wave A b)).fun_mul ((Complex.hasDerivAt_exp _).comp 0 e)).congr_deriv
    fin_cases a <;> simp [ddW,hb,rd,wave,radialD,radial] <;> ring
end AdS4CFT3.Planar.Hor
