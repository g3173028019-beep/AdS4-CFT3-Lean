import AdS4CFT3.TwistedDensity
/-! # Exact chamber integrals of the Bethe density, phase and two tails
We integrate actual affine cell profiles with the physical eigenvalue-coordinate
Jacobian. The formulas are arranged as three endpoint quadratic forms rather
than invoking a precomputed expression for the on-shell twisted index. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Charges MeasureTheory
structure Nodes where
  A:ℝ
  B:ℝ
  C:ℝ
  D:ℝ
def rNodes (d:Charges)(μ:ℝ):Nodes:=⟨0,L d μ,R d μ,0⟩
def wNodes (d:Charges)(μ:ℝ):Nodes:=⟨0,-d.c*L d μ,d.a*R d μ,0⟩
def yL (d:Charges)(μ:ℝ):Nodes:=⟨μ/d.c,0,0,0⟩
def yR (d:Charges)(μ:ℝ):Nodes:=⟨0,0,0,μ/d.a⟩
def seg (a b c d:ℝ):ℝ:=∫u in (0:ℝ)..1,mix a b u*mix c d u
def moment (d:Charges)(μ:ℝ)(F G:Nodes):ℝ:=
  (tB d μ-tA d μ)*seg F.A F.B G.A G.B + (tC d μ-tB d μ)*seg F.B F.C G.B G.C+
    (tD d μ-tC d μ)*seg F.C F.D G.C G.D
theorem seg_exact (a b c d:ℝ):seg a b c d=(2*a*c+a*d+b*c+2*b*d)/6:=by
  let v:=a*c;let w:=a*(d-c)+c*(b-a);let y:=(b-a)*(d-c)
  have hh (u:ℝ):HasDerivAt (fun t=>v*t+w/2*t^2+y/3*t^3) (mix a b u*mix c d u) u:=by
    convert (((hasDerivAt_id u).const_mul v).add (((hasDerivAt_id u).pow 2).const_mul (w/2))).add
      (((hasDerivAt_id u).pow 3).const_mul (y/3)) using 1 <;>
      simp only [Pi.add_def,Pi.pow_apply,id_eq] <;>dsimp [mix,v,w,y] <;>ring
  unfold seg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hh x)
    ((show Continuous (fun u=>mix a b u*mix c d u) by unfold mix;fun_prop).intervalIntegrable _ _)]
  dsimp [v,w,y];ring
def Aform (d:Charges)(μ:ℝ):ℝ:=(tC d μ-tA d μ)*(L d μ)^2
def Bform (d:Charges)(μ:ℝ):ℝ:=(tC d μ-tB d μ)*(L d μ)*(R d μ)
def Cform (d:Charges)(μ:ℝ):ℝ:=(tD d μ-tB d μ)*(R d μ)^2
def rr (d:Charges)(μ:ℝ):ℝ:=moment d μ (rNodes d μ) (rNodes d μ)
def rwMom (d:Charges)(μ:ℝ):ℝ:=moment d μ (rNodes d μ) (wNodes d μ)
def ww (d:Charges)(μ:ℝ):ℝ:=moment d μ (wNodes d μ) (wNodes d μ)
def ltMom (d:Charges)(μ:ℝ):ℝ:=moment d μ (rNodes d μ) (yL d μ)
def rtMom (d:Charges)(μ:ℝ):ℝ:=moment d μ (rNodes d μ) (yR d μ)
theorem rr_eval (d:Charges)(μ:ℝ):rr d μ=(Aform d μ+Bform d μ+Cform d μ)/3:=by
  simp only [rr,moment,rNodes,seg_exact,Aform,Bform,Cform];ring
theorem rw_eval (d:Charges)(μ:ℝ):rwMom d μ=
    (-d.c*Aform d μ+(d.a-d.c)*Bform d μ/2+d.a*Cform d μ)/3:=by
  simp only [rwMom,moment,rNodes,wNodes,seg_exact,Aform,Bform,Cform];ring
theorem ww_eval (d:Charges)(μ:ℝ):ww d μ=
    (d.c^2*Aform d μ-d.c*d.a*Bform d μ+d.a^2*Cform d μ)/3:=by
  simp only [ww,moment,wNodes,seg_exact,Aform,Bform,Cform];ring
theorem tail_eval (D:Charges)(μ:ℝ):ltMom D μ=(tB D μ-tA D μ)*L D μ*(μ/D.c)/6 ∧
    rtMom D μ=(tD D μ-tC D μ)*R D μ*(μ/D.a)/6 := by
  simp only [ltMom,rtMom,moment,rNodes,yL,yR,seg_exact];constructor <;> ring
/-- A common denominator for the three bulk moments. -/
def boxDen (D:Charges):ℝ:=D.a*D.b^2*D.c*D.d^2*(D.a+D.c)^2*(D.b+D.c)*(D.a+D.d)
theorem forms_scaled {D:Charges}(H:D.positive)(μ:ℝ):
    boxDen D*Aform D μ=μ^3*(D.a*D.b*(D.a+D.d)) ∧
    boxDen D*Bform D μ=μ^3*(D.a*D.c*(D.b+D.d)) ∧
    boxDen D*Cform D μ=μ^3*(D.c*D.d*(D.b+D.c)) := by
  rcases H with ⟨ha,hb,hc,hd⟩
  unfold boxDen Aform Bform Cform tA tB tC tD L R
  refine ⟨?_,?_,?_⟩ <;>field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',
    (add_pos hb hc).ne',(add_pos ha hd).ne'] <;>ring
theorem tails_scaled {D:Charges}(H:D.positive)(μ:ℝ):
    6*D.c*boxDen D*ltMom D μ=μ^3*D.a*D.b^2*(D.a+D.c)*(D.a+D.d)*(D.d-D.c) ∧
    6*D.a*boxDen D*rtMom D μ=μ^3*D.c*D.d^2*(D.a+D.c)*(D.b+D.c)*(D.b-D.a) := by
  rw [(tail_eval D μ).1,(tail_eval D μ).2]
  rcases H with ⟨ha,hb,hc,hd⟩
  unfold boxDen L R tA tB tC tD
  constructor <;>field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',
    (add_pos hb hc).ne',(add_pos ha hd).ne'] <;>ring
#print axioms seg_exact
#print axioms forms_scaled
#print axioms tails_scaled
end AdS4CFT3.Twisted
