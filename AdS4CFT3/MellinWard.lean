import AdS4CFT3.MellinShift
/-! # Actual half-BPS Ward operator on a quadratic R tensor (d=3, k=2)
Universal input: (χ∂χ−(1/2)α∂α) G at α=1/χ is zero (Zhou 1712.02800).
We derive both finite-shift Mellin equations from this operator on each
Mellin monomial using χ²=(1+U−V)χ−U. No assumed relative vertices. -/
namespace AdS4CFT3.MellinWard
noncomputable section
structure Quad (K:Type*) where
  xx:K
  xy:K
  xz:K
  yy:K
  yz:K
  zz:K
variable {K:Type*} [Field K] [CharZero K]
def eval (P:Quad K) (x y z:K) := P.xx*x^2+P.xy*x*y+P.xz*x*z+P.yy*y^2+P.yz*y*z+P.zz*z^2
def dα (P:Quad K) (α b:K):=b*(P.xy+2*P.yy*(α*b)+P.yz*((1-α)*(1-b)))-
  (1-b)*(P.xz+P.yz*(α*b)+2*P.zz*((1-α)*(1-b)))
theorem alpha_deriv (P:Quad ℂ) (α b:ℂ):
    HasDerivAt (fun θ=>eval P 1 (θ*b) ((1-θ)*(1-b))) (dα P α b) α :=by
  have h₁ : HasDerivAt (fun θ:ℂ=>θ*b) b α:=by simpa using (hasDerivAt_id α).mul_const b
  have h₂ : HasDerivAt (fun θ:ℂ=>(1-θ)*(1-b)) (-(1-b)) α:=by simpa using ((hasDerivAt_const α 1).sub (hasDerivAt_id α)).mul_const (1-b)
  have h:=(((((hasDerivAt_const α (P.xx*1^2)).add (h₁.const_mul (P.xy*1))).add (h₂.const_mul (P.xz*1))).add ((h₁.pow 2).const_mul P.yy)).add ((h₁.const_mul P.yz).mul h₂)).add ((h₂.pow 2).const_mul P.zz)
  convert! h using 1 <;>simp only [eval,dα] <;>ring

def raw (s t b h:K) (P:Quad K):=
  P.xx*h^2*((1-h)*s-h*(t-2))+
  P.xy*h*b*((1-h)*(s-1)-h*(t-2))+
  P.xz*h*(h-1)*(1-b)*((1-h)*s-h*(t-2)-1)+
  P.yy*b^2*((1-h)*(s-2)-h*(t-2))+
  P.yz*b*(h-1)*(1-b)*((1-h)*(s-1)-h*(t-2)-1)+
  P.zz*(h-1)^2*(1-b)^2*((1-h)*s-h*(t-2)-2)

/-- Multiply by 2χ²(1−χ) and evaluate the physical Ward operator on the
Mellin plane wave U^{s/2} V^{t/2−1} with polarization polynomial P. -/
theorem plane (s t b h:K) (P:Quad K) (hh:h≠0) :
    h^2*((1-h)*s-h*(t-2))*eval P 1 ((1/h)*b) ((1-1/h)*(1-b))-
    h^2*(1-h)*(1/h)*dα P (1/h) b=raw s t b h P :=by
  unfold eval dα raw;field_simp [hh];ring
def a00 (s t b:K) (P:Quad K):=b^2*(s-2)*P.yy+b*(b-1)*(s-2)*P.yz+(b-1)^2*(s-2)*P.zz
def a10 (s t b:K) (P:Quad K):=(t-2)*P.xx+b*(s+t-5)*P.xy+(b-1)*(s-3)*P.xz-b*(b-1)*(s+t-5)*P.yz-(b-1)^2*(2*s+t-8)*P.zz
def a20 (s t b:K) (P:Quad K):=(s+t-6)*(P.xx-(b-1)*P.xz+(b-1)^2*P.zz)
def a11 (s t b:K) (P:Quad K):=-(s+t-6)*(P.xx-(b-1)*P.xz+(b-1)^2*P.zz)
def b00 (s t b:K) (P:Quad K):=(2-t)*P.xx-b*(t-2)*P.xy-b^2*(s+t-4)*P.yy-b*(b-1)*(s-2)*P.yz-(b-1)^2*(s-2)*P.zz
def b01 (s t b:K) (P:Quad K):=(s+2*t-8)*P.xx+b*(s+t-5)*P.xy-(b-1)*(t-3)*P.xz-b*(b-1)*(s+t-5)*P.yz-(b-1)^2*(s-2)*P.zz
def b02 (s t b:K) (P:Quad K):=-(s+t-6)*(P.xx-(b-1)*P.xz+(b-1)^2*P.zz)

def c₂ (s t b:K) (P:Quad K):=s*P.xx-b*(s+t-3)*P.xy-(b-1)*(2*s+t-3)*P.xz+
  b*(b-1)*(s+t-3)*P.yz+(b-1)^2*(3*s+2*t-6)*P.zz
def c₃ (s t b:K) (P:Quad K):=-(s+t-2)*(P.xx-(b-1)*P.xz+(b-1)^2*P.zz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Root elimination yields two polynomial coefficients, with U,V powers
displayed *before* the inverse-Mellin shift. -/
theorem root_split (s t b h U V:K) (P:Quad K) (hh:h^2=(1+U-V)*h-U) :
    raw s t b h P=
      a00 s t b P+U*a10 (s+2) t b P+U^2*a20 (s+4) t b P+U*V*a11 (s+2) (t+2) b P+
      h*(b00 s t b P+V*b01 s (t+2) b P+V^2*b02 s (t+4) b P-
        U*a10 (s+2) t b P-2*U*V*a11 (s+2) (t+2) b P-U^2*a20 (s+4) t b P) :=by
  unfold raw a00 a10 a20 a11 b00 b01 b02
  linear_combination (norm:= (unfold c₂ c₃;ring)) (c₂ s t b P+c₃ s t b P*(h+1+U-V))*hh

def r10 (s u:K):=((2-s)/u)^2
def r20 (s u:K):=((2-s)*(4-s)/(u*(u+2)))^2
def r11 (s t u:K):=((2-s)*(2-t)/(u*(u+2)))^2

/-- Constant and linear coefficients in χ of the Mellin Ward operator.
The gamma-density shift ratios appear explicitly, without assumptions on
the crossing or relative normalization of the exchange channels. -/
def ward₀ (M:K→K→Quad K) (s t b:K):=
  let u:=4-s-t
  a00 s t b (M s t)+r10 s u*a10 s t b (M (s-2) t)+
    r20 s u*a20 s t b (M (s-4) t)+r11 s t u*a11 s t b (M (s-2) (t-2))
def ward₁ (M:K→K→Quad K) (s t b:K):=
  let u:=4-s-t
  b00 s t b (M s t)+r10 t u*b01 s t b (M s (t-2))+
    r20 t u*b02 s t b (M s (t-4))-r10 s u*a10 s t b (M (s-2) t)-
    2*r11 s t u*a11 s t b (M (s-2) (t-2))-r20 s u*a20 s t b (M (s-4) t)

#print axioms root_split
end
end AdS4CFT3.MellinWard
