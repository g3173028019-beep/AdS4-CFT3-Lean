import AdS4CFT3.MellinContactSpherePolynomialProjection
/-!
# Actual principal symbols of the four R-symmetry-constant contact components

Use only the literal R-symmetry-constant amplitudes, not the values of
their integrated sphere functionals. The radius-scaled limit kills
all strictly lower-degree deformations. At degree seven the surviving
symbol is the degree-four symbol multiplied by stu, u=−(s+t).
-/
namespace AdS4CFT3.MellinContactFlatPrincipalSymbols
open Filter
open scoped Topology
open MellinContactSpherePolynomialProjection (Term Slot original monomials)
noncomputable section
def degree:Term→ℕ | .four=>4 | .six=>6 | .seven=>7 | .eight=>8
def bounded (d:ℕ) (xs:List Slot):Bool:=xs.all fun e=>decide (e.1+e.2.1≤d)
def lifted (d:ℕ) (z s t:ℂ):List Slot→ℂ
  | []=>0
  | (i,j,c)::xs=>(c:ℂ)*z^(d-(i+j))*s^i*t^j+lifted d z s t xs

theorem bound (c:Term):bounded (degree c) (original c)=true:=by cases c <;> decide +kernel

theorem scales (xs:List Slot) (d:ℕ) (s t z:ℂ) (hz:z≠0) (h:bounded d xs=true):
    z^d*monomials (s/z) (t/z) xs=lifted d z s t xs:=by
  induction xs with
  | nil=>simp [monomials,lifted]
  | cons e xs ih=>
    rcases e with ⟨i,j,c⟩
    have H:i+j≤d ∧ bounded d xs=true:=by simpa [bounded] using h
    have E:z^d=z^(d-(i+j))*z^i*z^j:=by
      rw [←pow_add,←pow_add]
      congr 1;omega
    rw [monomials,lifted,mul_add,ih H.2]
    congr 1
    rw [E,div_pow,div_pow]
    field_simp <;> ring

theorem polynomial (xs:List Slot) (d:ℕ) (s t:ℂ):Continuous (fun z=>lifted d z s t xs):=by
  induction xs with
  | nil=>exact continuous_const
  | cons e xs ih=>rcases e with ⟨i,j,c⟩;exact (((continuous_const.mul (continuous_id.pow _)).mul
                         continuous_const).mul continuous_const).add ih

def leading : Term→ℂ→ℂ→ℂ
  | .four,s,t=>t^2*(s+t)^2
  | .six,s,t=>2*t^2*(s+t)^2*(s^2+s*t+t^2)
  | .seven,s,t=> -s*t^3*(s+t)^3
  | .eight,s,t=>4*t^2*(s+t)^2*(s^2+s*t+t^2)^2

set_option maxHeartbeats 1000000 in
theorem highest (c:Term) (s t:ℂ):lifted (degree c) 0 s t (original c)=leading c s t:=by
  cases c <;> norm_num [degree,original,lifted,leading] <;> ring

theorem flat (c:Term) (s t:ℂ):
    Tendsto (fun z:ℂ=>z^(degree c)*monomials (s/z) (t/z) (original c))
      (𝓝[≠] 0) (𝓝 (leading c s t)):=by
  rw [←highest]
  apply Filter.Tendsto.congr' (f₁:=fun z=>lifted (degree c) z s t (original c)) ?_
    ((polynomial _ _ _ _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (scales _ _ _ _ z hz (bound c)).symm

def stu (s t:ℂ):ℂ:=s*t*(-(s+t))

/-- The kinematic dressing of the 11d functional and its common
orientation cancel between the two protected amplitudes. -/
theorem ratio {s t:ℂ} (good:t*(s+t)≠0):leading .seven s t/leading .four s t=stu s t:=by
  have T:t≠0:=fun e=>good (by rw [e,zero_mul])
  have U:s+t≠0:=fun e=>good (by rw [e,mul_zero])
  unfold leading stu
  field_simp <;> ring

theorem homogeneous_separation (s t:ℂ) :
    leading .six s t=2*(s^2+s*t+t^2)*leading .four s t ∧
    leading .seven s t=stu s t*leading .four s t ∧
    leading .eight s t=4*(s^2+s*t+t^2)^2*leading .four s t:=by
  unfold leading stu
  repeat
    first | constructor | ring
#print axioms flat
#print axioms ratio
end
end AdS4CFT3.MellinContactFlatPrincipalSymbols
