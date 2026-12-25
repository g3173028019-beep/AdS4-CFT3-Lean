import AdS4CFT3.MellinOddKKRayMack
/-!
# Common-denominator integer Mack compositions at the interpolation nodes

At an integral external charge, 2A is an integer. Each surviving
four-index angular summand has exactly 3J−2r half-integer factors.
Multiplying the whole shell by 2^(3J−2r)(J−2r)! turns every summand into
an integer multinomial times eight step-two Pochhammer products. This
eliminates rational normalization from the inner four-leg sum used to
certify the variable-charge identity. No modular reduction or numerical
rounding is used.
-/
namespace AdS4CFT3.MellinOddKKIntegerAngular
open MellinOddKKCompositionQuadrature (poch rising_phys)
open MellinOddKKNodeKinematics
open MellinChargeGermCertificate (Entry)
open MellinOddKKChargeCircuit (angular angularSum)
noncomputable section

def ladder (z:ℤ) : ℕ→ℤ | 0=>1|k+1=>(z+2*(k:ℤ))*ladder z k

theorem ladder_cast (z:ℤ) (k:ℕ):
    ((ladder z k:ℤ):ℚ)=(2:ℚ)^k*poch ((z:ℚ)/2) k:=by
  induction k with
  | zero=>simp [ladder,poch]
  | succ k ih=>simp [ladder,poch,ih,pow_succ];ring

def multinomial (M a b c:ℕ):ℕ:=M.choose a*(M-a).choose b*(M-a-b).choose c

theorem multinomial_spec {M a b c e:ℕ} (total:a+b+c+e=M) :
    multinomial M a b c * (a.factorial*b.factorial*c.factorial*e.factorial)=M.factorial := by
  have h₁:a≤M:=by omega
  have h₂:b≤M-a:=by omega
  have h₃:c≤M-a-b:=by omega
  have tail:M-a-b-c=e:=by omega
  have x:=Nat.choose_mul_factorial_mul_factorial h₁
  have y:=Nat.choose_mul_factorial_mul_factorial h₂
  have z:=Nat.choose_mul_factorial_mul_factorial h₃
  rw [tail] at z
  unfold multinomial
  calc
    _=M.choose a*a.factorial*((M-a).choose b*b.factorial*
        ((M-a-b).choose c*c.factorial*e.factorial)):=by ring
    _=_:=by rw [z,y,x]

def core (V:ℤ) (J d m r k₀ k₁ k₂ k₃:ℕ):ℤ:=
  let u:=V-1
  let w:=2-V-2*(J:ℤ)
  let v:=V+2*(d:ℤ)+2*(m:ℤ)
  let v':= -2*(m:ℤ)
  (-1:ℤ)^(k₀+k₃)*
   ladder u (J-r-k₀-k₁)*ladder u (J-r-k₂-k₃)*ladder w (J-r-k₀-k₂)*ladder w (J-r-k₁-k₃)*
   ladder v k₀*ladder v' k₁*ladder v' k₂*ladder v k₃

def term (V:ℤ) (J d m r k₀ k₁ k₂ k₃:ℕ):ℤ:=
  (multinomial (J-2*r) k₀ k₁ k₂:ℤ)*core V J d m r k₀ k₁ k₂ k₃

def denom (J r:ℕ):ℚ:=2^(3*J-2*r)*((J-2*r).factorial:ℚ)

theorem term_spec {V:ℤ} {U:Entry} (p:ℚ) (UV:U.phys p=(V:ℚ)/2)
    (J d m r k₀ k₁ k₂ k₃:ℕ) (hr:2*r≤J) (mix:k₀+k₁+k₂+k₃=J-2*r) :
    (angular U J d m r k₀ k₁ k₂ k₃).phys p=
      (term V J d m r k₀ k₁ k₂ k₃:ℚ)/denom J r := by
  have e:(J-r-k₀-k₁)+(J-r-k₂-k₃)+(J-r-k₀-k₂)+(J-r-k₁-k₃)+k₀+k₁+k₂+k₃=3*J-2*r:=by omega
  have comb:(multinomial (J-2*r) k₀ k₁ k₂:ℚ)*
      ((k₀.factorial:ℚ)*k₁.factorial*k₂.factorial*k₃.factorial)=((J-2*r).factorial:ℚ):=by
    exact_mod_cast multinomial_spec mix
  have u:((V:ℚ)-1)/2=(V:ℚ)/2-1/2:=by ring
  have w:(2-(V:ℚ)-2*J)/2=1-(V:ℚ)/2-J:=by ring
  have v:((V:ℚ)+2*d+2*m)/2=(V:ℚ)/2+d+m:=by ring
  have v':(-2*(m:ℚ))/2= -(m:ℚ):=by ring
  unfold angular term core denom
  simp only [Entry.div_val,Entry.mul_val,Entry.lit_val,Entry.add_val,Entry.sub_val,
    N_phys,half_phys,one_phys,factorial_phys,rising_phys,UV,Int.cast_mul,Int.cast_natCast,
    Int.cast_pow,Int.cast_neg,Int.cast_one,ladder_cast,Int.cast_add,Int.cast_sub,Int.cast_ofNat,
    u,w,v,v']
  rw [←e];simp only [pow_add]
  field_simp (disch:=positivity)
  rw [←comb]
  ring

def isum (f:ℕ→ℤ) : ℕ→ℤ | 0=>0|n+1=>isum f n+f n
theorem isum_cast (f:ℕ→ℤ) (n:ℕ):((isum f n:ℤ):ℚ)=∑j∈Finset.range n,(f j:ℚ):=by
  induction n with
  | zero=>simp [isum]
  | succ n ih=>simp [isum,Finset.sum_range_succ,ih]

def shell (V:ℤ) (J d m r:ℕ):ℤ:=
  let M:=J-2*r
  isum (fun a=>isum (fun b=>isum (fun c=>term V J d m r a b c (M-a-b-c))
    (min m (M-a-b)+1)) (min m (M-a)+1)) (M+1)

theorem shell_spec {V:ℤ} {U:Entry} (p:ℚ) (UV:U.phys p=(V:ℚ)/2) (J d m r:ℕ) (hr:2*r≤J):
    (angularSum U J d m r).phys p=(shell V J d m r:ℚ)/denom J r := by
  unfold angularSum shell
  simp only [Entry.sum_val,isum_cast,Finset.sum_div]
  apply Finset.sum_congr rfl;intro a ha
  apply Finset.sum_congr rfl;intro b hb
  apply Finset.sum_congr rfl;intro c hc
  simp only [Finset.mem_range] at ha hb hc
  exact term_spec p UV J d m r a b c _ hr (by omega)

#print axioms shell_spec
end
end AdS4CFT3.MellinOddKKIntegerAngular
