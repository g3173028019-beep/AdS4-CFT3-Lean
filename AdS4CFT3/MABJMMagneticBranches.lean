import AdS4CFT3.MABJMMagneticAllScalars
/-! Complete inversion for the physically important two-equal-flux
family n1=n2=n, n3=1−2n. Derive the two algebraic branches from
the *same* flux map as the full-triangle existence theorem.
Distinct horizons need not have distinct entropy (branch one). -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set

def branch1Disc (n:ℝ):ℝ:=(1+n)*(1-3*n)
def branch2Disc (n:ℝ):ℝ:=(1+n)*(n-1/3)
def branch1plus (n:ℝ):ℝ:=(1-n+sqrt (branch1Disc n))/2
def branch1minus (n:ℝ):ℝ:=(1-n-sqrt (branch1Disc n))/2
def branch2plus (n:ℝ):ℝ:=(1-n+sqrt (branch2Disc n))/2
def branch2minus (n:ℝ):ℝ:=(1-n-sqrt (branch2Disc n))/2

theorem flux_pair_factor {a b c:ℝ}(h:simplex a b c):
    (nu a (ps a b c)=nu b (ps a b c)) ↔ a=b ∨ a*b=c^2:=by
  have p:=pair_pos h
  unfold nu
  rw [div_eq_div_iff p.ne' p.ne']
  have e:(a*(1-ps a b c-a)-b*(1-ps a b c-b))=(a-b)*(c^2-a*b):=by
    unfold ps
    nlinarith [congrArg (fun x:ℝ=>x*(a-b)*(1-c)) h.2.2.2,
      congrArg (fun x:ℝ=>x*(a-b)*c) h.2.2.2,h.2.2.2]
  constructor
  · intro h'
    have q:(a-b)*(c^2-a*b)=0:=by
      rw [←e]
      have z:=mul_right_cancel₀ p.ne' h'
      linarith
    rcases mul_eq_zero.mp q with q|q
    · exact Or.inl (sub_eq_zero.mp q)
    · exact Or.inr (sub_eq_zero.mp q).symm
  · rintro (rfl|h')
    · rfl
    · have z:(a-b)*(c^2-a*b)=0:=by rw [h',sub_self,mul_zero]
      rw [←e] at z
      linarith [congrArg (fun x:ℝ=>x*ps a b c) z]

theorem branch1_necessity {a b c n:ℝ}(h:simplex a b c)
    (hn:nu c (ps a b c)=1-2*n)(hprod:a*b=c^2):
    c=n ∧ n≤1/3 ∧ ((a=branch1plus n ∧ b=branch1minus n) ∨
      (a=branch1minus n ∧ b=branch1plus n)):=by
  have p:ps a b c=c:=by unfold ps;nlinarith [congrArg (fun x:ℝ=>x*c) h.2.2.2,hprod]
  rw [p] at hn
  unfold nu at hn
  field_simp [h.2.2.1.ne'] at hn
  have e:c=n:=by nlinarith
  have s:a+b=1-n:=by linarith [h.2.2.2,e]
  have prod:a*b=n^2:=by rw [←e];exact hprod
  have d:branch1Disc n=(a-b)^2:=by
    unfold branch1Disc
    nlinarith [congrArg (fun x:ℝ=>x^2) s,prod]
  have nn:0<n:=e ▸ h.2.2.1
  have bound:n≤1/3:=by
    have z:0≤(1+n)*(1-3*n):=by rw [←branch1Disc,d];positivity
    exact (by nlinarith [nonneg_of_mul_nonneg_right z (show 0<1+n by linarith)])
  refine ⟨e,bound,?_⟩
  unfold branch1plus branch1minus
  rw [d,sqrt_sq_eq_abs]
  rcases le_total b a with q|q
  · rw [abs_of_nonneg (sub_nonneg.mpr q)]
    left;constructor <;>linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr q)]
    right;constructor <;>linarith

theorem branch2_necessity {a b c n:ℝ}(h:simplex a b c)
    (hn:nu a (ps a b c)=n)(he:a=b):
    1/3≤n ∧ c=1-2*a ∧ (a=branch2plus n ∨ a=branch2minus n):=by
  subst b
  have cp:c=1-2*a:=by linarith [h.2.2.2]
  have ha:a≠0:=h.1.ne'
  have p:=pair_pos h
  unfold nu at hn
  have en: a*(1-ps a a c-a)=n*ps a a c:=(div_eq_iff p.ne').mp hn
  have pp:ps a a c=a*(2-3*a):=by unfold ps;rw [cp];ring
  rw [pp] at en
  have E:3*a^2+(3*n-3)*a+1-2*n=0:=by
    apply (mul_eq_zero.mp (show a*(3*a^2+(3*n-3)*a+1-2*n)=0 by nlinarith)).resolve_left ha
  have D:branch2Disc n=(2*a-(1-n))^2:=by unfold branch2Disc;nlinarith
  have nn:0<n:=by rw [←hn];exact (flux_simplex h).1
  have q:0≤(1+n)*(n-1/3):=by rw [←branch2Disc,D];positivity
  have nn2:1/3≤n:=by linarith [nonneg_of_mul_nonneg_right q (show 0<1+n by linarith)]
  refine ⟨nn2,cp,?_⟩
  unfold branch2plus branch2minus
  rw [D,sqrt_sq_eq_abs]
  rcases le_total (1-n) (2*a) with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)];left;ring
  · rw [abs_of_nonpos (sub_nonpos.mpr e)];right;ring

theorem branch1_entropy_equal {G g n a b:ℝ}(h:simplex a b n)(hab:a*b=n^2):
    magneticEntropy G g 1 a b n=π*sqrt n*(1-n)/(2*G*g^2):=by
  have p:ps a b n=n:=by unfold ps;nlinarith [congrArg (fun x:ℝ=>x*n) h.2.2.2,hab]
  unfold magneticEntropy horizonH2 rootProd
  rw [p,hab,show n^2*n=n^2*n by rfl,sqrt_mul (sq_nonneg n),sqrt_sq h.2.2.1.le]
  field_simp [h.2.2.1.ne']

#print axioms flux_pair_factor
#print axioms branch1_necessity
#print axioms branch2_necessity
#print axioms branch1_entropy_equal
end AdS4CFT3.MABJM.Magnetic
