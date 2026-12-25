import AdS4CFT3.TwistedChamberReflection
import AdS4CFT3.TwistedPairedTrial
/-! # A branch criterion forcing positivity of actual finite Bethe saddles
Gauge exchange plus complex conjugation shifts the row integers by k−N.
If paired labels sum to k−N, chamber uniqueness forces conjugate holonomies.
The phase of the original genus-three summand is then fixed by the equations,
rather than assuming a conjugation-invariant solution. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Finset Set
def reflect {N:ℕ}(w:Point N)(u:Cartan N):ℂ:=bar (w (exch N u))+period
def opposite {N:ℕ}(k:ℕ)(n:Cartan N→ℤ)(u:Cartan N):ℤ:=(k:ℤ)-N-n (exch N u)
theorem dif_reflect {N:ℕ}(w:Point N)(i j:Fin N):dif (reflect w) i j=flip (dif w j i):=by
  change bar (w (low j))+period-(bar (w (high i))+period)= -bar (w (high i)-w (low j))
  unfold bar;rw [map_sub];ring
theorem reflect_chamber {N:ℕ}{w:Point N}(h:chamber w):chamber (reflect w):=by
  intro i j;rw [dif_reflect];exact flip_strip (h j i)
private theorem summa {N:ℕ}(k:ℕ)(z:ℂ)(v u:Fin N→ℂ)(H:∀i,u i=bar (v i)-period):
    (k:ℂ)*(bar z+period)+(∑i,u i)=bar ((k:ℂ)*z+∑i,v i)+((k:ℂ)-(N:ℂ))*period:=by
  rw [sum_congr rfl (fun i _=>H i)]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,bar,map_add,map_mul,map_natCast,map_sum];ring
attribute [local irreducible] L dif period in
theorem logged_reflect {N:ℕ}(k:ℕ){w:Point N}(h:chamber w)(u:Cartan N):
    logged k (reflect w) u=bar (logged k w (exch N u))+((k:ℂ)-(N:ℂ))*period:=by
  have e(i j:Fin N):L (dif (reflect w) i j)=bar (L (dif w j i))-period:=by rw [dif_reflect,L_flip (h j i)]
  cases u with
  | inl i=>exact summa k (w (high i)) (fun j=>L (dif w j i)) (fun j=>L (dif (reflect w) i j)) (e i)
  | inr j=>exact summa k (w (low j)) (fun i=>L (dif w j i)) (fun i=>L (dif (reflect w) i j)) (fun i=>e i j)
theorem label_reflect {N k:ℕ}{n:Cartan N→ℤ}{w:Point N}(h:chamber w)(hn:label k w n):label k (reflect w) (opposite k n):=by
  intro u;rw [logged_reflect k h u,hn];unfold bar period opposite
  simp only [map_mul,map_intCast,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Int.cast_sub,Int.cast_natCast];ring
def complementary {N:ℕ}(k:ℕ)(n:Cartan N→ℤ):Prop:=∀i,n (low i)+n (high i)=(k:ℤ)-N
theorem forced_pairing {N k:ℕ}(hk:0<k){n:Cartan N→ℤ}{w:Point N}(h:chamber w)(hn:label k w n)(C:complementary k n):
    hol w=paired (fun i=>hol w (low i)):=by
  have e:opposite k n=n:=by
    funext u;cases u with
    | inl i=>change (k:ℤ)-N-n (high i)=n (low i);linarith [C i]
    | inr i=>change (k:ℤ)-N-n (low i)=n (high i);linarith [C i]
  have H:=label_reflect h hn;rw [e] at H
  have f:=unique_with_label hk h (reflect_chamber h) hn H
  funext u;cases u with
  | inl i=>rfl
  | inr i=>
    have Q:=congrFun f (high i)
    change w (high i)=starRingEnd ℂ (w (low i))+period at Q
    change Complex.exp (w (high i))=starRingEnd ℂ (Complex.exp (w (low i)))
    rw [Q,Complex.exp_add,period,Complex.exp_two_pi_mul_I,mul_one,Complex.exp_conj]
theorem complementary_nonnegative {N k:ℕ}(hk:0<k){n:Cartan N→ℤ}{w:Point N}(h:chamber w)(hn:label k w n)(C:complementary k n):
    handleAt k (hol w)=(‖amplitude k (fun i=>hol w (low i))‖^2:ℝ):=by
  conv_lhs=>rw [forced_pairing hk h hn C]
  exact paired_nonnegative _ _ (fun i=>Complex.exp_ne_zero _)
theorem complementary_no_cancellation {α:Type*}{N k:ℕ}(hk:0<k)(s:Finset α)(w:α→Point N)(n:α→Cartan N→ℤ)
    (hw:∀a∈s,chamber (w a))(hn:∀a∈s,label k (w a) (n a))(C:∀a∈s,complementary k (n a)):
    ‖∑a∈s,handleAt k (hol (w a))‖=∑a∈s,‖handleAt k (hol (w a))‖:=by
  have pp (a)(ha:a∈s):handleAt k (hol (w a))=handleAt k (paired (fun i=>hol (w a) (low i))):=
    congrArg (handleAt k) (forced_pairing hk (hw a ha) (hn a ha) (C a ha))
  rw [sum_congr rfl pp,no_cancellation k s (fun a i=>hol (w a) (low i)) (fun a _ i=>Complex.exp_ne_zero _)]
  exact sum_congr rfl (fun a ha=>congrArg norm (pp a ha).symm)
#print axioms forced_pairing
#print axioms complementary_no_cancellation
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber
