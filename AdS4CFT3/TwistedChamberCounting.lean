import AdS4CFT3.TwistedChamberInjective
import AdS4CFT3.TwistedSaddleCount
/-! # An unconditional entropy bound for the actual chamber Bethe vacua
Integer log branches lie in a finite window because the microscopic principal
arguments are bounded with a fixed sign. Global secant injectivity gives at
most one ordered solution per integer branch. Dividing the free Weyl action
gives exp(O_k(N)) inequivalent separated vacua without algebraic Bézout
and without assuming their isolation, simplicity, or saddle dominance. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber
open Complex Finset Set
def chart {N:ℕ}(w:Point N):Prop:=∀u,|(w u).im|≤2*Real.pi
theorem L_im {a:ℂ}(ha:InStrip a):-(4*Real.pi)≤(L a).im ∧ (L a).im≤0:=by
  have hp:=inside ha
  have neg:(1-I*Complex.exp a).im<0:=by simpa [Complex.mul_im] using neg_lt_zero.mpr hp
  have pos:0≤(1+I*Complex.exp a).im:=by simpa [Complex.mul_im] using hp.le
  have q:=Complex.arg_neg_iff.mpr neg
  have s:=Complex.arg_nonneg_iff.mpr pos
  have m:=Complex.neg_pi_lt_arg (1-I*Complex.exp a);have M:=Complex.arg_le_pi (1+I*Complex.exp a)
  simp only [L,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero,Complex.sub_im,Complex.log_im]
  constructor <;>linarith
theorem log_window {N k:ℕ}{w:Point N}(hw:chamber w)(c:chart w)(u:Cartan N):
    -((2*N+k:ℕ):ℝ)*(2*Real.pi)≤(logged k w u).im ∧ (logged k w u).im≤(k:ℝ)*(2*Real.pi):=by
  have h(i j:Fin N):-(4*Real.pi)≤(L (dif w i j)).im ∧ (L (dif w i j)).im≤0:=L_im (hw i j)
  have sums (f:Fin N→ℂ)(e:∀j,-(4*Real.pi)≤(f j).im ∧ (f j).im≤0):
      -(4*Real.pi)*N≤(∑j,f j).im ∧ (∑j,f j).im≤0:=by
    rw [Complex.im_sum];constructor
    · have u:=sum_le_sum (s:=univ) (fun j _=>(e j).1)
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using u
    · exact sum_nonpos (fun j _=>(e j).2)
  have hk:0≤(k:ℝ):=Nat.cast_nonneg _
  have l:=mul_le_mul_of_nonneg_left (abs_le.mp (c u)).1 hk
  have b:=mul_le_mul_of_nonneg_left (abs_le.mp (c u)).2 hk
  cases u with
  | inl i=>
    have v:=sums (fun j=>L (dif w i j)) (h i)
    simp only [logged,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    push_cast;constructor <;>nlinarith [v.1,v.2]
  | inr j=>
    have v:=sums (fun i=>L (dif w i j)) (fun i=>h i j)
    simp only [logged,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    push_cast;constructor <;>nlinarith [v.1,v.2]
theorem labels_bounded {N k:ℕ}{w:Point N}{n:Cartan N→ℤ}(hw:chamber w)(c:chart w)(hn:label k w n)(u:Cartan N):
    -((2*N+k:ℕ):ℤ)≤n u ∧ n u≤k:=by
  have L:=log_window (k:=k) hw c u;rw [hn u] at L
  have H:(((n u:ℤ):ℂ)*(2*(Real.pi:ℂ)*I)).im=(n u:ℝ)*(2*Real.pi):=by simp [Complex.mul_im,Complex.mul_re] <;>ring
  rw [H] at L;have hp:0<2*Real.pi:=by positivity
  exact ⟨by exact_mod_cast (le_of_mul_le_mul_right L.1 hp),by exact_mod_cast (le_of_mul_le_mul_right L.2 hp)⟩
theorem chamber_act {N:ℕ}{w:Point N}(hw:chamber w)(g:Weyl N):chamber (act g w):=by
  intro i j;exact hw (g.1 i) (g.2 j)
theorem logged_act {N:ℕ}(k:ℝ)(w:Point N)(g:Weyl N)(u:Cartan N):logged k (act g w) u=logged k w (wCoord g u):=by
  cases u with
  | inl i=>
    change k*w (low (g.1 i))+(∑j,L (dif w (g.1 i) (g.2 j)))=k*w (low (g.1 i))+(∑j,L (dif w (g.1 i) j))
    rw [Equiv.sum_comp g.2 (fun j=>L (dif w (g.1 i) j))]
  | inr j=>
    change k*w (high (g.2 j))+(∑i,L (dif w (g.1 i) (g.2 j)))=k*w (high (g.2 j))+(∑i,L (dif w i (g.2 j)))
    rw [Equiv.sum_comp g.1 (fun i=>L (dif w i (g.2 j)))]
theorem label_act {N k:ℕ}{w:Point N}{n:Cartan N→ℤ}(hn:label k w n)(g:Weyl N):
    label k (act g w) (n∘wCoord g):=by intro u;rw [logged_act,hn];rfl
theorem unconditional_count {N k:ℕ}(hk:0<k){α:Type*}[Fintype α](w:α→Point N)
    (hw:∀a,chamber (w a))(c:∀a,chart (w a))(sol:∀a,hol (w a)∈solutionSet N k)(sep:∀a,separated (w a))
    (different:∀a b,∀g h:Weyl N,act g (w a)=act h (w b)→a=b):
    Fintype.card α*N.factorial^2≤(2*N+(2*k+1))^(2*N):=by
  classical
  choose n hn using fun a=>(exponentiation_iff k (hw a)).mp (sol a)
  have b (a)(u): -((2*N+k:ℕ):ℤ)≤n a u ∧ n a u≤k:=labels_bounded (hw a) (c a) (hn a) u
  let code (a:α)(u:Cartan N):Fin (2*N+(2*k+1)):=⟨(n a u+(2*N+k:ℕ)).toNat,by obtain ⟨m,M⟩:=b a u;omega⟩
  let C:α×Weyl N→Cartan N→Fin (2*N+(2*k+1)):=fun t=>code t.1∘wCoord t.2
  have inj:Function.Injective C:=by
    rintro ⟨a,g⟩ ⟨b',h⟩ E
    have labs:(n a∘wCoord g)=(n b'∘wCoord h):=by
      funext u;have e:=congrArg Fin.val (congrFun E u)
      change (n a (wCoord g u)+(2*N+k:ℕ)).toNat=(n b' (wCoord h u)+(2*N+k:ℕ)).toNat at e
      change n a (wCoord g u)=n b' (wCoord h u)
      obtain ⟨p,_⟩:=b a (wCoord g u);obtain ⟨s,_⟩:=b b' (wCoord h u);omega
    have la:=label_act (hn a) g;rw [labs] at la
    have eq:=unique_with_label hk (chamber_act (hw a) g) (chamber_act (hw b') h) la (label_act (hn b') h)
    have ab:=different a b' g h eq;subst b';rw [weyl_free (sep a) eq]
  have E:=Fintype.card_le_of_injective C inj
  simpa only [Fintype.card_prod,Weyl,Fintype.card_perm,Fintype.card_fin,Fintype.card_fun,Cartan,Fintype.card_sum,pow_two,two_mul] using E
theorem unconditional_entropy {N k:ℕ}(hN:0<N)(hk:0<k){α:Type*}[Fintype α](w:α→Point N)
    (hw:∀a,chamber (w a))(c:∀a,chart (w a))(sol:∀a,hol (w a)∈solutionSet N k)(sep:∀a,separated (w a))
    (different:∀a b,∀g h:Weyl N,act g (w a)=act h (w b)→a=b):
    (Fintype.card α:ℝ)≤Real.exp (entropicCost (2*k+1)*N):=
  exp_count hN (unconditional_count hk w hw c sol sep different)
#print axioms unconditional_entropy
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber
