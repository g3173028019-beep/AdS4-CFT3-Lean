import AdS4CFT3.MellinOddKKBulkCut
/-! # Even branch of the same five bulk R⁴ vertices: double poles, not OPE input

For p=2b+2 the two radial Gamma poles can coincide. When one Gamma is
regular the log coefficient is exactly zero, including the small-charge
low shells. Both cases are taken as actual punctured complex limits.
The shared quartic polynomial arises from their finite recurrence. -/
namespace AdS4CFT3.MellinEvenKKSource
open Real Finset Filter MeasureTheory BarnesFirst MellinOddKKSource MellinEvenKKR4Physical
open scoped Topology
noncomputable section
def h (b m:ℕ):ℝ:=ch b/2+m
def w (k:ℝ)(b:ℕ):ℝ:=64/3*C₄ k*((ch b)^2-1)/Gamma (ch b/2)
def sgn (b:ℕ):ℝ:=(-1)^(b+1)
/-- Residue of Γ(z+j-v), zero for a regular Gamma argument. -/
def res (v j:ℕ):ℝ:=if j ≤ v then (-1)^(v-j)/((v-j).factorial:ℝ) else 0
theorem jump (v j:ℕ):res v (j+1)=((j:ℝ)-v)*res v j:=by
  by_cases h:j<v
  · have eq:v-j=(v-(j+1))+1:=by omega
    simp only [res,if_pos (show j+1≤v by omega),if_pos h.le]
    rw [eq,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,Nat.cast_sub (show j+1≤v by omega),Nat.cast_add_one]
    rw [show (v:ℝ)-(j+1)+1=v-j by ring]
    field_simp [(show (v:ℝ)-j≠0 by exact (sub_pos.mpr (by exact_mod_cast h)).ne')] <;>ring
  · by_cases e:j=v
    · subst j;simp [res]
    · simp [res,show ¬j+1≤v by omega,show ¬j≤v by omega]
theorem rise (v j:ℕ):res v j=rising j (-(v:ℝ))*((-1)^v/(v.factorial:ℝ)):=by
  induction j with
  | zero=>simp [res,rising]
  | succ j ih=>rw [jump,ih,rising];ring
def rad (b m j:ℕ):ℝ:= -((-1)^m/(m.factorial:ℝ))*res (b+m) j
theorem double_pole (b m j:ℕ):
    Tendsto (fun z:ℂ=>z^2*Complex.Gamma (z-m)*Complex.Gamma (z+j-(b+m:ℕ)))
      (𝓝[≠] 0) (𝓝 (-(rad b m j:ℝ):ℂ)):=by
  by_cases h':j ≤ b+m
  · have a:=(MellinEvenKKPole.primary m).mul (MellinEvenKKPole.primary (b+m-j))
    have e (z:ℂ):z-((b+m-j:ℕ):ℂ)=z+j-((b+m:ℕ):ℂ):=by rw [Nat.cast_sub h'];ring
    simp only [e] at a
    have t:-(rad b m j:ℝ)=((-1)^m/(m.factorial:ℝ))*((-1)^(b+m-j)/((b+m-j).factorial:ℝ)):=by simp [rad,res,h']
    rw [←Complex.ofReal_neg,t];push_cast
    apply a.congr';filter_upwards with z;push_cast;ring
  · have p:0<(j:ℝ)-((b+m:ℕ):ℝ):=by exact sub_pos.mpr (by exact_mod_cast Nat.lt_of_not_ge h')
    have hd:∀n:ℕ,((j:ℂ)-((b+m:ℕ):ℂ))≠-n:=by
      intro n e;have u:(j:ℝ)-((b+m:ℕ):ℝ)= -(n:ℝ):=by exact_mod_cast e
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have c:ContinuousAt (fun z:ℂ=>Complex.Gamma (z+j-((b+m:ℕ):ℂ))) 0:=by
      apply ContinuousAt.comp (g:=Complex.Gamma) (f:=fun z:ℂ=>z+j-((b+m:ℕ):ℂ))
      · simpa only [zero_add] using Complex.continuousAt_Gamma _ hd
      · fun_prop
    have hz:Tendsto (fun z:ℂ=>z) (𝓝[≠] 0) (𝓝 0):=tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have u:=(hz.mul (MellinEvenKKPole.primary m)).mul (c.continuousWithinAt.tendsto (s:={0}ᶜ))
    simp only [zero_mul] at u;simp only [rad,res,if_neg h',mul_zero,neg_zero,Complex.ofReal_zero]
    apply u.congr';filter_upwards with z;ring
theorem log_pole (b m j:ℕ)(L:ℂ):
    Tendsto (fun z:ℂ=>z*Complex.Gamma (z-m)*Complex.Gamma (z+j-(b+m:ℕ))*(Complex.exp (-z*L)-1))
      (𝓝[≠] 0) (𝓝 ((rad b m j:ℝ)*L)):=by
  have d:HasDerivAt (fun z:ℂ=>Complex.exp (-z*L)) (-L) 0:=by
    simpa using (((hasDerivAt_id (0:ℂ)).neg.mul_const L).cexp)
  have s:=hasDerivAt_iff_tendsto_slope.mp d
  simp only [slope_fun_def_field,neg_zero,zero_mul,Complex.exp_zero,sub_zero] at s
  have u:=(double_pole b m j).mul s
  simp only [Complex.ofReal_neg,neg_mul_neg] at u
  apply u.congr';filter_upwards [self_mem_nhdsWithin] with z hz
  change z^2*Complex.Gamma (z-m)*Complex.Gamma (z+j-(b+m:ℕ))*((Complex.exp (-z*L)-1)/z)=_
  field_simp [(show z≠0 from hz)] <;>ring
def line (b m n:ℕ):ℝ→ℂ:=P (h b m/2) (h b m/2) (h b m/2+n) (h b m/2)
def angular (b m n:ℕ):ℝ:=Gamma (h b m+n)^2*Gamma (h b m)^2/(Gamma (2*h b m+n)*(n.factorial:ℝ))
theorem ang (b m n:ℕ):Integrable (line b m n) ∧ BarnesFirst.B (line b m n)/(n.factorial:ℂ)=(angular b m n:ℂ):=by
  have h':0<h b m/2:=by unfold h ch;positivity
  have k:0<h b m/2+n:=by positivity
  refine ⟨BarnesFirst.integrable h' h' k h',?_⟩
  unfold line angular;rw [barnes h' h' k h'];unfold BarnesFirst.val
  rw [show h b m/2+(h b m/2+n)=h b m+n by ring,show h b m/2+h b m/2=h b m by ring,
    show h b m+(h b m/2+n)+h b m/2=2*h b m+n by ring];push_cast;ring
def logRow (k:ℝ)(b m n:ℕ):ℂ:=(w k b:ℂ)*∑j:Fin 5,(c (ch b) j:ℂ)*(rad b m j.val:ℂ)*
    (BarnesFirst.B (line b m n)/(n.factorial:ℂ))
theorem direct (k:ℝ)(b m n:ℕ):logRow k b m n=(w k b*sgn b/(m.factorial*Gamma (h b m))*
    polynomial (ch b) m*angular b m n:ℝ):=by
  have sign: -((-1:ℝ)^m)*(-1)^(b+m)=sgn b:=by
    unfold sgn;rw [pow_add,pow_succ,show -((-1:ℝ)^m)*((-1)^b*(-1)^m)= -((-1)^b)*((-1)^m)^2 by ring,
      pow_right_comm];norm_num
  have eq:Gamma (h b m)=((b+m).factorial:ℝ):=by apply MellinEvenKKR4Physical.gf (b+m);unfold h ch;push_cast;ring
  have e (j:Fin 5):(c (ch b) j:ℂ)*(rad b m j.val:ℂ)*(BarnesFirst.B (line b m n)/(n.factorial:ℂ))=
      ((sgn b/(m.factorial*Gamma (h b m))*angular b m n:ℝ):ℂ)*(c (ch b) j*rising j.val (1-ch b/2-m):ℝ):=by
    rw [(ang b m n).2];norm_cast
    rw [rad,rise,eq,←sign,show 1-ch b/2-m= -((b+m:ℕ):ℝ) by unfold ch;push_cast;ring];ring
  unfold logRow;simp_rw [e];rw [←mul_sum,←Complex.ofReal_sum,cancel];push_cast;ring
#print axioms log_pole
#print axioms direct
end
end AdS4CFT3.MellinEvenKKSource
