import AdS4CFT3.HorizonIncomingSelect
import AdS4CFT3.HorizonBoundaryPaths
/-! # Neutral AdS₄ boundary energy-density pole-skipping: intrinsic two-path ambiguity
The charged horizon result by itself was not used as a boundary proof.
On each of these neutral approaching curves, *all* regular nonzero-UV
solutions of the standard longitudinal master determine the same Green
value. Any dictionary using that value fails to admit a joint limit at
(K,s)=(−3,3/2). This need not be read as a proof of analytic pole and
zero curves throughout a full complex neighborhood. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace AdS4CFT3.Planar.Hor.PoleSkipping
open Master Incoming SoundK Paths
def Value(K s g:ℝ):Prop:=∃Y P B:ℝ→ℝ,Regular K s Y P B ∧
    (Y 0≠0 ∨ P 0≠0) ∧ g=response K s (Y 0) (P 0)
lemma U1:Tendsto (id:ℝ→ℝ) (𝓝[<]1) (𝓝 1):=nhdsWithin_le_nhds
lemma wr_limit{K s:ℝ}{Y P B Z Q C:ℝ→ℝ}(a:Regular K s Y P B)(b:Regular K s Z Q C):
    Tendsto (wr Y P Z Q) (𝓝[<]1) (𝓝 (P 1*Z 1-Q 1*Y 1)):=(a.p1.mul b.y1).sub (b.p1.mul a.y1)
lemma ordinary{K s:ℝ}{Y P B Z Q C:ℝ→ℝ}(k:K< -3)(sh:0<s)
    (a:Regular K s Y P B)(b:Regular K s Z Q C):
    wr Y P Z Q 0=0:=by
  have d(x:ℝ)(h:x∈Ico (0:ℝ) 1):den K x≠0:=by unfold den;linarith [h.2]
  apply wronskian_zero sh a.toEquation b.toEquation d _ (by norm_num)
  have q:den K 1≠0:=by unfold den;linarith
  have c:ContinuousAt (fun u=>ff u/(den K u)^2) 1:=by
    have a:Continuous ff:=by unfold ff;fun_prop
    have b:Continuous (fun u=>den K u^2):=by unfold den;fun_prop
    have bn:(fun u=>den K u^2) 1≠0:=pow_ne_zero 2 q
    exact a.continuousAt.div b.continuousAt bn
  have t:Tendsto (fun u=>ff u/(den K u)^2) (𝓝[<]1) (𝓝 0):=by simpa [ff] using c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  change Tendsto (fun u=>ff u/(den K u)^2*wr Y P Z Q u) _ _
  simpa only [zero_mul] using t.mul (wr_limit a b)
lemma vertical_wr{s:ℝ}{Y P B Z Q C:ℝ→ℝ}(h:Paths.star<s)
    (a:Regular (-3) s Y P B)(b:Regular (-3) s Z Q C):
    wr Y P Z Q 0=0:=by
  have st:s≠3/2:=ne_of_gt h
  have sy:Y 1=0:=forced_zero st (horizon a)
  have sz:Z 1=0:=forced_zero st (horizon b)
  have yq:Tendsto (fun u=>Y u/(1-u)) (𝓝[<]1) (𝓝 (-P 1)):=by simpa only [sy,sub_zero] using a.linear
  have zq:Tendsto (fun u=>Z u/(1-u)) (𝓝[<]1) (𝓝 (-Q 1)):=by simpa only [sz,sub_zero] using b.linear
  have d(x:ℝ)(hx:x∈Ico (0:ℝ) 1):den (-3) x≠0:=by unfold den;linarith [hx.2]
  apply wronskian_zero (lt_trans (by norm_num [Paths.star]) h) a.toEquation b.toEquation d _ (by norm_num)
  have c:Continuous (fun u:ℝ=>gg u/9):=by unfold gg;fun_prop
  have l:=((c.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul ((a.p1.mul zq).sub (b.p1.mul yq))
  have zero:gg 1/9*(P 1*(-Q 1)-Q 1*(-P 1))=0:=by ring
  rw [zero] at l
  apply l.congr';filter_upwards [left_dom] with u hu
  unfold scaled wr;rw [factor];unfold den
  rw [show -3+3*u= -3*(1-u) by ring,mul_pow]
  field_simp [(sub_pos.mpr hu.2).ne'] <;> ring
lemma algebraic_branch{K g:ℝ}(k:K< -3):
    Value K (K^2/6) g ↔ g= -6:=by
  have k0:K≠0:=by linarith
  have h:0<K^2/6:=by positivity
  constructor
  · rintro ⟨Y,P,B,r,n,eq⟩
    have w:=ordinary k h r (constantRegular K)
    have p:P 0=0:=by simpa [wr] using w
    have z:Y 0≠0:=n.resolve_right (by simp [p])
    rw [eq,p];unfold response;field_simp [k0,z] <;> ring
  · rintro rfl;exact ⟨_,_,_,constantRegular K,Or.inl one_ne_zero,(algebraic_value k0).symm⟩
lemma ratio{K s x p a b:ℝ}(ha:a≠0)(n:x≠0 ∨ p≠0)(w:p*a-b*x=0):
    response K s x p=response K s a b:=by
  have z:x≠0:=by rintro rfl;simp [ha] at w;exact n.elim (fun h=>h rfl) (fun h=>h w)
  let c:=x/a
  have cn:c≠0:=div_ne_zero z ha
  have px:p=c*b:=by unfold c;field_simp [ha];linear_combination w
  have xx:x=c*a:=by unfold c;field_simp
  rw[px];nth_rw 1 [xx];unfold response
  rw [show c*b-s*(c*a)=c*(b-s*a) by ring,show K^2*(c*a)=c*(K^2*a) by ring,mul_div_mul_left _ _ cn]
lemma vertical_branch{s g:ℝ}(h:Paths.star<s)(nz:psi s 0≠0):
    Value (-3) s g ↔ g=vertical s:=by
  have hs:=low.trans h.le
  constructor
  · rintro ⟨Y,P,B,r,n,eq⟩
    rw [eq];exact ratio nz n (vertical_wr h r (verticalRegular hs))
  · rintro rfl;exact ⟨_,_,_,verticalRegular hs,Or.inl nz,rfl⟩
/-- Intrinsic retarded prescription on the two curves, with existence and
uniqueness proved above. The quantification allows any values away from
these curves and any assignment at the special point. -/
theorem boundary_ambiguity(g:ℝ×ℝ→ℝ)
  (A:∀ᶠ e:ℝ in 𝓝[>]0,Value (pathA e).1 (pathA e).2 (g (pathA e)))
  (B:∀ᶠ e:ℝ in 𝓝[>]0,Value (pathB e).1 (pathB e).2 (g (pathB e))):
  ¬∃L:ℝ,Tendsto g (𝓝[≠]((-3,Paths.star):ℝ×ℝ)) (𝓝 L):=by
  apply incompatible
  · filter_upwards [A,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he hp
    have k: -3-e < -3:=by change 0<e at hp;linarith
    rw [algebraic_value (by linarith)];exact (algebraic_branch k).mp he
  · have nz:psi Paths.star 0≠0:=by rw [UV.1];exact div_ne_zero total_pos.ne' (Real.exp_pos _).ne'
    have c:ContinuousAt (fun e:ℝ=>psi (Paths.star+e) 0) 0:=by
      have cy:ContinuousAt (fun s:ℝ=>psi s 0) Paths.star:=by simpa [psi] using boundary_cont above
      have ce:ContinuousAt (fun e:ℝ=>Paths.star+e) 0:=by fun_prop
      have h:ContinuousAt (fun s:ℝ=>psi s 0) (Paths.star+(0:ℝ)):=by simpa using cy
      exact h.comp (f:=fun e:ℝ=>Paths.star+e) ce
    have n:∀ᶠ e:ℝ in 𝓝[>]0,psi (Paths.star+e) 0≠0:=(c.eventually_ne (by simpa using nz)).filter_mono nhdsWithin_le_nhds
    filter_upwards [B,n,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he hy hp
    exact (vertical_branch (by change 0<e at hp;linarith) hy).mp he
end AdS4CFT3.Planar.Hor.PoleSkipping
