import AdS4CFT3.MellinTree

/-! # Residue of the complete all-channel N=8 tree amplitude
The regulator/contact and crossed channels are proved regular locally. -/
namespace AdS4CFT3.MellinTreePole
open MellinScalarTower MellinPole MellinWeights MellinSpin MellinTree Filter Set
open scoped Topology
noncomputable section

theorem avoid (P:ℕ→Prop) {s:ℂ} (h:∀m,P m→s≠p m) : ∀ᶠ z in 𝓝 s,∀m,P m→z≠p m :=by
  classical
  obtain ⟨N,hN⟩:=exists_nat_gt (‖s‖+1)
  have finite (I:Finset ℕ) : ∀ᶠ z in 𝓝 s,∀m∈I,P m→z≠p m :=by
    induction I using Finset.induction_on with
    | empty=>simp
    | insert a I ha ih=>
      by_cases hv:P a
      · filter_upwards [ih,eventually_ne_nhds (h a hv)] with z hz he m hm hp
        rcases Finset.mem_insert.mp hm with rfl|hg
        · exact he
        · exact hz _ hg hp
      · filter_upwards [ih] with z hz m hm hp
        rcases Finset.mem_insert.mp hm with rfl|hg
        · exact (hv hp).elim
        · exact hz _ hg hp
  filter_upwards [finite (Finset.range N),Metric.ball_mem_nhds s (show (0:ℝ)<1 by norm_num)] with z hf hb m hp
  by_cases hm:m<N
  · exact hf _ (Finset.mem_range.mpr hm) hp
  · intro he
    have hr:=norm_sub_norm_le z s
    rw [Metric.mem_ball,dist_eq_norm] at hb
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pole_pos m)] at hr
    have hn : (N:ℝ)≤m:=by exact_mod_cast Nat.le_of_not_gt hm
    rw [he] at hb;unfold pole at hr;linarith

theorem near {s:ℂ} (h:Regular s) : ∀ᶠ z in 𝓝 s,Regular z:=by
  simpa only [Regular,true_implies] using avoid (fun _=>True) (fun m _=>h m)
theorem puncture (n:ℕ) : ∀ᶠ z in 𝓝[≠] (p n),Regular z :=by
  have h:=avoid (s:=p n) (fun m=>m≠n) (fun m h he=>h ((same _ _).mp he.symm))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz he m
  by_cases hm:m=n
  · subst m;exact he
  · exact hz _ hm

def resColor (n:ℕ) (w x y z:ℂ) := (weight n:ℂ)*(scalarColor x y z+vectorColor x y z*w/p n+
  x^2*(2*w^2+1-4*(n:ℂ)^2)/(p n*(p n+2)))
theorem coefficient (n:ℕ) (w x y z:ℂ) : D (p n) w x y z*(weight n:ℂ)=resColor n w x y z :=by
  rw [D,A,onShell,resColor];ring

theorem dcont {s w:ℂ→ℂ} {c:ℂ} (hs:ContinuousAt s c) (hw:ContinuousAt w c)
    (h:s c≠0) (h':s c+2≠0) (x y z:ℂ) : ContinuousAt (fun v=>D (s v) (w v) x y z) c :=by
  unfold D A N
  fun_prop (disch:=first | exact h | exact h' | exact mul_ne_zero h h')
theorem hcont {s w:ℂ→ℂ} {c:ℂ} (hs:ContinuousAt s c) (hw:ContinuousAt w c)
    (h:s c≠0) (h':s c+2≠0) (x y z:ℂ) : ContinuousAt (fun v=>H (s v) (w v) x y z) c :=by
  unfold H B C
  fun_prop (disch:=first | exact h | exact h')
theorem ccont {s t u:ℂ→ℂ} {c:ℂ} (hs:ContinuousAt s c) (ht:ContinuousAt t c) (hu:ContinuousAt u c)
    (l x y z:ℂ) : ContinuousAt (fun v=>contact l (s v) (t v) (u v) x y z) c :=by
  unfold contact;fun_prop

def u (t s:ℂ):=4-s-t
def d (l t x y z s:ℂ):=l*D s (t-u t s) x y z
def q (l t x y z s:ℂ):=l*(H s (t-u t s) x y z+D t (s-u t s) z y x*F t+H t (s-u t s) z y x+
    D (u t s) (t-s) y x z*F (u t s)+H (u t s) (t-s) y x z)+contact l s t (u t s) x y z
theorem ucont (t c:ℂ):ContinuousAt (u t) c:=by unfold u;fun_prop
theorem polene (c:ℂ) (h:c≠0) (h':c+2≠0) : ∀ᶠ s in 𝓝 c,s≠0 ∧ s+2≠0 :=by
  have h₂:c≠ -2:=by intro he;apply h';rw [he];ring
  filter_upwards [eventually_ne_nhds h,eventually_ne_nhds h₂] with s hs h'
  exact ⟨hs,by intro he;apply h';linear_combination he⟩
theorem localeq (n:ℕ) (l t x y z:ℂ) (rt:Regular t) (ht:t≠0) (ht':t+2≠0)
    (ru:Regular (u t (p n))) (hu:u t (p n)≠0) (hu':u t (p n)+2≠0) :
    ∀ᶠ s in 𝓝[≠] p n,amplitude l s t (u t s) x y z=d l t x y z s*F s+q l t x y z s :=by
  have Hs: ∀ᶠ s in 𝓝[≠] p n,s≠0 ∧ s+2≠0 :=(polene _ (pn n) (pn' n)).filter_mono nhdsWithin_le_nhds
  have Hu:=((ucont t (p n)).tendsto.mono_left (nhdsWithin_le_nhds (s:={(p n)}ᶜ))).eventually
    ((near ru).and (polene _ hu hu'))
  filter_upwards [Hs,Hu,puncture n] with s hs hU rs
  rw [all_channels hs.1 hs.2 rs ht ht' rt hU.2.1 hU.2.2 hU.1];unfold d q;ring

theorem dcon (n:ℕ) (l t x y z:ℂ) : ContinuousAt (d l t x y z) (p n):=by
  let idc:ContinuousAt (fun v:ℂ=>v) (p n):=continuousAt_id
  let tc:ContinuousAt (fun _:ℂ=>t) (p n):=continuousAt_const
  exact continuousAt_const.mul (dcont idc (tc.sub (ucont t _)) (pn n) (pn' n) x y z)

theorem qcon (n:ℕ) (l t x y z:ℂ) (ht:t≠0) (ht':t+2≠0)
    (ru:Regular (u t (p n))) (hu:u t (p n)≠0) (hu':u t (p n)+2≠0) :
    ContinuousAt (q l t x y z) (p n):=by
  have uc:=ucont t (p n)
  have fu : ContinuousAt F (u t (p n)):=(F_holomorphic ru).continuousAt
  have ff : ContinuousAt (F ∘ u t) (p n):=fu.comp uc
  have idc:ContinuousAt (fun v:ℂ=>v) (p n):=continuousAt_id
  have tc:ContinuousAt (fun _:ℂ=>t) (p n):=continuousAt_const
  have q₁:=hcont idc (tc.sub uc) (pn n) (pn' n) x y z
  have q₂:=dcont tc (idc.sub uc) ht ht' z y x
  have q₃:=hcont tc (idc.sub uc) ht ht' z y x
  have q₄:=dcont uc (tc.sub idc) hu hu' y x z
  have q₅:=hcont uc (tc.sub idc) hu hu' y x z
  exact (continuousAt_const.mul ((((q₁.add (q₂.mul (continuousAt_const (y:=F t)))).add q₃).add (q₄.mul ff)).add q₅)).add (ccont idc tc uc l x y z)

theorem productLimit {a r:ℂ} (A D F Q:ℂ→ℂ) (hd:ContinuousAt D a) (hq:ContinuousAt Q a)
    (h:Tendsto (fun s=>(s-a)*F s) (𝓝[≠] a) (𝓝 r))
    (he:∀ᶠ s in 𝓝[≠] a,A s=D s*F s+Q s):
    Tendsto (fun s=>(s-a)*A s) (𝓝[≠] a) (𝓝 (D a*r)) :=by
  have zd : ContinuousAt (fun s:ℂ=>(s-a)*Q s) a:=(continuousAt_id.sub continuousAt_const).mul hq
  have hz:Tendsto (fun s:ℂ=>(s-a)*Q s) (𝓝[≠] a) (𝓝 0):=by simpa only [sub_self,zero_mul] using zd.continuousWithinAt.tendsto (s:={a}ᶜ)
  have L:=(hd.continuousWithinAt.tendsto (s:={a}ᶜ)|>.mul h).add hz
  rw [add_zero] at L
  apply L.congr';filter_upwards [he] with s hs
  change D s*((s-a)*F s)+(s-a)*Q s=(s-a)*A s
  rw [hs];ring

theorem residue_all (n:ℕ) (l t x y z:ℂ) (rt:Regular t) (ht:t≠0) (ht':t+2≠0)
    (ru:Regular (4-p n-t)) (hu:4-p n-t≠0) (hu':4-p n-t+2≠0) :
    Tendsto (fun s:ℂ=>(s-p n)*amplitude l s t (4-s-t) x y z)
      (𝓝[≠] (p n)) (𝓝 (l*resColor n (t-(4-p n-t)) x y z)) :=by
  have hh:=productLimit (a:=p n) (fun s=>amplitude l s t (u t s) x y z) (d l t x y z) F (q l t x y z)
    (dcon n l t x y z) (qcon n l t x y z ht ht' ru hu hu') (residue n) (localeq n l t x y z rt ht ht' ru hu hu')
  rw [d,mul_assoc,coefficient] at hh
  exact hh

#print axioms residue_all
end
end AdS4CFT3.MellinTreePole
