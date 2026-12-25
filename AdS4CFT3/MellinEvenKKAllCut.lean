import AdS4CFT3.MellinEvenKKCutFrame
/-! # The complete even-KK c_T^{-10/3} highest-log cut in the singlet S₂×S₂ sector

At each twist there are m+1 intermediate free two-particle channels,
including the measured elastic p=2 tree. We form the actual finite Gram
sum R|D⁶R⁴ + R⁴|R⁴, pull through the independently derived tree selection,
and compute its double discontinuity. Vanishing is about the S₂-sourced
vector and this cut: no individual eigenvalue of a mixing matrix is set to zero. -/
namespace AdS4CFT3.MellinEvenKKAllCut
open Real Finset MellinD6MixedWard MellinEvenKKTomography MellinEvenKKAllShell
open MellinEvenKKOPE MellinEvenKKCutFrame MellinOneLoopMonodromy
open scoped InnerProductSpace
noncomputable section
structure Trees where
  sixData:ℕ→ℕ→ℕ→ℂ
  fourData:ℕ→ℕ→ℕ→ℂ
  suppress6:∀b n i,1 < i→sixData b n i=0
  suppress4:∀b n i,0 < i→fourData b n i=0
def six (T:Trees):=T.sixData
def four (T:Trees):=T.fourData
theorem six_zero (T:Trees)(b n i:ℕ)(hi:1 < i):six T b n i=0:=T.suppress6 b n i hi
theorem four_zero (T:Trees)(b n i:ℕ)(hi:0 < i):four T b n i=0:=T.suppress4 b n i hi
/-- Construct the packaged data from the physical vertices and convergent OPE.
In particular the high-spin zeros are derived, never supplied by this constructor. -/
def from_vertices
    (elastic:Expansion 0 MellinEvenKKElastic.logAt)
    (M:ℕ→Amp)(F:∀k:ℕ,FlatLocal k (M k))(C:∀k:ℕ,Contact k (M k))
    (E:∀k:ℕ,Expansion (k+1) (MellinEvenKKOPE.logAt k (M k)))
    (N:ℕ→Amp)(V:∀b:ℕ,MellinEvenKKR4OPE.Vertex b (N b))
    (Q:∀b:ℕ,Expansion b (@MellinEvenKKR4OPE.logAt b (N b) (V b))):Trees where
  sixData b n i:=match b with
    | 0=>elastic.a n i
    | k+1=>(E k).a n i
  fourData b n i:=(Q b).a n i
  suppress6 b n i hi:=by
    cases b with
    | zero=>exact MellinEvenKKElastic.cutoff elastic n i hi
    | succ k=>exact mixed_cutoff (F k) (C k) (E k) n i hi
  suppress4 b n i hi:=MellinEvenKKR4OPE.cutoff (V b) (Q b) n i hi
/-- map measured 22pp OPE insertion to the two real matrix-element columns;
the two common real factors allow any consistent 11D Wilson convention. -/
structure Match {m:ℕ}(T:Trees)(F:Frame m)(i:ℕ)(H V:Op m) where
  hnorm:ℝ
  vnorm:ℝ
  hrow:∀q:Fin (m+1),(entry F (H (phys F 0)) q:ℂ)=hnorm*six T q.val (m-q.val) i
  vrow:∀q:Fin (m+1),(entry F (V (phys F 0)) q:ℂ)=vnorm*four T q.val (m-q.val) i
theorem hentry {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(q:Fin (m+1)):
    entry F (H (phys F 0)) q=D.hnorm*(six T q.val (m-q.val) i).re:=by
  have e:=congrArg Complex.re (D.hrow q);simpa using e
theorem ventry {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(q:Fin (m+1)):
    entry F (V (phys F 0)) q=D.vnorm*(four T q.val (m-q.val) i).re:=by
  have e:=congrArg Complex.re (D.vrow q);simpa using e
def cut {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(A:Op m):ℝ:=
  (∑q:Fin (m+1),entry F (A (phys F 0)) q*(D.hnorm*(six T q.val (m-q.val) i).re)/F.free q)/4+
  (∑q:Fin (m+1),(D.vnorm*(four T q.val (m-q.val) i).re)^2/F.free q)/8
theorem all_intermediate {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(A:Op m)
    (sa:isSym A)(sh:isSym H)(sv:isSym V)(L:ℝ):
    full A H V (phys F 0) L=L^2*cut D A:=by
  rw [kk_sum F A H V sa sh sv];simp only [cut,hentry D,ventry D,pow_two];ring
theorem zero_vectors {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(hi:1 < i):
    H (phys F 0)=0 ∧ V (phys F 0)=0:=by
  constructor
  · apply complete F;intro q;rw [hentry D,six_zero _ _ _ _ hi];simp
  · apply complete F;intro q;rw [ventry D,four_zero _ _ _ _ (by omega)];simp
theorem cutoff {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(A:Op m)(hi:1 < i):cut D A=0:=by
  unfold cut;simp only [six_zero _ _ _ _ hi,four_zero _ _ _ _ (by omega:0 < i),Complex.zero_re,mul_zero,zero_pow (by decide:2≠0),zero_div,sum_const_zero,add_zero]
theorem spin_two {m:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F 1 H V)(A:Op m):
    cut D A=(∑q:Fin (m+1),entry F (A (phys F 0)) q*(D.hnorm*(six T q.val (m-q.val) 1).re)/F.free q)/4:=by
  unfold cut;simp [four_zero _ _ _ _ (by decide:0<1)]
def packet (m:ℕ)(z c l:ℂ)(t:ℂ):=level (m+1) t*(c+l*t+z*t^2)
theorem dd_packet (m:ℕ)(z c l t:ℂ):dd (packet m z c l) t=level (m+1) t*(4*(π:ℂ)^2*z):=by
  simp only [dd,packet,(periodic (m+1) t).1,(periodic (m+1) t).2]
  ring_nf;rw [Complex.I_sq];ring
theorem discontinuity {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(A:Op m)
    (sa:isSym A)(sh:isSym H)(sv:isSym V)(U:ℝ)(hu:0<U)(c l:ℂ):
    dd (packet m (full A H V (phys F 0) 1:ℂ) c l) (Real.log U:ℂ)=
      (U:ℂ)^(m+1)*(4*(π:ℂ)^2*(cut D A:ℂ)):=by
  rw [dd_packet,all_intermediate D A sa sh sv,MellinOneLoopGravity.level_positive (m+1) hu];norm_num
theorem discontinuity_zero {m i:ℕ}{T:Trees}{F:Frame m}{H V:Op m}(D:Match T F i H V)(A:Op m)
    (sa:isSym A)(sh:isSym H)(sv:isSym V)(U:ℝ)(hu:0<U)(c l:ℂ)(hi:1 < i):
    dd (packet m (full A H V (phys F 0) 1:ℂ) c l) (Real.log U:ℂ)=0:=by
  rw [discontinuity D A sa sh sv U hu c l,cutoff D A hi];simp
#print axioms from_vertices
#print axioms all_intermediate
#print axioms zero_vectors
#print axioms discontinuity_zero
end
end AdS4CFT3.MellinEvenKKAllCut
