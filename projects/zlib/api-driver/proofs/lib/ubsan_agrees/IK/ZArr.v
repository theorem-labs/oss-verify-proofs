(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import PreOmega.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk AllocSim ShapeAlg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.IK Require Import ZSysLite ZCall ZCallL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZArr () := KReplay.lz_vm "##M[I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees2IK4ZMem3mem!t+,4Init9Datatypes4list00I45stdpp9bitvector;definitions2bv00K!to=N02!sD=8positive!sKI3C:!uaZArr3FXG7mem_arr!ui25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!u]>Z01!s`>t!sB<3add!sC=mul!tB@2!xj_6mem_isC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_bytes!u1<6to_nat!tn_5zdisj!t0=of!t0$!z|;6lengthC8!tPU7CatExec6w!u[%!u;Y5ZStep3w64K!z,<1!v?_<!x/%_frame!{982or00C!s@78eq_ind_r!~\<3nat00C4!wE&9micromega;ZifyClasses;rew_iff_rev!{,>ax!snB9and_morph!sOB6eq_iff!vp82eq01!sfB5mkrel!v19!u>%fl!tQCmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!so?@!{n%_!}#%_eq!sxB8or!w0&!wv24Znat5Nat2Z9is_nonneg!xC<8max_specI!wQ;0K!#9O@2I!tw5:ZM!u&,!t?$!{z$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK5!sOK3!sO67EnvRing3Pol!#;,H1!slC!t5D1!u#K2K!~]@!sEB!t5L7!x,N1!yMB!tC76VarMap1t!v98!sD,!z17!sD,!y{75Tauto8GFormula08I!uiC7!sQ'!#6:6!su%5eKind!#BV<uni!t\?4kind!u~8!t|36!sJF5!sJF4K!ulL!z{?5PExpr!yMF3Op2!tg8!sp2!z^=!vb%!t8J!sMJ3!vHF3!t`<6option!#4M7!uM23!sIE5!ys<8B!tZ&!sH6!}&-CZ!sT$Checker_sou!zP?bool!#7w>!sF$1!t@A=!t@0!sR6!}@&4find!#C=^D!#D$$_!#F$/".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [comment removed for export] *)
Ltac zlia_div := Z.to_euclidean_division_equations; lia.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Definition zfupd (f : Z -> Z) (i v : Z) : Z -> Z :=
  fun j => if Z.eqb j i then v else f j.

Lemma zfupd_same : forall f i v, zfupd f i v i = v.
Proof. intros. unfold zfupd. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma zfupd_other : forall f i v j, j <> i -> zfupd f i v j = f j.
Proof. intros f i v j H. unfold zfupd. rewrite (proj2 (Z.eqb_neq j i) H). reflexivity. Qed.

Definition cell_mod (k : Z) : Z := 2 ^ (8 * k).

Lemma Z_to_le_bytes_mod_cell : forall (k : Z) z, 0 <= k ->
  Z_to_le_bytes (Z.to_nat k) (z mod cell_mod k) = Z_to_le_bytes (Z.to_nat k) z.
Proof.
  intros k z Hk. unfold cell_mod.
  replace (z mod 2 ^ (8 * k)) with (bv_wrap (Z.to_N (8 * k)) z).
  - apply Z_to_le_bytes_wrap. lia.
  - unfold bv_wrap, bv_modulus. f_equal. f_equal. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition mem_arr (k : Z) (segs : list Segment) (M : mem) (base n : Z) (f : Z -> Z) : Prop :=
  0 <= base /\ 0 <= n /\ 0 < k /\ base + k * n <= two64 /\
  forall i, 0 <= i < n -> mem_is segs M (base + k * i) (Z_to_le_bytes (Z.to_nat k) (f i)).

Section Basic.
Variable segs : list Segment.

Lemma mem_arr_bounds : forall k M base n f,
  mem_arr k segs M base n f -> 0 <= base /\ 0 <= n /\ 0 < k /\ base + k * n <= two64.
Proof. intros k M base n f (A & B & C & D & _). auto. Qed.

(* [comment removed for export] *)
Lemma mem_arr_get : forall k M base n f i,
  mem_arr k segs M base n f -> 0 <= i < n ->
  mem_is segs M (base + k * i) (Z_to_le_bytes (Z.to_nat k) (f i)).
Proof. intros k M base n f i (_ & _ & _ & _ & H) Hi. apply H. exact Hi. Qed.

Lemma mem_arr_rdn : forall k M base n f i a,
  mem_arr k segs M base n f -> 0 <= i < n -> a = base + k * i ->
  rdn segs M (w64 a) (Z.to_nat k) = Some (Z_to_le_bytes (Z.to_nat k) (f i)).
Proof.
  intros k M base n f i a H Hi ->. pose proof (mem_arr_get k M base n f i H Hi) as E.
  unfold mem_is in E. rewrite length_Z_to_le_bytes in E. exact E.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Lemma mem_arr32_get : forall M base n f i,
  mem_arr 4 segs M base n f -> 0 <= i < n -> mem_u32 segs M (base + 4 * i) (f i).
Proof. intros. eapply mem_arr_get in H; eauto. Qed.
Lemma mem_arr64_get : forall M base n f i,
  mem_arr 8 segs M base n f -> 0 <= i < n -> mem_u64 segs M (base + 8 * i) (f i).
Proof. intros. eapply mem_arr_get in H; eauto. Qed.

(* [comment removed for export] *)
Lemma mem_arr_ext : forall k M base n f g,
  mem_arr k segs M base n f -> (forall i, 0 <= i < n -> f i = g i) -> mem_arr k segs M base n g.
Proof.
  intros k M base n f g (A & B & C & D & H) E. repeat split; try assumption.
  intros i Hi. rewrite <- (E i Hi). apply H. exact Hi.
Qed.

Lemma mem_arr_ext_mod : forall k M base n f g,
  mem_arr k segs M base n f -> (forall i, 0 <= i < n -> f i mod cell_mod k = g i mod cell_mod k) ->
  mem_arr k segs M base n g.
Proof.
  intros k M base n f g (A & B & C & D & H) E. repeat split; try assumption.
  intros i Hi. rewrite <- (Z_to_le_bytes_mod_cell k (g i)), <- (E i Hi), Z_to_le_bytes_mod_cell by lia.
  apply H. exact Hi.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma mem_arr_of_elems : forall k M base n f,
  0 <= base -> 0 <= n -> 0 < k -> base + k * n <= two64 ->
  (forall i, 0 <= i < n -> mem_is segs M (base + k * i) (Z_to_le_bytes (Z.to_nat k) (f i))) ->
  mem_arr k segs M base n f.
Proof. intros. repeat split; assumption. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition le_cell (k : Z) (bs : list byte) (i : Z) : Z :=
  bytes_le_to_Z (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs)).

Lemma lor_shiftl8_mod : forall (b : byte) z, 0 <= z ->
  Z.lor (bv_unsigned b) (Z.shiftl z 8) mod 256 = bv_unsigned b.
Proof.
  intros b z Hz. pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R.
  change 256 with (2 ^ 8). rewrite <- Z.land_ones by lia.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.lor_spec.
  destruct (Z.ltb_spec n 8).
  - rewrite Z.ones_spec_low, Z.shiftl_spec_low by lia. rewrite Bool.orb_false_r, Bool.andb_true_r. reflexivity.
  - rewrite Z.ones_spec_high by lia. rewrite Bool.andb_false_r.
    symmetry. apply Z.bits_above_log2; [lia|].
    destruct (Z.eq_dec (bv_unsigned b) 0) as [->|]; [cbn; lia|].
    apply (Z.lt_le_trans _ 8); [|lia]. apply Z.log2_lt_pow2; [lia|]. change (2^8) with 256. lia.
Qed.

Lemma lor_shiftl8_shiftr : forall (b : byte) z, 0 <= z ->
  Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl z 8)) 8 = z.
Proof.
  intros b z Hz. pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R.
  rewrite Z.shiftr_lor, Z.shiftr_shiftl_l, Z.sub_diag, Z.shiftl_0_r by lia.
  replace (Z.shiftr (bv_unsigned b) 8) with 0; [apply Z.lor_0_l|].
  symmetry. rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. change (2^8) with 256. lia.
Qed.

Lemma bytes_roundtrip : forall bs, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bytes_le_to_Z_nonneg bs) as Hz. f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    apply lor_shiftl8_mod. exact Hz.
  - rewrite lor_shiftl8_shiftr by exact Hz. exact IH.
Qed.

Lemma bytes_roundtrip_len : forall bs k, length bs = k -> Z_to_le_bytes k (bytes_le_to_Z bs) = bs.
Proof. intros bs k <-. apply bytes_roundtrip. Qed.

Lemma mem_arr_of_bytes : forall k M base n (bs : list byte),
  mem_is segs M base bs -> 0 < k -> 0 <= n -> Z.of_nat (length bs) = k * n ->
  0 <= base -> base + k * n <= two64 ->
  mem_arr k segs M base n (le_cell k bs).
Proof.
  intros k M base n bs H Hk Hn Hlen Hb Hbn. repeat split; try lia.
  intros i Hi. unfold le_cell, mem_is.
  assert (Hsub := mem_is_sub segs M base bs (k * i) (Z.to_nat k) H ltac:(nia) ltac:(nia)).
  assert (L : length (firstn (Z.to_nat k) (skipn (Z.to_nat (k * i)) bs)) = Z.to_nat k).
  { rewrite length_firstn, length_skipn. nia. }
  rewrite (bytes_roundtrip_len _ _ L). rewrite L. exact Hsub.
Qed.

(* [comment removed for export] *)
Lemma mem_arr_split : forall k M base n f m,
  mem_arr k segs M base n f -> 0 <= m <= n ->
  mem_arr k segs M base m f /\ mem_arr k segs M (base + k * m) (n - m) (fun j => f (m + j)).
Proof.
  intros k M base n f m (A & B & C & D & H) Hm. split.
  - repeat split; try lia; try nia. intros i Hi. apply H. lia.
  - repeat split; try nia. intros i Hi.
    replace (base + k * m + k * i) with (base + k * (m + i)) by lia. apply H. lia.
Qed.

Lemma mem_arr_join : forall k M base n m f g,
  mem_arr k segs M base m f -> mem_arr k segs M (base + k * m) (n - m) g -> 0 <= m <= n ->
  mem_arr k segs M base n (fun j => if j <? m then f j else g (j - m)).
Proof.
  intros k M base n m f g (A & B & C & D & H) (A' & B' & C' & D' & H') Hm. repeat split; try nia.
  intros i Hi. destruct (Z.ltb_spec i m).
  - apply H. lia.
  - replace (base + k * i) with (base + k * m + k * (i - m)) by lia. apply H'. lia.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Fixpoint zseq (s : Z) (n : nat) : list Z :=
  match n with O => [] | S n' => s :: zseq (s + 1) n' end.

(* [comment removed for export] *)

(* [comment removed for export] *)

End Basic.

Section Stores.
Variable segs : list Segment.

(* [comment removed for export] *)
Lemma mem_arr_upd : forall k M base n f a i v,
  mem_arr k segs M base n f -> a = base + k * i -> 0 <= i < n ->
  mem_arr k segs (wbytes M (w64 a) (Z_to_le_bytes (Z.to_nat k) v)) base n (zfupd f i v).
Proof.
  intros k M base n f a i v (A & B & C & D & H) -> Hi. repeat split; try assumption.
  intros j Hj. unfold zfupd. destruct (Z.eqb_spec j i) as [->|Hne].
  - apply mem_is_stored; rewrite ?length_Z_to_le_bytes; nia.
  - apply mem_is_frame; [apply H; exact Hj|].
    unfold zdisj. rewrite !length_Z_to_le_bytes. nia.
Qed.

(* [comment removed for export] *)
Lemma mem_arr_frame : forall k M base n f a bs,
  mem_arr k segs M base n f ->
  zdisj a (Z.of_nat (length bs)) base (k * n) ->
  mem_arr k segs (wbytes M (w64 a) bs) base n f.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZArr ()) [] "#'%Wp%1p%2p%3p%4p'2g0000S10g000NQ10!s%+pB1000Q!s@$1NS11g001ng002Qg002oS12Q!s%$g003TS13O1O1S14O1S15!s2%6O1g0049S17f6p,4segsf5f4f3f2O6g005AS18g005\S19g0068S1:f5O2Q18Q19Q1:f4!s3$g006VS1;Q1:f7!sE'g0072S1<f5g007OS1=f7f4O2O2g007lS1>Q!tr'!s%~!s%x!v_$!s$~!s$8S1?O1S1@O1S1AO1S1BO1S1CO2!y#$!wW'0O2S1DQ1;f0f5!w3&8JS1E!xO'8Q1<f7Q1=f9f1!sG&9MS1Fg00:JS1Gf9O1f5f1O1O2O4!y~%i201ipB1120O2!s[&:jS1Hf3g00;lS1Ig00<LS1JQ16f2O2O1f6Q1=f8!tT$4Q17f9!tQ&g00<lS1Kf8g00=oS1Lf4O1f3O3f7f6f5O6!tC%f0!uJ&7O2S1M!uZ$!s+%!z#$:!zF,<f8Q1=f!sP$O2Q!v3/!v%&8!s?%!u|+;Q1<f:Q1=f<!u|%Q1FQ1Gf<O1f8!ur1!um/!w-,8!s3&!tY$;!tY/9Q1=f;!t@'!tY59!tY2<Q1<f;Q1=f=!tY0=O1!wi$!tY8Q1Hf7Q1IQ!w7%6!w7$!uF&9!w7'=!t1&Q1Kf<Q1Lf8O1f7O3f;f:f9!w,4:!uI/>!uI/<Q1=f>f;!uI;<!uI2?Q1<f>Q1=f@!uI0@O1!w6$!uI:!tJ'?!tJ/=Q1=f?!t1'!tJ5=!tJ2@Q1<f?Q1=fA!tJ0AO1!w#$!tJ6Q1Hf;!vk,:!vk$!u5&=!vk'A!vk-@Q1L!yA$;O3f?f>f=!vk/!u:$A!u:/@Q1=fBf?!u:;@!u:2CQ1<fBQ1=fD!u:0DO1!vp$!u:8!t;'AQ1=fC!sz'!t;5A!t;2DQ1<fCQ1=fE!t;0EO1!va$!t;4Q1Hf?!vM,>!vM$!t|&A!vM'E!vM-DQ1L!xj$?O3fCfBfA!z:2!tN+B!u';D!u'2GQ1<fFQ1=fH!u'0HO1!vR$!u'8B!u',A!u'$EQ1=fG!t'$4g00?0S1N!{s&F!vq,:fEO2S1O!z_,HO2S1P!w9,!tW&E!u4+S1Q!u72FO2O2S1R!u:,Q1KfIQ1L!w/$DO3Q1<fHQ1=fJ!uH%S1S!uK&JO1fF!uK%S1T!uN1S1UO2S1VO2S1WO2f>Q1NQ1OQ1Wf:!s1$PQ1Vf6!s1$QQ1Uf!vx%Rg00?K!vl'IfEfDQ1SQ1Tf3f1f!yf'8!sp$;fE!uK$!y{/E!vi,DO2!th%X!x#&8!vW,HO2Q1;fH!sf4!u_&G!u_%Y!sF$g00@TS1Z!sI$X!sb%9Q1Y!vv%!s$%Q1HfF!tJ,EO2O1Q1<fIQ1=fKf!sJ&!sE&!v]&KO1fGf!ts$!ty$4f!xI-G!tp%G!tp7!t4'G!uX'[!uX5K!sf%K!sf4KQ1=fMfJ!uX%\!s`&!uS%[!s]%9Q1\fH!uS/!sc'I!tK,H!tK']!tK5L!tK%L!tK4LQ1=fNfK!tK%^!tK0]!s]%9Q1^fI!vv/J!tC,I!vv'MQ1=fOf6!vv7OO1fKf6!vv-0!ur,!sp'J!u5%!u25O!u2%O!u24OQ1=fQfN!u2%_!u20!uP$!t%'K!t%%!sp%9Q1_fL!vh0!t8'P!t8%P!t84PQ1=fRfO!t8%`!t82M!t8,L!t8&P!t8&`fM!vU,N!sN,M!vU'QQ1=fSf:!vU7SO1fOf:!vU1!tz'R!tz%R!tz4SQ1=fUfR!tz%a!tz2P!tR,O!tz&S!tz&afPO!yt2TQ1=fVfS!sr%b!sr2Q!sr,P!sr&T!sr&bfQ!ul'R!sL,Q!ul'UQ1=fWf>!ul7WO1fSf>!yC6VQ1=fXfU!s\%!tY0T!t3,S!tY&W!tY&<fWQ1=fYfVO2!tp%!#3G$ng00ALS1cQ1GfZO1Q1c!x{0V!w#%V!w#4V!t:,U!}%'d!zu4Q1<fYQ1=f[!#:J$S1e!sw$Q1e!sx3!s9$If0!sq%f!uQ0dQ!s^%9Q1f!u8%!s$'i211npB0121g00Ak!u30U!u3%U!t9&S1g!u6,U!u6,TO2S1hO1S1iO2S1j!sU$S1k!u?3XQ1=fZ!#>O$S1l!u?&l!t++m!uB-l!t,$!vq$O1S1nO2S1o!t#&p!uM'jQ1lO2S1q!s4$ofUO2S1rO2S1sO2S1tO2S1uO2S1v!vF&!u6%!tg%!t<0g00BVS1wQ1:fZO2S1xO2S1y!t?&z!t?$!t4%y!t4%{O2S1|O2S1}O2S1~O2S20!y%$C3S21!t9$vQ1gQ20g00C\S22!s:$gg00DBS23p-0Q1gO2O3Q21!tb$u!s+$~Q22!s/$kQ!sK&k!sK+mQ1t!s+$}!sK$mQ1m!sK'm!sK+pQ1sQ1zQ1|g00D\S24!#Ts&9Q10f0i221x!x`$!y#%!#U'%EAQ19!#<z$O1i231y!sJ$3!sP%S25Q1oQ1yg00E_!#Uo-!s%'<!t'$!s~'!s19<!sS&23!tB%FE!tM+FhQ1<!tM&4O2i241m!s]$4!z[%!y$$l!s`%!xd$Q1nQ1xg00GLS26!},$!tZ+!#:m$!tR9c!sj'!|9&!s>'!}t&xQ26!sE$!sv+G!se0I!s:$!y>$0!sc'g00H1fZfZ!t%%fZO2O<O<OBS27Q1CQ1C!tB'CO2O<g00H^!ye$r!s+${!x;$qQ1q!x;'q!x;%!x#2!wz,!wS'Q27fUfU!tE&U!tE$6!s$'g00IFQ1hO1!}8'i!z^$IkQ1:f[!~{&!#E9&[!sB$JMS28!uX,[O2S29f[O3!#3n&f[Q1:O2Q!sL%29Q1:O3!#45$!sX$\O2Q10!u;$!s%6g00JgS2:g00KGS2;g00L3S2<g00L_S2=!sI%MHS2>!s1%N1S2?!s1&ZS2@!s1%O;S2AQ13O1g00O`!s;%PAS2B!t5$>!sA$O2Q13Q!s9&:O2O4S2CO3O2S2DQ!t9$Q!t4'PbS2E!s1%QKS2FQ!s%$g00QjS2GO1O1S2HO1S2IO2S2JQ!sS$Q2HO2S2KO3Q2KO3S2LO3S2M!t%2RIS2N!xi'S2O!s?%Q2D!sk'F!s%=IO1S2PO1S2QO1S2RO1S2SO1S2TO1S2U!tf%VO1S2WO2S2XO3S2YO3!tP/!t71GO1O2S2ZO3S2[!sM:PO2S2\!sl3N!vw'2!s%~!s%~!s%+BO1S2]!#^5>!s$~!s$&S2^!z]$!vz&JQ2XO3!w83O!sE-\!sE>XQ!z7%_!sH?!sg?Z!tM8!x_'2AQ1AO1S2`!yR%a!s]-\O3S2b!s`3!sH+\!s>1J!zG-WO1S2cO2S2dO3Q2dO3S2eO3S2f!u}?!sH$g!u??JO3S2h!t`<Z!tQ'GO2S2i!ul%!sJ2i!vn$!s$Ag00S2S2jO2S2kQ2:Q2;Q2<!|@~!|@~!|@D2Q2`O1S2l!{?E!s$~1S2m!s/$2S2n!w&'e!{b&o!x`<?!s+$@!wR$3Q!#8N&p!xR&!s[:pQ2Z!sEA!|^6!|?+m!ts%q!tQ1CO2S2r!{&&s!sc3!sS+r!tI$S2t!sH?iO3S2u!ujH2Q13O1!uo+v!}:-cO1S2wO2S2x!uc>!sX+SO2S2yO3S2z!sSERO2S2{!vC=12Q2^!x='|!sD'x!v=$!sZ3n!sE-y!sEA!v7$}!sH3!t-+!tj%VO2S2~!t98!w'+~!yo%30!sH?yO3S31!sH?\!t}8f!yQ<]!v/$3!#8h'Z!yF%3!uk=y!uk%34!uk<{!{R8!sE/!tt&!s6$!tJ,{!t$&5O3!s$OQ2jO2!#5i~!#5i~!#5iI2A!s%~!s%~!s%-!u<~!u<~!u<'`!#8y@!s$~1O1S36!s,%7O1!s$~!s$~!s$n2S38Q!#<n4!#86-A!s%~!s%~!s%'!u9~!u9~Q!u0/!#59U!s%~!s%L!ufS!s%~!s%X1B!|OF!s$~S39!sKE!s$~!s$~!s$~!s$s!#B/'!#5v$!#HM'wO1S3:O2S3;!#BH%<!#EK%=!#DN;A!s%~!s%~!s%~!s%~!s%2!#4?$!#>:$!s$~!s$FS3>!sKE!s$~!tQ$?!#>;$@!zb'!#Q'-4!#P~&3A!#KC7!#I~~!#I~~!#I~2!u{$!s$~!s$ES3B!wN%C!#N~&AQ2J!w84!wm+3A!#X%6!sE0!#X%>!#?1~!#?1~!s%&!u6~!u6~!u6&!#44%@O1S3D!y0E!s$~1S3EO1S3F!sPE!s$~!s$%2S3G!ze'rQ!#]`5!sE0~!sEA!#=2$TO2S3H!sPA{!#5'~!#5'~!#5'D12Q3EO!xT$I!wED!s$~!s$$2S3J!w#'D!xM$S3K!w_38Q!#uL3!s\0~O3S3L!sH>3HO3S3M!sj?!x_~!x_~!x_K!s%~!s%~Q12Q!#Y{~!#Y{~!#Y{m2Q!#uj4!#4;~!#4;~!#4;6!#Q{~!#Q{GS3N!s/$2S3!#yb'xQ!#8q6!#G4'x!#386!#C''2xQ2K!#G=~!#G=~!#G=E!#XF~!#XFE!s$$2S3P!vw'dQ3<!wT>d!wsAX!#s17!#o2~!#o2~!#o2~!#o2~!#o2:!u9~!u9~!u9&!wF~!wF~!wF,!#DP~!#DPI!s$~!s$~!s$~!s$~!s$72S3QQ!$933!#6z+X!#6z6!#r~~!#r~~!#r~3!#6B~!#6B~!s%$!#X`~!#X`~!#X`,!#W&~!#W&K!s$~!s$~!s$m!#oH'\!~J$S3R!#Ac~!#Ac~!#AcE!~M~!~M~!~M&!s%~!s%~!s%02AQ1!#k=~!#k=G!s$~!s$~!s$t2S3S!~Z,2\O3S3T!#R4~!#R4~!#R4C!#vs~!#vsG!w8%UQ3!#bi~!#bi~!#biF!$3u~!$3u~!$3u&!#SY~!#SY~!#SY,!s%~!s%|!%Cu%3V!|QD!s$|S3W!sKE!s$~!s$~!s$~!s$q!$RX-!$,O4!#f='3H!#xZ7!#a%'{!$cY6!#f{+{!#f{@{!$Vf6!#;p/!ti6U!sE'J!#Gk%X!tl<K!u38Q!sE-\O3S3YO!$b{'!$Gu~!$Gu~!$Gu~!$Gu~!$Gu7!s%%!#9OU!s%~!s%O!#Ja~!#Ja~!#Ja,!$/_~!$/_FO1S3Z!sKE!s$~!s$~!s$~!s$s!#8u,!#6k$[O3!s$k!$cG=3;!#I,0\Q2xO3!$-U%!${y23;Q2Z!#I_2X!sg4JO3!$te$3]!sS6!$4@$QO2S3^!sE3KQ2XO3S3_!tE1HQ!tY5H!tY6y!sN&!s4'2ZO3S3`!v,N!#[]~!#[]~!#[]<!s+~!s+y!#G]&a!|AD!s$vS3b!s,%cO1S3dO1!s$~!s$DS3e!#Sf$f!z\'DQ3;O!$''~!$''~!$''De!v2E!s$~!s$%2S3gQ!$=#3!$;`~!$;`~!$;`~!$;`~!$;`8!s%%!#4/~!s+~!s+%3c!zBF!s$~S3h!sKE!s$~!s$~!s$P!#BM'DQ2d!#6Q33fQ!$Gb4!#7+,!%';6!#3$&!xP$2S3i!s?'v!#7[6!sE0H!sE8z!#42~!#42~!#42~!#42~!#42J!#3,~!#3,%!s+}!#@c~!#@cF!s$~!s$~!s$p2S3j!~2'!%D?'!$pS&3:!#4L$iO3S3k!~w5!s`/!#aG5g!sE,3^!#5-6!s/&;!$H}6!sE/!#4C5!#A;~!#A;~!#A;~!#A;~!#A;A!#Kq$O1S3!%E]~!%E]E!s$~!s$K2S3m!zd'XQ3!$l_4!sE0!{A~!{A~!{AH2AQ!#Ch~!#ChM!#B@'X!$qV7!#3q'^!sE@2KQ3]!x<>KQ!#5{6gQ3Y!sY<!#6h$UO2!sa8!tf+H!#Bv7!tf+y!sE:3`!yq~!yq~!yqH!s+~!s+~Q2AQ!#5z~!#5z~!#5znQ3_O3!|o7!{/$!s$U!#dvF39!#7D$nQ!%1z4OQ2M!|;;3N!s^%o!$oo42OQ!$oa32OQ2[!s:6!s/%D!#AB6!#^u~!#^u~!#^u4!$'j~!$'jGS3p!wt%q!$k~43!%W3-!#~b5nQ!%VP3!sY,~!$u@%r!s\61!s:6!$Ht23qQ!%d%4!yy+Z!u'%s!s?'{!#GY7!sE'3^!sE8o!sE,!%,|5!y{~!y{~!y{3!xM$!s$~!s$F2Q!$,T4!wA'2J!yp;!~q$!yj2Z!sS&!s$I!#s2J3!tt%S3t!%Oa/s!s/'t!s/'u!ts1tQ!%`'33t!{y/3r!tC92l!t>%u!%^{4!%]G+\Q!%l@&!t-2!s:4uQ!%nt33tQ!%_&33t!t%'{!#C=7tQ35O3Q3T!vrLkg00S^Q2;O1!sN411!s>$g00T>S3v!t0$v!%y:$T\S3wQ10f4O2f2Q!s2%6O2O4f1!sK%!s:&5O2f3!s2&7O2O4O4g00U:Q10!t$$UXS3xg00V<S3y!s;'VgS3zg00WFS3{Q3{g00WfS3|g00XFS3}Q!sQ&Q3zQ!sG$Q!sB%jS3~!sB:YNS40!sB:Z2S41!uN%Z]S4!&Cd$:O2S43g00[@S44g00[gS45!sA$4O2S46!u?$\JS47O7S48Q!t,9Q!t$$Q!s`&!#AH$!zk'49g00\jQ46O4Q47O7O7Q!u79!t'B6g00]QS4:Q43!sq&g00^8!sZ7f9O6O!sG&\S4;Q3{O1Q3x!tEV3Q4:!uP,!&$o$S4<!tP&Q!t&B!u`X!tA-3aO2S4=!t<+!s^@=Q44!s^'VO2S4>!w9,!tvC}!tvTg00_>S4?!xh-3O2S4@Q4<O3S4A!u<,!x~'2S4B!uAI!s|%Bg00_aS4C!xo%Q4>O3O3S4D!t%$@!uTL!t:A!st%!{w%CO2S4E!t#&S4F!xN~!v$'S4G!sVBB!xF$E!uej!w^%!uZ,H!uZ~@!x\I@!uW2S4I!uZD!waD48Q!~Wf>!~GJ4G!sH,!vN:I!s@<H!s@;!wA^!|P&Q!|K,=!|K%J!wZIJ!z33!tZX?!sr'9O3S4K!z90!#3{V!z}'!u;JK!#3/1!s$+8!s$9g00`D!sw,|O2g00`ff0f2Q23g00aXS4Lg00b8S4M!&<=$!s6%Xf0f2O2Q4MO3dg00cDQ10Q1:f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x!&@B$9i2:4__x!&Ce$:i2;4__x!&BJ$;i2<4__x5!s4$<i2=4__x6!s4$=i2>4__x7!s4$>i2?4__p!t0%?!&>5:!&?O/3!ue%10f5f3!&??,3Q1:O2!&jp&9Q1:f!&LL,:f6!&KR$6!&i_&!&Nr&3f4O2!&s'$!s6$5Q1=f6!&il$f3!st+<!&m5$7!&S&&!&M~&MQ1;f7!&KI&4N!sS'!&s^$CO2Q!s:+:Q1=f;!&P}&!sg$!uH$<!u#+@!s0+=O!&Uj0!sJ$;f<!&Om3<f=O2S4O!&O`7>Q1=f?!&e1$S4!&VV$Q4!&VW3Q4PfAO2S4Q!&O[-4OQ!sY%9Q4Q!&iF$!s$'!&`_'!s+e128!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0!xi&1Q1:O3f[f1fEf^f\!&PZ+XO2O1fYf2f3fDf4f5f9f=fAfHfLfPfTODi2@7__arith!{L$@i2A2z6!s2$Ai2B2H!s2%Bi2C4cstr!s4$CO4!&Uu/ZO1fVfAO!&d$$4Rg00cc!s?36Q1HfUQ1i!&QE%4RO1O4ei2D2D!|'%Di2E2D!|E%E!&L+$n21010!s#$12!s/&i2F2H!&I6$Fi2G2D!},%G!sX+1!sX3!sR'H2D!}g%H!sREI2D!}?%I!sR=O8i2J2Hj!sN$Ji2K1!s1%KO4!s$%i2L2Hd!s:$Li2M1H!s1$Mi2N1D!s1$N!u]=!tW'O1C!s1$O!sQ'0!u&<P1B!s1$P!sQEQ1A!s1$Q!sQER2bs!s2$Ri2S1a!s1$Si2T1f!s1$T!s+$1i2U4base!s4$Ui2V1M!s1$Vi2W1k!s1$Wo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma mem_arr_magree : forall k M0 M lo1 hi1 lo2 hi2 base n f,
  magree M0 M lo1 hi1 lo2 hi2 -> mem_arr k segs M0 base n f ->
  (base + k * n <= lo1 \/ hi1 <= base) -> (base + k * n <= lo2 \/ hi2 <= base) ->
  mem_arr k segs M base n f.
Proof.
  intros k M0 M lo1 hi1 lo2 hi2 base n f HA (A & B & C & D & H) H1 H2. repeat split; try assumption.
  intros j Hj. eapply mem_is_magree; [exact HA | apply H; exact Hj | nia | rewrite length_Z_to_le_bytes; nia | |];
    rewrite length_Z_to_le_bytes; nia.
Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)

End Stores.

(* [comment removed for export] *)
Section Loads.
Variable segs : list Segment.

Lemma bytes_le_cell : forall k v, 0 <= k <= 8 ->
  bytes_le_to_Z (Z_to_le_bytes (Z.to_nat k) v) = v mod cell_mod k.
Proof.
  intros k v Hk. rewrite bytes_le_Z_to_le_any by lia. unfold cell_mod. f_equal. f_equal. lia.
Qed.

Lemma zu_ld_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ8 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 8 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 8 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_ld_u64; [exact F | exact E | exact D | exact Hh | | exact Hk].
  rewrite Heq. exact (mem_arr64_get segs M base n f i Ha Hi).
Qed.

Lemma zu_lwu_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i mod two32) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lwu_u32; [exact F | exact E | exact D | exact Hh | | exact Hk].
  rewrite Heq. exact (mem_arr32_get segs M base n f i Ha Hi).
Qed.

Lemma zu_lw_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 32 (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lw_u32; [exact F | exact E | exact D | exact Hh | | exact Hk].
  rewrite Heq. exact (mem_arr32_get segs M base n f i Ha Hi).
Qed.

Lemma zu_lhu_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i mod 65536) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lhu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 2 M base n f i _ Ha Hi eq_refl).
  - rewrite (bytes_le_cell 2) by lia. exact Hk.
Qed.

Lemma swrap16_mod : forall v, bv_swrap 16 (v mod 65536) = bv_swrap 16 v.
Proof. intros. change (v mod 65536) with (bv_wrap 16 v). apply bv_swrap_wrap. Qed.

Lemma zu_lh_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 16 (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lh; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 2 M base n f i _ Ha Hi eq_refl).
  - rewrite (bytes_le_cell 2), swrap16_mod by lia. exact Hk.
Qed.

Lemma zu_lbu_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 1 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 1 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i mod 256) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lbu; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 1 M base n f i _ Ha Hi eq_refl).
  - rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. exact Hk.
Qed.

Lemma swrap8_mod : forall v, bv_swrap 8 (v mod 256) = bv_swrap 8 v.
Proof. intros. change (v mod 256) with (bv_wrap 8 v). apply bv_swrap_wrap. Qed.

Lemma zu_lb_arr : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 1 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 1 * i -> 0 <= i < n ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (bv_swrap 8 (f i)) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hk.
  eapply zu_lb; [exact F | exact E | exact D | exact Hh | |].
  - rewrite Heq. apply (mem_arr_rdn segs 1 M base n f i _ Ha Hi eq_refl).
  - unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite swrap8_mod. exact Hk.
Qed.

(* [comment removed for export] *)
Lemma zu_lbu_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ1 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 1 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 1 * i -> 0 <= i < n ->
  0 <= f i < 256 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lbu_arr; try eassumption. rewrite Z.mod_small by exact Hr. exact Hk.
Qed.

Lemma zu_lhu_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  0 <= f i < 65536 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lhu_arr; try eassumption. rewrite Z.mod_small by exact Hr. exact Hk.
Qed.

Lemma zu_lh_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ2 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 2 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 2 * i -> 0 <= i < n ->
  -32768 <= f i < 32768 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lh_arr; try eassumption.
  rewrite bv_swrap_small by (change (bv_half_modulus 16) with 32768; lia). exact Hk.
Qed.

Lemma zu_lwu_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 false rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  0 <= f i < two32 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lwu_arr; try eassumption. rewrite Z.mod_small by exact Hr. exact Hk.
Qed.

Lemma zu_lw_arr' : forall pc Rb l M MD T w rd rs (imm : bv 12) base n f i,
  fetch_word segs (w64 pc) = Some w -> is_ecall w = false ->
  decode_any w = Some (Load SZ4 true rd rs imm, 4%Z) -> m_halted MD = None ->
  mem_arr 4 segs M base n f -> zrd_l Rb l rs + bv_signed imm = base + 4 * i -> 0 <= i < n ->
  -2147483648 <= f i < 2147483648 ->
  realizes segs (zcfg segs (pc + 4) (zupd Rb (wb rd (f i) l)) M MD) T ->
  realizes segs (zcfg segs pc (zupd Rb l) M MD) T.
Proof.
  intros until T. intros w rd rs imm base n f i F E D Hh Ha Heq Hi Hr Hk.
  eapply zu_lw_arr; try eassumption. rewrite swrap32_small by lia. exact Hk.
Qed.

End Loads.
End FXG.
