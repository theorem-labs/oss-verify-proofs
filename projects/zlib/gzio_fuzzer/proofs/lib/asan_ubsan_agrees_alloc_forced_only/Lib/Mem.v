(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/bzip2/bzip2_compress_target/proofs/lib/K/Lib/Mem.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Mem () := KReplay.lz_vm "##ZbI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00C:9OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only3Lib3Mem8WithSegs8bytes_atC56Stdlib6ZArith6BinInt1Z2le!vh>Z01!u625Peano2le00C!s@13Nat3add!t9<6to_natC!vo<length!t?3Logic3and00!t%<!tFAof!tF$!sc<pow!uz@2!x2<3nat!v#4!vA't!u@82eq!xc~Segs3mrdC9!t/u2waC4!vb&5Lists4List9nth_errorC4ELinuxProcessSemantics?!s<2>Riscv!sE+<write_to_mem!v8~gs9upd_!{y$K!y{<1!uZ+9micromega;ZifyClasses7rew_iff!ye=max!sjB5mkrel!sh34Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8!z=$Na!}G<!t6-7inj_add!t~Eapp!sK68ZifyInst@!|r%_!~A%_eqK!{b;1!t]>9is_nonneg!v|<8max_spec!|k9or!#3+=2l!~c=>pow_po!tN'!t+84True!t->:pow!sf9!#38+:comparison!sp>7!sL%eK!#93@1I!wY5:ZM!x1,!s|$!|T$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#;y<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!sF<!#?u&2!v{<8B!uI&C!yL@CZ!sT$Checker_sou!wX?bool!#Bk-!sF81!t@A=!t@0C!zH<4findC!}P78eq_ind_r!{K@3!sD@!xVF!x/F7!#:_~s@!#:_'_!#Ac$!#7_A;!#:K%_rev!#FlF1!v|86!v|%!#:NC!#Ca<4andb!#;x<le!sC?t!sC>sub!#;E?!t$/!sF8tb!#FE6!s}/!tB39leb_spec!#IQ<7reflect!#80=9lt!sl&!tn?!t:,!sLA!sr+3!#MN$7tactics<f_equal_help!xJ87iff_sym!xK>7inj!#A$/!vg7!vP6!si-;inj_sub_max!#:rA2K!#32?!#:r/2!#6vC5Psatz06!sOK!#6~<3nat!sEC1!t5K4!#3O=3Pol!#86-!#KW53!vBN!#;TF6!sJF5!#;&H5!#5yD4!spI!u/G3!{:83not!s?89False_in!#FoB9not_morph!tSF7!#D[75!t:$!#;aC2!#8~~s=!#8~+nth!t9~gs?!#Om'_write".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition wa (a : Z) : word := Z_to_bv 64 a.

Lemma wa_unsigned : forall a, (0 <= a < 2^64)%Z -> bv_unsigned (wa a) = a.
Proof. intros. unfold wa. apply unsigned_lit. assumption. Qed.

Lemma wa_succ : forall a, (wa a + 1 : word) = wa (a + 1).
Proof.
  intros. unfold wa. apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned.
  change (bv_unsigned (1 : word)) with 1%Z. unfold bv_wrap. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma firstn_skipn_step : forall {A} (bs : list A) k n b,
  nth_error bs k = Some b -> b :: firstn n (skipn (S k) bs) = firstn (S n) (skipn k bs).
Proof.
  intros A bs. induction bs as [|x bs IH]; intros k n b E.
  - destruct k; discriminate.
  - destruct k as [|k]; cbn in E.
    + inversion E; subst. reflexivity.
    + cbn [skipn]. apply IH. exact E.
Qed.

Section WithSegs.
Variable segs : list Segment.

Definition mrd (m : word -> option byte) (a : word) : option byte :=
  match m a with Some b => Some b | None => seg_rom segs a end.

Lemma rdn_unfold : forall m a n,
  rdn segs m a n = match n with
                   | O => Some []
                   | S n' => match mrd m a with
                             | Some b => match rdn segs m (a + 1) n' with Some r => Some (b :: r) | None => None end
                             | None => None end
                   end.
Proof. intros m a [|n']; reflexivity. Qed.

Definition bytes_at (m : word -> option byte) (a : Z) (bs : list byte) : Prop :=
  (0 <= a)%Z /\ (a + Z.of_nat (length bs) <= 2^64)%Z /\
  forall i, (i < length bs)%nat -> mrd m (wa (a + Z.of_nat i)) = nth_error bs i.

Definition wr_at (m : word -> option byte) (a : Z) (n : Z) : Prop :=
  (0 <= a)%Z /\ (a + n <= 2^64)%Z /\
  forall i, (0 <= i < n)%Z -> wview segs m (wa (a + i)) <> None.

Definition ro_addr (a : word) : bool :=
  match find_segment segs (bv_unsigned a) 1 with
  | Some seg => negb (seg_writable seg)
  | None => false
  end.

Definition seg_addr (a : word) : bool :=
  match find_segment segs (bv_unsigned a) 1 with
  | Some _ => true
  | None => false
  end.

Definition UTOP : Z := 0x800000000000%Z.

Definition mem_ok_at (m : word -> option byte) (a : word) : bool :=
  (if seg_addr a then Z.ltb (bv_unsigned a) UTOP else true) &&
  match m a with
  | Some _ => negb (ro_addr a) && Z.ltb (bv_unsigned a) UTOP
  | None => true
  end.
Definition mem_inv (m : word -> option byte) : Prop := forall a : word, mem_ok_at m a = true.

Lemma mem_inv_ro : forall m a b, mem_inv m -> m a = Some b -> ro_addr a = false.
Proof.
  intros m a b H E. specialize (H a). unfold mem_ok_at in H. rewrite E in H.
  apply andb_prop in H. destruct H as [_ H]. apply andb_prop in H. destruct H as [H _].
  destruct (ro_addr a); [discriminate|reflexivity].
Qed.

Lemma mem_inv_ov_below : forall m a b, mem_inv m -> m a = Some b -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a b H E. specialize (H a). unfold mem_ok_at in H. rewrite E in H.
  apply andb_prop in H. destruct H as [_ H]. apply andb_prop in H. destruct H as [_ H].
  apply Z.ltb_lt. exact H.
Qed.

Lemma mem_inv_seg_below : forall m a, mem_inv m -> seg_addr a = true -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a H E. specialize (H a). unfold mem_ok_at in H. rewrite E in H.
  apply andb_prop in H. destruct H as [H _]. apply Z.ltb_lt. exact H.
Qed.

Lemma mem_inv_intro : forall m,
  (forall a, seg_addr a = true -> (bv_unsigned a < UTOP)%Z) ->
  (forall a b, m a = Some b -> ro_addr a = false /\ (bv_unsigned a < UTOP)%Z) ->
  mem_inv m.
Proof.
  intros m H1 H2 a. unfold mem_ok_at. apply andb_true_intro. split.
  - destruct (seg_addr a) eqn:E; [|reflexivity]. apply Z.ltb_lt. exact (H1 a E).
  - destruct (m a) eqn:E; [|reflexivity]. destruct (H2 a _ E) as [R B].
    rewrite R. apply Z.ltb_lt in B. rewrite B. reflexivity.
Qed.

Lemma bytes_at_rdn : forall m a bs k n,
  bytes_at m a bs ->
  (k + n <= length bs)%nat ->
  rdn segs m (wa (a + Z.of_nat k)) n = Some (firstn n (skipn k bs)).
Proof.
  intros m a bs k n (Ha & Hlen & H). revert k.
  induction n as [|n IH]; intros k Hk.
  - reflexivity.
  - rewrite rdn_unfold. rewrite (H k) by lia.
    destruct (nth_error bs k) as [b|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    rewrite wa_succ. replace (a + Z.of_nat k + 1)%Z with (a + Z.of_nat (S k))%Z by lia.
    rewrite (IH (S k)) by lia.
    f_equal. apply firstn_skipn_step. exact E.
Qed.

Lemma bytes_at_ov_read : forall m a bs k n,
  bytes_at m a bs ->
  (k + n <= length bs)%nat ->
  ov_read_bytes segs m (wa (a + Z.of_nat k)) n = Some (firstn n (skipn k bs)).
Proof. intros. rewrite ov_rdn. apply bytes_at_rdn; assumption. Qed.

Lemma bytes_at_read : forall m a bs (k : Z) n,
  bytes_at m a bs ->
  (0 <= k)%Z -> (Z.to_nat k + n <= length bs)%nat ->
  ov_read_bytes segs m (wa (a + k)) n = Some (firstn n (skipn (Z.to_nat k) bs)).
Proof.
  intros m a bs k n H Hk Hn. rewrite <- (Z2Nat.id k) at 1 by lia.
  apply bytes_at_ov_read; assumption.
Qed.

Lemma wr_at_store_ok : forall m a n (k : Z) (j : nat),
  wr_at m a n -> (0 <= k)%Z -> (k + Z.of_nat j <= n)%Z ->
  store_ok segs m (wa (a + k)) j = true.
Proof.
  intros m a n k j (Ha & Hn & H) Hk Hj. revert k Hk Hj.
  induction j as [|j IH]; intros k Hk Hj; [reflexivity|].
  cbn [store_ok]. destruct (wview segs m (wa (a + k))) eqn:E.
  2:{ exfalso. apply (H k); [lia|exact E]. }
  rewrite wa_succ. replace (a + k + 1)%Z with (a + (k + 1))%Z by lia.
  apply (IH (k + 1)%Z); lia.
Qed.

Lemma write_to_mem_spec : forall bs m (a : Z) (x : word),
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  write_to_mem m (wa a) bs x =
    if (Z.leb a (bv_unsigned x) && Z.ltb (bv_unsigned x) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (bv_unsigned x - a))
    else m x.
Proof.
  induction bs as [|b bs IH]; intros m a x Ha Hl.
  - cbn [write_to_mem length].
    destruct (Z.leb_spec0 a (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + Z.of_nat 0)); cbn [andb]; try reflexivity.
    exfalso; lia.
  - cbn [write_to_mem]. cbn [length] in Hl.
    rewrite wa_succ.
    rewrite (IH _ (a + 1)%Z x) by lia.
    pose proof (bv_unsigned_in_range 64 x) as Hx. unfold bv_modulus in Hx.
    assert (Ewa : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
    unfold bv_eqb. rewrite Ewa. cbn [length].
    destruct (Z.eqb_spec (bv_unsigned x) a) as [E|E];
    destruct (Z.leb_spec0 (a+1) (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + 1 + Z.of_nat (length bs)));
    destruct (Z.leb_spec0 a (bv_unsigned x)); destruct (Z.ltb_spec0 (bv_unsigned x) (a + Z.of_nat (S (length bs)))); cbn [andb];
    try (exfalso; lia); try reflexivity.
    + rewrite E, Z.sub_diag. reflexivity.
    + replace (Z.to_nat (bv_unsigned x - a)) with (S (Z.to_nat (bv_unsigned x - (a + 1)))) by lia. reflexivity.
Qed.

Lemma bytes_at_write_same : forall m a bs,
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  bytes_at (write_to_mem m (wa a) bs) a bs.
Proof.
  intros m a bs Ha Hl. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite write_to_mem_spec by lia.
  rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (a + Z.of_nat i)); destruct (Z.ltb_spec0 (a + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb]; try (exfalso; lia).
  replace (Z.to_nat (a + Z.of_nat i - a)) with i by lia.
  destruct (nth_error bs i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
Qed.

Lemma bytes_at_write_other : forall m a bs c cs,
  bytes_at m c cs ->
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  (c + Z.of_nat (length cs) <= a \/ a + Z.of_nat (length bs) <= c)%Z ->
  bytes_at (write_to_mem m (wa a) bs) c cs.
Proof.
  intros m a bs c cs (Hc & Hcl & H) Ha Hal Hd. split; [lia|]. split; [lia|].
  intros i Hi. unfold mrd. rewrite write_to_mem_spec by lia. rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb]; try (exfalso; lia);
  apply H; exact Hi.
Qed.

Definition upd_bytes (cs : list byte) (k : nat) (bs : list byte) : list byte :=
  firstn k cs ++ bs ++ skipn (k + length bs) cs.

Lemma upd_bytes_length : forall cs k bs, (k + length bs <= length cs)%nat ->
  length (upd_bytes cs k bs) = length cs.
Proof.
  intros. unfold upd_bytes. rewrite !app_length, firstn_length, skipn_length. lia.
Qed.

Lemma upd_bytes_nth : forall cs k bs i, (k + length bs <= length cs)%nat -> (i < length cs)%nat ->
  nth_error (upd_bytes cs k bs) i =
    if (Nat.leb k i && Nat.ltb i (k + length bs))%bool then nth_error bs (i - k) else nth_error cs i.
Proof.
  intros cs k bs i Hk Hi. unfold upd_bytes.
  destruct (Nat.leb_spec0 k i); destruct (Nat.ltb_spec0 i (k + length bs)); cbn [andb].
  - rewrite nth_error_app2 by (rewrite firstn_length; lia).
    rewrite firstn_length. replace (Nat.min k (length cs)) with k by lia.
    rewrite nth_error_app1 by lia. reflexivity.
  - rewrite nth_error_app2 by (rewrite firstn_length; lia).
    rewrite firstn_length. replace (Nat.min k (length cs)) with k by lia.
    rewrite nth_error_app2 by lia.
    rewrite nth_error_skipn. f_equal. lia.
  - rewrite nth_error_app1 by (rewrite firstn_length; lia).
    rewrite nth_error_firstn. destruct (Nat.ltb_spec0 i k); [reflexivity| exfalso; lia].
  - rewrite nth_error_app1 by (rewrite firstn_length; lia).
    rewrite nth_error_firstn. destruct (Nat.ltb_spec0 i k); [reflexivity| exfalso; lia].
Qed.

Lemma nth_error_write : forall m a bs c cs i,
  bytes_at m c cs ->
  (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  (i < length cs)%nat ->
  mrd (write_to_mem m (wa a) bs) (wa (c + Z.of_nat i)) =
    if (Z.leb a (c + Z.of_nat i) && Z.ltb (c + Z.of_nat i) (a + Z.of_nat (length bs)))%bool
    then nth_error bs (Z.to_nat (c + Z.of_nat i - a))
    else nth_error cs i.
Proof.
  intros m a bs c cs i (Hc & Hcl & H) Ha Hal Hi. unfold mrd. rewrite write_to_mem_spec by lia.
  rewrite wa_unsigned by lia.
  destruct (Z.leb_spec0 a (c + Z.of_nat i)); destruct (Z.ltb_spec0 (c + Z.of_nat i) (a + Z.of_nat (length bs))); cbn [andb];
  try (apply H; exact Hi).
  destruct (nth_error bs _) eqn:E2; [reflexivity|]. apply nth_error_None in E2. lia.
Qed.

Lemma bytes_at_write_inside : forall m c cs (k : Z) bs,
  bytes_at m c cs ->
  (0 <= k)%Z -> (Z.to_nat k + length bs <= length cs)%nat ->
  bytes_at (write_to_mem m (wa (c + k)) bs) c (upd_bytes cs (Z.to_nat k) bs).
Proof.
  ltac2:(KReplay.run1z (kr_t_Mem ()) [] "#%~^p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s4%6O1S17O1g002;Q10Q11Q!sD%S18O1S19pB1000g002]S1:g003;S1;Q!sD%<Q1:Q1<g003[S1=f4f3f2O3g005AS1>g005]S1?f2O2S1@g006;S1Ag006US1Bg006lS1Cf3!tO$7LS1DQ18f2O2O2Q!s2%4O2O2f2Q1=f7f6f5!t'$7lS1EQ1>Q1?f7O2Q!s3$g008GS1Ff7g008dS1G!si&6O2O1O2g009Dg009aS1H!v8$!v0&IQ1HQ!v$%JO2S1K!sR$:?S1Lg00:^S1Mf0!sr&7O2!sD$;6S1NQ19g00;PS1Of:g00=1S1PQ1Ff9Q1Gf1O1!tG+>HS1QQ18f8f1O3O3!vs%i201ipB1120O2Q1=g00>fS1Rf9Q!sn%!u2&f5O3f8g00?jS1Sf7Q1Cf6!s=%O3f0!v#&9!v#'Q1Ff:Q!uu+9!tT%Q1KO2Q1LQ!uD-:O2S1TO2Q!uB$Q1Of=!tH&<!u80Q!u3%;!u3/!u-,!tB';!tB$T!t;;;!xD%!t8'>!t8&=!t87<!t85Q1=Q1R!to,f:!v9$9O3f<Q1Sf;Q1Cf:!s8%!v4+!t,%!tO&<O2S1UO1S1V!tp9>O2S1W!ts/A!t<&@!ts7?!ts5g00AQS1X!wY&?!v=/?!tX+Q1Sf>Q1Cf=O1f<O3O2S1Y!vU+S1Z!tf1Q1Sf?Q1Cf>O1f=O3O!|\$[!tt+Q1RfB!tw&Af?!v5$>O3!s8'!u16Q1Sf@Q1Cf?!sQ%S1\!uB5S1]!zz$AlS1^Q1AQ1B!u&&Q1UO2S1_Q1WO2S1`!uW%g00BSS1aQ1?f=O2S1bQ1VO2S1c!uo$WO1S1dO2S1eg00C0S1f!u]$:!t%$G!}w%CUS1gQ1_Q1F!s@$!ss$0O2i211xpB0121S1hf=O1S1i!t,$g00D7S1j!sr$L!sx':Q1:g00D]S1k!t'$!s%%Fg00E=S1l!u?+ig00E`S1m!sZ$!sc+CQ1:f0!t?%!s`$hg00FES1nf=f=g00G2S1oQ1:f=O2O<S1pQ1UQ1VQ!s;$!un&qOBQ1WQ1d!s<'!ut$rO<f9O4S1sQ!v$$GLS1t!z?&?O2S1uO1S1v!yX%!tJ$!s7$wO2S1xQ1t!vh&y!sG'!s{$zg00H1S1{Q1?f@O2S1|g00HSS1}Q1Eg00HmS1~!sC&!yO$!v{'@O2S20f@O3!zj'f@Q1?!sL+20Q1?!z2&21!s[&AO2S22!w&%IIQ1IQ1JO2S23Q!t3$Q1IO2S24!tq'JO2!s?'KO2!yz%S25!s/'6!sN'!s\$7g00J1S28g00JM!t&%f1O3pB0000i222Ha!w_$2S29Q27Q28!sf'!t'+!{#$2S2:f1Q1og00K1g00KW!t4'O2Q24eO1S2;Q25!u>%L8S2<g00LXS2!y1$;Q2=O1g00MDS2>Q1:f1O2S2?g00MbS2@Q1:!sE$N@S2Ag00NdS2B!s;'OOS2Cg00OnS2DQ2Dg00PNS2Eg00PnS2FQ!sQ&Q2CQ!sG$Q!sB$QRS2G!t^%R=S2H!wn$?O2S2Ig00R`S2Jg00SGS2K!sA$3O2S2LO4g00SjS2MO7S2Ng00TJS2OQ2DO1Q2NO8g00Tl!tA,EO2S2Pg00UNf0f2!vA%V@S2Qg00V`S2R!xm%!s6$W@f0f!vP$RO3dg00Wl!td%f1O3O4S2Si234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!x3$6!sr$>!~E&S2T!s3&!w1$U!x<-6f0fHf>O2i277__arith!sv$7i286__sat3!s6$8i29!s6%2!s6$9!s<':2z1!s2$:i2;2H!s2%;i2<5cstr0!s5$<i2=4cstr!s4$=i2>4Hkl!sB%>Q1XQ1ZQ1]g00XKS2VQ1L!~?$L!#80%@Q1Gf0!#7o'i2?1n!u\$?Q!~L$Q1vQ1xQ1yQ1zQ1|Q21Q!|T$Q23Q26Q29Q2:Q!zQ'!s>$<Q!zJ2XiS2W!sA$!zP$!}L$Xf1g00YGS2Y!xO$O4S2ZQ!z_&Q2A!z&7Q!zA9Q!z<'YeS2[!t6$LQ!z&&!#Ag%2S2\O3S2]Q!zJ$Z!zb$!zh&IO2Q17O3S2^O4Q!zM%_Q!zH+_O8Q2PQ2S!y@%!y4%!y'%!x{%i2@4__x2!s4$@!u{&!vz%0!y%%`!#=N%!s:$1!uv%a!~X36!s+$@f0!#>:+GO2S2bO1S2cfHf:O!tK%7!y2%!y>/!y8%!y2%!y%%!xy%!xq'Yg00ZkS2d!#=X,g00\YS2eQ1`!xT$!#:w2Q!#:r%cQ!#:F6Q!#:A0Q!#:<,bQ!#9O+!#9D,rO<!ygZ!yj5Q!ye&Xf1!yj&3O2S2fO4!yX_Q!y5$!yP%g00]DS2g!yU+h!y2+i!y2,i!y2C!y&%i2A4__x3!s4$AS2j!ve->Q2`f2!y4%2af3!y&7!s+$AS2kf0Q2c!y6,EO2O1S2lf4f8O4!y3YO4O4O6!xI$[g00]i!s1$!#CH$\O2S2m!#C^%2f0O!{J%?!#ER'@O2S2nQ2d!#Bw,Q2e!#BV+?O1!#BN$2oQ2n!{j'!#=#%?O2S2p!#>K$2qQ1GQ2nO1S2rO2!zM92oQ2q!zMN?O1Q2pQ!#A^DQ1nf?f?!#A%$f?O2O<!zu,BQ2nQ2r!#AF%2rO2S2sO<Q1^Q1Mf1Q2m!#>h%Gf1O!sw$2mO1S2tO2S2u!u@-M!t;$~g00^ES2vf1!sY+!#BH$!#Fp%Q2mQ2t!t='tO2O<f0O4Q2uQ!#FQ-@O1Q1uO2S2w!wT&AO2S2xO2S2!#BF$FQ20Q1wO2S2z!te$xO1S2{O2S2|!w#:w!v[$hf@O1S2}!sc$!w6N@O1Q2}!w6J@f@!w6&@O2O<S2~Q1uQ1w!v+'wO2S30OBQ2xQ2{!v,'{O2S31O<f<O4Q2|Q1tf3O1!#B&&Gf!}d$Q!#Er'CO2S32O1S33!sJ+Q!s7%4O2S35!sQ,BO2S36!sr-Q36O1S37!sv-Q1SfEQ1CfDO1fCO3O2S38!sY08!tN%{Q1?fEO2S39Q1}Q1E!#Dy$fE!#FG1!sI$:fE!#FG,E!#FG-3:!#FG+3;!s[&FO2S3<Q!#6072jQ2k!#9:-LO2S3=O1S3>!s;,JO!uy$?f4f:!#3?&i2B!#?h$5!s6$Bi2C!s6%!sF%C!s<'D2z!#5?$Di2E2H!s2%Ei2F5cstr!#@M$Fi2G!s5$!#@>$G!#3}4i2H3Hi!#@2$H!#42&!|\$nO2Q2VQ19Q2Q!#WR$^gS3@g00_ES3AQ1FfBf@O2S3B!s2$Q1Gf2O1O2S3!x\$Dg00_bS3EQ3CQ1FQ3B!yb$!#Tv$!#Ra$Q1Cg00`?S3FQ3CQ3BO2O1O3!sE&Af2O3S3Gn010!s#$20000Q19!#Qr$f0!#QE+!}?$AO1f@O3f3O3O3i2I1o!{Q$I!u</Q!u7$`\S3H!|7&f!#Z1$a<S3If2Q2w!to/g00a\S3Jf2!sT&O2O3Q!ta<!t2+Q!v>%C!~i$3K!s2$!{|+S3!xz$MQ3EQ3L!v9$KQ2r!v90@Q1CQ3FQ3LQ3K!v40Bf3O3!tN1f0O!#:q$Ig00b3Q3BQ3C!uL$bVS3NQ1>!s9'Q3DO2Q3MQ2QQ!s?%1FfDfBO2!s/$Q1Gf4!u[$2!uG2f1Q3EQ1FfFQ1Gf6!u=%OQ1F!s:$fDO2S3PQ!~&%QO2S3R!uA+C!uA'OQ3P!uA0Ef6O3S3S!vl2!vc,H!~A'6O2Q3If6!#6q%DO1Q32!vO0CQ3Jf6!sC&!wl%!s~2O3f!#3#$FfEfC!uh%EQ1Gf5!uh%S3Tg00c9!tw$!u:$U!vB$~!s7'Q3RO2S3V!v$&GQ1Gf7!#3m$!u}$G!#3\$!~:'!v2$WO1S3X!t,%Y!w<'~Q1FfHQ1Gf8!se-HfFO2Q2l!sS%Z!yh32Rf!w;$[!ug&G!vu&1FfJQ1Gf:!sq&fJfH!v8$1O3S3\!sT&If:O3S3]!w1AHO1f:O2S3^Q3If:!w4&HO1Q2b!w40GQ3Jf:!sC&!w4%!t%2S3_!w7%!uc$IQ1Gf9!uc-IfG!vJ/F!#\N$O2S3`g00c\!t\0a!vT$A!s:-Q3^O2S3b!u-&IO1f;O2S3c!w%'!sS$JO1f<O2S3d!vk5Q2!x;$e!uG&K!vl,NQ1Gf>!vl'NfL!vl,f!sT&Mf>O3S3g!vl:f1Q3If>!v]&LO1!u\&K!uX%hO2S3i!vj+KQ3J!#J,$L!vj'!t#2S3j!vj%!uL$KO1f=O2S3kg00dBf>Q!sx%l!uo$M!s6&Q3iO2S3mQ3If?!tX&MO1Q3=!tS%n!vH'Mf@!sE&N!tw+M!x[%S3o!vW1!vL'O!vL,RQ1GfB!vL'RfP!s_%pO1S3qO3S3r!sZ&QfBO3S3s!uQ3t!t''!{?'OQ3J!#7w$P!#3m$uO3S3vQ!sa5w!v4%Mf!#Bi&O!u8+N!u8'xg00dhQ1LQ19!t/'O2S3yQ3yQ3qQ3uQ1o!sE%!#If$Q3yO2Q2e!up$L!sI%O3!#>k-Q3pO2S3z!s4'F!uy&!#>T%PO2S3{!tL%|O3!#Cg,NQ1!x{$G!st%O1!#CS$g00eE!t/'!#F:&f0!#6#$NQ1Lf1f0O3g00eb!s1$2O3i2J1ypB012J!#CV%3qQ3z!#CyHQ3pQ3p!#CP%3pO2O<Q3uQ3|Q!#d89fE!#E;,:!v#-F!t^&2i2K1m!t5$K!#Ka$g00fe!#>S$B!#H$-!yA$S3}!xN&Q3{!#E}IPfP!#E}%PO2O<S3~OB!#Is'B!xo&P!xo+OO2S40O2S41O2S4!#J7&!tZ$F!tD$GQ40O1S4!#C[$44!#J?4Q2v!u8,3}Q41!#Hd%PO1S45Q43O2S46!#HgMPO1Q45Q3~Q40Q43!v5&!tQ$BO<S47f0O4S48Q44!#K&&CfQO1fCO2S49Q1>!y{&QO2Q1GfC!vl$4:!#V49!sb$Q1hfQO1S4;!w0JQfQ!w0&QO2O<!#@H$C!x3/!tE$O<S4<f5O4S4=Q4:!wP&D!wF&SO2S4>O!w>'D!{^%4>O1S4?O2S4@!w69D!sT+!t;'DO1O2Q4>Q4!#O~%Q4?!tf$BO4S4AQ4@!#NM/S!xq+RO2S4BO2S4C!s8&TO2S4DO!#R\0S!#:#$4BO1S4!#=X%4DO1S4FO2S4G!vz94C!xz&SO1S4HQ!s`%!xwLSO1Q4H!wWJSfS!wW&S!}b$4BQ4E!v&'EO2OBQ4DQ4F!s9'F!v=$OO4S4IQ4GQ1tfF!#M3,fF!yL%J!#N2+VO2S4KO1S4L!#MZ+4K!sN%M!sN,UO2S4NO1S4O!sN-N!sN%P!#N,%WO2S4Q!#N,/!#um&!#N,&!sI$RfW!#N,,W!#N,-4R!#N,+4S!s[&XO2S4T!sk${!#6w+KO1f!~F$UO2!tB/Q!s7%!#7],4!u4$VQ4U!tE,Q4U!tF0V!tF+!#8+/LO1f!#G=%!tL/Ff]Q1GfM!#;E&]f[!u%%W!tZ3!uw2!s7$S4XQ4!uy-Q4!uz1X!tZ7Ff^Q1GfN!tA'^f\!#;1$Q!#Q=6p-0Q!zG,!#7w+gLS4YQ2=g00glS4Zg00hXS4[!sD%iAS4\!s1&jS4]Q!s%1g00jIS4^O1O1S4_O1S4`O1S4aO1S4bO1S4cO2S4dQ!sv'jhS4e!s1%kQ!s-%l!#g6'4fQ!t;$Q4aO2S4gO3S4h!s9'^O2S4iO3S4jO3g00lPS4kO2Q!u3$Q4Z!t1%Q!t+$Q4fQ4dO3S4l!s='gQ4iO3O3S4mQ!s^A!t=%bO2S4nO3S4o!sH'!s?%`O2S4p!st$S4qO3S4r!sw9n!t$4pO3S4s!tW&!s[9d!t~-!t`2_O2S4tO3S4u!sf+S4v!si'v!sr4!s]%]Q4c!v|%w!th4pQ!sr%!t\DnQ4j!sMFh!s/'t!tR4^!tR%x!vW&yO3S4z!sy=!w~/!tz+!s/%u!x8+{!sf=oQ4{!sB;!uu+s!t}-!td$|!w_It!sM@r!sB;wQ4m!sB>!tk2tQ4xO3S4}!t;,!#k8%!wx%!s$=!#kX2!s+/>Q1:f6O2f4Q!#rC'f2!s>&5O2S4~O4f1Q!#k~Eg00m<S50!sB;`S51!#l^UIg00nDS52g00nkS53!s<$!v2$!#sF%4O2S54!#sT+!#m$&1O2S55O3!sT&54Q2hO3O3S56!#m?%!tIBLg00oNS57Q!sX+O7Q!u<W56Q2JQ2I!tFJQ57!sS,!tC$!#o5'!#pA8!w<9!tyX2IQ52Q!w,%55!vt'5O2S58O3S59!u:I\Q57Q!sS+!vU[9!vUO\!vU~!{&$105S5:!sB7f8O6S5;!uDB8!to$h!v2a2h!v2N!tA&!v2O!y3C2J!u9,!sr,!{6F\!tS'8!s$%!#w<F!#w4$i2L4__x4!s4$Li2M4__x!sN%Mi2N4__x!sV%Ni2O4__p!$+1$O!#@q7!#B[/!#Am$3f4O2S5<!s2%2O2S5=O2S5>!#BO&f0Q5>!#Bl,5>!#Bl,f!$47+!t&2f5f6O2S5!sQ,2Q5?!sn/?!sn/2!sn2f8!s?&7f4!#G4,4!sZ/7!sZ->Q1?f5!sA+4f5!$;~,!s+5!#zY1!s+$L!s+$M!s+$N!s+$Of0!#Hw%aO2f8Q1GfSO1fcfaf6f4f5f7f9f^O;!#n_&P!#nO$!#{&$Pi2Q!s6%6!s6$Q!s<'R2z!#o%$Ri2S2H!s2%Si2T2z!xt%Ti2U2H!s2%U!s+$D!s+$E!s+$!#nk5!s+$Hi2V2l!yd%V!s+%O4O!ve%9Q!#\>+eQ!#[{65@O3ei2W2l!#|2$Wf0O1g010YS5AQ3xO1S5Bg0112S5C!sz'rQ3sO3S5DQ1^Q5AQ42O1!s-$4O1S5Eg011QS5FQ!#Ve/46O2Q47O3f0O4S5GQ5EQ!#S0$!#Qk$!#NZ/4JQ4LQ4MQ4OQ4PQ4QQ4SQ!#L[$!#IK6!{[6!#?C2!#Aq-yO3S5H!#?m35H!#?I3!#?,8ff2Q!#>b&!#?9,!|_$If5!#?<+O4S5J!$+%B!#:fP!#7297O6S5K!#5oA5Q57Q2L!#4B%S5LO7S5M!#78XL!#78/S5N!tJH!sV,O!#7>Eg012:S5P!tmU54Q52!#A:&!#=g&2g!$Pw+O2S5QO3!t]+RO6S5S!#8v`!#B~$\Q54O3S5T!tP,!s@+2LO3S5UQ!tI0V!tD+5;!#8tR!#8l$!#8d$!#8N$i2X4__p!~+%X!|&9!#6h$5!#62'0O3O2S5W!#6k%0!$@t$5X!sG'Q1?O3S5Y!#6q$~f3Q1Ff5!{V%ZO2S5[g012^S5\!$Dt%5]Q1~Q5<Q1FQ5=f5O2O2S5^f9!#7;WO!s+$Xf0Q5\!#7>%]O2S5_f4Q1!#pA&\O2O1S5`Q1GfOO1f_f]f5f<fEO!$3%$!#7C$!#~l$!$3A$Ci2Y2z!#~W$Yi2Z2H!s2%Z!#6m@!s+$Wi2[2n!#~e$[!#9t%!#6k-@Q2Rg013;S5aO2S5b!#6{8cO3e!wo$?f0O1i2\1bi2]1ri2^1ln10212\12]01021112^1112?!tC$\!s+$]i2_2l!#>8$_f0!#7+$3kO1S5dQ3lQ3mQ!#o@'!#n{'!tt/5af!{q$!#8k9fO3f1Q3xQ5CQ5DQ!#e_'5AQ49!#8B%:O1S5gQ5FQ!#eg$4;!#dA'Q4<O3f5O4S5hQ5g!#87h!{63!#875}!#Up&5i!sE7y!#PZ3S5j!#8:>5I!#8:$!$CX'5k!#7{~!#7{'6O6Q!#7K$l!s`<KQ!#6IG!#FaF54!#4B'm!#JdC!#7;V5!t42nO6S5o!u0`5U!sz$T!sz+p!#6L3!#6NYO!#6@$i2`4__p!$,#$`!zA9!#6N$4!#6,%3!#6N&q!#6d-3!#F32!sI$rQ1>!#6H&sQ!#6>&!$&u%4!sJ%t!s2%5O2S5uO2S5vf:!#FaW!#6F%!s+$`!#6L%>f]!#8<%wQ!#6O%!#6=,8f;fI!#Ff&!#63$!s+$8!s2-Y!s+$!#63AS5x!s/$[!s+$W!#6075a!$#k$5y!#4;8z!#6'&!#5@%B!#4D%!#Dy$!#3hjQ!#DvDzO3S5{!#3h%|!#3L+!#3G'!#CzE!{\D!#?sD!#>w,!sH;!{s-K!{s`!#?C%!#?26>f4f2O2!z{+S5}Q5]Q5^Q5v!#>/9!#>5I!za$f4Q!#=k0;f<fEfI!#=m<!zTMi2a2n!$=a$a!s+%!zW;!#=\$~!zW860!zW'[f0O1!#=MF!sT$?!sTKi2b2l!#u\$b!#={'`O1S61Q3aQ3bQ!$1_'!$1Q15bQ3f!$/f3Q!$/f%3k!#>b;!se,r!ug62Q!$,B%!#>X$!vP&sQ3vO3S63!#>f%!#OCm!}N<5|!s/'i!#Nu7!#N<\!#M,;5;!#<`%S64!}7DR!#<6Y5VO6S65!#;aCN!~?,!#?%89O6S66!~ZhB012X!s+$!#;M::Q1}Q5WQ1Ef6Q!#JM$S67Q5[!~l$!#:{&5rf;!~u_!#:d4!#:Z&!#It5fZO!~W%!#:]`6!sY%W!s+%!#3+'62Q5@!#:531o!{v%O2S69!sP-c!#3-X!~R&!#IG<62Q!#Hx/!}F,sO3S6:!}F&!#;h$!u@&!#5F$_!u@0!#<O'b!#<O,6:!#<O/5xi2c2n!#M@$c!s+%!sk/!#5c+a!u[P!#69y!sT$^!#63'TO1Q3UQ3VQ!$Dl'!$DH15eQ3\!$B\3Q!$B\%3`!#6oBy!#6o`y!#6o8;!#6o0!#6a~!#6a&!#A-5|!#w_:s!#Mj6!#7+-!#ME[!#Lf<NQ5K!#oUG!#L9Dn!#7KZpO6S6<!#K7q!#6`?}Q5qQ1EQ5X!#YK$Q5rQ5sQ5v!#6]'!#J:l5Y!#J0~S6!s5%!#6Q3;!#6Q6!#47-!#?>~!#?>&!{B,gQ4q!{^;h!#Vi+!#?d~!#?d/NQ5;!{^j!#K$e!{d-66O8S6>!#?Q~!#?Q7Q5Xf6!{r'1~f4Q1Ff6!#bR%6?!#S[,~Q5uQ1FQ5t!sW%S6@Q1>Q5Z!#cU$6O2S6A!#L8,f<!s-%S6B!#@>qY!#@>88!#LI%=!|me!s+$_!s+$a!|j0!#?k{;!#?k,!#A,+;!#?=H!~+~!~+3!#:m'!$40=h!#:oB!~7D!#J:E!}WE!#U{p!#I}+!}T~!}T'67!}E$>f6f4!|a-Q1~f5Q1Ff7!}j'!}T-6A!}T$Z!%Bv$!}4'!}1r!#JI98!#VV$!}1l!#GA3;!#GA~!#GA,!#Fk$!#UpD~!#F#`~!#F#8C!#F#~!#F#8!~D85!$@G;g!#=Jc!~9h!#UoC!#US,!#<C~!#<C1!}m%6?Q6@!}Q,!#;Esw!#;E~B!#E4$!$/a$!#;H$!#RE,C!#E4,b!#E4<!#Es%b!s+$c!se0c!}|Y^!#</CC!#Tt0!#Tf2!uG%!#3^$b!t`0!#<O'^!#<O~!y;,5j!#v%8?f3Q2fO4f3!%46+3!$/3-!%43`!#tR$Q!$<53!#<M~!#<M'!#_E95O!#_BZ!#jj02UQ2UQ5}Q5]f7!||R!#jF56!#:n$O!|F%!|X%B!s+$C!s2-!$8lId2n!uG%d!s+%!z:/!#:r+c!{tP!#[c~!#[cK!$n~$Q1SfAQ!%$K%?O!%^1%13[!s<-f2Q2eQ2yQ!%3#=2z!%2pR0Q!%2:'!%2/,31!$kM'2Q2xO2S6!$AT$Gf2O1!%2H$6F!$fl82!sL'!$fl'!%U~$!t$,S6Gf0O4S6HQ6F!$fg/AO!%,{$S6IQ36!#zE%FQ22Q2rO2Q37O2S6J!uu96I!$f<%AO1S6!%&\$!v+NAO1Q6K!$f<IAfA!$f<%AO2O<!%9{%2sOBQ36Q37!$q>&7O2O<f=O4S6LQ6JQ1tf4!$f4-4O1O2S6MQ1tQ3WO1S6!%'G$?Q3XO2S6OQ33Q35Q39Q3;Q!%3^B3>Q3?f4f9!%?V/!#:\YO4Q2eQ6EQ6FQ6GQ!wr%!u<06MQ6NQ!trJ!#3i%!%DY2!%Jt_Q2LQ52!$Kg+S6P!#@>+P!#5dH!xV'~!%J-$Q1~!%I{$!#5D4!w#%1Gf=O1!%If1!w%\S6QO6O6!%_Y%CQ1PQ3B!~a%!s2$CO1O2g015FfCQ3Bf?fBfAf2f>!wVj!#Eo+z!#Ed1!wiON!#:bB!$QQF\!$QQP!s[%]!$QQ,!x\N2TQ1@!}<'Ff2f3O!xa/!xg4fKfMfCfH!|fg!x$c!#V_Ns!$+V$6R!#KO36R!$JEH5I!$JE,!%O%E!$9%Q!$IcH!$W#'!$YoY\!$Yo0!$9bf[!tm&2hO3!$8_/!s}f2LQ54!s}%!%XD'!{|J!sf%]!te+!sf+O!$0Ew!$HQ11!$X;,1!$X;$!$H>&>!#ce$3O2f4!s6+2!$XC$!%Yu'Q5<!s8+!#ONX!$XB'KO2f4!#;W%KfMf5f9f?O9!}ugQO:O6i2e2Hi!s9$!#EQ$!s+%0O4O4i2f1H!s5$fi2g3Hcl!s3$g!%/~$n20!#WV&12!s/&i2h2H!#?K$hi2i2Hc!s2$i!sX+1!sX3!tH$hi2j3Hk!t,%ji2k2Hk!s2$ki2l3Hat!s3$li2m2bs!s2$mi2n1!sJ%ni2o2c!s=%oi2p1!tB%p!s+$Ko").
Qed.

Lemma wview_write_mono : forall m a bs x,
  wview segs m x <> None -> wview segs (write_to_mem m a bs) x <> None.
Proof.
  intros m a bs. revert m a. induction bs as [|b bs IH]; intros m a x H; cbn; [exact H|].
  apply IH. unfold wview in *. destruct (bv_eqb x a); [discriminate|]. exact H.
Qed.

Lemma wr_at_write : forall m a n c bs,
  wr_at m a n -> wr_at (write_to_mem m c bs) a n.
Proof.
  intros m a n c bs (Ha & Hn & H). split; [lia|]. split; [lia|].
  intros i Hi. apply wview_write_mono. apply H. lia.
Qed.

Lemma write_to_mem_some : forall bs m (a : word) x b,
  write_to_mem m a bs x = Some b ->
  m x = Some b \/ (exists i, (i < length bs)%nat /\ x = wa (bv_unsigned a + Z.of_nat i)).
Proof.
  induction bs as [|b0 bs IH]; intros m a x b H; cbn in H.
  - left; exact H.
  - destruct (IH _ _ _ _ H) as [H1 | (i & Hi & Hx)].
    + destruct (bv_eqb x a) eqn:E.
      * right. exists 0%nat. split; [cbn; lia|]. unfold bv_eqb in E. apply Z.eqb_eq in E.
        apply bv_eq. rewrite wa_unsigned. 2:{ pose proof (bv_unsigned_in_range 64 a); unfold bv_modulus in *; cbn [Z.of_nat]; lia. }
        cbn [Z.of_nat]. lia.
      * left; exact H1.
    + right. exists (S i). split; [cbn; lia|]. rewrite Hx. unfold wa. apply bv_eq.
      rewrite !Z_to_bv_unsigned, bv_add_unsigned. change (bv_unsigned (1:word)) with 1%Z.
      unfold bv_wrap. rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma store_ok_wview : forall m a j i, store_ok segs m a j = true -> (i < j)%nat ->
  wview segs m (wa (bv_unsigned a + Z.of_nat i)) <> None.
Proof.
  intros m a j. revert a. induction j as [|j IH]; intros a i Hs Hi; [lia|].
  cbn [store_ok] in Hs. destruct (wview segs m a) eqn:E; [|discriminate].
  destruct i as [|i].
  - replace (wa (bv_unsigned a + Z.of_nat 0)) with a. { rewrite E. discriminate. }
    unfold wa. apply bv_eq. rewrite Z_to_bv_unsigned. cbn [Z.of_nat]. rewrite Z.add_0_r, bv_wrap_small; [reflexivity|apply bv_unsigned_in_range].
  - specialize (IH (a + 1) i Hs ltac:(lia)).
    replace (wa (bv_unsigned a + Z.of_nat (S i))) with (wa (bv_unsigned (a + 1) + Z.of_nat i)); [exact IH|].
    unfold wa. apply bv_eq. rewrite !Z_to_bv_unsigned, bv_add_unsigned. change (bv_unsigned (1:word)) with 1%Z.
    unfold bv_wrap. rewrite Zplus_mod_idemp_l. f_equal. lia.
Qed.

Lemma wview_not_ro : forall m a, wview segs m a <> None -> m a = None -> ro_addr a = false.
Proof.
  intros m a H Hm. unfold wview, ro_addr in *. rewrite Hm in H.
  destruct (find_segment segs (bv_unsigned a) 1) as [seg|]; [|reflexivity].
  destruct (seg_writable seg); [reflexivity|]. exfalso; apply H; reflexivity.
Qed.

Lemma mem_inv_store : forall m a bs,
  mem_inv m -> store_ok segs m a (length bs) = true -> mem_inv (write_to_mem m a bs).
Proof.
  intros m a bs Hinv Hok. apply mem_inv_intro; [intros x; exact (mem_inv_seg_below _ _ Hinv)|]. intros x b Hx.
  destruct (write_to_mem_some _ _ _ _ _ Hx) as [H | (i & Hi & ->)].
  - exact (conj (mem_inv_ro _ _ _ Hinv H) (mem_inv_ov_below _ _ _ Hinv H)).
  - pose proof (store_ok_wview _ _ _ _ Hok Hi) as W.
    destruct (m (wa (bv_unsigned a + Z.of_nat i))) eqn:E.
    + exact (conj (mem_inv_ro _ _ _ Hinv E) (mem_inv_ov_below _ _ _ Hinv E)).
    + split; [exact (wview_not_ro _ _ W E)|].
      apply (mem_inv_seg_below _ _ Hinv). unfold wview, seg_addr in *. rewrite E in W.
      destruct (find_segment segs (bv_unsigned (wa (bv_unsigned a + Z.of_nat i))) 1); [reflexivity|].
      exfalso; apply W; reflexivity.
Qed.

Lemma wview_below : forall m a, mem_inv m -> wview segs m a <> None -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a Hinv W. destruct (m a) eqn:E.
  - exact (mem_inv_ov_below _ _ _ Hinv E).
  - apply (mem_inv_seg_below _ _ Hinv). unfold wview, seg_addr in *. rewrite E in W.
    destruct (find_segment segs (bv_unsigned a) 1); [reflexivity|]. exfalso; apply W; reflexivity.
Qed.

Lemma mrd_below : forall m a b, mem_inv m -> mrd m a = Some b -> (bv_unsigned a < UTOP)%Z.
Proof.
  intros m a b Hinv H. unfold mrd in H. destruct (m a) eqn:E.
  - exact (mem_inv_ov_below _ _ _ Hinv E).
  - apply (mem_inv_seg_below _ _ Hinv). unfold seg_addr. unfold seg_rom, memory_read in H. cbn [Z.of_N] in H.
    destruct (find_segment segs (bv_unsigned a) 1); [reflexivity|discriminate].
Qed.

Lemma bytes_at_below : forall m a bs,
  mem_inv m -> bytes_at m a bs -> bs <> [] -> (a + Z.of_nat (length bs) <= UTOP)%Z.
Proof.
  intros m a bs Hinv (Ha & Hl & H) Hne.
  destruct bs as [|b0 bs'] using rev_ind; [congruence|].
  rewrite length_app in *. cbn [length] in *.
  specialize (H (length bs') ltac:(lia)).
  rewrite nth_error_app2 in H by lia. rewrite Nat.sub_diag in H. cbn [nth_error] in H.
  pose proof (mrd_below _ _ _ Hinv H) as B. rewrite wa_unsigned in B by lia. lia.
Qed.

Lemma wr_at_below : forall m a n,
  mem_inv m -> wr_at m a n -> (0 < n)%Z -> (a + n <= UTOP)%Z.
Proof.
  intros m a n Hinv (Ha & Hl & H) Hn.
  specialize (H (n - 1)%Z ltac:(lia)).
  pose proof (wview_below _ _ Hinv H) as B. rewrite wa_unsigned in B by lia. lia.
Qed.

Definition ro_byte (a : Z) (b : byte) : Prop :=
  seg_rom segs (wa a) = Some b /\ ro_addr (wa a) = true.

Lemma mem_inv_ro_read : forall m a b,
  mem_inv m -> ro_byte a b -> mrd m (wa a) = Some b.
Proof.
  intros m a b Hinv [Hro Hnw]. unfold mrd. destruct (m (wa a)) eqn:E.
  - exfalso. pose proof (mem_inv_ro _ _ _ Hinv E). congruence.
  - exact Hro.
Qed.

Fixpoint ro_bytes (a : Z) (bs : list byte) : Prop :=
  match bs with
  | [] => True
  | b :: bs' => ro_byte a b /\ ro_bytes (a + 1) bs'
  end.

Lemma ro_bytes_nth : forall bs a i b, ro_bytes a bs -> nth_error bs i = Some b -> ro_byte (a + Z.of_nat i) b.
Proof.
  induction bs as [|x bs IH]; intros a i b H Hn; [destruct i; discriminate|].
  destruct H as [H1 H2]. destruct i as [|i]; cbn in Hn.
  - inversion Hn; subst. rewrite Z.add_0_r. exact H1.
  - replace (a + Z.of_nat (S i))%Z with (a + 1 + Z.of_nat i)%Z by lia. apply IH; assumption.
Qed.

Lemma ro_bytes_at : forall m a bs,
  mem_inv m -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
  ro_bytes a bs -> bytes_at m a bs.
Proof.
  intros m a bs Hinv Ha Hl H. split; [lia|]. split; [lia|].
  intros i Hi. destruct (nth_error bs i) eqn:E. 2:{ apply nth_error_None in E; lia. }
  apply mem_inv_ro_read; [assumption|]. eapply ro_bytes_nth; eassumption.
Qed.

Lemma bytes_at_app : forall m a bs1 bs2,
  bytes_at m a (bs1 ++ bs2) <-> bytes_at m a bs1 /\ bytes_at m (a + Z.of_nat (length bs1)) bs2.
Proof.
  intros m a bs1 bs2. unfold bytes_at. rewrite app_length. split.
  - intros (Ha & Hl & H). repeat split; try lia.
    + intros i Hi. rewrite (H i) by lia. rewrite nth_error_app1 by lia. reflexivity.
    + intros i Hi. replace (a + Z.of_nat (length bs1) + Z.of_nat i)%Z with (a + Z.of_nat (length bs1 + i))%Z by lia.
      rewrite (H (length bs1 + i)%nat) by lia. rewrite nth_error_app2 by lia. f_equal. lia.
  - intros ((Ha & Hl1 & H1) & (Ha2 & Hl2 & H2)). repeat split; try lia.
    intros i Hi. destruct (Nat.ltb_spec0 i (length bs1)).
    + rewrite nth_error_app1 by lia. apply H1. lia.
    + rewrite nth_error_app2 by lia. rewrite <- (H2 (i - length bs1)%nat) by lia. f_equal. f_equal. lia.
Qed.

Lemma bytes_at_nil : forall m a, (0 <= a <= 2^64)%Z -> bytes_at m a [].
Proof. intros. split; [lia|]. split; [cbn; lia|]. intros i Hi; cbn in Hi; lia. Qed.

Lemma bytes_at_bound : forall m a bs, bytes_at m a bs -> (0 <= a /\ a + Z.of_nat (length bs) <= 2^64)%Z.
Proof. intros m a bs (Ha & Hl & _). lia. Qed.

Lemma bytes_at_ext : forall m a bs bs', bytes_at m a bs -> bs = bs' -> bytes_at m a bs'.
Proof. intros; subst; assumption. Qed.

End WithSegs.

Definition le8 (v : word) : list byte := word_to_le_bytes 8 v.
Definition le4 (v : word) : list byte := Z_to_le_bytes 4 (bv_unsigned v).
Definition le2 (v : word) : list byte := Z_to_le_bytes 2 (bv_unsigned v).
Definition le1 (v : word) : list byte := Z_to_le_bytes 1 (bv_unsigned v).

Lemma length_Z_to_le_bytes : forall n z, length (Z_to_le_bytes n z) = n.
Proof. induction n; intros; cbn; [reflexivity| now rewrite IHn]. Qed.
Lemma length_le8 : forall v, length (le8 v) = 8%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le4 : forall v, length (le4 v) = 4%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le2 : forall v, length (le2 v) = 2%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.
Lemma length_le1 : forall v, length (le1 v) = 1%nat. Proof. intros; apply length_Z_to_le_bytes. Qed.

Lemma bytes_le_to_Z_to_le_bytes : forall n z, (0 <= z)%Z ->
  bytes_le_to_Z (Z_to_le_bytes n z) = (z mod 2 ^ (8 * Z.of_nat n))%Z.
Proof.
  induction n as [|n IH]; intros z Hz.
  - cbn. rewrite Z.mod_1_r. reflexivity.
  - cbn [Z_to_le_bytes bytes_le_to_Z]. rewrite IH by (apply Z.shiftr_nonneg; lia).
    rewrite Z_to_bv_unsigned. change (bv_wrap 8 z) with (z mod 2^8)%Z.
    set (w := (8 * Z.of_nat (S n))%Z). set (w' := (8 * Z.of_nat n)%Z).
    assert (Hw : (w = w' + 8)%Z) by lia. assert (Hw' : (0 <= w')%Z) by lia.
    apply Z.bits_inj'. intros k Hk.
    rewrite Z.lor_spec, Z.shiftl_spec by lia.
    rewrite <- !Z.land_ones by lia. rewrite !Z.land_spec.
    destruct (Z.ltb_spec0 k 8).
    + rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite (Z.ones_spec_low 8) by lia.
      rewrite (Z.ones_spec_low w) by lia. rewrite orb_false_r. reflexivity.
    + rewrite (Z.ones_spec_high 8) by lia. rewrite andb_false_r. rewrite orb_false_l.
      rewrite Z.shiftr_spec by lia. replace (k - 8 + 8)%Z with k by lia.
      destruct (Z.ltb_spec0 k w).
      * rewrite !Z.ones_spec_low by lia. reflexivity.
      * rewrite !Z.ones_spec_high by lia. reflexivity.
Qed.

Lemma le_bytes_to_word_le8 : forall v : word, le_bytes_to_word (le8 v) = v.
Proof.
  intros v. unfold le_bytes_to_word, le8, word_to_le_bytes.
  rewrite bytes_le_to_Z_to_le_bytes by (apply bv_unsigned_in_range).
  apply bv_eq. rewrite Z_to_bv_unsigned. change (8 * Z.of_nat 8)%Z with 64%Z.
  pose proof (bv_unsigned_in_range 64 v) as Hr. unfold bv_modulus in Hr.
  rewrite Z.mod_small by lia. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma bytes_le_to_Z_le4 : forall v : word, bytes_le_to_Z (le4 v) = (bv_unsigned v mod 2^32)%Z.
Proof. intros. unfold le4. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.
Lemma bytes_le_to_Z_le2 : forall v : word, bytes_le_to_Z (le2 v) = (bv_unsigned v mod 2^16)%Z.
Proof. intros. unfold le2. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.
Lemma bytes_le_to_Z_le1 : forall v : word, bytes_le_to_Z (le1 v) = (bv_unsigned v mod 2^8)%Z.
Proof. intros. unfold le1. rewrite bytes_le_to_Z_to_le_bytes by apply bv_unsigned_in_range. reflexivity. Qed.

Lemma Z_to_bv8_mod : forall x y, (x mod 2^8 = y mod 2^8)%Z -> Z_to_bv 8 x = Z_to_bv 8 y.
Proof. intros. apply bv_eq. rewrite !Z_to_bv_unsigned. change (bv_wrap 8 ?a) with (a mod 2^8)%Z. exact H. Qed.

Lemma shiftr_mod_mod8 : forall z k w, (0 <= k)%Z -> (k + 8 <= w)%Z ->
  (Z.shiftr (z mod 2^w) k mod 2^8 = Z.shiftr z k mod 2^8)%Z.
Proof.
  intros z k w Hk Hw. apply Z.bits_inj'. intros i Hi.
  rewrite <- !Z.land_ones by lia. rewrite !Z.land_spec, !Z.shiftr_spec by lia.
  rewrite Z.land_spec.
  destruct (Z.ltb_spec0 i 8).
  - rewrite !Z.ones_spec_low by lia. rewrite !andb_true_r. reflexivity.
  - rewrite (Z.ones_spec_high 8) by lia. rewrite !andb_false_r. reflexivity.
Qed.

Lemma mod_mod8_of_modw : forall z w, (8 <= w)%Z -> ((z mod 2^w) mod 2^8 = z mod 2^8)%Z.
Proof.
  intros z w Hw. pose proof (shiftr_mod_mod8 z 0 w ltac:(lia) ltac:(lia)) as H.
  rewrite !Z.shiftr_0_r in H. exact H.
Qed.

Lemma Z_to_le_bytes_mod : forall n z w, (8 * Z.of_nat n <= w)%Z ->
  Z_to_le_bytes n (z mod 2^w) = Z_to_le_bytes n z.
Proof.
  induction n as [|n IH]; intros z w Hw; [reflexivity|].
  cbn [Z_to_le_bytes]. f_equal.
  - apply Z_to_bv8_mod. apply mod_mod8_of_modw. lia.
  - rewrite !Z.shiftr_div_pow2 by lia.
    replace w with (8 + (w - 8))%Z at 1 by lia. rewrite Z.pow_add_r by lia.
    rewrite Z.rem_mul_r by lia.
    rewrite <- (IH (z / 2^8)%Z (w - 8)%Z) by lia. f_equal.
    rewrite Z.mul_comm, Z.div_add by lia. rewrite (Z.div_small (z mod 2^8)) by (apply Z.mod_pos_bound; lia).
    rewrite Z.add_0_l. reflexivity.
Qed.

Lemma store_bytes_8 : forall v : word, Z_to_le_bytes (width_bytes 64) (bv_unsigned v) = le8 v.
Proof. reflexivity. Qed.

Lemma store_bytes_4 : forall v : word, Z_to_le_bytes (width_bytes 32) (bv_unsigned (low32 v)) = le4 v.
Proof.
  intros. unfold le4, low32. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 32 ?x) with (x mod 2^32)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Lemma store_bytes_2 : forall v : word, Z_to_le_bytes (width_bytes 16) (bv_unsigned (bv_extract 0 16 v)) = le2 v.
Proof.
  intros. unfold le2. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 16 ?x) with (x mod 2^16)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Lemma store_bytes_1 : forall v : word, Z_to_le_bytes (width_bytes 8) (bv_unsigned (bv_extract 0 8 v)) = le1 v.
Proof.
  intros. unfold le1. cbn [width_bytes]. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  change (bv_wrap 8 ?x) with (x mod 2^8)%Z. apply Z_to_le_bytes_mod. cbn; lia.
Qed.

Definition zx32 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^32).
Definition sx32 (v : word) : word := Z_to_bv 64 (bv_swrap 32 (bv_unsigned v)).
Definition zx16 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^16).
Definition sx16 (v : word) : word := Z_to_bv 64 (bv_swrap 16 (bv_unsigned v)).
Definition zx8 (v : word) : word := Z_to_bv 64 (bv_unsigned v mod 2^8).
Definition sx8 (v : word) : word := Z_to_bv 64 (bv_swrap 8 (bv_unsigned v)).
Definition zxb (b : byte) : word := Z_to_bv 64 (bv_unsigned b).
Definition sxb (b : byte) : word := Z_to_bv 64 (bv_signed b).

Lemma zext_small : forall n (b : bv n) , zext 64 b = Z_to_bv 64 (bv_unsigned b).
Proof. intros. reflexivity. Qed.
Lemma sext_small : forall n (b : bv n), sext 64 b = Z_to_bv 64 (bv_signed b).
Proof. intros. reflexivity. Qed.

Lemma extract_low_mod : forall n (w : word), (0 < n)%N -> bv_unsigned (bv_extract 0 n w) = (bv_unsigned w mod 2^(Z.of_N n))%Z.
Proof. intros. rewrite bv_extract_unsigned, Z.shiftr_0_r. reflexivity. Qed.

Lemma signed_of_extract : forall n (w : word), (0 < n)%N ->
  bv_signed (bv_extract 0 n w) = bv_swrap n (bv_unsigned w).
Proof.
  intros. unfold bv_signed. rewrite extract_low_mod by assumption. unfold bv_swrap.
  f_equal. unfold bv_wrap, bv_modulus. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma le_bytes_to_word_le4 : forall v : word, bv_unsigned (le_bytes_to_word (le4 v)) = (bv_unsigned v mod 2^32)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le4.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^32)). lia.
Qed.
Lemma le_bytes_to_word_le2 : forall v : word, bv_unsigned (le_bytes_to_word (le2 v)) = (bv_unsigned v mod 2^16)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le2.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^16)). lia.
Qed.
Lemma le_bytes_to_word_le1 : forall v : word, bv_unsigned (le_bytes_to_word (le1 v)) = (bv_unsigned v mod 2^8)%Z.
Proof.
  intros. unfold le_bytes_to_word. rewrite Z_to_bv_unsigned, bytes_le_to_Z_le1.
  apply bv_wrap_small. unfold bv_modulus. pose proof (Z.mod_pos_bound (bv_unsigned v) (2^8)). lia.
Qed.
Lemma le_bytes_to_word_byte : forall b : byte, bv_unsigned (le_bytes_to_word [b]) = bv_unsigned b.
Proof.
  intros. unfold le_bytes_to_word. cbn [bytes_le_to_Z]. rewrite Z.shiftl_0_l, Z.lor_0_r, Z_to_bv_unsigned.
  apply bv_wrap_small. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. lia.
Qed.

Lemma load_u64 : forall v : word, bv_extract 0 64 (le_bytes_to_word (le8 v)) = v.
Proof.
  intros. rewrite le_bytes_to_word_le8. apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r.
  apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

Lemma zext_extract_le4 : forall v : word, zext 64 (bv_extract 0 32 (le_bytes_to_word (le4 v))) = zx32 v.
Proof.
  intros. rewrite zext_small. unfold zx32. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le4.
  change (Z.of_N 32) with 32%Z. apply Z.mod_mod. lia.
Qed.
Lemma zext_extract_le2 : forall v : word, zext 64 (bv_extract 0 16 (le_bytes_to_word (le2 v))) = zx16 v.
Proof.
  intros. rewrite zext_small. unfold zx16. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le2.
  change (Z.of_N 16) with 16%Z. apply Z.mod_mod. lia.
Qed.
Lemma zext_extract_le1 : forall v : word, zext 64 (bv_extract 0 8 (le_bytes_to_word (le1 v))) = zx8 v.
Proof.
  intros. rewrite zext_small. unfold zx8. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_le1.
  change (Z.of_N 8) with 8%Z. apply Z.mod_mod. lia.
Qed.
Lemma sext_extract_le4 : forall v : word, sext 64 (bv_extract 0 32 (le_bytes_to_word (le4 v))) = sx32 v.
Proof.
  intros. rewrite sext_small. unfold sx32. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le4.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 32) with 32%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma sext_extract_le2 : forall v : word, sext 64 (bv_extract 0 16 (le_bytes_to_word (le2 v))) = sx16 v.
Proof.
  intros. rewrite sext_small. unfold sx16. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le2.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 16) with 16%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma sext_extract_le1 : forall v : word, sext 64 (bv_extract 0 8 (le_bytes_to_word (le1 v))) = sx8 v.
Proof.
  intros. rewrite sext_small. unfold sx8. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_le1.
  unfold bv_swrap. f_equal. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8%Z. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.
Lemma zext_extract_byte : forall b : byte, zext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = zxb b.
Proof.
  intros. rewrite zext_small. unfold zxb. f_equal. rewrite extract_low_mod by lia. rewrite le_bytes_to_word_byte.
  apply Z.mod_small. pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in *. change (Z.of_N 8) with 8%Z in *. lia.
Qed.
Lemma sext_extract_byte : forall b : byte, sext 64 (bv_extract 0 8 (le_bytes_to_word [b])) = sxb b.
Proof.
  intros. rewrite sext_small. unfold sxb. f_equal. rewrite signed_of_extract by lia. rewrite le_bytes_to_word_byte.
  reflexivity.
Qed.

Lemma le1_zxb : forall b : byte, le1 (zxb b) = [b].
Proof.
  intros. unfold le1, zxb. cbn [Z_to_le_bytes]. f_equal. apply bv_eq.
  pose proof (bv_unsigned_in_range 8 b). unfold bv_modulus in H.
  rewrite !Z_to_bv_unsigned, (bv_wrap_small 64) by (unfold bv_modulus; lia).
  apply bv_wrap_small. unfold bv_modulus; lia.
Qed.
