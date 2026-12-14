(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeW () := KReplay.lz_vm "##bhI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC!tx~ate;ds_strstart!t9~tate?set_block_!t=~!t=+<set!uQ~!uQ5match!uQ~!uQ,:set_window!t8u6ZIface8arr_bli!uB~!uB$9ds!uA&K!|3?1!u_|6wrap32!};=su!};~!};$>ds!yT~!yT3>ds!}=~!}=39ds_insert!#5[+4Init9Datatypes4bool!#5{-!sF$5Logic3and!sA:2eq00!|x~!|x$ds_pending!t8~tate8set_prev!t6~!t6+head!#4R~!#4R&!xg%!t8u9!t8&Lz?slide_hash_loop!}}<6to_na!#9k~tate<ds!tZ%size!t:~tate7ds!x7~!x7+9ds_w!uF~!uF0!{g~!{g'>!~1,_ou!y#~!y#$;ds_bi_vali!wo~!wo+bi_buf!#;r{3arr!we~!we3!uAx!t<4lit_buf!{H~!{H'C!uR1!|c~!|c+;ds_sym_nex!#El~!#;r&sym_en!{P~!{P$8ds_level!v[~!v[+trategy!t9~tate?!#D1'length!|t~!|t+rev!t<~!t<-B!uS+available!vm~!vm'dyn_ltree_fc!t=~!t=/d!t=~!t=-9!zV$atus!#Gz<list!#GE~!#GE$cs_out_!#=L~!#=L$7!}A%m!t5~tate<cs!zb%!#>Y~!#>Y%<cs_tota!t:%!#Q5;ad!#6M~t!#F3%looka!#D|~!#D|%;!w#+inK!#OW;1K!#OW:!#U^u<RefDeflSafeW7fw_keep!t5vFillWinModel8fw_slide".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* [comment removed for export] *)
Definition fw_keep (a b : deflate_state) : Prop :=
  ds_pending b = ds_pending a /\ ds_pending_out b = ds_pending_out a /\ ds_bi_valid b = ds_bi_valid a /\ ds_bi_buf b = ds_bi_buf a
  /\ ds_pending_buf b = ds_pending_buf a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a
  /\ ds_sym_next b = ds_sym_next a /\ ds_sym_end b = ds_sym_end a /\ ds_level b = ds_level a /\ ds_strategy b = ds_strategy a
  /\ ds_match_length b = ds_match_length a /\ ds_prev_length b = ds_prev_length a /\ ds_match_available b = ds_match_available a
  /\ ds_dyn_ltree_fc b = ds_dyn_ltree_fc a /\ ds_dyn_dtree_fc b = ds_dyn_dtree_fc a /\ ds_status b = ds_status a
  /\ cs_out_rev (ds_strm b) = cs_out_rev (ds_strm a) /\ cs_avail_out (ds_strm b) = cs_avail_out (ds_strm a)
  /\ cs_total_out (ds_strm b) = cs_total_out (ds_strm a)
  /\ ds_lookahead b + cs_avail_in (ds_strm b) = ds_lookahead a + cs_avail_in (ds_strm a).

Lemma fw_keep_refl : forall a, fw_keep a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma fw_keep_trans : forall a b c, fw_keep a b -> fw_keep b c -> fw_keep a c.
Proof.
  intros a b c HA HB. unfold fw_keep in *.
  destruct HA as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20 & A21).
  destruct HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17 & B18 & B19 & B20 & B21).
  rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12, B13, B14, B15, B16, B17, B18, B19, B20, B21.
  repeat split; assumption.
Qed.

Lemma fw_slide_keep : forall s ws more, fw_keep s (fw_slide s ws more).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeW ()) [] "##V0p%1p%2p'2g0000S10g001_S11Q11g002=g002ZS12g004ES13g0064S14g007`S15g009OS16f2g00;9S17!s`%<[S18f2O1g00>DS19Q!s5%f!s7$bS1:g00@BS1;f1f0O2O1O6O2S1<Q1:Q1;g00@_S1=Q1<O1f1!sF$2S1>Q1;Q12Q1>!s<&2S1?!sU%BMS1@Q1?!s?,A!tK$D;Q1AO1O2g00EdS1BQ1Bg00FDS1Cg00F_S1D!u%%G9S1Eg00HcS1Fg00JKS1GQ1BQ10f0g00L3S1HQ13Q14Q15Q16f4Q!ue$Q18f4O1Q!u[%4O1f3!u<%f3f2!uQ,I!s;%Q1=Q1IO1f3!uL'J!uL'J!s<&2S1K!s:$@Q1K!s:,L!sK$LO1O2Q1Ln010!s#$20101S1Mg00M]S1Ng00OIS1Og00OiS1PQ1MO1S1Q!v,$QUS1R!s8$Q1Qg00S<S1S!sH&TO4O2S1UQ1NQ1OQ1T!sX$TeS1VQ1UO1Q1TQ!sK'WO1Q1Ef4O1O3Q1CQ!vc'VLS1XQ!sE%X!sE5X:S1Y!sE&Y!sE5YeS1Z!sE&Z!sE/g00[NS1[g00\kS1\!sJ&\!si5^YS1]!sE&]!sE5`GS1^!sE&^!sE5b:S1_!sE&_!sE5ceS1`!sE&`!sE5eOS1a!sE&a!sE5g7S1b!sE&b!sE5hbS1c!sE&c!sE5jQS1d!sE&d!sE5l?S1e!sE&e!sE1[g00n1S1f!sE&f!sE5o`S1g!sE&g!t'411OS1h!sE&h!w^1138S1iQ11O1g013XS1jg015BS1k!sW$S1lO1Q1jQ1k!s_$!t$26iS1mQ!sJ%m!sJ:8US1n!sJ&n!sJ0!sG&:AS1og01:^S1p!tD$g01<JS1q!s\$O2Q1oQ1pf!}[$q!sh,2O!|h$!s$Gf0g01>5S1r!tD%Q1Ef3O!s,'!t~-Q1X!s?%!s,$O3S1s!sB-Y!sB%Y!sB't!sB-Z!sB%Z!sB'u!wg+Q1\!sB%\!sB'v!s^-]!sB%]!sB'w!sB-^!sB%^!sB'x!sB-_!sB%_!sB'y!sB-`!sB%`!sB'z!sB-a!sB%a!sB'{!sB-b!sB%b!sB'|!sB-c!sB%c!sB'}!sB-d!sB%d!sB'~!sB-e!sB%e!sB&20!v6-f!sB%f!sB'1!sB-g!sB%g!sB'2!sz-h!sB%h!sB'!x-+!{0%!zn&3O1O1S24Q24O3S25!sg-m!sF-6Q26O3S27!sF-n!sF-8Q28O3S29!sC'!zK$!tO$q!sM+O2S2:Q2:O3S2;O2S2<O2S2=O2S2>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2g01>PS2N!tX$!z|%2Q1rQ1sQ2MQ!s>&X!s>-tQ2L!s>'Y!s>-uQ2K!s>'Z!s>-vQ2J!s>$!zv'!s>&wQ2I!sV']!s>-xQ2H!s>'^!s>-yQ2G!s>'_!s>-zQ2F!s>'`!s>-{Q2E!s>'a!s>-|Q2D!s>'b!s>-}Q2C!s>'c!s>-~Q2B!s>'d!s>,20Q2A!s>'e!s>-1Q2@!uf'f!s>-2Q2?!s>'g!s>-3Q2>!sn'h!s>-5Q2=!s>$!zB&24!s?&7Q2<!sW&26!s:&9Q2;!s:'8O2!s1':O2O4!s$IS2O!zn-EQ1FQ1GQ!#@p13!#@p+!zn$9!s0&f2!#@p%2!#B{%6O2S2P!#@p+2PO1!#A3%2S2Q!#@p%2Q!s<&2S2R!#@p%2R!s:,S!sK$S!s[%T!#?n&PQ2TO1S2UO1Q1R!s3$Q2UQ1S!s>&VO4O2S2W!sV&2VO1Q1VQ2WO1Q2VQ!sF'XO!#7U8Q!s@%X!s@4Y!s@&Y!s@4Z!s@&Z!s@1[Q1\!s@&\!sZ4]!s@&]!s@4^!s@&^!s@4_!s@&_!s@4`!s@&`!s@4a!s@&a!s@4b!s@&b!s@4c!s@&c!s@4d!s@&d!s@4e!s@&e!uz4f!s@&f!s@4g!s@&g!st4h!s@&h!s@1!#75-!sH$S2Y!|%%!sc/mQ!s<%6!s<0n!s<&8O!#>h%!#6w$!t7&q!sD$O2Q2:!#>DLeQ!|C82S!zi-SO1S2ZO!zi%SO1Q2Z!zi$!s>$[!zI%\!zi'[O!zi%\O1Q2[Q!sF']O!zi;!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi8!s@$!zi@]O1S2^!zi8^!zi8^!zi8!t7$q!sD$!ziSi201bn0112001!#P3$pB2120g01>jf2g01@Qf2f1f0O3!sV$14morepB0121i222ws!s2$2i231!s1%3o").
Qed.

Lemma read_buf_keep : forall s off more,
  let r := read_buf s (RB_window off) more in fw_keep s (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)).
Proof.
  intros s off more r. subst r. unfold read_buf. cbv zeta.
  destruct (_ =? 0); cbv iota beta; unfold fw_keep; dsred; [repeat split; reflexivity || lia|].
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; repeat split; try reflexivity; lia.
Qed.

Lemma fill_window_insert_keep : forall n s str, fw_keep s (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str; [apply fw_keep_refl|].
  cbn [fill_window_insert]. destruct (negb (ds_insert s =? 0)); [| apply fw_keep_refl]. cbv zeta.
  match goal with |- fw_keep s (if ?c then ?a else ?b) =>
    assert (K : fw_keep s a) by (unfold fw_keep; dsred; repeat split; reflexivity);
    destruct c; [exact K | exact (fw_keep_trans _ _ _ K (IH _ _))] end.
Qed.

Lemma fw_insert_keep : forall s, fw_keep s (fw_insert s).
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [| apply fw_keep_refl]. cbv zeta.
  eapply fw_keep_trans; [| apply fill_window_insert_keep]. unfold fw_keep. dsred. repeat split; reflexivity.
Qed.

Lemma fill_window_body_keep : forall s ws, fw_keep s (fst (fill_window_body s ws)).
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- fw_keep s (fst (let '(s1, more1) := ?p in _)) => destruct p as [s1 more1] eqn:Ep end.
  assert (K1 : fw_keep s s1).
  { destruct (_ <=? _); injection Ep as <- <-; [apply fw_slide_keep | apply fw_keep_refl]. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst]; [exact K1|].
  pose proof (read_buf_keep s1 (ds_strstart s1 + ds_lookahead s1) more1) as K2. cbv zeta in K2.
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [fst snd] in *.
  exact (fw_keep_trans _ _ _ K1 (fw_keep_trans _ _ _ K2 (fw_insert_keep _))).
Qed.

Lemma fill_window_loop_keep : forall n s ws, fw_keep s (fill_window_loop n s ws).
Proof.
  induction n as [|n IH]; intros s ws; [apply fw_keep_refl|].
  rewrite fill_window_loop_step. pose proof (fill_window_body_keep s ws) as K.
  destruct (fill_window_body s ws) as [s' brk]. cbn [fst] in K.
  destruct brk; [exact K|]. destruct (_ && _); [exact (fw_keep_trans _ _ _ K (IH _ _)) | exact K].
Qed.

Lemma fill_window_high_keep : forall s, fw_keep s (fill_window_high s)
  /\ ds_lookahead (fill_window_high s) = ds_lookahead s /\ ds_strstart (fill_window_high s) = ds_strstart s
  /\ cs_avail_in (ds_strm (fill_window_high s)) = cs_avail_in (ds_strm s) /\ ds_block_start (fill_window_high s) = ds_block_start s.
Proof.
  intros s. unfold fill_window_high, fw_keep.
  destruct (_ <? _); [| repeat split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; repeat split; reflexivity|].
  destruct (_ <? _); dsred; repeat split; reflexivity.
Qed.

Lemma fill_window_keep : forall s, fw_keep s (fill_window s).
Proof.
  intros s. unfold fill_window. eapply fw_keep_trans; [apply fill_window_loop_keep | apply (proj1 (fill_window_high_keep _))].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma fill_window_body_break : forall s ws,
  snd (fill_window_body s ws) = true -> ds_lookahead (fst (fill_window_body s ws)) = ds_lookahead s.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  assert (L1 : ds_lookahead s1 = ds_lookahead s).
  { destruct (_ <=? _); injection Ep as <- <-; [| reflexivity]. unfold fw_slide, slide_hash. destruct (_ <? _); dsred; reflexivity. }
  destruct (cs_avail_in (ds_strm s1) =? 0); cbn [fst snd]; [intros _; exact L1|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

(* [comment removed for export] *)
Lemma fill_window_body_break_avail : forall s ws,
  snd (fill_window_body s ws) = true -> cs_avail_in (ds_strm (fst (fill_window_body s ws))) = 0.
Proof.
  intros s ws. rewrite fill_window_body_eq.
  match goal with |- snd (let '(s1, more1) := ?p in _) = true -> _ => destruct p as [s1 more1] eqn:Ep end.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm s1)) 0) as [A|A]; cbn [fst snd]; [intros _; exact A|].
  destruct (read_buf s1 _ more1) as [s2 n]. cbn [snd]. intros H; discriminate H.
Qed.

Section WF.
  Variables ws hs : Z.

  Lemma fill_window_loop_wf : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    fw_wf ws hs (fill_window_loop n s ws) /\ fw_const s (fill_window_loop n s ws)
    /\ ds_lookahead s <= ds_lookahead (fill_window_loop n s ws) <= 2 * ws.
  Proof.
    induction n as [|n IH]; intros s HW Hl.
    { cbn [fill_window_loop]. split; [exact HW|]. split; [repeat split; reflexivity|].
      pose proof (wf_sl _ _ _ HW). pose proof (wf_look _ _ _ HW). pose proof (wf_ins _ _ _ HW). lia. }
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    pose proof (wf_sl _ _ _ HW') as Vsl'. pose proof (wf_look _ _ _ HW') as Vl'. pose proof (wf_ins _ _ _ HW') as Vins'.
    pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vl. pose proof (wf_ins _ _ _ HW) as Vins.
    destruct brk.
    { split; [exact HW'|]. split; [exact HC'|]. rewrite (Bk eq_refl). lia. }
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (negb (cs_avail_in (ds_strm s') =? 0)).
      + destruct (IH s' HW' Hlo) as (HW2 & HC2 & HL2). split; [exact HW2|].
        split; [| lia]. revert HC' HC2. unfold fw_const. intuition congruence.
      + split; [exact HW'|]. split; [exact HC' | lia].
    - split; [exact HW'|]. split; [exact HC' | lia].
  Qed.

  Lemma fill_window_high_wf' : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
  Proof.
    intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
    pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
    unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
    destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
    destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
    - destruct HW; constructor; dsred; try assumption.
      + rewrite arr_len_fill. assumption.
      + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
      + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
    - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
      destruct HW; constructor; dsred; try assumption.
      + rewrite arr_len_fill. assumption.
      + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
      + intros i Hi. rewrite arr_get_fill. destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  Qed.

  (* [comment removed for export] *)
  Lemma fill_window_loop_exhausts : forall n s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat n ->
    ds_lookahead (fill_window_loop n s ws) < MIN_LOOKAHEAD -> cs_avail_in (ds_strm (fill_window_loop n s ws)) = 0.
  Proof.
    induction n as [|n IH]; intros s HW Hl Hn; [lia|].
    rewrite fill_window_loop_step. pose proof (fill_window_body_wf ws hs s HW Hl) as B.
    pose proof (fill_window_body_break_avail s ws) as Bk.
    destruct (fill_window_body s ws) as [s' brk]. destruct B as (HW' & HC' & HL'). cbn [fst snd] in Bk.
    destruct brk; [intros _; exact (Bk eq_refl)|].
    destruct (HL' eq_refl) as [Hlt Hle].
    destruct (Z.ltb_spec (ds_lookahead s') MIN_LOOKAHEAD) as [Hlo|Hhi]; cbn [andb].
    - destruct (Z.eqb_spec (cs_avail_in (ds_strm s')) 0) as [A|A]; cbn [negb]; [intros _; exact A|].
      apply (IH s' HW' Hlo). lia.
    - intros H. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma fill_window_facts : forall s,
    fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
    let s' := fill_window s in
    fw_wf ws hs s' /\ fw_const s s' /\ fw_keep s s'
    /\ ds_lookahead s <= ds_lookahead s' <= 2 * ws
    /\ cs_avail_in (ds_strm s') = cs_avail_in (ds_strm s) - (ds_lookahead s' - ds_lookahead s)
    /\ (ds_lookahead s' < MIN_LOOKAHEAD -> cs_avail_in (ds_strm s') = 0).
  Proof.
    intros s HW Hl s'. subst s'.
    pose proof (fill_window_loop_exhausts 263%nat s HW Hl ltac:(pose proof (wf_look _ _ _ HW); unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as EX.
    pose proof (fill_window_keep s) as K. pose proof (wf_ws _ _ _ HW) as Ews.
    unfold fill_window in K |- *. rewrite Ews in K |- *.
    destruct (fill_window_loop_wf 263%nat s HW Hl) as (HW1 & HC1 & HL1).
    pose proof (fill_window_high_keep (fill_window_loop 263 s ws)) as (K2 & L2 & S2 & A2 & B2).
    split; [apply fill_window_high_wf'; exact HW1|].
    split. { revert HC1 K2. unfold fw_const, fw_keep. generalize (fill_window_loop 263%nat s ws). intros s1 HC1 K2.
             pose proof (wf_ws _ _ _ HW1) as E1. unfold fill_window_high. destruct (_ <? _); [| exact HC1]. cbv zeta.
             destruct (_ <? _); [| destruct (_ <? _)]; dsred; exact HC1. }
    split; [exact K|].
    rewrite L2, A2. split; [exact HL1|].
    split; [destruct K as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & M); rewrite L2, A2 in M; lia|].
    exact EX.
  Qed.
End WF.
