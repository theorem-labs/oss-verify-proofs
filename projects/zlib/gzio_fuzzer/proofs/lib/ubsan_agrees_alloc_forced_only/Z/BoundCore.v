(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundCore.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel TreeModel CompressModel FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeZ RefDeflSafeG RefDeflSafeFB RefDeflSafeLF RefDeflFastM RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BoundArith BoundDefs BoundFw BoundTfb BoundMc BoundSlow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_BoundCore () := KReplay.lz_vm "#$7>I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z9BoundCore4Core2CI00!tI,4Init5Logic2or!s@;eq00C9!t_j6ZIface:Z_NO_FLUSH!t%s8Z_FINISH!uD83and00C56Stdlib6ZArith6BinInt1Z2ltK!w`?1!t|l<DeflateState;cs_avail_inC!u,8not!tIy9ds_status!t-y<!wS%_STATE!t1z!v\+outC!|Iz5ci_s!wJm=RefDeflSafeI42ST!t$y12DC!{n29Datatypes4prod!~:n5ZProg3blk!tA<6option!tCn!ue022KV!xo|RESOK!u-l7!{$&<d!s-%_core!xs|DI!t$zSV00!t&tateRel3dwf!t'v!v1'X!#8U?e!#8U?2!sD=8positive01!sKG!spH3!#8b78eq_ind_rK!#=M:1K!~Y<list01I4!uw&9micromega:ZM!s1';!v4%!w;$!#>[3!sr30K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula05!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!y#@CZ!sT$Checker_sou!vk?bool00K!sFA1!t@A=!t@0C!y[<4findC!t9;3orb!tVB2!t&+4Bool!s'$=orb_false_iff!#8HsAd!#@R,!uX$!#4>;3ltb!#GNr7Z_BLOCK!#3D73and01!#<9z8ci_shape!#D>x:INIT!#EG~7ds_wrap!#J'yds_strstar!#Ijy:BUSY!v?%!#;,?3!|`<4negb!zm=eqb!u0zGZIP!xI~e;EXTRA!t0~e:NAME!t/~e=COMMEN!{h~te:HCRC!t/&!xt;6ltb_ge!#>V?2!#<:E8!sJF3!#<3D2!#8P;!#K[&2I!wVy!#IX&state!#;X>prod!#Vam!#87%>Z_STREAM_ERROR!~2=andb!#;+s:err_return!#73|strm!vUs;Z_BUF!vR&!|Syds_pending!t/y>set_last_flush!t3l9!t3&Lz=!t#$!u<'!|pD!{Bt4Z_OK!#Am=e!{7u4RANK!#7`yds!wuw!z31set!#a#r!v9'C!#5@&zlib_header!t3}gzip!t3{>!t3'blocks!zus<!#79+ND!u3t?!u3'trailer!|-<8eqb_spec!#O';7reflect00!#W%79F!#M4$nd!#MU5<and!#MV&r!#<Ix5cstrm!#Zg=7eqb_neq!#SGH5!#?PE7!sqI1!#n<75!vN$00!#Moz6CI_slf!wr86!#[u$!#8Sl!tI$Slow3AIN!tA85proj2!#eg{CI_f!#NBl7!t+$Fw9CF_fields!vIv@CF_!#;y/!#83x8ds_level!t,y!#QX%ategy!wFt3fwT!yd87f_equal!yf{:!#;\$_slf!#e$8or02!~584Tru!#IO4!sB/1!sx<!#ezB!#M86!#ez:2!#4JC5Psatz06!sOK4!#Mn=3Pol!#byE!sp&!#N=<3nat!sEC1!u|N1!#Q$?3!#82E6!~Xv7AIN_def!tMF:!sJ<!#hO$!#S;F!sJG!#`n{6ci_fi!#OVl;!#4'&afe7zhdr_st!#<1~hdr!$0n<!#qM+!#=]{9CI!#EO&!{|<fst!sC=snd!#C{<le!#C{A8BoolSpec!uX}:CI!#Et'!#h3zRESOK_ok!zExF!#LY5_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition BVW (s : deflate_state) :=
  ((ds_pending_buf s, ds_lit_bufsize s, ds_sym_next s, ds_strstart s, ds_block_start s, ds_match_available s),
   (ds_match_length s, ds_match_start s, ds_w_size s, ds_lookahead s, cs_next_in (ds_strm s))).

Lemma BVW_fields : forall s s', BVW s' = BVW s ->
  ds_pending_buf s' = ds_pending_buf s /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ ds_sym_next s' = ds_sym_next s
  /\ ds_strstart s' = ds_strstart s /\ ds_block_start s' = ds_block_start s /\ ds_match_available s' = ds_match_available s
  /\ ds_match_length s' = ds_match_length s /\ ds_match_start s' = ds_match_start s /\ ds_w_size s' = ds_w_size s
  /\ ds_lookahead s' = ds_lookahead s /\ cs_next_in (ds_strm s') = cs_next_in (ds_strm s).
Proof.
  intros s s' E. unfold BVW in E. injection E as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11. repeat split; assumption.
Qed.

Lemma COV_BVW : forall s s', BVW s' = BVW s -> COV s -> COV s'.
Proof.
  intros s s' E C. destruct (BVW_fields _ _ E) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  apply (COV_same s s'); try assumption.
  - rewrite E4, E5. reflexivity.
  - unfold nbP. rewrite E5, E9, E4. exact (cv_nb _ C).
  - rewrite E4, E8. reflexivity.
Qed.

Lemma Apos_BVW : forall IN0 s s', BVW s' = BVW s -> Apos IN0 s' = Apos IN0 s.
Proof.
  intros IN0 s s' E. destruct (BVW_fields _ _ E) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11).
  unfold Apos. rewrite E11, E10, E4, E5. reflexivity.
Qed.

Lemma COV_symsame : forall s s',
  (forall i, 0 <= i -> sym_buf_get s' i = sym_buf_get s i) -> ds_sym_next s' = ds_sym_next s ->
  ds_strstart s' = ds_strstart s -> ds_block_start s' = ds_block_start s -> ds_match_available s' = ds_match_available s ->
  ds_match_length s' = ds_match_length s -> ds_match_start s' = ds_match_start s -> ds_w_size s' = ds_w_size s ->
  COV s -> COV s'.
Proof.
  intros s s' SB EN ES EB EM EML EMS EW [C1 C2 C3 C4 C5].
  destruct (sym_readers_same s s' SB) as [RL RD].
  assert (ENS : nsym s' = nsym s) by (unfold nsym; rewrite EN; reflexivity).
  constructor.
  - rewrite (cov_ext s s' ENS), ES, EB, EM; [exact C1|]. intros j Hj. split; [apply RD | apply RL]; lia.
  - intros j Hj. rewrite ENS in Hj. apply (near3_same s s' j); [apply RD; lia | apply RL; lia | exact (C2 j Hj)].
  - rewrite EB, EW, ES. exact C3.
  - rewrite EML, ES, EMS. exact C4.
  - rewrite EML, EM. exact C5.
Qed.

Lemma put_byte_bound : forall IN0 s b, 0 <= ds_pending s < ds_lit_bufsize s ->
  let s' := put_byte s b in
  Mc s' = Mc s + 1 /\ Apos IN0 s' = Apos IN0 s /\ CF s' = CF s /\ AIN s' = AIN s /\ (COV s -> COV s')
  /\ ds_pending s' = ds_pending s + 1 /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ ds_strstart s' = ds_strstart s.
Proof.
  intros IN0 s b Hp s'. subst s'.
  split; [unfold Mc, olen, Mloc, put_byte; dsred; lia|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [| unfold put_byte; dsred; repeat split; reflexivity].
  apply COV_symsame; try reflexivity. intros i Hi. apply sym_buf_get_put_byte; lia.
Qed.

Lemma putShortMSB_bound : forall IN0 s w, 0 <= ds_pending s -> ds_pending s + 1 < ds_lit_bufsize s ->
  let s' := putShortMSB s w in
  Mc s' = Mc s + 2 /\ Apos IN0 s' = Apos IN0 s /\ CF s' = CF s /\ AIN s' = AIN s /\ (COV s -> COV s')
  /\ ds_pending s' = ds_pending s + 2 /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ ds_strstart s' = ds_strstart s.
Proof.
  intros IN0 s w Hp0 Hp s'. subst s'. unfold putShortMSB.
  destruct (put_byte_bound IN0 s (Z.shiftr w 8) ltac:(lia)) as (M1 & A1 & C1 & I1 & V1 & P1 & L1 & S1).
  set (s1 := put_byte s (Z.shiftr w 8)) in *. clearbody s1.
  destruct (put_byte_bound IN0 s1 (Z.land w 255) ltac:(lia)) as (M2 & A2 & C2 & I2 & V2 & P2 & L2 & S2).
  set (s2 := put_byte s1 (Z.land w 255)) in *. clearbody s2.
  split; [lia|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [tauto|]. split; [lia|]. split; congruence.
Qed.

Lemma hdr_fin_bound : forall IN0 u a st,
  let h := set_status (set_strm u (cset_adler (ds_strm u) a)) st in
  Mc h = Mc u /\ Apos IN0 h = Apos IN0 u /\ AIN h = AIN u /\ BVW h = BVW u
  /\ ds_level h = ds_level u /\ ds_strategy h = ds_strategy u /\ ds_wrap h = ds_wrap u /\ fwT h = fwT u /\ ds_status h = st.
Proof. intros IN0 u a st h. subst h. repeat split; reflexivity. Qed.

Lemma zhdr_bound : forall IN0 s, ds_pending s = 0 -> 2048 <= ds_lit_bufsize s -> ds_strstart s = 0 ->
  let h := zhdr_st s in
  Mc h = Mc s + 2 /\ Apos IN0 h = Apos IN0 s /\ AIN h = AIN s /\ (COV s -> COV h)
  /\ ds_level h = ds_level s /\ ds_strategy h = ds_strategy s /\ ds_wrap h = ds_wrap s /\ fwT h = fwT s
  /\ ds_status h = BUSY_STATE.
Proof.
  intros IN0 s Hp Hl Hs0 h. subst h. unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => generalize hd end. intros hdr.
  destruct (putShortMSB_bound IN0 s hdr ltac:(lia) ltac:(lia)) as (M1 & A1 & C1 & I1 & V1 & P1 & L1 & S1).
  set (s1 := putShortMSB s hdr) in *. clearbody s1.
  rewrite S1, Hs0. change (negb (0 =? 0)) with false. cbv iota.
  destruct (hdr_fin_bound IN0 s1 adler32_init BUSY_STATE) as (M2 & A2 & I2 & B2 & E1 & E2 & E3 & E4 & E5).
  set (h := set_status (set_strm s1 (cset_adler (ds_strm s1) adler32_init)) BUSY_STATE) in *. clearbody h.
  destruct (CF_fields _ _ C1) as (F1 & F2 & F3 & _ & F5).
  split; [lia|]. split; [congruence|]. split; [congruence|]. split; [intros C; exact (COV_BVW s1 h B2 (V1 C))|].
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence | exact E5].
Qed.

Lemma trailer_bound : forall IN0 s, ds_pending s = 0 -> 2048 <= ds_lit_bufsize s -> ds_wrap s <> 2 ->
  let h := trailer_st s in
  Mc h = Mc s + 4 /\ Apos IN0 h = Apos IN0 s /\ AIN h = AIN s /\ CF h = CF s.
Proof.
  intros IN0 s Hp Hl Hw h. subst h. unfold trailer_st. cbv zeta.
  destruct (Z.eqb_spec (ds_wrap s) 2) as [E|_]; [contradiction|].
  generalize (wrap32 (Z.shiftr (cs_adler (ds_strm s)) 16)), (Z.land (cs_adler (ds_strm s)) 65535). intros w1 w2.
  destruct (putShortMSB_bound IN0 s w1 ltac:(lia) ltac:(lia)) as (M1 & A1 & C1 & I1 & _ & P1 & L1 & _).
  set (s1 := putShortMSB s w1) in *. clearbody s1.
  destruct (putShortMSB_bound IN0 s1 w2 ltac:(lia) ltac:(lia)) as (M2 & A2 & C2 & I2 & _).
  set (s2 := putShortMSB s1 w2) in *. clearbody s2.
  split; [lia|]. split; [congruence|]. split; congruence.
Qed.

Lemma GI_putShortMSB : forall u w, GI (putShortMSB u w) = GI u. Proof. reflexivity. Qed.
Lemma GI_hdr_fin : forall u a st, GI (set_status (set_strm u (cset_adler (ds_strm u) a)) st) = GI u. Proof. reflexivity. Qed.
Lemma GI_zhdr : forall s, ds_strstart s = 0 -> GI (zhdr_st s) = GI s.
Proof.
  intros s Hs0. unfold zhdr_st. cbv zeta.
  match goal with |- context [putShortMSB s ?hd] => generalize hd end. intros hdr.
  assert (S1 : ds_strstart (putShortMSB s hdr) = ds_strstart s) by reflexivity.
  pose proof (GI_putShortMSB s hdr) as G1.
  set (s1 := putShortMSB s hdr) in *. clearbody s1.
  rewrite S1, Hs0. change (negb (0 =? 0)) with false. cbv iota. rewrite GI_hdr_fin. exact G1.
Qed.
Lemma GI_trailer : forall s, ds_wrap s <> 2 -> GI (trailer_st s) = GI s.
Proof.
  intros s Hw. unfold trailer_st. cbv zeta. destruct (Z.eqb_spec (ds_wrap s) 2) as [E|_]; [contradiction|].
  rewrite !GI_putShortMSB. reflexivity.
Qed.

Lemma GI_set_wrap : forall u v, GI (set_wrap u v) = GI u. Proof. reflexivity. Qed.

Lemma slf_bound : forall IN0 u v, let h := set_last_flush u v in
  Mc h = Mc u /\ Apos IN0 h = Apos IN0 u /\ AIN h = AIN u /\ BVW h = BVW u /\ CF h = CF u /\ ds_pending h = ds_pending u
  /\ ds_strm h = ds_strm u.
Proof. intros IN0 u v h. subst h. repeat split; reflexivity. Qed.

Lemma sst_bound : forall IN0 u v, let h := set_status u v in
  Mc h = Mc u /\ Apos IN0 h = Apos IN0 u /\ AIN h = AIN u /\ BVW h = BVW u
  /\ ds_level h = ds_level u /\ ds_strategy h = ds_strategy u /\ ds_wrap h = ds_wrap u /\ fwT h = fwT u /\ ds_status h = v
  /\ ds_pending h = ds_pending u /\ ds_strm h = ds_strm u.
Proof. intros IN0 u v h. subst h. repeat split; reflexivity. Qed.

Lemma swr_bound : forall IN0 u v, let h := set_wrap u v in
  Mc h = Mc u /\ Apos IN0 h = Apos IN0 u /\ AIN h = AIN u /\ BVW h = BVW u
  /\ ds_level h = ds_level u /\ ds_strategy h = ds_strategy u /\ ds_wrap h = v /\ fwT h = fwT u /\ ds_status h = ds_status u
  /\ ds_pending h = ds_pending u /\ ds_strm h = ds_strm u.
Proof. intros IN0 u v h. subst h. repeat split; reflexivity. Qed.

Lemma fp_bound : forall IN0 c0 s, C0OK c0 -> DC c0 s ->
  let s' := flush_pending s in
  Mc s' = Mc s /\ Apos IN0 s' = Apos IN0 s /\ AIN s' = AIN s /\ BVW s' = BVW s /\ CF s' = CF s.
Proof.
  intros IN0 c0 s HC0 HDC s'. pose proof HDC as [[D X] V].
  pose proof (DC_flush_pending c0 s HC0 HDC) as F. cbv zeta in F. fold s' in F.
  destruct F as (_ & _ & _ & EC & _ & _ & _ & _ & _ & EPB & _ & ENI).
  pose proof (dx_core2_fields _ _ EC) as (_ & _ & _ & _ & _ & _ & _ & _ & Ews & Eml & _ & Ema & _ & _ & _ & _ & Elk & Ebs & Estr & Esn & _ & _ & Elbs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ems).
  assert (EB : BVW s' = BVW s) by (unfold BVW; rewrite EPB, Elbs, Esn, Estr, Ebs, Ema, Eml, Ems, Ews, Elk, ENI; reflexivity).
  pose proof (df_bi _ D) as (B1 & _). pose proof (df_pend _ D) as (P1 & P2 & P3). pose proof (dwf_sizes s D) as (_ & _ & Sl & _).
  pose proof (dx_biv _ X) as B7.
  split.
  { subst s'. apply Mc_flush_pending; [exact B1 | rewrite (tr_flush_bits_id7 s B7); lia | rewrite (tr_flush_bits_id7 s B7); exact (sv_aout _ _ V)]. }
  split; [exact (Apos_BVW IN0 s s' EB)|].
  split; [subst s'; exact (AIN_flush_pending s)|].
  split; [exact EB | subst s'; apply CF_flush_pending].
Qed.

Section Core.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Variable IN0 : Z.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFB : FB_CALL.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition paid (s : deflate_state) : Z :=
    (if ds_status s =? INIT_STATE then 0 else 2) + (if ds_status s =? FINISH_STATE then 5 else 0) + (if ds_wrap s <=? 0 then 4 else 0).
  Definition Gs (s : deflate_state) : Z := phi0 (Apos IN0 s) + paid s - Mc s.

  Definition SHAPE (s : deflate_state) : Prop :=
    (ds_status s = INIT_STATE /\ ds_wrap s = 1 /\ ds_strstart s = 0)
    \/ (ds_status s = BUSY_STATE /\ ds_wrap s = 1)
    \/ (ds_status s = FINISH_STATE /\ (ds_wrap s = 1 \/ ds_wrap s = -1)).

  Record CI (s : deflate_state) : Prop := {
    ci_st : ST s;
    ci_lvl : ds_level s = 6;
    ci_strat : ds_strategy s = 0;
    ci_fwT : fwT s = fwT s0;
    ci_shape : SHAPE s;
    ci_cov : ds_status s <> FINISH_STATE -> COV s;
    ci_apos : 0 <= Apos IN0 s;
    ci_fin : ds_status s = FINISH_STATE -> AIN s = 0;
    ci_G : Gs s0 <= Gs s;
    ci_gz : GZ s = 0;
    ci_ins : INS s = 0 \/ ds_status s = FINISH_STATE }.

  Lemma ST_sizes : forall s, ST s -> ds_lit_bufsize s = 16384 /\ ds_w_size s = 32768.
  Proof. intros s [_ K]. pose proof (KV_fields _ _ K) as (A & _ & B & _). rewrite A, B. auto. Qed.

  Lemma paid_CF : forall s s', CF s' = CF s -> paid s' = paid s.
  Proof. intros s s' E. destruct (CF_fields _ _ E) as (_ & _ & Ew & Est & _). unfold paid. rewrite Ew, Est. reflexivity. Qed.

  Lemma CI_same : forall s s', CI s -> ST s' -> BVW s' = BVW s -> CF s' = CF s -> Mc s' = Mc s -> AIN s' = AIN s -> GI s' = GI s -> CI s'.
  Proof.
    intros s s' [C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11] HS EB EC EM EA EG. destruct (GI_fields _ _ EG) as [Eg Ei].
    destruct (CF_fields _ _ EC) as (El & Es & Ew & Est & Ef).
    destruct (BVW_fields _ _ EB) as (_ & _ & _ & Estr & _).
    constructor.
    - exact HS.
    - rewrite El; exact C2.
    - rewrite Es; exact C3.
    - rewrite Ef; exact C4.
    - unfold SHAPE in *. rewrite Est, Ew, Estr. exact C5.
    - rewrite Est. intros H. exact (COV_BVW s s' EB (C6 H)).
    - rewrite (Apos_BVW IN0 s s' EB). exact C7.
    - rewrite Est, EA. exact C8.
    - unfold Gs in *. rewrite (Apos_BVW IN0 s s' EB), (paid_CF _ _ EC), EM. exact C9.
    - rewrite Eg. exact C10.
    - rewrite Ei, Est. exact C11.
  Qed.

  Lemma CI_slf : forall s v, CI s -> - 2 <= v <= 5 -> CI (set_last_flush s v).
  Proof.
    intros s v C Hv. destruct (slf_bound IN0 s v) as (M & _ & A & B & F & _).
    exact (CI_same s _ C (ST_set_last_flush c0 s0 s v (ci_st _ C) Hv) B F M A eq_refl).
  Qed.

  Lemma CI_fp : forall s, CI s ->
    CI (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s C. pose proof (ci_st _ C) as HS.
    destruct (ST_flush_pending c0 s0 HC0 s HS) as (HS' & _ & Hor & _).
    destruct (fp_bound IN0 c0 s HC0w (proj1 HS)) as (M & _ & A & B & F).
    split; [exact (CI_same s _ C HS' B F M A (GI_PF _ _ (PF_flush_pending s))) | exact Hor].
  Qed.

  Lemma CI_hdr : forall s, CI s -> ds_pending s = 0 -> ds_status s = INIT_STATE ->
    let h := flush_pending (zhdr_st s) in
    CI h /\ ds_status h = BUSY_STATE /\ (ds_pending h = 0 \/ cs_avail_out (ds_strm h) = 0).
  Proof.
    intros s C Hp Hst h. pose proof (ci_st _ C) as HS. destruct (ST_sizes s HS) as [Elbs Ews].
    destruct (hdr_zlib c0 s0 HC0 Hs0 D0 s HS Hp Hst) as (_ & HSh & Sth & Horh & _). fold h in HSh, Sth, Horh.
    destruct (zhdr_facts c0 s (proj1 HS) Hp Hst) as ((DCz & _) & _).
    assert (Hstr : ds_strstart s = 0).
    { destruct (ci_shape _ C) as [(_ & _ & E)|[(E & _)|(E & _)]]; [exact E | |]; rewrite Hst in E; discriminate E. }
    destruct (zhdr_bound IN0 s Hp ltac:(lia) Hstr) as (M1 & A1 & I1 & V1 & E1 & E2 & E3 & E4 & E5).
    destruct (fp_bound IN0 c0 (zhdr_st s) HC0w DCz) as (M2 & A2 & I2 & B2 & F2). fold h in M2, A2, I2, B2, F2.
    destruct (CF_fields _ _ F2) as (G1 & G2 & G3 & G4 & G5).
    pose proof (GI_zhdr s Hstr) as GIz. pose proof (GI_PF _ _ (PF_flush_pending (zhdr_st s))) as GIh. fold h in GIh.
    set (z := zhdr_st s) in *. clearbody z.
    destruct (GI_fields _ _ GIz) as [Gz1 Iz1]. destruct (GI_fields _ _ GIh) as [Gz2 Iz2].
    assert (Wr : ds_wrap s = 1).
    { destruct (ci_shape _ C) as [(_ & E & _)|[(_ & E)|(E & _)]]; [exact E | exact E |]. rewrite Hst in E; discriminate E. }
    split; [| split; [exact Sth | exact Horh]].
    constructor.
    - exact HSh.
    - rewrite G1, E1. exact (ci_lvl _ C).
    - rewrite G2, E2. exact (ci_strat _ C).
    - rewrite G5, E4. exact (ci_fwT _ C).
    - right. left. split; [exact Sth | rewrite G3, E3; exact Wr].
    - intros _. apply (COV_BVW z h B2). apply V1. apply (ci_cov _ C). rewrite Hst. discriminate.
    - rewrite A2, A1. exact (ci_apos _ C).
    - rewrite Sth. intros H; discriminate H.
    - pose proof (ci_G _ C) as G. unfold Gs, paid in *. rewrite A2, A1, M2, M1, Sth, G3, E3, Hst in *.
      change (INIT_STATE =? INIT_STATE) with true in G. change (BUSY_STATE =? INIT_STATE) with false.
      change (INIT_STATE =? FINISH_STATE) with false in G. change (BUSY_STATE =? FINISH_STATE) with false.
      cbv iota in G |- *. lia.
    - rewrite Gz2, Gz1. exact (ci_gz _ C).
    - left. rewrite Iz2, Iz1. destruct (ci_ins _ C) as [E|E]; [exact E | rewrite Hst in E; discriminate E].
  Qed.

  Lemma dmode4 : forall s, ds_level s = 6 -> ds_strategy s = 0 -> dmode s = 4.
  Proof. intros s E1 E2. unfold dmode. rewrite E1, E2. reflexivity. Qed.

  Lemma CI_blocks : forall s flush, CI s -> ds_pending s = 0 -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
    ds_status s <> INIT_STATE ->
    let r := deflate_blocks s flush in
    CI (fst r) /\ (snd r = None \/ snd r = Some Z_OK)
    /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE))
    /\ (flush = Z_NO_FLUSH -> ds_status s <> FINISH_STATE -> ds_status (fst r) <> FINISH_STATE).
  Proof.
    intros s flush C Hp HFL Hni. pose proof (ci_st _ C) as HS. pose proof HS as [H K]. pose proof H as [[D X] V].
    assert (Hfl : 0 <= flush <= 5) by (destruct HFL as [-> | ->]; unfold Z_NO_FLUSH, Z_FINISH; lia).
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [exact C|]. split; [left; reflexivity|]. split.
        - intros _. split; [exact Hp|]. intros Hf.
          apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
          + exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
          + destruct (Z.eqb_spec (ds_status s) FINISH_STATE); [assumption | discriminate C3].
        - intros _ Hnf. exact Hnf. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. pose proof (ci_fin _ C Ef) as A0. unfold AIN in A0.
      rewrite A0, (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    assert (Em : dmode s = 4) by (apply dmode4; [exact (ci_lvl _ C) | exact (ci_strat _ C)]).
    assert (PRE : BFPRE c0 s flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl]).
    destruct (slow_bf_spec HFB c0 s flush PRE Em) as [_ POST].
    destruct (ST_sizes s HS) as [Elbs Ews].
    pose proof (bslow c0 s flush IN0 HFB PRE Em Elbs Ews HFL (conj (ci_cov _ C Hst0) (ci_apos _ C))) as BS. cbv zeta in BS.
    assert (SB : ds_status s = BUSY_STATE /\ ds_wrap s = 1).
    { destruct (ci_shape _ C) as [(E & _)|[(E & W)|(E & _)]]; [contradiction | split; assumption | contradiction]. }
    destruct SB as [SB1 SB2].
    rewrite run_compress_func_dmode, Em. cbv iota.
    unfold BFPOST in POST.
    destruct (deflate_slow s flush) as [s1 bst]. cbn [fst snd] in POST, BS. cbv beta iota zeta.
    destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd). destruct BS as (B1 & B2 & B3 & B4 & B5).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    destruct (CF_fields _ _ B3) as (El & Es & Ew & Est & Ef).
    pose proof (ci_G _ C) as G0.
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (B1 eq_refl) as [[CV1 AP1] PS1].
      assert (C1 : CI s1).
      { constructor.
        - exact HS1.
        - rewrite El. exact (ci_lvl _ C).
        - rewrite Es. exact (ci_strat _ C).
        - rewrite Ef. exact (ci_fwT _ C).
        - right. left. rewrite Est, Ew. split; assumption.
        - intros _. exact CV1.
        - exact AP1.
        - rewrite Est. intros E. contradiction.
        - unfold Gs in *. rewrite (paid_CF _ _ B3). unfold Psi in PS1. lia.
        - rewrite B4. exact (ci_gz _ C).
        - left. apply (B5 eq_refl). destruct (ci_ins _ C) as [E|E]; [exact E | contradiction]. }
      assert (N1 : ds_status s1 <> FINISH_STATE) by (rewrite Est; exact Hst0).
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply CI_slf; [exact C1 | lia]|]. split; [right; reflexivity|]. split; [intros E; discriminate E|].
        intros _ _. exact N1.
      + split; [exact C1|]. split; [right; reflexivity|]. split; [intros E; discriminate E|]. intros _ _. exact N1.
    -
      exfalso. destruct (B2 ltac:(discriminate)) as (_ & _ & _ & [E|E] & _); discriminate E.
    -
      destruct (B2 ltac:(discriminate)) as (F4 & AP1 & PS1 & _ & AI1).
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      destruct (sst_bound IN0 s1 FINISH_STATE) as (M2 & A2 & I2 & BV2 & L2 & SG2 & W2 & FT2 & ST2 & P2 & SM2).
      assert (GZ2 : GZ (set_status s1 FINISH_STATE) = GZ s1) by reflexivity.
      set (s2 := set_status s1 FINISH_STATE) in *. clearbody s2.
      assert (C2 : CI s2).
      { constructor.
        - split; [exact H2 | rewrite K2, K1; exact K].
        - rewrite L2, El. exact (ci_lvl _ C).
        - rewrite SG2, Es. exact (ci_strat _ C).
        - rewrite FT2, Ef. exact (ci_fwT _ C).
        - right. right. split; [exact ST2 | left; rewrite W2, Ew; exact SB2].
        - intros N. contradiction.
        - rewrite A2. exact AP1.
        - intros _. rewrite I2. rewrite AIN_def. exact AI1.
        - unfold Gs, paid in *. rewrite ST2, W2, Ew, SB2, A2, M2. rewrite SB1, SB2 in G0.
          change (BUSY_STATE =? INIT_STATE) with false in G0. change (BUSY_STATE =? FINISH_STATE) with false in G0.
          change (FINISH_STATE =? INIT_STATE) with false. change (FINISH_STATE =? FINISH_STATE) with true.
          change (1 <=? 0) with false in *. cbv iota in G0 |- *. unfold Psi in PS1. lia.
        - rewrite GZ2, B4. exact (ci_gz _ C).
        - right. exact ST2. }
      assert (NF : flush = Z_NO_FLUSH -> False) by (intros F0; rewrite F0 in F4; discriminate F4).
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply CI_slf; [exact C2 | lia]|]. split; [right; reflexivity|]. split; [intros E; discriminate E|].
        intros F0. exfalso. exact (NF F0).
      + split; [exact C2|]. split; [right; reflexivity|]. split; [intros E; discriminate E|]. intros F0. exfalso. exact (NF F0).
    -
      destruct (B2 ltac:(discriminate)) as (F4 & AP1 & PS1 & _ & AI1).
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_intror eq_refl)))) as (H2 & K2 & S2).
      destruct (sst_bound IN0 s1 FINISH_STATE) as (M2 & A2 & I2 & BV2 & L2 & SG2 & W2 & FT2 & ST2 & P2 & SM2).
      assert (GZ2 : GZ (set_status s1 FINISH_STATE) = GZ s1) by reflexivity.
      set (s2 := set_status s1 FINISH_STATE) in *. clearbody s2.
      assert (C2 : CI s2).
      { constructor.
        - split; [exact H2 | rewrite K2, K1; exact K].
        - rewrite L2, El. exact (ci_lvl _ C).
        - rewrite SG2, Es. exact (ci_strat _ C).
        - rewrite FT2, Ef. exact (ci_fwT _ C).
        - right. right. split; [exact ST2 | left; rewrite W2, Ew; exact SB2].
        - intros N. contradiction.
        - rewrite A2. exact AP1.
        - intros _. rewrite I2. rewrite AIN_def. exact AI1.
        - unfold Gs, paid in *. rewrite ST2, W2, Ew, SB2, A2, M2. rewrite SB1, SB2 in G0.
          change (BUSY_STATE =? INIT_STATE) with false in G0. change (BUSY_STATE =? FINISH_STATE) with false in G0.
          change (FINISH_STATE =? INIT_STATE) with false. change (FINISH_STATE =? FINISH_STATE) with true.
          change (1 <=? 0) with false in *. cbv iota in G0 |- *. unfold Psi in PS1. lia.
        - rewrite GZ2, B4. exact (ci_gz _ C).
        - right. exact ST2. }
      assert (NF : flush = Z_NO_FLUSH -> False) by (intros F0; rewrite F0 in F4; discriminate F4).
      cbn [fst snd]. split; [exact C2|]. split; [left; reflexivity|].
      split; [intros _; split; [rewrite P2; exact (Pfd eq_refl) | intros _; exact ST2]|]. intros F0. exfalso. exact (NF F0).
  Qed.

  Lemma CI_trailer : forall s, CI s -> ds_pending s = 0 -> ds_status s = FINISH_STATE -> 0 < ds_wrap s ->
    let r := deflate_trailer s in CI (fst r) /\ (snd r = Z_OK \/ snd r = Z_STREAM_END) /\ ds_status (fst r) = FINISH_STATE.
  Proof.
    intros s C Hp Hst Hw. pose proof (ci_st _ C) as HS. destruct (ST_sizes s HS) as [Elbs Ews].
    assert (W1 : ds_wrap s = 1).
    { destruct (ci_shape _ C) as [(E & _)|[(E & _)|(_ & [E|E])]]; [rewrite Hst in E; discriminate E | rewrite Hst in E; discriminate E | exact E | lia]. }
    destruct (finish_stage c0 s0 HC0 Hs0 D0 s Z_FINISH HS Hp ltac:(unfold Z_FINISH; lia) ltac:(intros _; exact Hst)) as [_ HT].
    specialize (HT eq_refl Hw).
    destruct (trailer_facts c0 s (proj1 HS) Hp) as ((DCt & _) & _).
    destruct (trailer_bound IN0 s Hp ltac:(lia) ltac:(lia)) as (M1 & A1 & I1 & F1).
    destruct (fp_bound IN0 c0 (trailer_st s) HC0w DCt) as (M2 & A2 & I2 & B2 & F2).
    pose proof (GI_trailer s ltac:(lia)) as GIt. pose proof (GI_PF _ _ (PF_flush_pending (trailer_st s))) as GI2.
    revert HT. rewrite deflate_trailer_eq. cbv zeta.
    set (t := trailer_st s) in *. clearbody t. set (s2 := flush_pending t) in *. clearbody s2.
    destruct (CF_fields _ _ F2) as (G1 & G2 & G3 & G4 & G5). destruct (CF_fields _ _ F1) as (J1 & J2 & J3 & J4 & J5).
    assert (W2 : ds_wrap s2 = 1) by congruence.
    rewrite W2. change (0 <? 1) with true. cbv iota. change (Z.opp 1) with (-1). intros HT. cbn [fst snd] in HT |- *.
    destruct (swr_bound IN0 s2 (- 1)) as (M3 & A3 & I3 & B3 & L3 & SG3 & W3 & FT3 & ST3 & P3 & SM3).
    pose proof (GI_set_wrap s2 (-1)) as GI3.
    set (s3 := set_wrap s2 (-1)) in *. clearbody s3.
    destruct (GI_fields _ _ GIt) as [Gt _]. destruct (GI_fields _ _ GI2) as [G2' _]. destruct (GI_fields _ _ GI3) as [G3' _].
    assert (St3 : ds_status s3 = FINISH_STATE) by congruence.
    split; [| split; [destruct (negb (ds_pending s3 =? 0)); [left | right]; reflexivity | exact St3]].
    constructor.
    - exact HT.
    - rewrite L3, G1, J1. exact (ci_lvl _ C).
    - rewrite SG3, G2, J2. exact (ci_strat _ C).
    - rewrite FT3, G5, J5. exact (ci_fwT _ C).
    - right. right. split; [exact St3 | right; exact W3].
    - intros N. contradiction.
    - rewrite A3, A2, A1. exact (ci_apos _ C).
    - intros _. rewrite I3, I2, I1. exact (ci_fin _ C Hst).
    - pose proof (ci_G _ C) as G0. unfold Gs, paid in *. rewrite St3, W3, A3, A2, A1, M3, M2, M1. rewrite Hst, W1 in G0.
      change (FINISH_STATE =? INIT_STATE) with false in *. change (FINISH_STATE =? FINISH_STATE) with true in *.
      change (1 <=? 0) with false in G0. change (-1 <=? 0) with true. cbv iota in G0 |- *. lia.
    - rewrite G3', G2', Gt. exact (ci_gz _ C).
    - right. exact St3.
  Qed.

  Definition RESOK (flush : Z) (r : deflate_state * Z) : Prop :=
    CI (fst r) /\ (snd r = Z_OK \/ (flush = Z_FINISH /\ snd r = Z_STREAM_END /\ ds_status (fst r) = FINISH_STATE))
    /\ (flush = Z_NO_FLUSH -> ds_status (fst r) <> FINISH_STATE).

  Lemma RESOK_ok : forall flush s, CI s -> (flush = Z_NO_FLUSH -> ds_status s <> FINISH_STATE) -> RESOK flush (s, Z_OK).
  Proof. intros flush s C N. split; [exact C|]. split; [left; reflexivity | exact N]. Qed.

  Lemma status_slf : forall u v, ds_status (set_last_flush u v) = ds_status u. Proof. reflexivity. Qed.

  Theorem bcore : forall flush, CI s0 -> flush = Z_NO_FLUSH \/ flush = Z_FINISH ->
    (flush = Z_NO_FLUSH -> 0 < cs_avail_in c0 /\ ds_status s0 <> FINISH_STATE) ->
    0 < cs_avail_out c0 ->
    RESOK flush (deflate_core s0 flush).
  Proof.
    ltac2:(KReplay.run1z (kr_t_BoundCore ()) [] "#,Ihp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000S10g000NS11p,2s0O1g001kS12g002ES13Q10f1g002_S14O3Q!s8,4:S15O3O2!s:&2Q14O3g005SS16g005nS17g006JS18g006hS19p,2c0O1O2S1:g008JS1;!sg%g008cS1<!tW,:CS1=O3S1>O1S1?O2S1@pB1000Q17Q!sz$;fS1A!sz+g00=I!sf$f3!s4$>g!sB$!s9$!s~%3S1Bf0Q1BQ!tr$@A!sG,O2S1CQ13g00A[S1DQ!s%&0Q10O2!s'&!s<+Dg00B;S1Eg00CNS1FQ1EO1O2Q!s0@!td$D0S1G!u]&Q!s0+O3S1Hg00EJS1If7g00FhS1J!uE%7O2O2f0Q1CQ1Hf1!s-$6g00HFS1K!vP,I`!uE1LQ1If<Q!sl'<!sl'!sY'!sk%K<S1M!sk,LYS1N!sG+!si$@!si+@O2O2!wK%f0Q!s]+Q!sX1!y&'CQ!yK-CQ15O3!tA%N5S1OQ18fDO2Q1OfDg00NQS1Pg00NoS1Qg00OTS1Rg00P9S1SO1O1S1TO1S1U!u<$A!s|&D!z5'P^S1V!wt$4!s+$!sD$0!tO&!yN+6Q!tF%!z@$WQ1Of1Q1UO2S1XO2i203HNFpB1120i215flushpB0121S1Y!sz%!t-$!s{/f0g00Q<S1Z!sD%O2O1Q1@g00QVS1[g00R6S1\!vz$RbS1]Q!s3&SBS1^Q1!w<%S`S1_!s3'T>S1`g00TbS1a!s;'UMS1bg00UlS1cQ1cg00VLS1dg00VlS1eQ!sQ&Q1bQ!sG$Q!sB$WPS1f!|n%X;S1g!ts$8O2S1hg00X^S1iQ1hO4g00YES1jO7Q!sr9Q!sm$Q1hQ1iQ!sn&!vX$kO4Q1jO7O7g00Y!sb-dO2S1lg00ZGf0f2Q1Zg00[9S1mg00[YS1n!#3D%mg00\9f0f2O2Q1nO3dg00\e!ty%f1O3O4S1oi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4!x[+!ue$!s1'!yT%0i257__arith!sT$5!s+$!y7,!x6$!s1$4!sZ&e!xv$0fEf0fBO7i262H0!s:$6f!ud$!zM'!{K$!zH%5Q!yL,5!zI3[!xv$Q!x~&Q!xy&Q!xt&Q1`!wK9!wbLPQ1R!s%$!|K&pO1S1qO2S1r!ww&!ssBr!ss$!xL,Q1lQ1o!wD%!w8%!w/4q!vS&q!w/+!v|%!sI-5!sI&5!vv9!vp,n20010!s#$2110001!}y1C!#3A$C!sn&Q1m!s%$6!yh+]DS1sf1f0O2g00]aS1tO3!sG+f2Q!s6%!s3$1!s3$S1uO2S1v!#34,u!sG&0!sG$!zn'Q1sf2f1O!sj%!sU%S1wQ1v!sF,3!{4%!sF+g00^A!t]%f0!uS-12!s-%0i272b2!uw$7i282b1!s2$8S1x!uS'wpB1127!s+$8S1yf0Q1sg00^bS1z!#7i+`ES1{g00`bS1|fEO2O2S1}Q1{fE!~Z&~g00b:S20!t~'}!v+-Q1~!s4&xQ!t2%!t&'Q1{Q1|fFO2S21Q!sd,!sF,tO3S2!vD'2!s7%g00bUS23!#99$EO2Q12!wN'0Q!#>1-d6S24O3S!yH&!#>V%eWS26!t0+P!{8%3S27!sH+g5S28!sH+8O3O2S29O2S2:!t:<hWS2;O3S2<Q27O2S2=!sN$>Q12Q!t%'Q!tF+g00j8S2>!tK&O2S2?O2S2@O2S2A!uI%2:Q2A!z=+jVS2BQ1s!s%5g00k4S2C!t],Q24O2Q!s8/g00kQS2D!{A$!s?2m2S2E!s?7nTS2F!s?6105S2G!s?71YS2H!s?4Q2;!s:51=O2S2I!#:}$!xU$Jf0Q2:Q16Q25Q29Q!s7%!s1$!#5W$2!#<y'mQ!v&:Q2Cf0!uu$S2K!s3&DO2S2L!tN$f0Q!ua+f0Q!uT+f0Q!uG+f0Q!u:+f0!u2,f0!u&$!u#+i291z!|a$9S2MQ1Z!zy$tO2S2N!u^,f1O6i2:2_H!sQ$:i2;1E!s1$;!}s%!}q+1012!}z&!#8V,2A!xy$=Q2@!v/&!yn$!y|$!s7&!s1$!v@&;Q2MQ!tN3!tH%!tCO@!zz&2?!t2%!s1%!#9}%=!t2g!sD-!#75,!sFCi2<1spB212<Q2JeQ22!#=l$0!#7-'Q1{!tM%!#3y%Of1f2O2S2O!#7+&Of0!#6i$!sU'!#6x32PQ2O!sF,!#6x413:!#6x@=1y!uA$=i2>1x!s1$>S2Q!tz&2PpB112=!s+$>S2Rf0Q1|fGp-!uA%!#=a0g013ZS2SQ1!u-$S2T!#=k&g0148S2U!#<d8!#>/7g014\S2V!sB7f3O6S2W!#=]?g015@S2X!tv$SO2S2Y!#=m/S2ZO7g015cS2[Q1cO1Q2ZO8!#>&:i2?4__x!#:8$?i2@4__p!s4%@!v+'6f1!w{$!#DM$2\O2Q1X!wP%!v_$?!s+$@f0!#=_%HO2fHf4O3!#>j&OfGQ1|O2e!s9&6O!sC'6Q2QQ2Rf0fFQ18!wE9Q!w6,Q!w1P!#B:F2Y!vV+]Q2WO7Q!vT+]!vT=!vL%!vD2!ut&0O2S2^!{8%W!vD:fG!vj$fGf3!vD'!v96!#?`&!s%$!#=H1!#9>$1{fDQ18O!|,'Q1V!#5Z$!s+$IfF!s-$Dg016ES2!vb$2S2`f0g017kS2aQ!s;$!t%$g018KS2bO4Q1mQ2`g019jS2cQ2IQ2BQ2CfFQ15O2O1S2dO2S2eg01:HS2f!se$Q2bO2S2g!sc%Q2CQ1Ag01;dS2h!u1&!#=a$2S2iQ!s[&g01=BS2jO2S2kQ1D!t]$F!xY&`!u3%!s:-O2S2l!t[%g01>^S2mg01@?S2n!su$!#@V$o!t6&O1!tZ$l!tZ%Q2hg01AdS2pQ2oO1S2q!t`+Q!v#&!tH'nQ2qQ!#>Y&2g01CES2r!}3%CgS2sO2S2tO4!s^3q!yS$0O1O4n!#Fi'0000!tW'c!s%$CQ19Q2h!tU$!tP&g01E<S2ug01EYS2vfFO1Q2vg01Fo!v\+S2w!#;P$dO2!v7'0!s~$fQ2oQ2j!u@3f1Q!u,$f0O2O4S2xi2A2rcn200112>!#60$12<12A!uA3o!uA;!s401!sW%Q2`f0!sh'0f2f0O4S2y!xy'!ui%<f!uc$=O2!x0%!u{%f1!y--z!xQ%{Q2ff1!uF$S2|!y,8!xD&<!s2$_!t11!#BY&26f!t%'!w#$HSS2}f!#AB$f1!uL1S2~!s`&g01J4S30Q!s8%!v41~!v4;S3!v%1y!u+@!tu%D!t;$KYS32!s7%!x%3!t9'S33!t<34!t<Bg01M>S35f1fLO2!sS3!w]%!~2$N!~2'36!x/,1Q2sO4S37!sQ'u!vk/!sN-g01N^S38O4g01P;S39f1O!vy33:!s71i2B1rn10112B00021012A00!zT6B!sL41!sL01!sLP!zw0!sZX!s4>O2i2C1bpB012C!#^o+E!#^o-E!#VJ%!#Ge$eQ1tO3fC!sC&F!sP$fD!#Vz$!#D,$:Q1?!sU'!#7-,I!wz&!#8C%f0!sP%g01Q\S3;!#IY1g01R>S3<Q1>Q2IO2Q2IQ1mQ!s7%!t''f1!t&&P!x~+=!t,'1Q1>g01RaS3!sW,Q1nQ!sI,4f0O!uy$D1!#UU$!u=&?Q2Ni2E1n!s;$Ef0O1n10212C!wB-D1012EpB212C!s+$Bi2F1N!sY$F!#FT$!#FN10!#FN+i2G1a!s\$Gi2H1!sV%H!#Z_,F!#Z_20!vp60!ul+?!#E?'0121g01S@S3@Q2IO1fGf0!#H5%H!#Wv8000!t+7E!wv1!#=;2G!|t%f0Q!#<++iQ!#;V9!#;F&Q2mQ!#;<&GO2S3A!#;<:Q2pQ3AO1S3B!#;7=3B!#;7+Q!#:z53B!#:zP3A!t;-uQ2vfGO1Q!#:_&!v5$G!v5-!#:k03A!#:k%x!#:IE3A!#:IU!#5['{Q!#9X6!#7tD!#7$CQ35f1fM!#6{?O!ux&Q37Q!#5|2!#5w~!#5wlS3C!#5l@!#5g&Vg01S`S3Dp,2c0Q3D!|6'CQ1A!}e%8!|-&i2I1c!s^$IQ!#Pi12C!#Pi/!#sp%f2f1O3O1S3E!#Pq&!s@'1f0O3!~j&!se$!#Py33FQ3E!sF,!#Py5U>!#Py>!#Pt$!#Po$!t}&3F!#Pl-f0Q!#u%'Q18Q!#LOX!#L8@g01U_S3G!#L=+!#L5&g01VFS3H!s|U2Yg01VjS3IQ1h!#M;&3JO6!#M,B!ta$7!#Ly%!wN'Q18O3S3Kg01WQS3L!#M/'!#M5'!vF/fDO2!#M,0Q!#Jd'p,3Hs0O!y%+i!#6S7H!#6S+!#6GLHO2S3M!#6G?MO1S3N!#6G>N!#6GAN!#6GQM!#6G2H!#6G2H!#6G<M!#6GNM!#6G~!#6GaN!#6G93=!#6;~!#6;~!sZ3!#6&&g01WnS3O!#=r%fFQ!#Xan2]Q2Z!#X4,!#Y0Wg!wN$>!#t;,3PO2S3Q!#YH/!t7$!#33G6Q2^Q!#\F$6Q1OQ3P!#7L$X!$$%&!#3$&fHf4!~x+4Q11Q3AO1g01YMS3RQ3D!#3,+!#9Y&0g01YiS3S!~D+IO2S3TO1Q19f0O1O3i2J2c!#7o$JQ!#~4%9!sp,O1O2!$&e%!#4$,0Q3S!}S$Q!$/'+3!sd&2m!sa'!#5V%Q2mQ!tA$!s@,!sR'!#H{'!sR+1<!ty+J!#45$<!s[-3Q10fKQ14O3S3U!#FV&!#Ih+!#;C,0Q1=O3O!#`\$9S3Vg01[@!#JK$fI!ur%!t</LO2S3WO1S3X!#gw'HQ3U!sx+Q3X!sy+1000Q3W!}b$!#6L/!#=c'O1S3Y!#6B4!tF$!#Yp=!sG$!#6B@!sJ'!#6FM!tD%!#6E-M!#6E2M!#6E:f0!#6DLf0!#Tf-Z!#6F?2lQ1ZQ2lf0O2S3[Q13!s9$!vl1!#Wi'!#:,5!#Y3$!vi?1!viF1!viKz!vX&N!vX,36!vL3|!vE;!#Wk2!v'1f0O3!#8I1!v,83!v,?3!v,C3!v,F3!ypS3!yp3P!v>-=!yd53!ydN3!#=%H!v\%IfQ!#<+3f!#=E~!#=E<W!#Lf?Y!#Su'\!#=T~!#=T~2BO2i2K5EheadpB112Kf1!z|D6!z|?6!z|C6!z|F6!z|S6!z|3SO!#5n1S!#5n;6!{0N6!#E3I!s\11f0O4S3]O3!vc,7!vc01ZQ1m!#6@$^!#J1&!sP'8!sP+!|/%m!sG3:!sG2!wz,f!wh7;!wh%S3_!wk=;!wkF;!wkS;!wk3X!wk3X!wk+S3`!wn3;!wnN;!wnX6f5O4S3aO!$6N$1!wk%!#A`%fY!#@=%b!#?0+1<!wd%=!#Tg$c!#T<&d!s\$!#AA$!yP43S3e!s@2tO3S3fO2S3gQ!sC&0!xi-3S3h!t%%O2S3iO!$F'$12Ki2L2Ep!s2$Lf1!y-39!y-+S3jQ1n!y21!y&0:!}lC:!y#F:!y#>!w/15f4O4S3kO3g01[[f;f@!#G]%!yp'O1!#hM'Q2m!s;-8!#Dm&Q!z~%3!#y,$!sa'<!sa7<!sa3!un+<!un,3!sm'!w<%!xd'Z!#ir%!xa-9!xa-l!#ZJ&!x^37!x^/m!s@2tO3O2S3nQ!s@&0!wu-3S3o!x['O!$LH%!uQ$>!uQ7?!uQ<?!uQ0g01]9f@Q2pf@O1g01^Tf@!#Ga$!$:0'1`8S3p!sI&O1Q3p!sI5aWS3q!sI-q!sI2Q26!sD,26!sD31<!sD,1<!sD%S3r!t,+c9S3s!t,-s!sI%!v$%O!$;9,!tv%A!tv'A!t51!tq%!sD&q!sD3!tq%A!tq'A!tq7!#fw%<!sD'!s}%s!s}-s!sA%!tg'!sb-!#hp%<!s/$3f0!u%0C!u%'C!u%7D!u%'D!u%7D!u%'D!u%7D!tE'D!u%4!s}&s!sA%!vj4!tI$E!tI'E!tI7E!tI'E!tI7E!tI'E!tI4!s}&s!sA%!vJ4F!s`'F!vJ1!ta$G!ta'G!ta7H!ta'H!ta7H!t#'H!ta4H!ta'H!ta,!t%1I!t%'I!t%7I!t%'I!t%4I!t%'!sA$!ub2J!s^'J!ub0!tA%K!tA'K!tA7L!sa'L!tA4L!tA'L!tA'!sa1!#_`%<!s/$!sa1M!sa'!sA/!s\%!#aS%<!s/$!tz,!sC%O!sC'O!sy4P!sy'P!s^$1i2M3_H!#[[$M!s+$;!#u]5!s-%!$<e%i2N3_H!#UF$N!#v2<!sS'O3_!$Qh%O!sSC!s+$!#w,=!#w$$Q3rQ3;!#6G+!~N$O1S3t!#;e$3<!uh'!s7$3Q2C!s1&2O2!#<D/!~g$!#7%$2Q!#zL%!ve%!sH'C!sH,!#C?2!#<t6E!#<t3S3u!#<w4E!#<w-S3v!#<z?@f?O4S3w!z3&1fAO!#;E,c!#;E4BO!#;E+x!#A$&y!sY$!#;H/@!#;H-z!s@2!$Q+$!s=&0Q2m!s}%8O3S3{!#;E-!#K\'!vX2D!vX-S3|!v[&3uQ!u@%!s4$!va7F!va6}!sV%!w;3fCfBO4S3~!v9+D!v9/f!v95E!v9&S40!#\L'!v64C!v6-41!s@2!v6%!s=&!v6$E!u['42!v62000S4!}R&2lQ3}!u52Af@O4S44!v-@GO!#C_@fBfAO4S45O3g01dNS46!zd$!sk'l!#X>2!s]&0f0i2P1pi2Q1di2R1o!#I,%P!#I,&Q12R!}H$DS47!tj8H!tj53~f!#cB&!sQ'tfBO3Q!te%2_!t`52_f0f1!tL?8!tL8I!tL/S49!v;7DfCO4S4:f1!tc%2_Q49fD!w8&_!sp&J!sp/fE!#6N&!sF+K!sF0FO3Q3R!sD,L!u|1_!us2GO3S4;!z_&1!z_/k!z_52!}r,4<!z_;H!z_/=!s@2!z_&=!z_,2!z_+>!z_/S4?!#im&012Q!u+2FO3S4@f0Q4;Q3R!s@-!y_,!#II$n!#9g%!wQ/!#4P/l!#NU$4B!u_/!s^&P!s^1CO1S4D!#f{0!ut40!ut/E!s@2!#I/$4FQ!s@&0Q2mQ4C!ux&!}V1012R!x70N!t\1G!x:&!}O44A!#4F$4H!z+20fIO4S4I!#4>&!tH$S4J!v',m!v'&K!v'6Q!tM1L!xy+!#3Q&M!v'4Q2t!v+/N!sA3tO3S4OO2S4PQ!sD&!v0%L!v00S4QO2S4RO2S4S!#Qr+S2s!vE%S!u}9G!#Pv64GfHO4!|1%!yL7!so7C!so8Cf0!so$!vi&L!yk/n!vf&T!vf6R!vf1U!vf2Q16Q!v,3U!|1+V!#:z4i2T2r!v#%T!u6&4HQ4HO3Q20Q4JQ4SQ3O!{52fA!$k1w!#uS$!#uq+!uZ&W!$jyG4W!$jyP3P!#5-,1O!s3'!$k'1S4XO4!v$$MQ4R!#s1'!v-&O1S4Y!tK$!wq,f!wW1!#s?%4Z!sb+!vg$4ZfQQ4Yf?O6S4[Q4Dg01dkS4\!#3?3O6!tM$PQ4Qg01fNS4]Q4NQ4OQ1Z!zB-O2O3S4^Q4N!zZ;FQ10p-0f0g01fhS4_Q3L!#e}$R!#e}$!#F&+Dg01gDS4`!}6'f0O6S4aQ3LQ3>Q4Vf0!#y9%6i2U2H!$`e$UO4O4O!#z3$KfIf2f0!$n:%KfIf3f8O7fHf0O6i2V2H!wT%Vi2W2!#Hp%W!$=t&212Wi2X2!#HU%Xf0O1!s<$!s0-!#Gz$!s6%0126n2002!#<P$0101!#ry%3Q2lf0Q45!#A{'C!|w/e!|w&!#_;0D!|b&S4c!#7O<B!#4I-d!s@2!#:E%d!};+!sz%!#7K3!y7+PQ44O1S4ef0!#t~$Q4!#lL$4!$w@$!#J[$Ki2Y2Ea!s2$Y!#xr$;Q3|O!#4#&3v!#EV=!#ES%!#Hg'4gQ!#CE,4gQ!#C1<!#C-%!sa'!vm%!#Bh0!#Az4!#Aw%!s[+!#Ar5!yr&!#Aw/!#AE4!#AB%!tL,!#@~-!sD%!#A&-pfJO1!#@u0pfKO1!#@h-!#@e%_!t\7GO3S4hQ!#>~=!sO&FO3S4if0Q4h!}%0!sE%!}-,!#aS&!#Qn%6Q!#>k-4Y!#7e4!#=v0!#R5'!#=z@!#=w%_!x0;O!xk1jQ!#=_,!#4{+k!tO$!#=V1pfQ!tO%!#=F/l!#=F5[!s-0O3S4m!sF8tO3S4nO2S4oQ4m!ub0Q!ub2S4pO2S4qO2S4r!#:S&!#=N=!v#'!yE+!sE7!#=[5!w|3!t%9P!t%APO1!#=m/!uF,6Q!#=d2pfR!vt4!sN$!v14!sN$S4s!#3G6!v''!#=R'jQ4j!#=R%kQ4rfA!s1$lQ4qQ4[!s2$oQ4pg01g`S4tQ4mQ4n!#9@/!uT&2S4uO3S4vQ4m!$e5&!s%0g01h:S4wQ1\g01hZS4xg01iFS4y!sD%io!s-%jXQ!#=f-g01k9S4z!sC%kbS4{Q4{g01lAS4|!ua%}!#:l$~Q!sM$Q4|O2O3g01l`S50O2S51Q!tG$Q!s/b4xQ!t|$!t6'{Q4}O1O2Q4~O3Q!t9%2!s['!s/[!#A`%O3!s$A!$oP,mLS5!xn$!s+/!$ob$4O2S54f2!#BN&O4f6!s2-1Q!s_;6O2f5!sP-3!sh9O4!$:sB!$FFW!$p9$QQ1RQ1pO1S55!w,$!$FV/56O!#tU$c!tK<g01mj!td9JQ56!$mP-!u39!$IQV!u3&pO2S57Q3I!s7'TO2!$I_1!$>/;!$sp88O6!vl^55O2S58!t_-Q!vz$O2S59!#G'&6O7O8!tm+3JO8O8!$>MBi2Z4__x!#9V$Zi2[4__x!$Z'$[i2\4__x!sP%\i2]4__x5!s4$]i2^4__x!#@9$^!s+$@!#3@7!#53$f5!#bV$!$KN&Q12Q3K!sB&6!sB$!#i8&f3f!#6R$f9!sF'f7!sa-!#B%&!sT'!#6#,!s+2!$ra&Z!s+$[!s+$\!s+$]!s+$^!s+$@!$`]%!#`|&R!#`|&=!$=|-4foQ4sf=fBflO:!#JM$!ul$:!#G-J!#G$$!s@$!#Fz/!s8$!#FtY4eQ!#Db0!s+$Yf!$a,01021112D1112Ef8!t,&!$a1'_3St!sk%_i2`3Hor!sl$`i2a2Cf!s2$a!#i?B!tL-L!w_$mQ3j!$P6%3Q!#~F+!$'+0:!#>=&!$'+&WO!$'+1W!$/q;:!$'%M:!#=]+!#hn13kO3!$gc+X!#J@$5:!s6,!$gf,!u21!#~#'2S5;!u5&Y!u5,3\O2S5<!$f+$VQ3bfW!#I:$!$h77!s~-?!v23\!v23\!$7s&5!$g5'!$h_%Q3RQ10Q3S!#iX$!%HR,!$GX+!wj$9fF!t=&BO1O1S5>g01nNS5?!s7$!#r4&5>!$H:0!#R2$!s8'!t/'!u9,f!%FW%5@!u2&a!u23a!$ep0!t[%Q3;!s|/!#o_/!s>03S5A!vH%!sS/S5BO2Q5B!#o]%5A!td/f1!tY&d!tY3d!ve+C!ve'1Q5AfH!$4S$!#P1,GO!#P1%5DO1S5Efbf;!x9&m!#5D3!#Xx1!#=8:3O2!#=n/5!sD05!#=V0!sF-!s+&4!#=u/1!#=iN!#9d?!#9Y$!#=='!#=8DoiS5F!sB6!#;b4g020MS5G!tO85G!tO'9!#;&,RQ1TO1O2O4S5H!t_%!#<16!szC!#;x+S!#?o&57!#;{'S5IO7g020m!si7O5S5J!#@9C!%/6Z3GQ58!w2'!#>\P!v/&O!#A>-!wPJ!v8$!s=8g021Q!u}9!#@f75Gf!tP%5IO7Q5JO6!#?ZF!s+$Z!s+$[!s+$\!s+$]!s+$!|c83Q!%]v$8!#74/Cf4f5!~-+1f2!#3`,Q16!$dB%4!#??'5f6!#?-/!#4l/1nf8!sr+3f4!#4T/!#?CU@f0!#4$%g!#4$%!#?81!#4r+5fgf3fQf1O9!#??&2120i2b2N!#=B$!${,$!$x2%;Q5AO1Q2!$wW$!$x261!$x26!#8?%C!#8?$K!#`%$c2A!t0%!$ln$:i2d2Ai!s2$d!#>2G!$xH-Y!$xH>!#;%,>!#;%20!#;~,!$x^0Q3@!sa0=!sa2Q15!sb+O1fZ!$y#B!#Dg'mQ3`!y?%3RQ1mQ5<!z6$!#@:+f0!#?X2=!#?XM=!#Yu,5L!$%K?8f7O4S5M!ui&Cf1Q1t!#^|&!#W=2f<!t#/N!sC27f6O4S5O!#BT'5L!s/%!$#U3:f9O4S5PO3S5Q!#d[%;O!#d[,]!#ww4<O!#ww'5R!#Wi+!#dX0!#BI+3S5S!s@2!#u%$5TQ!s@&0Q2m!s}%8O3S5U!#[K%5V!#da-!#c<'5LQ5M!#c<8f>!#ZG:f9f8O4S5W!#cKCf?!sj-5P!#cF:9O3S5X!#cI<!$,b,4S5Y!sC2;f:O4S5Z!#c[+f@f;!#cV&fAf<!#cQ+fBf=!|]%2_f>!sl$!t]5>O3S5[!x0&@!x0/b!x05A!x0-\!x0;?!x0/]!s@2tO3S5^O2S5_Q!sC&!x3$A!x3+`!#]J1!#e+?=O3S5af0Q5[!#e+C!$2K&!$1v$!#df$!$162!#dR+fE!vO&!yA4F!wf/b!sC20f@O4S5c!#`c&!$$t0d!#J>%dQ!$$`-!#`R$!$#x0!#c@BfE!tT/e!sC3f?!#c9UfG!{k<G!#c/-fH!uJ%!#oo1I!y3&S5fO1S5g!uW3!xZ+I!xZ+h!ui:!#b~&5bQ5b!#b~$11!#Gm$6Q5d!tE0H!tE+iO1S5j!~b'k!tH6H!tH+!$L:%S5mO2S5nO2fLQ20Q5kQ5nfH!#d$%5mQ4vQ4mQ3;!sd-2Q3<Q5l!$Q/%!s;'O!%?h$!uT+!$;K02mfJ!tJ&!s8$mQ2B!y1%!{w$o!sM,!$zk%3!v+$!$RG&!s@$K!u3+p!sj+Q1n!sk&f!#U:$LS5q!#>&1pO!$S4,1t!tC+r!#:X%!s<+mQ1mp-0f0Q!#x<$0112C!#9k&!s{%Q4`!#9S%S5s!#x-%!to+N!to&!#x=+!ta%!#?M;!%8Y'f@!#VR0!#?2$!#Xg/@!#Xg/@!#Xg%?!#Xg3C!#Xgh!#x],5WO3S5t!{b&:O!~--\!#5y4;!zM+uO1S5v!#5|:9!#5|-w!s@2!#;-%xQ!s@&!v}$;!xn+y!|E'S5z!#5|1PQ5MO1!#xf'5W!#QX${!wV'212Ki2e2Eb!s2$!%=R$!#Yn%!x_&1020101!%r&$!sL$L!wb%!ux&2!ux/T!ux53O!#8s+|!uu;!#rU-5}!s@2!uu&~Q!s@&!uu$!$m^%3S60!#3<-!tc&3!tc/U!tc54!tc,6!#}<;2!tc-6!s@3!tc%63Q!s@&!tc$4!tc+4!tc,Q1IfV!sa%Q2`f3!#6J&0f5f0O4S65!},$!%M>,!tl&!%M>04!#F%'O1O2Q2ff4!#Do$!$l/3!$]z+!%M534O!%M5/!t~&2O2Q2}f4!%M0$!%LH266!s['30Q!s3%!#8[-Q6!$g@;!uk,!$nJ_ZO!$nJ85!%+i~!%+im!$]_%f5!zS%5:!zI07!zI-7!zI;5!zI/8!s@2tO3S69O2S6:Q!sC&!zL$7!zL+;!zL/6Q3dQ3iQ1IfZ!vv,!#F<'0f9!zU%<!zU38!zU78!zU48!zUU8!zU18!zU08!zU%8!zU3=!zU/=!zU5=!zU~5f1f^O!$uy>`!%Ca~!%Cas!za%3Q10f[!#6+4:!za&S6>O1S6!$-[%Q5z!{5$TQ5VQ1If^!v+,;!yc,=!yc%@!yc3<!yc-5;!yR'<!yRU<!yR1<!yR0<!yR%<!yR3A!yR/A!yR5A!yR~5f1fb!#5%:C!yF~!yFt!#4Q/!#VH+3!s=2!#;q%B!s=/=!#5#-C!#4b+?!#4b'D!#5b&!t40>!s^/E!s@2tO3S6FQ1Ifb!v|,?!zJ,A!zJ%G!zJ3@!#5/6@!#5/3@!z[U@!z[1@!z[0@!z[%@!z[3H!z[/H!z[5H!z[~5f1ff!#5/?h!#5/~!#5/v1Q5]Q1V!u],!#RY1!$;6,f!$R,&S6I!z='Ife!v+,!wR+0fD!yc%J!yc3C!yc&S6K!yf&5K!y]+S6LQ2ffC!y`UC!y`1C!y`0C!y`%C!y`3M!y`/M!y`5M!y`~5f1fi!y`@k!y`~!y`wi2f3Hp!#W?$!$$V$TS6NQ4m!#[~'f0Q4uO1S6OQ3{Q3;!x~/!#yz,!s;+3Q6K!xA%!$Ip+2S6PQ!#V'$4!#ig+!%ev&!#4K%G!#4K0!#yd%!t,+F!#=G'Qg0225fGfA!%/G&!#}g$G!{O&!#}y+HO!#}y08!#}r'!%G4%!$sC$S6RQ5?!s2$!#}m&6R!sq%!#ko%8Q!#ko-1nQ2BQ5@!#}:22N!s|&IO1!$OI$i2g1ApB212g!s+'012;!#W_&6QO!#nc';!#ncL!tV$6LQ!%Uz6!%eD%f0Q2ffE!}JUE!|m&S6S!}M&E!}M+S6TQ2}fE!}P%E!}P3U!}P/U!}P5U!}P~5f1fk!}P@m!}P~!}Pc!#en%CQ23fDf>O!&>z2!|V$2!#b|&!#8#$6!|k%!&>g'6V!s@'8!$R{'!#M3$!sq6;O3Q6V!#MP$4cQ12Q!se,!t#%!$E5&!%'3,!sn1E!ta7E!ta1W!ta,E!ta>E!ta+W!ta&0!ta$W!t#1!ta2!}F,!zx%F!zx+X!zx&F!#9G+!$1y&!tD-!sV&3S6Y!u:0F!u:1Z!u:,F!u:0!sq-G!sq+[!sq0G!sq1\!sq,!#4Z&O2S6]!u@3!#Ac&S6^!u@&H!u@1S6_!#LJ&Q!#he%!tM%`!tM0J!tM1a!tM,J!tM-b!sZ0K!sZ1c!sZ,!#es&!t|3L!t|+d!t|&L!w>5!t,'M!t,1!%:{'8!#e1'!#6q&!sK%Q!#6v-!t>%P!#3m&5@!#6}03@!sH&O!sH&O1Q26fO!&>I,O!#6i%!%$BA!s+$:!%#fB!#7l$2!yk5!{1$Z!y:%6Q!{1$Z!yv1!{14!yf6!sl$\O2S6fQ16Q5D!so$\!yt1!so0S6gQ!y0%!sr-H!sr'!s^+H!wJ1hO2S6i!sZ0I!sZ&S6j!s],I!s]1k!w^3JO!#CT/J!zq3l!zq/K!t0+!#nz'!yN&!t0,n!xyDN!xyD!#D\&S6o!x|%M!#=/$!xv%!xV<0!xV56Q5i!wH$h!vh1!wH2p!sP$f!sP$k!v[1!sP-S6qQ!v/5!#@m$r!sb$n!v51!sb0s!&Fr+!v20K!wA&N!wA1!#@+,!v/$!&G?A!uv8!sD-!&G?@!sF2212<!w|3D!y?1D!t|1!#@_2h!#@MEf0Q2}fF!#?~$F!#?~2tO!#?~,!s3$!#?~0t!#?~~f1flO!#?~>n!#?~~!#?~?S6u!sO7!#?s'1V!w,$pg023TS6v!%=S%2!%dK&3!$'@1Q2nf!$]-,!$wL$!%ae2S6w!y+$SS6xQ2l!xP@6Xf0Q5b!w[2!u+@P!sa'SQ6xQ5e!sb22lQ!%br16XQ2pQ6v!%?a%2_Q!to'!tH4!%`]A6^!sp&H!sp4!$#P0!#X:;!%^0&!%x'4f!%]Zjo!zJ@q!#GJ~!#GJSO!%8<+!w9:!#3V$K!#3V'!wE$K!wEBK!~M<3]O3!#R@%!#@c&!#R@/!s;&3S6yQ6dO2Q6oQ!%=^/!#:0'!#A[+f1!#5=%P!#5=%S6z!#5@'!$;Q,!u4'Q!u43S6{!u72Q!u7,S6|!u:2!$:8$6!%Qo3t!#iy$!%QX-!%Q#%6Q3o!#j9/9!u:&O1O!%9Z212Ki2h2E4!s2$h!#TN-O!v;+}!#8?+1nQ!ue36{!tr$g0251fRfLf?f2O!%#&$1!uz&!$kf$6~!u6-Q1<Q!s7$!#@Y$!#z>+!s<%1!%RP26~!#VL&!%LN-!t/'S!t/$70!t/2!s7$!t/4!sM%!t/370!t/0!w9&!$%q/v!w9%!$%W-!$$~%6Q5y!$&13!w93S71O2O2S7!%UJ'Q6vfUO!$^y%!u--!s@%V!uK%3!u:83!u:83!u:5!sz1W!sz%4!sz84!sz84!sz-!v4&>!v4/z!#qB4?O!#x}&!#xz/!#jb%!{\&=!$~D&6CQ16Q6D!si4!v_1S75!xh%!#BD,!uL&Y!vb&!uI4!sE%Z!uk%6!uU86!uU/!#]U$!s_+[O!%IW+O1!~y$!%f=2!sP&\!sP0!%fG8!sQ&^!t\%7!sT2!#3A,!%J;7Q6vf_!sa%8!#=&1S79!sX278!#3Y,7!#8G1!#4+1EfDO4S7;!#3m'F!xL-p+01!'%F%5E!#~7:!$=-+3S7<!s@2!xR%7<!zK,2m!#`h+1;Q6[!#4F8!$8\/!vd4]!w70S7=!%d/-!v]477!#@U24:!sT+79!s/%!$Ig3GfFO4S7>O!$>C1!v8+!&Lg$S7?Q!$>9-!v;1G!v;/@!s@2!v;&@Q16Q5h!v+$`!v+6!{d$A!$IK'79Q7;!uc=!v?%`!yB%!&Fp@fFfEO4S7C!%-,E!t#'a!t#%D!t#37>f0O6Q4@!%-%>!sk'b!sk%E!sk,S7F!to7HfGO4S7G!%-P,7FfH!ut&_!sx,c!sx%H!sx,fI!%HX2Q6vfd!sN%I!sN-J!%H`0Q6vfe!sL%J!u[/!%Hh2KO3S7K!y1&1!y12J!y1&LQ!%HW<L!y1/M!s@2!y1&MQ16Q4>!#5r/2!#5r,S7N!yC/S7!&n?%pB!%Hd5J!v/$7K!%HaDQ6vfh!uz%!%=\,S7Q!u]2!&1Z%7R!to/!si,i!si%S!si/TO1S7U!#8n3!%1K%!#3'+Q7T!#3+,!s<%7U!#@W9!%H[2Q6vfg!tK%V!tK/!&2%$!|F67Q!#6I%X!z?20fMO4S7Y!~c'!te$S7Z!u}0L!u}&[!u}9j!tX%\!tX/]O1S7^!u}0S7_Q!%E4+!v$/]!v$5^!#;e3`O2S7aO2S7b!#Cb+i2s!$vr$i!um9W!}'6Q7WfL!%HSQ7T!so8T!%1d/!u>%!vV-M!vV&c!vV9k!vV%d!vV/eO1S7f!yU5!vS5e!vS5f!|F-g!#9i4i2j2r!vM%j!u\&7XQ7X!$NM$7ZQ7bQ3OQ!{6,fCQ!%F=&7_Q7aQ7[!%F@+7\O1S7hQ3V!s:&2;!s2$!to%;!#[d$7i!#u4%2;!s]$!%Do$Q3Lg026P!$Ka,!$Kd&P0003100!#Z='!s?'90003001012P!s'$!u>$DS7jQ4`Q1=f0O6!$L,%3Lf0O2S7k!$J9-Q1;Q7iO1eQ7hf@O6S7lQ7^Q4\Q!zw/!#\X&!%GY%7`Q!%G9$!%F9'7g!$Lz1!%F30M!$LB/M!$LB%L!$LB3K!$LBs7C!#=^'G!zE2!'B,$Q!$SO&!#7P4F!#7P-m!s@2!#7P%mQ16Q5l!#7P/!#lg%3S7nO!#=m7!#X2%7;O1S7o!$L2'7C!#@d$p!vf-!$~h07=!#NB-!}+2!%z;+!#@w0:Q!#?+-:!#?+<7!&^G,Q!#>\F7D!sW/!#>H%i!#>H=7!$Zk,Q!#=u0E!#=u,7H!#=\/7I!#=C,7JQ2!$`n7KO3S7qQ!#;Q=!sO&!#;V%q!%E4D7P!s1%!#;/17SO1S7r!#:kFS!#4<4r!#:kD7VQ!#:O:P!#IY-sQ!#:@-!td$t!t~$!#:0,7h!#9d1uQ!$[u+!ty/\O1S7v!t|$S7w!sg0!u#%S7x!#9m+yO2S7zO2S7{!#I1+!#9g<V!xf-!sA3!#9l5!wT3!sy7S!sy=S!#9v0\!x4&!#9f07dO1S7|!x45!v95!sP$}!x73|!#YU=!v&$!#9D'sQ7s!#9D%tQ7{fC!s1$uQ7zQ7[Q7l!#6[,oQ7y!$_r%20Q7wQ7xQ3;Q!w_%2Q3<Q7wQ2C!s7'!#kE$!tj%!$_o2!#<=%l!#MJ+3Q!$_g,!sE&o!sE-!$_q3!sJ&m!sJ-S7~Q!$_`27~O1Q5rQ!$^h3!sf&p!sf-!$^rU>!$^r0!#<F+1!&Ox/!wT%!sv$!%:n%Q2;!#7/$80!#<^+!#;`$24!#;`&!#;V480!#;V+!#:a%:!#:m~!#:mB7oQ!#8b6!$]\3;O!$]\/i2k4Hor!'U'$ki2l3St!s3%l!#s211!#{Z2i2m2C!sR%m!sR?!%:/1!sX%!$5-+}O!#Tv'cQ1t!#a{4|Q!$w%,!#HP0R!#5?,81Q!$vz8w!#=Y%!$vc,!$v2%6Q5U!#='/<O!#\I382!#='-!#;i'81!$v<<!#3{-!$v$FT!sV/!$v$$!$ui?!$5s,Q!$uR/U!$uR,V!$uR/W!$uR2!$u;8|!vI&!$t|,!$tH%6Q5`!vI0AO!#g`;!#<G+!$t;R!tT%}!#i6%x!#;|53{!tT0B!#RN-8!%ZA;fZ!#;r9f[!yX/4Q!$tY:~!#KT$85!$tY5!#Sm0!#;,BfZ!#:1:fZ!$tVX\!sw<\!$tV/!#Mx2@!#et4^O!$_s'86!#;4=!sO%8!sd6!#;4I84Q84!$ty'!#<j%85!su0]O!#gQ0S87!t[9!#Ra&S88!sg4!#?|%89!~/,:O2S8;O2fVQ20Q87Q8;fR!#<F%8:!#<F+88Q89fJf=!#8,7!$q8JX!#Ktk5tQ7!#J:05MO1Q!$o4+!#6a6!%K>;9!$o6'!#;x'6!$o6,4TQ!$nm-!$n<%6Q60!w%03!xa:!ss&!$nF/o!z-%!$n/-!$mV%6Q64!s}04!s}8Q1Ifp!{C%Q2`f3Q65!$+_?!sm%DO2Q32!s2%!|+04!|F,!$+:Q5f1fr!#|L?t!#|L~!#|L?!$k41!wA%r!wA&!$k#,!$jK%6Q6;!wA07!wA:!sq's!#7C%c!sq,!&Q1%6Q3h!sq08!sq6Q1Ift!vW,7Q6<!x2A8!x2-8!x248!x2`v!x2@x!x2~!x2G!w5$u!x$&!$hC&7!xD$5TQ8!vi$x!u6,;Q6@!viA<!vi-<O1Q5N!vRVz!vR@|!vR~!vRF6BQ75Q12Q6EQ!$d8$|!t{,?Q6G!v?A@!v?-@O1Q5Y!v?V~!v??p+01A!vB~!vBD!$aDF6Q6I!~#0C!~#+S8<!~&'Q1I!#?+%!uc'1Q6J!w#AC!w#-C!~'4C!~'_p+01B!wACD!wA~!wACi2n3Hr5pB112!'CV$jS8=Q4mQ!#F6&Q6OQ83!wF&8<!w#&A!vqAD!vq-D!vq4D!vqcC!vqCE!vq~!vq/!~>$42Q1;Q6YO1Q23fGf!'m~%16Q6[Q6]!s4%6fQ6gO!$MA+7n!sG$!$HZ'8!%:W'!sK'6iQ6pO!$U|'!vv$I!vv'!$Ue+!$S9$!$Hy+8!%<j'O!$U<2!$LO%3Q6b!s|0K!s|/S8>f0Q6y!s|$!$R=,!%:S&O2!#Wl&!'mM-L!$Hw,S8?!$Hz%N!$HzX!v\'jQ6k!u9%5fQ6qO!$Pw5!uI$;O3Q6a!uc61=O3S8@!vl$!$V;'6!&F>/!vD%!uj$16Q6mQ6c!so2L!t1+n!vT0M!vT1A!$L{-NO!$Qj2OO!$P%-8!#[Q,!vL+P!vL[6Q!$N2%!$X;'6!&HR/!xx5!&Ac&Q6sQ!u05!vU%CQ12Q8B!u91!sy-!$O&+!u8c!sD-!$NZ[!wY$G!wY/!$NF1p+01F!#4d9f0Q32!|k%!#4W/I!#4WbHO!#4WAJ!#4W~!#4W/!vm$Cg0275fHp+01EfBf2p+01C!#ZK$6Q11g028WS8!uE03!sV'O2S8EO!#MT&!#sv-g0294S8F!s]/8EO3S8!$2l-8H!sY-Q8!$2m'16Q8H!z],2mQ!tO4!x+%O2S8IO3S8!%H6/0!xH&!%q<&0Q1<!sh5Jp+01GO2S8KO3S8!{g'S8M!#I{&!#FJ&?Q5gQ1;Q8M!#U:&!#PR4Q!tQ%!&4]2!ux2!tz$N!ux/O!sT0N!ux/O!ux1L!uY4G!uYCK!z0&O3S8P!uV+Q!uV2!vQ/!#Y`%8@O1!s-$Q!uh5!|H&!#Ez58K!{AAI!{Ad!&s3&!uD%!w3A35fL!tD$!uv%R!w</!%\Q-Q8R!w</S!z6AM!}Z$O2S8TO3!wX4J!wXCNp+01KO2S8UO3S8V!w[+W!w[;I!#^=4M!s\&!wj&W!wj7!zGBTO3S8X!v1/Y!sT0X!v1/Y!v11V!um4K!umCOp+01LO2S8ZO!%JH&S8[!|w3L!uF$C!uN&[!uN3!z8&K!z86U!z8AM!z8j!vq?ZO3S8!#ck+3!sQ0\!vn-!zp?P!t|$O2O3!so/!zO?Qp+01NO2S8]!zO6N!w`CRp+01OO2S8^O3S8_!wc+`!wc3!#yh/fQ!zB1`!wr5!u_>8]!uV=_!u:4O!u:CSp+01PO2S8a!yt-b!|`;N!|`5R!uD1b!uD1!z6&O!z66^!z6AQ!z6j!vg<a!y?MT!t_$O2!y<6Q!w$CUp+01RO2S8c!w$+!v};Q!v}5U!v}0!t5=Vp+01S!tq'!#jr,!t2&8cQ2!&kU31!sn1!'a@&!}a=f1O3S8d!}`:d!}`+!se;!}SJf3!w06W!w0?f4!v{DW!v{5[!v{Ff5!vq;!{A%X!{A4f!$eS3!{@1Z!{@fi2o2N!+FS$oi2p3Hr!s3%pi2q2R!s2%qi2r2C!s2%rf0!xh?Q3]!xiC!#ID12f1O4O3S8e!x{:e!x{C!sw23f2O4!}IJ!#lT1f3O4!yG6Z!}QAk!yHD!'7E%86!}1?a!y5<!sm'!%P>$S8ff1f0fUf0!#jL$012HQ8f!zO06!sq2Q12Q68Q69!z'&]!yp,!+#s,8f0!+3Y&!y|,]!y|'!sM+7Q2s!sN,uQ26!'DW'!sK/38O4Q39f7!+$52!zhCO2f3Q3e!#bZD!xD'!'E3&3S8g!vM,`!w}%5u!uy%S8h!#bn1`!u{,!uT-;!u{7`!u{4:!u{5:!u{4:!u{+:!u{U!}>'s2r!#y2$sS8i!#zo%3o!u^,_!u^%6!%tu'S8!$Dq&6OQ8jQ16Q8gQ8h!um&a!uS3a!uS4;!uS5;!uS4;!uS+;!uSAO2f0Q5U!u$,c!|_1!$fH$!|N+Q3;p+01!&=<$!$97'!s9+3!u+&!&=\%2!s5&e!sU%!$9i,p+01fQ!&CN1I!%r^%!#W5'!v1$i!v1+f!u~0C!+0l$8k!v%0!%J0&S8l!sQ/!v+'C!+0e38m!v/3i2t2E!xP%t!$:~&p+01g!t~$S8n!u%2Q1n!u&+g029Q!tV/g02:3S8oQ1O!s=/!&5\$!s8&O2Q8lO3!u8&!%%S&Q1mQ!s^+E!s^4!+j`%!vA$m!uy%!|8/G!ui$S8pQ39fG!ul3O2f1!t$&!%;8&!$'J$!#5O&0Q8pO3S8qO!#PV-0!#8'&!sE'rQ2sO3S8s!~P+!t]&!vG$t!~f,8rQ3!~b$u!#6b,q!yq&S8vO2S8wO2S8xO2S8y!sr04O3S8z!#7E6!+;s,H!uf$!#7M3S8{O2fEQ20Q8yQ8{Q4]Q8sQ8x!s8$tQ8wf5!s1$uQ8v!'hY%3!yU$|f9f5O1O4O4O3Q8z!$>S$p+01n!tS$3Q!%J?$5!&5k&S8}f6Q1!$>j$!tx&4!v$&~!$?9%!+kJ%0!$Td5!$TK'0!s'&!s|$!%yR$5f0O6S90!$Ah&!v$@J!v$3!&s/-u2E!&Pc$u!#::$O4O4i2v2Hw!s6$!&8C$!yz+FO1!{$%WfGfEf:!v1%f0O!+\u$!yD-!y{%O3S91!yH;!sI,2!yL$!sF&92!y0$!#?&%!uJ$!sj%=!#e\,!t81H!sm%3!t8>!sI&4!t804!t85!vD+!|Y'oQ39fIO!$&^&!tF0JO1O!tC?K!tC%5!tC05!tC4!sy/K!sy'=!#R\'!t$7L!t$%6!t$06!t$@L!t$-!uR%23Q39fMO!%c=/!t61N!t6%7!t607!t6@O!t6/39!%BJ$!'Yq,!vb-!#KA0!tH,f!tC$8!tC08!tC<f2!uN3;f3O2i2w3SttpB112wi2x2R!s2%xi2y2C!s2%y!#GG%!xH1!|H+1!$;n$!tq7!sK,!#G:&99!t~09!vC=!sa+!#F|%!u3'2!tU:4f3O4S9:O3S9;!z,;!sE%<!tR&!#6{+2>!#<D%!#42&9<!th$!tf,9;!|l-O2S9=!sc0!uR$!#3jB!'Yu$9?!uC+S9@!#6q'9AO2f2Q20Q9=Q9A!u3+f3!vP-f3!te&!uP5?O3S9B!uP5?!uP3B!si%9@!u@%!#=B&f!~T'!#s6$s!u<$!x?=7f0O4S9CO3S9D!tD5A!tD3D!vn2!v<+9C!~%-O2O2i2z3rc8pB012zS9EQ4t!tT<!~9$4S9FO3S9G!tU5@!#9@$9!#le,9G!tX<F!tX0!'|}&sO2O3f5!%FK'!#uc%!vR&!sr%!vR$38Q9EQ4]!t|>38O4S9IO3S9J!t|+!tl0J!sx$S9K!to7I!yP-LO2S9M!#?h$9HQ9M!&8y$9KQ9LQ8|!|C$4!u/5!#u:8Q9>!#=@'2?Q8}fG!#=&&8~Q!#<1I7f6!#<09!#<&2!s0$!#<&$!+dL$!+d]$zi2{2s!xh%{!#ww,!'Dm&112Q129f6!+<b$!s|$P!sr/!'Q?Gy!&OrGv!vK'2!&9o$!vN1i2|2b!sU%|!$D5$!#HE3!&;U$8kQ!#GQ4!&5@$t!s+$u!$Ty&8nO!$Ty,!#GI%t!#GI-<:S9N!t3$fCfAf=O4!tC6t!tCL!%d16112Ep+01PO!&jv1}5Hfin!#Ns$}i2~3Hp!s3%~!vlHpf7f0f4!+}#-Q3f!#Rm/tQ8iQ4NQ!#OP'!ub%_f9f7f3!yJ&!sn6!{79i303N7'pB213!xk%o!sg%!s+$!$_C$!&m1$si312s!sw$31!z321!z3+Rf:!z5&4!z5-!sz&!$[2B!tB%!sL+1!sL>r!sL?212G!$#h%HO!$#h$f0O6i322E!|r$32i334Hni5!uE$3i343Hp!s3%4!$\TGnf@f0f2!wo05^!wo3=!wo$!#R;&9Nf~fBf<f8!wl&!sk6!tE-!$&Y2ni352R!ts%5!$^uC362N!sR%6!sRE72C!sR%7!vu=i382H5!v\$!#4$$!$Sr%!s+$i!y#>!$Q6&K!y#%Q30fEO1g02=[fEO1O6Q6T!$Qu'hQ2cQ6P!#WH$!%n{%!'g_%!%q>%!x8%93Efa!t[$!&^}$!%s1$f!w\G6NQ4N!%sT'Q9Nfd!w\0f!w\Pfi3:2R2!v\$:!w0E;2N!sR%!+xLCi3<2C!sR%<!zQBW!wV-T!s+$S!wVMi3=2s!s8$3=!s8$bi3>3St!s9%>i3?2P!s2%?!sE$ci3@2C!s8%@!+Xh$3CO2eQ2i!wa%A2E3!sD$AQ2e!xG+tQ1sQ1}Q1~!x1'B4Echk!sP$BQ1IfD!,@='DO2O2ei3C3Hfl!sG$Ci3D1V!v'$Di3E1X!s1$Ei3F1D!s1$F!#:qB!#6}A6i3G1!v`$3Gi3H1H!s1$H!s\EI3HS!s3$3Ii3J3Hao!s`$J!tD$0i3K3HFL!s9$Ki3L2C!t]$3!$n&$1o").
Qed.
End Core.
