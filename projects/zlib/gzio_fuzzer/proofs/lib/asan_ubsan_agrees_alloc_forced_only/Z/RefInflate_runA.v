(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflate_runA.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 2 of its 273 lines of code are new or changed and 2 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/RefInflate_runA.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From Stdlib Require Import FunctionalExtensionality.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflate1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflate2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateInit_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateUpdw_run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflate_runA () := KReplay.lz_vm "##hUI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState=i!s3%_state00!t9~5icall!t1~te5iregs00C!t1p6ZIface3arrI47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_!sb-!sD$9Datatypes4prod!u'z6wrap32C56Stdlib6ZArith6BinInt1Z3subC!wW}6ir_out!t0~<ic_avail!t6$!w%<andb!sD=negb!vA=eq!sC=4land!uU~7is_wrap!t1q:RefUpdWin19updw_coreK!{B?2!sD=8positive!sKI3!t6@1!|4=bool!|4~p64!xq=ad!xS~e8is_total!t2~?icset!t5%!}I~tate>!t9/in!t8~;ic!t5~!t5+5ir!u>~!u>&!#4s$!t5~!#6&$!xoz;!t6&ArmsBUPDATE_CHECK_bytes!|K~8is_check!~xx9arr_slice!u9~9ic_outbuf!yz~;ic_next_outK!#?q@1!tU~:iset!www!t46!#6R~!#6R,data_type!x+~;!t9%adlerC:!t5o?Ref!t8&_runA!sx&8dt_modelI!#FS62eq!#Fm3!y\,3fst!ts~!ts,6lv_pre!tW=snd!#=k<leb!#4F~is_wsize!{M~!{M%whav!t4~!t4'next!t4~!t4&!vPu!#7p%5shl32!x_~!x_$bits!|@83an!#OJs!#3$1!v^$indow!v_x8arr_bli!xs~e9is!u9'!}m=t!}m~!}m%!{Q~!t2+!}k~!t2'flag!#BY~7is_bit!t1~!t1$last!t1~7is_modeK!}m<1K!#;J:!#A`~:icrc32_up!#Q2~<iadler!t6~!t6%4TYPE!#=?<or!~3~e4LEN_!t-~5COPY_!#A%~!#A%'7bk_updw!t;~!t;,<!#B>$_shape".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma zlength_slice : forall (a : arr) n, 0 <= n -> zlength (arr_slice a 0 n) = n.
Proof. intros a n Hn. rewrite arr_slice_length. lia. Qed.

Definition s_entry (st : inflate_state) : inflate_state :=
  if is_mode st =? TYPE then iset_mode st TYPEDO else st.
Definition W0 (st : inflate_state) (zc : ZCall) : iw :=
  mkW (s_entry st) (icall_of_zcall zc)
      (mkIR 0 (zlength (zc_input zc)) 0 (zc_avail_out zc) (is_hold st) (is_bits st)
            (zlength (zc_input zc)) (zc_avail_out zc) Z_OK).

Lemma s_entry_facts : forall st,
  is_hold (s_entry st) = is_hold st /\ is_bits (s_entry st) = is_bits st /\ is_wsize (s_entry st) = is_wsize st
  /\ is_window (s_entry st) = is_window st /\ is_window_blk (s_entry st) = is_window_blk st
  /\ is_wbits (s_entry st) = is_wbits st /\ is_self_blk (s_entry st) = is_self_blk st
  /\ is_lens (s_entry st) = is_lens st /\ is_work (s_entry st) = is_work st /\ is_codes (s_entry st) = is_codes st
  /\ is_mode (s_entry st) = (if is_mode st =? TYPE then TYPEDO else is_mode st)
  /\ (iwf st -> iwf (s_entry st)).
Proof.
  intros st. unfold s_entry. destruct (Z.eqb_spec (is_mode st) TYPE) as [E|E].
  - repeat (split; [reflexivity|]). apply iwf_set_mode. unfold TYPEDO, HEAD, SYNC; lia.
  - repeat (split; [reflexivity|]). intros H; exact H.
Qed.

Section Model.

  Context {St : Type} (hooks : zhooks St).
  Lemma inflate_m_W0 : forall st zc flush,
    inflateStateCheck st = false ->
    inflate_m ivar_ref hooks st zc flush
    = (let '(stop, w) := inf_loop ivar_ref flush (W0 st zc) in
       match stop with
       | SRet rc => sret (w_s w, zret_of_icall (w_c w) rc)
       | SLeave => inf_leave hooks flush w
       end).
  Proof.
    intros st zc flush Hc. unfold inflate_m. rewrite Hc. unfold W0, s_entry.
    destruct (is_mode st =? TYPE); reflexivity.
  Qed.
End Model.

Section ZS2.
Variable strm : Z.
Variable S : Z.
Variable fa : Z.
Variable ff : Z.
Hypothesis Hstrm : 0 <= strm /\ strm + 112 <= 2 ^ 63.
End ZS2.

Definition boxP (P : Prop) : Prop := P.

Ltac inl_tac := cbn; repeat (first [ left; reflexivity | right ]).

Section Proofs.
  Variable arm_ok : Z -> iw -> bool.

  Definition WNof (st : inflate_state) : Z := match is_window_blk st with Some _ => 2 ^ is_wbits st | None => 0 end.

  Hypothesis HSAFE : forall st zc flush,
    iwf st -> zstrm_ok (zc_strm zc) -> 0 <= zc_avail_out zc < 2 ^ 32 -> zlength (zc_input zc) < 2 ^ 32 ->
    bytes_ok (zc_input zc) -> 0 <= flush < 16 ->
    loop_ok arm_ok flush (W0 st zc) = true.

  Local Ltac dcs15 tac :=
    let r := fresh "rg" in let Hr := fresh "Hrg" in
    intros r Hr; cbn in Hr;
    destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]]; tac.

  Definition dt_model (s : inflate_state) : Z :=
    is_bits s + (if negb (is_last s =? 0) then 64 else 0) + (if is_mode s =? TYPE then 128 else 0)
    + (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0).

  Definition ret_model (flush in_ out : Z) (r : iregs) : Z :=
    if (((in_ =? 0) && (out =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  Definition lv_fin (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : inflate_state * ZRet :=
    let in_ := wrap32 (ir_in r - ic_avail_in c) in
    let out := wrap32 (ir_out r - ic_avail_out c) in
    let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
    let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
    let s := iset_total s (wrap64 (is_total s + out)) in
    let '(s, c) :=
      if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
        let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
        (iset_check s v, icset_adler c v)
      else (s, c) in
    (s, zret_of_icall (icset_data_type c (dt_model s)) (ret_model flush in_ out r)).
  Definition s_rest (s : inflate_state) (r : iregs) : inflate_state := iset_bits (iset_hold s (ir_hold r)) (ir_bits r).
  Definition c_rest (c : icall) (r : iregs) : icall :=
    icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r).

  Definition lv_cond (flush : Z) (s : inflate_state) (c : icall) (r : iregs) : bool :=
    negb (is_wsize s =? 0) || (negb (wrap32 (ir_out r - ic_avail_out c) =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (flush =? Z_FINISH))).

  Definition lv_pre (s : inflate_state) (c : icall) (r : iregs) : inflate_state * icall :=
    let in_ := wrap32 (ir_in r - ic_avail_in c) in
    let out := wrap32 (ir_out r - ic_avail_out c) in
    let c := icset_total_in c (wrap64 (ic_total_in c + in_)) in
    let c := icset_total_out c (wrap64 (ic_total_out c + out)) in
    let s := iset_total s (wrap64 (is_total s + out)) in
    let '(s, c) :=
      if negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) then
        let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
        (iset_check s v, icset_adler c v)
      else (s, c) in
    (s, icset_data_type c (dt_model s)).

  Definition lv_mem (s : inflate_state) (c : icall) (r : iregs) : inflate_state * ZRet :=
    (iset_mode (fst (lv_pre s c r)) MEM, zret_of_icall (snd (lv_pre s c r)) Z_MEM_ERROR).

  Lemma lv_fin_pre : forall flush s c r,
    lv_fin flush s c r
    = (fst (lv_pre s c r), zret_of_icall (snd (lv_pre s c r)) (ret_model flush (wrap32 (ir_in r - ic_avail_in c)) (wrap32 (ir_out r - ic_avail_out c)) r)).
  Proof.
    intros. unfold lv_fin, lv_pre. cbv zeta.
    lazymatch goal with |- (let '(a, b) := (if ?cnd then _ else _) in _) = _ => destruct cnd; reflexivity end.
  Qed.

  Lemma lv_pre_fields : forall s c r,
    is_wsize (fst (lv_pre s c r)) = is_wsize s /\ is_mode (fst (lv_pre s c r)) = is_mode s
    /\ is_window_blk (fst (lv_pre s c r)) = is_window_blk s /\ is_wbits (fst (lv_pre s c r)) = is_wbits s
    /\ ic_outbuf (snd (lv_pre s c r)) = ic_outbuf c /\ ic_next_out (snd (lv_pre s c r)) = ic_next_out c.
  Proof.
    intros. unfold lv_pre. cbv zeta.
    lazymatch goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd]; repeat split; reflexivity.
  Qed.

  Local Ltac saccA :=
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize
         is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode
         is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes
         is_sane is_back is_was is_self_blk
         iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits
         iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset
         iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
         iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk
         ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler
         ic_data_type ic_msg
         icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out
         icset_adler icset_data_type icset_msg fst snd].

  Lemma updw_core_comm : forall (f : inflate_state -> inflate_state),
    (forall x, is_wsize (f x) = is_wsize x) -> (forall x, is_wnext (f x) = is_wnext x) -> (forall x, is_whave (f x) = is_whave x) ->
    (forall x, is_window (f x) = is_window x) -> (forall x, is_wbits (f x) = is_wbits x) ->
    (forall x v, f (iset_wsize x v) = iset_wsize (f x) v) -> (forall x v, f (iset_wnext x v) = iset_wnext (f x) v) ->
    (forall x v, f (iset_whave x v) = iset_whave (f x) v) -> (forall x v, f (iset_window x v) = iset_window (f x) v) ->
    forall s src e copy, f (updw_core s src e copy) = updw_core (f s) src e copy.
  Proof.
    intros f R1 R2 R3 R4 R5 C1 C2 C3 C4 s src e copy. unfold updw_core.
    assert (EA : RefUpdWin1.sA (f s) = f (RefUpdWin1.sA s)).
    { unfold RefUpdWin1.sA. rewrite R1, R5. destruct (is_wsize s =? 0); [rewrite C3, C2, C1|]; reflexivity. }
    rewrite EA. set (x := RefUpdWin1.sA s). clearbody x. cbv zeta.
    Local Ltac norm_f R1 R2 R3 R4 C2 C3 C4 := saccA; rewrite ?R1, ?R2, ?R3, ?R4; rewrite ?C3, ?C2, ?C4; saccA; rewrite ?R1, ?R2, ?R3, ?R4.
    norm_f R1 R2 R3 R4 C2 C3 C4.
    destruct (is_wsize x <=? copy); [norm_f R1 R2 R3 R4 C2 C3 C4; reflexivity|].
    norm_f R1 R2 R3 R4 C2 C3 C4.
    repeat (match goal with |- context [if ?cnd then _ else _] =>
              lazymatch cnd with context [if _ then _ else _] => fail | _ => destruct cnd end end; norm_f R1 R2 R3 R4 C2 C3 C4); reflexivity.
  Qed.

  Lemma bk_updw : forall (b : bool) t v s src e copy,
    (if b then iset_check (iset_total (updw_core s src e copy) t) v else iset_total (updw_core s src e copy) t)
    = updw_core (if b then iset_check (iset_total s t) v else iset_total s t) src e copy.
  Proof.
    intros b t v s src e copy. destruct b.
    - apply (updw_core_comm (fun x => iset_check (iset_total x t) v)); intros; destruct x; reflexivity.
    - apply (updw_core_comm (fun x => iset_total x t)); intros; destruct x; reflexivity.
  Qed.
  Lemma bk_fresh : forall (b : bool) t v s wb w,
    (if b then iset_check (iset_total (iset_window (iset_window_blk s wb) w) t) v else iset_total (iset_window (iset_window_blk s wb) w) t)
    = iset_window (iset_window_blk (if b then iset_check (iset_total s t) v else iset_total s t) wb) w.
  Proof. intros b t v s wb w. destruct b; destruct s; reflexivity. Qed.

  Lemma lv_pre_shape : forall s c r,
    lv_pre s c r
    = (let out := wrap32 (ir_out r - ic_avail_out c) in
       let b := negb (Z.land (is_wrap s) 4 =? 0) && negb (out =? 0) in
       let t := wrap64 (is_total s + out) in
       let c2 := icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (ir_in r - ic_avail_in c)))) (wrap64 (ic_total_out c + out)) in
       let v := UPDATE_CHECK_bytes s (is_check s) (arr_slice (ic_outbuf c) (ic_next_out c - out) out) in
       ((if b then iset_check (iset_total s t) v else iset_total s t),
        icset_data_type (if b then icset_adler c2 v else c2) (dt_model s))).
  Proof.
    intros. unfold lv_pre. cbv zeta. saccA.
    destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (wrap32 (ir_out r - ic_avail_out c) =? 0)); cbn [fst snd]; reflexivity.
  Qed.

  Lemma lv_pre_updw : forall s c r src e copy,
    lv_pre (updw_core s src e copy) c r = (updw_core (fst (lv_pre s c r)) src e copy, snd (lv_pre s c r)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_RefInflate_runA ()) [] "#&B3p%1p%2p%3p%4p%5p%6p'2g0000S10g001[S11g003>g004ag006:S12Q12g006XS13g0076Q10Q11O2S14g007VS15g0092S16g009OS17f3O1g00;1S18f4O1O2O1S19!sp%<YS1:g00=7S1;g00=US1<g00>2S1=g00>PS1>g00@3S1?f6f3f2f1O4S1@O1S1Ag00AVS1Bg00B4S1CQ1Cg00BYS1DO1O1S1EO1S1FO2g00C>S1GO2O1Q1;Q1<f0Q!s5%S1H!sF%\S1Ig00D<S1Jg00EXS1Kg00F5S1LQ1?f7f4f3f2O4S1MO1S1Nf!uB$!u?%GYS1Og00IDS1Pf7Q1JQ!sd$JnS1Qf7O1Q15Q!v3$LUS1Rf6!v3$N6S1Sf7!v3%!s&%!s`+O]S1Tf7O1f2!s@%S1UQ!wZ$QES1VQ1?f9f6f5f4O4S1Wg00S2S1XQ1WO1S1Yg00TVS1Z!tm%V5S1[f8O1!tR%WZS1\f8O1f3O2f3O4S1]O3!sQ%YAS1^!xF%Q1IQ10f3g00YaS1_g00[GS1`Q1?f:f7f6f5O4S1af2O2S1bf0O2Q1bi201bn01120000!s'$g00\mS1c!sw$1!sw$^XS1df1f0O2f1!sT1S1eg00`?S1fQ1a!v7$4i211vpB2121i222c2!s2$2i231t!s1$3!s+$0i243ou!s9%4S1gQ!zW$amS1hQ14f0Q!uR,?g00bGS1i!s7%g00bdS1j!vr&3S1kO3!z/'g00dPS1l!sb'kO3O4O3i251ppB0125Q13Q14Q!{?$Q1:!y{%Q1=Q1>f6O1Q1FO2!z0&Q1HO2!v%$JQ1KQ1L!xT$!yc'Q!xU$Q1Vf9Q1Xf9O1Q!wc&Q!w^3Q1_Q1`f:!wF%m!wF%m!vk1Q1cQ1eQ1ff:!vh%!vc%!v]%!vX/!vQ'n!u=$h!s+$5Q16Q17f4O1Q18f5O!ts,!uX0Q1M!uY1S1o!u\4Q1?f8f5f4!z/%p!uj0OQ1Pf8!sR'Q!zi%!tM%R!|M%Sf8!|65Q1T!{,$!|1&!vW%Q1aQ1X!yQ$S1qQ!{j$Q1[!vi%6Q1\f9!{`,!vx?Q1?f;f8f7f6O4S1r!w-%s!w-%s!w-:Q1rO1S1t!w2E!zJ/Q!zE'f0!z4,Q!z/'f0!z-%!z%%g00dmg00eJS1u!u$%!wP$uf5O1!wG$g00fnS1vg00hTS1wg00j:S1xf5g00k`S1yQ1BQ1DO1g00m;S1z!xJ&!x-%!s'$f5n0100!}L-{O1S1|f0O2S1}!tF$Ig00n_S1~!yG$2!xx$!v_$0Q1vQ!tF$o:S20!ts07!ts&S21!sL%Q1xf7Q!tb,Q1z!#5j%!t]-S22f7!t`223g010aS24Q12g012?S25Q23O1S26Q1Gf4Q16f3Q1u!s;&7O2Q27O6!t#'!s7$!tj&!{4%5Q16f!s:%2g013dS28f2!zI&27g014AS29!sv&:!{R$2;O2f2Q2;!tm3<!sE%=!~V+!ud$20!s%$3Q!u,$Q26Q2:!tx&f2O2Q2<O6S2>O2S2?!sJ'>!uD-2=O2Q2=!u<$!s2%!u<,28g015eS2@!w9-5Q1KQ2:Q!t^'A!sX&w!t\$?Q2AO2S2B!v1&B!u<-101S2CO1S2D!vc$CO1O2S2EQ1vQ2C!t$'D!t$&O2Q2C!sd1!s4?S2FO1Q1>!xZ$3Q!y[,XQ!s@%X!s@2g017IS2G!sE%2G!s_4L!s_&L!s_58mS2H!s_&H!sE5:PS2I!sE&I!sE'!sB&<3S2J!sB&J!sB%O2!s$,f!{>'6!{>+K!|'%Q!{~0!xj'!|/0Q1xf8!{a28!{a5Lf8!yr3M!y1'5Q2M!tH$f!zz$4!wo$MO1S2NO2Q2N!{T-NO2S2O!w;%8!w;5!s@$X!s@32G!s@%2G!sZ4L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!s=%J!s=&J!s=%!w#1g01=VS2P!vl+!#3J$!yP6!s?%!yO&S2Q!u=/!sB$!yL'S2R!u?/!s^%!yN&S2S!uA/!s^%!yK&S2T!uC/!sB%!yH&S2U!uE+!s?%!yE&S2VO2S2WO2S2XO2S2YO2S2ZO2g01>1S2[!uL,O2Q2PQ2QQ2ZQ!s>&X!s>-RQ2Y!s>&!u@&!s>%SQ2X!sV'L!s>-TQ2W!sV'H!s>-UQ2V!s>'I!s>'[!u1,O2O4!s$,S2\!{2922!zD-2!zD%!#6r,2O1S2]O2Q2]!zD-]O2S2^!~Y<^!~Y7!zD$^!~T<^!~T7!zD$^!~O7!zD$^!~J4!zD$^!~E:eQ!u{:f7!uz+!xc$!uy/!vx&!s/&!uy+!s?'S2_!u}<_!u}<_!u}<_!u}<_!u}<_!u}9_!u};!#A+%1!#7j$!#@]$!#<'/!#Az$2Q28f!#CI'!#@4&2K!#5M+6!#5M16!#?g36!#5J2`O1Q29Q2`!sQ$1S2aO2f1Q2a!sO1!#<Z$!#<a%!#7/4!#6~/!#<{$!#@,-8!sc&Q!#6t6b!{V-b!t\&bO1S2c!#6|%f3!#<z%!uw$3!uw,!sM%dQ2c!u1%eO2f3Q!vn$!t00fO6S2gO2S2h!t:'g!#8'-5!#>C%f!sm%iO2Q2i!#>J$!s2$d!#>J,Q!#>E5c!sa+j!sS$S2k!#>H&hQ2jO2S2l!uv&l!#=F2mO1S2n!uD$m!{?%vQ2m!t$'n!t$&O2Q2m!#>7@oO!#9z:!s@$!#9z7oO!#9z:!sZ$!#9z7!sZ$!#9z7!s@$!#9z4!s=$!#9z7Q21!#=l>!#=o69!{H29!#=o4pf9!xo3q!yy-q!yy&qO1S2rf6Q1!#QS$2S2s!y|,4!y|-!sP$tQ2r!xR%uO2f4Q2u!t33vO6S2wO!#7e'wQ1G!t,&!yy&4Q2v!sj%xO2Q2x!yy%!s2$tO2S2y!x1%9!x15!s@$X!s@32G!s@%2G!sZ4L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!x1+!s=$J!s=%!x13!}H1L!v|&LO!#Pb'!xOA!xG':!xG2:!xG5z!x4-z!t6&zO1S2{f7Q16f6f5O2S2|!x4%f0!w>'!tg$!sO$}Q2{!wG%~!x+230O6S31!x++31Q1G!s}&!x+&5Q30!sc$32O2Q32!x+$!s2$2}O2S33!x+%:!x+4!s@%X!s@32G!s@%2G!sZ4L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!x+'!s=%J!s=%!x+3!#D-,9!z<:!s?%!z;&S34!u8/!sB$!z='S35!u:/!s^%!z?&S36!u</!s^%!zA&S37!u>/!sB%!zC&S38!u@+!s?%!zE&S39O2S3:O2S3;O2S3<O2S3=!#BR'!u@&2Q2PQ34Q3=!#D%+!s>,5Q3<!#D%+!s>,6Q3;!#D%+!s>,7Q3:!#D%+!s>,8Q39!#D%+!s>&[!u+,!#D%13>!{v<2p!{K-pO1S3?!{N$!s1$@f6Q2sf4O6S3A!zi,A!#3o4f4!zh%BO2S3CQ3B!zk%BO2!{s$!st$DO2S3E!#3y:!s@%!#3y6!s@$!#3y7!sZ%!#3y6!sZ%!#3y6!s@%!#3y3!s=%!#3y5eQ!v\G3?Q!vL&!~a&3DQ3@!v2%FO6S3G!v],G!#7N53F!sR%HO2Q3H!v[%!s2$!vS$I!vS<I!vS<I!vS<I!vS<I!vS<I!vS9I!vS;!#E87!#7a/f8O1Q29f8!#7_Hf:!#Hp+:!s`%:O1f7Q!#6}7!sI-!vv%J!#6}2KO6S3L!w[,L!#6}6K!sc%MO2Q3M!w[%M!#Iq$!t#$S3N!#7%;N!#7%;NO!#7%:N!#7%;!sZ$!#7%7!s@$!#7%4!s=$!#7%8!{5=f9!w&,9!v_%9O1!~b-O!vN,O!{'%!~J4!xz$2S3P!zq<P!zq<P!zq<P!zq<P!zq<P!zq9P!~FV!v7>!z1,!s?,!yL%QO6S3R!vP,R!~U7Q!sR%SO2Q3S!vf%S!vf0T!vf<T!vf<T!vf<T!vf<T!vf<T!vf9TO!~YN!~m9E!~Q7!#HO,!#Ld19!s8-!w5%1GO2S3UQ!#HQ53VO1S3W!#H/7!sB%XQ3W!wD%YO2f4Q3Y!si3Z!sE%[Q3XO!#eA'0Q3V!#;y+3VO1Q3W!xy%3Z!x0%[O2S3\!#Dx$3\!#MN13]!uF'@Q3]O1Q!t5%O2Q3]!sQ3^!xk<^!xk<^!xk<^!xk<^!xk<^!xk9^O!#Hn<k!#7o9!xG'!ve'!x;/:!x;&Q2zf:!wM3_!w5-_!|s$!s-$S3`!#8M,Q28!#HM-!sO$3`!x/%aO2f5Q3!#V`1S3b!#Zl$!wT$3`Q3b!wO%S3c!x&&c!wW3d!x&-dO1!sY-e!#8X;e!#8X;eO!#8X:e!#8X;!sZ$!#8X7!s@$!#8X4!s=$!#8X9U!#<b;!#i]9;!#MK1;O!#MK23ff!#pQ23g!x/-g!x/&gO1S3hf8Q16f7f6O2S3i!x8,6!x8-gO1Q3h!x8%jO2f6Q3j!t03k!x8/hQ3k!w]'!#XU$S3m!x#-mO1!sH-n!x#%;!x#5!s@$X!s@32G!s@%2G!sZ4L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!x#+!s=$J!s=%!|r38f5Q2~O2S3o!x1C!x%'<!x%2<!x%5!#J%,3p!wn&pO1S3qf9Q16f8f7O2S3r!wn%f0f7!wm-pO1Q3qO2O1!wc3s!wc/qQ3s!wA't!tF&u!wc-uO1!sH-v!wc%<!wc5!s@$X!s@32G!s@%2G!sZ4L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!wc+!s=$J!s=%!wc3!#RA,;!ys:!s?%!yr&S3w!u8/!sB$!yt'S3x!u:/!s^%!yv&S3y!u</!s^%!yx&S3z!u>/!sB%!yz&S3{!u@+!s?%!y|&S3|O2S3}O2S3~O2S40O2S41!#RA-!~O$Q2PQ3wQ41!#RA+!s>,xQ40!#RA+!s>,yQ3~!#RA+!s>,zQ3}!#RA+!s>,{Q3|!#RA+!s>&[!u+,!#RA142!{i<3f!{>-fO1S43!{A$!s1$4f8Q3if6!zb-44f6!z?&45!za%46!za,46O1!sG,7!#3E:!s@%!#3E647!#3E:!sZ%!#3E6!sZ%!#3E6!s@%!#3E3!s=%!#3E5eQ!vIG43Q!v9&!~A-fO1Q4!#U?$48!vO0Q48!v/'9!vP&:!vP-:O1!sH-!{{;Q4;!vQ<;!vQ<;!vQ<;!vQ<;!vQ9;!vQ;!#R+:5Q3JO2S4<!#7'@f<!#J]+<O1Q29f<O1f9Q!#6I7!sI-!#6L54=!w?-!sL%Q4=!vy'>!wC&?!wC-?!sH0@!#6P:!s@%!#6P6!s@$!#6P7!sZ%!#6P6!sZ%!#6P6!s@%!#6P3!s=%!#6P8!zo=f;!vx,!x+$9f;O1!~15!s>&!}l+A!vF&B!vF-B!sG/C!zb<C!zb<C!zb<C!zb<C!zb<C!zb9C!~5V!vD>!z4,!s?,!~?%D!v]4Q4D!v='E!v^&F!v^-F!sH0G!v_<G!v_<G!v_<G!v_<G!v_<G!v_9GO!~CN!~W8!#G]:3l!#@V,l!#E;-4H!v+<H!v+<H!v+<H!v+<H!v+<H!v+9HO!#E;;!#E1:3t!u]-t!#C5-4I!#3c;I!#3c;!#c-%!#3c5I!#3c;!#c-%!#3c5!#c-%!#3c2!#c-%!#3cH45!{<-5!~t/J!x5<J!x5<J!x5<J!x5<J!x5<J!x59JO!~tM49!uU-9!#=0/K!uV<K!uV<K!uV<K!uV<K!uV<K!uV9K!}kOQ!#<~:4>!up->!#;]/L!zx<L!zx<L!zx<L!zx<L!zx<L!zx9L!zxPA!uW-A!zx/M!xH<M!xH<M!xH<M!xH<M!xH<M!xH9M!zxOE!uU-E!#9e/N!uV<N!uV<N!uV<N!uV<N!uV<N!uV9NO!#9ea!#ER8!#_K63dO!#\r:!s@$!#\r7dO!#\r:!sZ$!#\r7!sZ$!#\r7!s@$!#\r4!s=$!#\rM3m!x=;!s@%!#Z37m!x=;!sZ%!#Z37m!x=;!s@%!#Z34mO!#;vP3u!#3_:!s@%!#Wh7uO!#Wh:u!#3_:!sZ%!#Wh7!s@$!#Wh4!s=$!#3_G46!|k<6!|k<6!|k<6!|k<6!|k<6!|k96O!#3CI4:!u9<:!u9<:!u9<:!u9<:!u9<:!u99:O!#:xc4?!yz;!s@%!#:[7?!yz;!sZ%!#:[7?!yz;!s@%!#:[4?!yzMB!wg<B!wg<B!wg<B!wg<B!wg<B!wg9B!yzLF!u9<F!u9<F!u9<F!u9<F!u9<F!u99FO!#Law3l!ug;!s@%!#7L7l!ug;!sZ%!#7L7l!ug;!s@%!#7L4lO!#7LQt!|P;!s@%!#7L7t!|P;!sZ%!#7L7t!|P;!s@%!#7L4t!|PM5!z=<5!z=<5!z=<5!z=<5!z=<5!z=95!|PL9!u9<9!u9<9!u9<9!u9<9!u9<9!u999O!#7Ld>!yz;!s@%!#7L7>!yz;!sZ%!#7L7>!yz;!s@%!#7L4>!yzMA!wg<A!wg<A!wg<A!wg<A!wg<A!wg9A!yzLE!u9<E!u9<E!u9<E!u9<E!u9<E!u99EO!#JHu!#K+_!vV/1!$'4$}Q!$5,'1{!#pe+1{O1S4OQ1Gf2Q!$[F$|O2Q1|O6O2S4P!#y\%uQ4PO!$=A&!$[x0!$#S$2Q28f0!#bs&|Q29!t%&!$5>$4R!zT%R!#j32S!sE%T!t6$O!$ps0!tv+4OQ4Q!tn&f0O2Q4S!tm%U!u?,4UO1!u<-4TO2Q4T!sM%V!s5%1uQ4V!u<-!$YY129Q1wQ4U!#di'!sz%!tq%O2S4WO1!sj$W!sj%wQ4W!v=%4W!$,E14XO1S4Y!sT$X!sT%vQ4X!t$&4Y!s{+Q4X!sa1!s4?S4Z!{i%5!{i5!s@$X!s@32G!s@%2G!sZ4L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!{i+!s=$J!s=%!}|1!zI0?f5f2!x2$4S4[O1S4\!uF:!sC$]!uI:[!uI<!s]$^!uL:[!uL<[!uL9[!uL:S4_eQ4_!tI-AQ!%+W$!u=21!#qQ%6!u:41!#qQ%!sZ3L!sZ&L!sZ4H!sZ&H!s@4I!s@&I!s@'!u7'!s=%J!s=%!u5,!sG$4!%%l1Q1:Q1o!~8/Q17!%#y$8!$f\%1S4`!}^&S4aO2S4b!%&H&M!%'W&NQ4`!|>'cQ1V!sA$X!%,8%!%'Q&6O!%'Q&6O1!sW$Q4`O4S4dO3S4eO2Q4c!#5-%!{a%!%&~$IQ11Q4bQ1d!%,H%6!%,H+!sy$!u+%R!u+%S!u+'!|x&!%,H'!tB'!ts%fQ!t?%f!t?3f!u'$O2O!%'p1!vK+!%2A,7O!%2A0!v<%g!%1X%7!%2I/!tJ-hQ1Vf7Q!$uO%!ut%iO2Q4h!t[-000!%9q&!u|-gQ1dQ4fQ!sV%!u35!$na$O4O3f0!}7-p!#3G$!$e]2YQ!$?971W!zc%!$?94!s@$!$?97!sZ%!$?96!s@%!$?93!s=%!$?93!t=-qQ!#^@71a!tl%!#^@4!s@$!#^@7!sZ%!#^@6!s@%!#^@3!s=%!#^@1!|O=!%5k-r!y'2!|i29!|i%:!|i'j!|i+kO2S4l!|i'r!%6A,rO1Q4j!yU'm!|n$r!|n$r!|n/:!|n+:!sW&Q4jO4S4nO3S4oO2Q4m!|n<l!|n,:!|n,:!|n/!u1$S!u1'!|n3:!ts0pQ!t?%p!t?3t!|iI;!|i3!v<$q!|i&;!|i,;!tE0rQ1Vf;!#DD%Q!uo%sO2Q4r!|i2!%8-%!uw-q!|i$pQ!sV%!u-4ff;!|i5XQ1?f<f9f8f7O4O!#J491?f=f:f9f8O4S4!#Q=%=!z}44!#Q=%=!z}4!sZ%H!s@4I!s@&I!s@'!z}'!s=%J!s=%!|i5!tb%>f;f:f9O4S4!#cG%>!tb5!#cG%>!tb5!#cG%>!tb5!#cG%>!tb2!#cG%>!tb,!|_I?f?f<f;f:O4S4v!|lA=!|l%>!|l'w!|l+xO2S4y!|l&4v!|l,!sy$4w!yX'zQ1V!sF$X!s@%!|l+>!|l+>!sW&Q4wO4S4{O3S4|O2Q4z!|l<y!|l,>!|l,>!|l/!u1$S!u1'!|l3>!ts0}Q!t?%}!#:\44vO!#:\I?!|q3!vA$~!|q&?!|q,?!tJ/50Q1Vf?Q1X!s>%{O3S51O2Q50!|q2!wz&!u|-~!|q$}Q!sV$!u36f?!|q4!zi%@f=f<f;!|q$2Gf@!#8I4?fAf>f=f<O4S5!y/$LfA!zs4!s@$2H!s@4I!s@&I!s@'!zs'!s=%J!s=%!#:@3!tF$Bf?f>f=O4S5!$pa%B!tF5!$pa%B!tF5!$pa%B!tF2!$pa%B!tF'!|9KCf@f?f>O4S54!|9AA!|9%B!|9&55!|9'56O2S57!|9&54!|9,!sy$55!xx'8Q1V!sF$X!s@%!|9+B!|9+B!sW&Q55O4S59O3S5:O2Q58!|9;57!|9,B!|9,B!|9/!u1$S!u1'!|93B!ts0;Q!t?%;!|9554!|9KC!vi2!vA%<!|9&C!|9,C!tJ0=Q1VfCQ1X!s>%!ut$>O2Q5=!|92!wz&!u|-<Q1dQ5;Q!sV%!u35fC!|94!zM%DfAf@f?!#:+$LfD!zJ41?fEfBfAf@O4S5!#m9%E!zW5!#m9%E!zW2!#m9%E!zW,!t&1FfCfBfAO4S5!#K~%F!t&5!#K~%F!t&2!#K~%!s=$!{YMGfDfCfBO4S5A!{YAE!{Y%F!{Y'B!{Y+CO2S5D!{Y'A!{Y-AO1Q5B!x@'E!{Y$A!{Y$A!{Y/F!{Y+F!sW&Q5!ta$FO3S5GO2Q5E!{Y<D!{Y,F!{Y,F!{Y/!u1$S!u1'!{Y3F!ts0HQ!t?%H!{Y6A!{YKG!{Y3!vA$I!{Y&G!{Y,G!tJ0JQ1VfGQ1X!s>%!ut$KO2Q5J!{Y2!wz&!u|-I!{Y$HQ!sV%!u35fG!{Y4!z1%HfEfDfC!#8l$HfH!z-41?fIfFfEfDO4S5!$1/%I!z;2!$1/%I!z;'!sf1JfGfFfEO4S5!$/?%J!sf2!$/?%!s=,!zyFKfHfGfFO4S5N!zyAI!zy%J!zy'O!zy+PO2S5Q!zy'N!zy-NO1Q5O!w`'R!zy$N!zy$N!zy/J!zy+J!sW&Q5OO4S5SO3S5TO2Q5R!zy<Q!zy,J!zy,J!zy/!u1$S!u1'!zy3J!ts0UQ!t?%U!zy6N!zyKK!zy3!vA$V!zy&K!zy,K!tJ0WQ1VfKQ1X!s>%!ut$XO2Q5W!zy2!wz&!u|-V!zy$UQ!sV%!u35fK!zy5!ym$LfIfHfG!zy%IfL!yj11?fMfJfIfH!sG%JfM!sG%!%]U$>f!x6$!#6#Df0!yq?M!yq%N!yq'Y!yq+ZO2S5[!%^U+OfLfKfJO4S5\!y~-\O1Q5Y!ve']!tN$2!t4&2G!sF%!sy'^g01>KS5_!zF$\O1S5`!zI,N!zI+N!sz&Q5YO4S5aO2g01@1S5bQ5`Q5aO2!#gy15cO2Q5]!zg<[!zg,!|2+Q!t?%!zg'!v#$S!v#'!zg3N!u\0dQ!t?%d!t?3K!s%&2H!uo&!v'/I!v'/Q1BQ1C!s%-EO1!s$%S5eO1S5fQ1G!u\3gO!%E@&1<Q2J!va&hg01AYS5iO2!s|&!sh%jO1S5k!sm6lO!%^,+C9S5mQ1<Q!sm$CVS5nO2!s6+E6S5o!#>#$!t#%j!tp%p!s|6qO2S5r!}[IO!}[3!z'$s!}[&O!}[,O!w>+S5tO2S5u!yw2!sq%!sl&_Q1X!sY%aO2S5vQ5b!s81w!u'3xO2Q5u!x51!{N'!yV-s!~A$dQ!sV%!xe2S5y!xh/!t`%!xg0!ts0!xG5O2S5z!xG/!u$%iO2Q!x-6!xr+!w~%!sT'!w}&!s5'!w|%!wo6O2O2S5{O4S5|O3i261zpB0126!#3_&X!#3_?!wk%!~F+5^Q5_f0!v}$Q5b!s0&!w+3}!}TA!v|+}!|c7!yj&5|!%j'%!tw'2G!twO1HQ5vQ!xo5~!tiJ~!tiO1L!tiF1`Q!#6G&f0!#3c+60!y|%60!tc55y!v+=H!tAL!|W$61!t5&1!{3262!t8&!{9'f0Q5gO2Q5lO2Q5qO2!tO:I!tO:!sw4!|22H!{y9!t>DJ!t>I!|h-f0!|cJf0!|^'f0!|YB!ti50!#5L;!#ClALO1Q18f!#n?$1S63!#;~&64O2S65!#5t%!#Ck+!sw$63!sJ%6O2S67!#4#0!|0&!#5t-!#D'/MO!#<`&M!sp&Q63O4S68!~+$!sV'68!~1469O2Q67!#671KfJfIO4S6:!ut$!w^0f0Q5{!vL&i271i!vQ$7Q2[!x+1:!}4,65!#=M+!#ss'Q!u+%!#=M&!vS$S!vS'!#=M2!uM'!|h%;Q!u,%;!#=M<!v>%!#7c0!vb/f!yP=!#6{$N!#7`ON!#7`0N!#7`CO4!sk&0Q!y#'Q1?fN!wA,<Q!xy%=!uc&=!uc1g01FWQ65Q66Q69!s_+7O6Q2JQ6<O1f0O6Q2I!s2%1O6Q2H!s2%5O6Q1L!s2$S6>f9O6Q2G!sA%=O6Q1X!sA&?fAO6Q1>!s5&@fEO6!#M&D6@!|&0!{Z%A!uY&6<!xB&6>!x>-BQ1VQ6<Q6?Q68O3S6CO2Q6B!#7s:6AQ1dQ6;Q!sN%!#[Z56<!#K+;!w4%67Q1VfN!|#-3S6D!{q30!{q,!{336;Q!sV%!#Zs5!#LQ%O3ei282F7!|/$8i292F6!s2$9!$/0$n20!y-%1012!y7&i2:1H!sK$:i2;2F5!s2$;!sW=!sR'<2F4!s2$<!sRE=2F!#5?$=!sRE>2F2!s2$>!sR+1!sR;?2F1!s2$?!sR=i2@1FpB212@!ybE4\!#6f69!#6N'EO2S6F!yr&4[!yr&4^Q19!yr'GQ1VQ4[Q4]!#6,+4!#6,'!s0$9O2Q19O4S6HO3S6IO2Q6G!z;<F!#4z+!#e''Q!so%!#4z&3!#4z$4!#4z8!tB'!tn%JQ!t?%J!{+54[!{+7!&,C%!#W=@!$%|$!}=/!vI$K!#9q%5!#9q+5!t\0LQ1Vf5Q!$10$Q!v-%MO2Q6L!{}1!v--K!{u$JQ!sN%!u=5f!&,u$4S6NO3!$2_&!&/E'Q6N!&/F$e!x|'g!ue:n!sd71n!sd+j!&3f%3g01HDS6O!s6'O6Q1jQ4[!s4%Q6O!s2+O6i2A4copy!zt$Ai2B1e!s1$Bi2C3src!s3$Ci2D1r!s1$Di2E1!s<%Ei2F1s!s1$Fo").
Qed.

  Lemma lv_pre_fresh : forall s c r wb w,
    lv_pre (iset_window (iset_window_blk s wb) w) c r
    = (iset_window (iset_window_blk (fst (lv_pre s c r)) wb) w, snd (lv_pre s c r)).
  Proof.
    intros. rewrite !lv_pre_shape. cbv zeta. cbn [fst snd]. unfold UPDATE_CHECK_bytes, dt_model. saccA. rewrite bk_fresh. reflexivity.
  Qed.

  Lemma inf_leave_eq0 : forall {St'} (hooks : zhooks St') flush s c r (g : St'),
    inf_leave hooks flush (mkW s c r) g
    = sbind (if lv_cond flush (s_rest s r) (c_rest c r) r
             then updatewindow hooks (fst (lv_pre (s_rest s r) (c_rest c r) r)) (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r))
                               (wrap32 (ir_out r - ic_avail_out (c_rest c r)))
             else sret (Some (fst (lv_pre (s_rest s r) (c_rest c r) r))))
            (fun so => match so with
                       | None => sret (lv_mem (s_rest s r) (c_rest c r) r)
                       | Some s' => sret (s', zret_of_icall (snd (lv_pre (s_rest s r) (c_rest c r) r))
                                                (ret_model flush (wrap32 (ir_in r - ic_avail_in (c_rest c r))) (wrap32 (ir_out r - ic_avail_out (c_rest c r))) r))
                       end) g.
  Proof.
    intros. unfold inf_leave, lv_mem, lv_pre, lv_cond, ret_model, dt_model. cbn [w_s w_c w_r RESTORE].
    change (iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) with (s_rest s r).
    change (icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r)) with (c_rest c r).
    cbv zeta.
    lazymatch goal with |- context [if negb (Z.land ?w 4 =? 0) && ?o then _ else _] => destruct (negb (Z.land w 4 =? 0) && o) end; reflexivity.
  Qed.

  Lemma inf_leave_eq : forall {St'} (hooks : zhooks St') flush s c r (g : St'),
    inf_leave hooks flush (mkW s c r) g
    = sbind (if lv_cond flush (s_rest s r) (c_rest c r) r
             then updatewindow hooks (s_rest s r) (ic_outbuf (c_rest c r)) (ic_next_out (c_rest c r)) (wrap32 (ir_out r - ic_avail_out (c_rest c r)))
             else sret (Some (s_rest s r)))
            (fun so => match so with
                       | None => sret (lv_mem (s_rest s r) (c_rest c r) r)
                       | Some s' => sret (lv_fin flush s' (c_rest c r) r)
                       end) g.
  Proof.
    intros. rewrite inf_leave_eq0.
    set (S0 := s_rest s r). set (C0 := c_rest c r).
    destruct (lv_pre_fields S0 C0 r) as (F1 & F2 & F3 & F4 & F5 & F6).
    destruct (lv_cond flush S0 C0 r).
    2:{ unfold sbind, sret. cbn [mbind fst snd]. rewrite lv_fin_pre. reflexivity. }
    destruct (is_window_blk S0) as [b|] eqn:EB.
    - rewrite (updatewindow_some hooks (fst (lv_pre S0 C0 r)) _ _ _ b) by exact F3.
      rewrite (updatewindow_some hooks S0 _ _ _ b EB).
      unfold sbind, sret. cbn [mbind fst snd]. rewrite lv_fin_pre, lv_pre_updw. reflexivity.
    - rewrite !updatewindow_unfold. rewrite F3, EB, F4.
      rewrite !sbind_assoc.
      assert (SE : forall {A B} (m : SM St' A) (f f' : A -> SM St' B) g0, (forall a g1, f a g1 = f' a g1) -> sbind m f g0 = sbind m f' g0).
      { intros A B m f f' g0 H. unfold sbind. f_equal. extensionality p. destruct p. apply H. }
      apply SE. intros a g1. destruct a as [[b g']|].
      + rewrite !sbind_ret_l. rewrite !updw_body_eq. rewrite !sbind_ret_l.
        rewrite lv_fin_pre, lv_pre_updw, lv_pre_fresh. cbn [fst snd]. reflexivity.
      + rewrite !sbind_ret_l. reflexivity.
  Qed.

  Definition lv_s2 (s : inflate_state) (out : Z) : inflate_state := iset_total s (wrap64 (is_total s + out)).
  Definition lv_c2 (c : icall) (in_ out : Z) : icall :=
    icset_total_out (icset_total_in c (wrap64 (ic_total_in c + in_))) (wrap64 (ic_total_out c + out)).

End Proofs.
