(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  Core.ZlibSpec.zmodel.Uncompr ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb
  ubsan_halts.ZlibSpec.zmodel.ModelRel ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateIeq
  Core.ZlibSpec.zmodel.InflateIeqKit Core.ZlibSpec.zmodel.InflateIeqLoop.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Ltac seq_unpack H :=
  unfold SEQ, SEQX, icoreq in H; proj_cbn_in H;
  destruct H as (?CORE & ?CK & ?LEN & ?OFS & ?EXT & ?LB & ?DB & ?DYN & ?ALl & ?ALw & ?ALc & ?ALn & ?LL & ?CL & ?CO & ?WIq & ?WW);
  injection CORE; clear CORE.
Ltac seq_goal :=
  unfold SEQ, SEQX, icoreq;
  cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk];
  split; [reflexivity|]; repeat match goal with |- _ /\ _ => split end.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition zret_dteq (r1 r2 : ZRet) : Prop :=
  zr_rc r2 = zr_rc r1 /\ zr_consumed r2 = zr_consumed r1 /\ zr_output r2 = zr_output r1
  /\ zs_total_in (zr_strm r2) = zs_total_in (zr_strm r1) /\ zs_total_out (zr_strm r2) = zs_total_out (zr_strm r1)
  /\ zs_adler (zr_strm r2) = zs_adler (zr_strm r1) /\ zs_msg (zr_strm r2) = zs_msg (zr_strm r1).
Definition zs_with_dt (z : zstrm) (dt : Z) : zstrm := mkZS (zs_total_in z) (zs_total_out z) (zs_adler z) dt (zs_msg z).
Definition zc_dt (zc : ZCall) (dt : Z) : ZCall := mkZCall (zc_input zc) (zc_avail_out zc) (zs_with_dt (zc_strm zc) dt).

(* [comment removed for export] *)
Definition RZS (p1 p2 : inflate_state * ZRet) : Prop := zret_dteq (snd p1) (snd p2) /\ SEQ (fst p1) (fst p2).

(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma shl32_wbits : forall w, 8 <= w <= 15 -> shl32 1 w = 2 ^ w.
Proof.
  intros w Hw. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

(* E1 respec: WDW's wbits range is 0..23. shl32_wbits keeps its statement (replayed proofs, e.g. InflateLeave, cite it) *)
Lemma shl32_wbits23 : forall w, 0 <= w <= 23 -> shl32 1 w = 2 ^ w.
Proof.
  intros w Hw. unfold shl32. rewrite Z.shiftl_1_l. apply wrap32_id.
  split; [apply Z.pow_nonneg; lia|]. apply Z.pow_lt_mono_r; lia.
Qed.

(* [comment removed for export] *)
Lemma blit_agree : forall (d1 d2 src : arr) dofs sofs n j,
  arr_len d2 = arr_len d1 ->
  (arr_get d2 j = arr_get d1 j \/ (dofs <= j < dofs + n /\ 0 <= j < arr_len d1)) ->
  arr_get (arr_blit d2 dofs src sofs n) j = arr_get (arr_blit d1 dofs src sofs n) j.
Proof.
  intros d1 d2 src dofs sofs n j L H. rewrite !arr_get_blit. unfold arr_inb. rewrite L.
  destruct H as [E | [R1 R2]].
  - rewrite E. reflexivity.
  - replace ((dofs <=? j) && (j <? dofs + Z.max 0 n) && ((0 <=? j) && (j <? arr_len d1))) with true; [reflexivity|].
    symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.

#[local] Transparent UPDATE_CHECK_bytes.
Lemma UPDATE_CHECK_flags : forall s s', is_flags s' = is_flags s -> UPDATE_CHECK_bytes s' = UPDATE_CHECK_bytes s.
Proof. intros s s' E. unfold UPDATE_CHECK_bytes. rewrite E. reflexivity. Qed.

Section UW.
  Context {St : Type}.
  Variable hooks : zhooks St.

  (* [comment removed for export] *)
  Definition UWnorm (s : inflate_state) : inflate_state :=
    iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0.
  Definition UWbody (src : arr) (end_ copy : Z) (s : inflate_state) : SM St (option inflate_state) :=
    (if is_wsize s <=? copy then
       let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
       sret (Some (iset_whave (iset_wnext s 0) (is_wsize s)))
     else
       let dist := wrap32 (is_wsize s - is_wnext s) in
       let dist := if copy <? dist then copy else dist in
       let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
       let copy := wrap32 (copy - dist) in
       if negb (copy =? 0) then
         let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
         sret (Some (iset_whave (iset_wnext s copy) (is_wsize s)))
       else
         let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
         let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
         let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
         sret (Some s))%sm.
  Definition UWK (src : arr) (end_ copy : Z) (so : option inflate_state) : SM St (option inflate_state) :=
    match so with
    | None => sret None
    | Some s => UWbody src end_ copy (if is_wsize s =? 0 then UWnorm s else s)
    end.
  Definition UWalloc (s : inflate_state) : SM St (option inflate_state) :=
    match is_window_blk s with
    | Some _ => sret (Some s)
    | None =>
        do r <- zalloc hooks (shl32 1 (is_wbits s)) 1 ;
        sret (match r with
              | None => None
              | Some (b, g) => Some (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s))))
              end)
    end%sm.
  Lemma updatewindow_eq : forall s src e copy, updatewindow hooks s src e copy = sbind (UWalloc s) (UWK src e copy).
  Proof. reflexivity. Qed.

(* [comment removed for export] *)

  Ltac uwred := cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       iset_wsize iset_whave iset_wnext iset_window].
  (* [comment removed for export] *)
  Ltac uw_len ALn := rewrite !arr_len_blit; exact ALn.
  Ltac uw_wdw := unfold WDW; cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window]; rewrite !arr_len_blit;
                 repeat match goal with |- _ /\ _ => split end; first [assumption | lia | (right; assumption) | idtac].

  (* [comment removed for export] *)
  (* SEQ respec (unit-d 10-30): flags too, which the new live_check reads at HEAD / BAD / MEM / SYNC *)
  Definition UWR (g : bool) (wb : blk) (m wr fl : Z) (o1 o2 : option inflate_state) : Prop :=
    match o1, o2 with
    | Some a, Some b => SEQX g a b /\ is_window_blk a = Some wb /\ is_mode a = m /\ is_wrap a = wr /\ is_flags a = fl
    | _, _ => False
    end.

  (* [comment removed for export] *)
  Lemma uw_body : forall g s1 s2 src e copy wb,
    SEQX g s1 s2 -> 0 <= copy -> is_window_blk s1 = Some wb -> is_wsize s1 <> 0 ->
    srel (UWR g wb (is_mode s1) (is_wrap s1) (is_flags s1)) (UWbody src e copy s1) (UWbody src e copy s2).
  Proof.
    intros g s1 s2 src e copy wb SQ Hc Hwb Hwz. dstate1 s1. dstate2 s2. seq_open_keep SQ. cbn [is_window_blk is_wsize is_mode is_wrap] in *. subst f_window_blk.
    pose proof WW as WW0. unfold WDW in WW. proj_cbn_in WW. destruct WW as (Hwb & Hsane & Hwh & Hwn & Hdisc & HL1 & HWS).
    assert (Hp : 1 <= 2 ^ f_wbits <= 8388608) by (change 1 with (2 ^ 0); change 8388608 with (2 ^ 23); split; apply Z.pow_le_mono_r; lia).
    destruct HWS as [HWS|HWS]; [exfalso; exact (Hwz HWS)|].
    unfold UWbody. uwred.
    destruct (Z.leb_spec f_wsize copy) as [LE|LT].
    - (* [comment removed for export] *)
      wred0. apply srel_ret. split; [| repeat split; reflexivity]. weq_auto.
      + uw_len ALn.
      + intros i Hi. apply blit_agree; [exact ALn | right; lia].
      + uw_wdw.
    - set (dist := if copy <? wrap32 (f_wsize - f_wnext) then copy else wrap32 (f_wsize - f_wnext)).
      assert (Hd : 0 <= dist <= copy /\ dist <= f_wsize - f_wnext /\ (dist = copy \/ dist = f_wsize - f_wnext)).
      { subst dist. rewrite (wrap32_id (f_wsize - f_wnext)) by lia. destruct (Z.ltb_spec copy (f_wsize - f_wnext)); lia. }
      clearbody dist.
      rewrite (wrap32_id (copy - dist)) by lia.
      destruct (Z.eqb_spec (copy - dist) 0) as [Ecd|Ecd]; cbn [negb].
      + (* [comment removed for export] *)
        rewrite (wrap32_id (f_wnext + dist)) by lia.
        assert (CELLS : forall wh, (wh = f_whave \/ (wh = f_whave + dist /\ f_wnext = f_whave)) -> forall i, 0 <= i < wh ->
          arr_get (arr_blit g_window f_wnext src (e - copy) dist) i = arr_get (arr_blit f_window f_wnext src (e - copy) dist) i).
        { intros wh Hwh0 i Hi. apply blit_agree; [exact ALn|].
          destruct (Z_lt_le_dec i f_whave) as [Hlt|Hge]; [left; apply WIq; lia | right; lia]. }
        destruct (Z.eqb_spec (f_wnext + dist) f_wsize) as [Ewrap|Ewrap]; uwred.
        * destruct (Z.ltb_spec f_whave f_wsize) as [WL|WL]; uwred.
          -- rewrite (wrap32_id (f_whave + dist)) by lia. pose proof (Hdisc Hwz WL) as Ewn.
             wred0. apply srel_ret. split; [| repeat split; reflexivity]. weq_auto.
             ++ uw_len ALn.
             ++ apply CELLS. right. split; [reflexivity | exact Ewn].
             ++ uw_wdw.
          -- wred0. apply srel_ret. split; [| repeat split; reflexivity]. weq_auto.
             ++ uw_len ALn.
             ++ apply CELLS. left. reflexivity.
             ++ uw_wdw.
        * destruct (Z.ltb_spec f_whave f_wsize) as [WL|WL]; uwred.
          -- rewrite (wrap32_id (f_whave + dist)) by lia. pose proof (Hdisc Hwz WL) as Ewn.
             wred0. apply srel_ret. split; [| repeat split; reflexivity]. weq_auto.
             ++ uw_len ALn.
             ++ apply CELLS. right. split; [reflexivity | exact Ewn].
             ++ uw_wdw.
          -- wred0. apply srel_ret. split; [| repeat split; reflexivity]. weq_auto.
             ++ uw_len ALn.
             ++ apply CELLS. left. reflexivity.
             ++ uw_wdw.
      + (* [comment removed for export] *)
        wred0. apply srel_ret. split; [| repeat split; reflexivity]. weq_auto.
        * rewrite !arr_len_blit. exact ALn.
        * intros i Hi. apply blit_agree; [rewrite !arr_len_blit; exact ALn|]. rewrite arr_len_blit.
          destruct (Z_lt_le_dec i (copy - dist)) as [Hlt|Hge]; [right; lia | left].
          apply blit_agree; [exact ALn|].
          destruct (Z_lt_le_dec i f_wnext) as [Hlt2|Hge2]; [left | right; lia].
          apply WIq. destruct (Z_lt_le_dec f_whave f_wsize) as [WL|WL]; [pose proof (Hdisc Hwz WL); lia | lia].
        * uw_wdw.
  Qed.

  (* [comment removed for export] *)
  Lemma uw_norm : forall g s1 s2 wb,
    SEQX g s1 s2 -> is_window_blk s1 = Some wb -> is_wsize s1 = 0 ->
    SEQX g (UWnorm s1) (UWnorm s2) /\ is_window_blk (UWnorm s1) = Some wb /\ is_wsize (UWnorm s1) <> 0
    /\ is_mode (UWnorm s1) = is_mode s1 /\ is_wrap (UWnorm s1) = is_wrap s1 /\ is_flags (UWnorm s1) = is_flags s1.
  Proof.
    intros g s1 s2 wb SQ Hwb Hz. dstate1 s1. dstate2 s2. seq_open_keep SQ. cbn [is_window_blk is_wsize] in Hwb, Hz. subst f_window_blk f_wsize.
    pose proof WW as WW0. unfold WDW in WW. proj_cbn_in WW. destruct WW as (Hwb & Hsane & Hwh & Hwn & Hdisc & HL1 & HWS).
    assert (Hp : 1 <= 2 ^ f_wbits <= 8388608) by (change 1 with (2 ^ 0); change 8388608 with (2 ^ 23); split; apply Z.pow_le_mono_r; lia).
    unfold UWnorm. wred0. rewrite (shl32_wbits23 f_wbits Hwb). split; [| repeat split; try reflexivity; lia].
    weq_auto.
    all: first [ solve [intros i Hi; exfalso; lia]
               | (unfold WDW; cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window];
                  repeat match goal with |- _ /\ _ => split end; first [assumption | lia | (right; reflexivity) | idtac]) ].
  Qed.

  Lemma uw_K : forall g s1 s2 src e copy wb,
    SEQX g s1 s2 -> 0 <= copy -> is_window_blk s1 = Some wb ->
    srel (UWR g wb (is_mode s1) (is_wrap s1) (is_flags s1)) (UWK src e copy (Some s1)) (UWK src e copy (Some s2)).
  Proof.
    intros g s1 s2 src e copy wb SQ Hc Hwb. unfold UWK.
    replace (is_wsize s2) with (is_wsize s1) by (destruct SQ as [C _]; unfold icoreq in C; congruence).
    destruct (Z.eqb_spec (is_wsize s1) 0) as [Z0|NZ].
    - destruct (uw_norm g s1 s2 wb SQ Hwb Z0) as (SQ' & Hwb' & NZ' & <- & <- & <-). apply uw_body; [exact SQ' | exact Hc | exact Hwb' | exact NZ'].
    - apply uw_body; assumption.
  Qed.

  (* [comment removed for export] *)
(* [comment removed for export] *)
End UW.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Leave.
  Context {St : Type}.
  Variable hooks : zhooks St.
  Variable flush : Z.

  Ltac lvred := cbn [RESTORE w_s w_c w_r cdt
       icset_next_out icset_avail_out icset_next_in icset_avail_in icset_total_in icset_total_out icset_adler icset_data_type
       ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg
       iset_hold iset_bits iset_total iset_check iset_mode
       is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
       is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
       is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk
       ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret].
  Ltac zret_tac := unfold zret_dteq, zret_of_icall, zstrm_of_icall;
                   cbn [zr_rc zr_consumed zr_output zr_strm zs_total_in zs_total_out zs_adler zs_msg
                        ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg];
                   repeat split; reflexivity.

(* [comment removed for export] *)
End Leave.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma SEQ_mode : forall s1 s2, SEQ s1 s2 -> is_mode s2 = is_mode s1.
Proof. intros s1 s2 [C _]. unfold icoreq in C. congruence. Qed.

(* [comment removed for export] *)
Lemma SEQ_entryM : forall s1 s2, SEQ s1 s2 -> SEQ (s_entryM s1) (s_entryM s2).
Proof.
  intros s1 s2 SQ. unfold s_entryM. rewrite (SEQ_mode s1 s2 SQ).
  destruct (Z.eqb_spec (is_mode s1) TYPE) as [E|E]; [| exact SQ].
  dstate1 s1. dstate2 s2. cbn [is_mode] in E. subst f_mode. unfold SEQ in SQ. seq_open SQ.
  unfold SEQ. wred0. weq_auto.
Qed.

Section Inflate.
  Variable iv : ivariant.
  Context {St : Type}.
  Variable hooks : zhooks St.

(* [comment removed for export] *)

(* [comment removed for export] *)
End Inflate.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Section U2Tail.
  Local Open Scope sm_scope.
  Context {St : Type}.
  Variable hooks : zhooks St.

(* [comment removed for export] *)
(* [comment removed for export] *)End U2Tail.

Definition u2_with_sd (x : u2st) (s : inflate_state) (dt : Z) : u2st :=
  mkU2 s (zs_with_dt (u2_z x) dt) (u2_len x) (u2_left x) (u2_in_pos x) (u2_avail_in x) (u2_avail_out x) (u2_out_rev x) (u2_err x).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
Section U2.
  Hypothesis LEAVE : leave_ui_stmt.
  Context {St : Type}.
  Variable hooks : zhooks St.

  (* [comment removed for export] *)
(* [comment removed for export] *)

  Ltac x_open EX :=
    unfold u2_with_sd, zs_with_dt in EX; cbn in EX; injection EX; intros; subst.

(* [comment removed for export] *)

(* [comment removed for export] *)

(* [comment removed for export] *)

  (* [comment removed for export] *)
(* [comment removed for export] *)
End U2.
