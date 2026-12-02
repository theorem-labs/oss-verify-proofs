(* W5W at 1.4 (pc-inflate           , DEV, the model class): the w14u r6 W5N/P/Zn_head0_pure.v md5
                                    (its 1.4 edition), image-free, taken as        's              takes it (its
   Requires name no W5N.P / W5R.P / W5P.P / W5P.MallocP module, only W5P.Z ones it keeps, so the renames are empty). The 1.3.1 W5W edition came from md5           *)
(* W5N (                  , N4 part 2: the header window 0). NEW. The model's HEAD arm when the stream's window bits
   are 0 (inflateInit2_ with windowBits 0): the zlib header sets wbits to its own window size len = CINFO + 8 before the
   window check, so the check is len > 15 only. W5P Z/RefInflateA_HEAD.arm_HEAD_eq is the same walk at wbits <> 0. *)
(* W5N at 1.4 (pc-inflate           , round B inflate class): zlib 1.4 (inflate.c l.548-554) checks the window size
   FIRST and stores wbits := len only after it, so at wbits 0 the check is still len > 15 only, but a failing header
   now leaves wbits 0 (hd_zres0's BAD state is iset_mode s BAD, was iset_mode (iset_wbits s len) BAD). The proof of
   arm_HEAD_eq0 follows             's 1.4 arm_HEAD_eq (rt14 W5P/Z/RefInflateA_HEAD). Edits marked [14]. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateInit1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateKZ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefCrc32_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefAdler_run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateCtx.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateArmLib2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HCRC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_NAME.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_EXTRA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_FLAGS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.Z.RefInflateA_HEAD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import DeflateLz.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the zlib-header result at wbits 0: wbits := len before the check (inflate.c: if (state->wbits == 0) state->wbits = len) *)
Definition hd_zres0 (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  let hold := ir_hold r1 in
  if (Z.land (is_wrap s) 1 =? 0) || negb (wrap64 (shl32 (BITSv hold 8) 8 + Z.shiftr hold 8) mod 31 =? 0) then
    ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_incorrect_header_check) r1)
  else if negb (BITSv hold 4 =? Z_DEFLATED) then
    ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_unknown_compression_method) r1)
  else
    let r2 := drop4 r1 in
    let len := BITSv (ir_hold r2) 4 + 8 in
    let s2 := iset_wbits s len in
    if 15 <? len then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_window_size) r2)   (* [14] check first; wbits stays 0 *)
    else ARun tt (mkW (iset_mode (hd_ok_s s2 len) (if negb (Z.land (ir_hold r2) 512 =? 0) then DICTID else TYPE)) (icset_adler c iadler32_init) (r00 r1)).

(** the gzip branch at wbits 0 takes window bits 15 (N6's; a harness stream has wrap 5 and never takes it) *)
Definition hd_res0 (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615) then
    ARun tt (mkW (iset_mode (hd_gz_s (iset_wbits s 15) (ir_hold r1)) FLAGS) c (r00 r1))
  else hd_zres0 s c r1.

Lemma arm_HEAD_eq0 : forall s c r, is_wbits s = 0 ->
  arm_HEAD ivar_ref (mkW s c r) =
    if is_wrap s =? 0 then ARun tt (mkW (iset_mode s TYPEDO) c r)
    else match NEEDBITS 16 (mkW s c r) with
         | ARun _ (mkW s1 c1 r1) => hd_res0 s1 c1 r1
         | ALeave w1 => ALeave w1
         | ARet rc w1 => ARet rc w1
         end.
Proof.
  intros s c r Hwb. unfold arm_HEAD. mstep1 (@gs_eq inflate_state).
  destruct (is_wrap s =? 0); [rewrite set_mode_eq; reflexivity|].
  rewrite abind_run. destruct (NEEDBITS 16 (mkW s c r)) as [[] [s1 c1 r1] | w1 | rc w1] eqn:HN; try reflexivity.
  destruct (NEEDBITS_k_run 8 16 s c r s1 c1 r1 HN) as [-> ->].
  mstep1 HOLD_eq. unfold hd_res0, hd_zres0. cbv zeta.
  destruct (negb (Z.land (is_wrap s) 2 =? 0) && (ir_hold r1 =? 35615)).
  - rewrite abind_run. rewrite (proj2 (Z.eqb_eq _ _) Hwb). rewrite us_eq. cbv beta iota.
    mstep1 us_eq. unfold CRC2. mstep1 us_eq. mstep1 INITBITS_eq. rewrite set_mode_eq. reflexivity.
  - mstep1 BITS_eq.
    destruct ((Z.land (is_wrap s) 1 =? 0) || negb (wrap64 (shl32 (BITSv (ir_hold r1) 8) 8 + Z.shiftr (ir_hold r1) 8) mod 31 =? 0)); [rewrite go_bad_eq; reflexivity|].
    mstep1 BITS_eq. destruct (negb (BITSv (ir_hold r1) 4 =? Z_DEFLATED)); [rewrite go_bad_eq; reflexivity|].
    mstep1 DROPBITS_eq. mstep1 BITS_eq. cbn [ir_hold irset_bits irset_hold]. fold (drop4 r1).
    (* [14] the window-size check first (at wbits 0 it is len > 15 only), the wbits store after it *)
    mstep1 (@gs_eq inflate_state).
    change (ir_hold (drop4 r1)) with (Z.shiftr (ir_hold r1) 4).
    rewrite (proj2 (Z.eqb_eq _ _) Hwb). cbn [negb andb]. rewrite Bool.orb_false_r.
    destruct (15 <? BITSv (Z.shiftr (ir_hold r1) 4) 4 + 8); [rewrite go_bad_eq; reflexivity|].
    rewrite abind_run. rewrite us_eq. cbv beta iota.
    unfold aux. cbn [iv_aux ivar_ref]. mstep1 us_eq. mstep1 us_eq. mstep1 set_adler_check_eq. mstep1 HOLD_eq. mstep1 set_mode_eq.
    rewrite INITBITS_eq. change (irset_bits (irset_hold (drop4 r1) 0) 0) with (r00 (drop4 r1)). rewrite r00_drop4. reflexivity.
Qed.

(** the header's window size, read from the model's own NEEDBITS (no byte tracking): the window bits a window-0
    stream takes at its zlib header, clamped to 15 where the header fails or is not all there *)
Definition hd_len0 (w : iw) : Z :=
  match NEEDBITS 16 w with
  | ARun _ (mkW s1 _ r1) =>
      if negb (Z.land (is_wrap s1) 2 =? 0) && (ir_hold r1 =? 35615) then 15   (* [N4b] the gzip branch's wbits := 15 *)
      else let len := BITSv (Z.shiftr (ir_hold r1) 4) 4 + 8 in if len <=? 15 then len else 15
  | _ => 15
  end.

Lemma hd_len0_range : forall w, 8 <= hd_len0 w <= 15.
Proof.
  intros w. unfold hd_len0. destruct (NEEDBITS 16 w) as [[] [s1 c1 r1] | w1 | rc w1]; try lia.
  destruct (negb (Z.land (is_wrap s1) 2 =? 0) && (ir_hold r1 =? 35615)); [lia|].
  cbv zeta. destruct (BITSv (Z.shiftr (ir_hold r1) 4) 4 + 8 <=? 15) eqn:E; [|lia].
  apply Z.leb_le in E. split; [|exact E].
  assert (Q : 0 <= BITSv (Z.shiftr (ir_hold r1) 4) 4).
  { unfold BITSv. apply Z.land_nonneg. right. unfold zmask, wrap32. apply Z.land_nonneg. right. lia. }
  lia.
Qed.
