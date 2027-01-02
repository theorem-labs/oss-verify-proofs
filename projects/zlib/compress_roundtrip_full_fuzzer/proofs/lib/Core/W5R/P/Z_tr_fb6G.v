(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_fb6G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_fb6.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt dd86a67765a87f10a69a2807d0eda524 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_cb3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st13G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_fb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_fb5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TreesTab ubsan_halts.Z.RefFlushBlk12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma tfb_dyn_hdr2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last bufp mb : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV0 BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 a0 a3 a4 a6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EMG LB m L s PB PD wcell (wz BV0) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  munch (WemG L LB) m0 m -> wmono psegs m0 m ->
  ct_readable (WemG L LB) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= mb <= 18 ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bdl i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (bl_calls s 0 (Z.to_nat (mb + 1))) ->
  R = sbs_run (upd4 s PB PD BB BV) (bl_calls s 0 (Z.to_nat (mb + 1))) ->
  evt psegs (tfb_blo_postG L WS HS LB s sp last bufp mb R ra gp tp s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 a0 w (wz (ds_l_max_code s)) a3 a4 (wz (mb + 1)) a6 (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x7f4)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros Ebdl EMH HW MI LAY MU WM RDB Rmb RBd RBV RPD HSB ER. unfold tfRG.
  pose proof EMH as EMo. lay_openR LAY. open_EMG EMo.
  zs2. do 7 zs2.
  destruct (Z.to_nat (mb + 1)) as [|k] eqn:En; [lia|].
  match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (EM1 : EMG LB mm L s PB PD wcell (wz BV)) by close_EMG GA GD Gpend end.
  clear GA GD Gpend.
  replace (wz (symaddr Symbols.Plain.s_bl_order)) with (wz (Z_BL_ORDER + 0)) by reflexivity. change ((symaddr Symbols.Plain.s_bl_order) + (mb + 1)) with (Z_BL_ORDER + (mb + 1)).
  eapply (tfb_blo_loopG k L WS HS LB s bfc bdl sp last bufp mb 0 R m0 PB PD BB BV wcell w);
    [exact Ebdl| exact EM1| exact HW| eassumption| assumption| exact MU| exact WM| exact RDB| lia| lia| lia| exact RBd| exact RBV| exact RPD| exact HSB| exact ER].
Qed.

Lemma tfb_dyn_hdrG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last len bufp mb : Z) (R : deflate_state)
    (PB : arr) (PD BB BV : Z) (wbb : word) (hB1 hB2 hB3 : list byte)
    (ra gp tp t0 t1 t2 a1 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  rw_cells psegs m (dl_As L + 2904) (dsB_cells L s hB1 hB2 hB3) ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= last <= 1 -> 0 <= ds_l_max_code s < 2^31 -> 0 <= ds_d_max_code s < 2^31 -> 0 <= mb <= 18 ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bdl i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (hd_calls last s mb) ->
  R = sbs_run (upd4 s PB PD BB BV) (hd_calls last s mb) ->
  evt psegs (tfb_blo_postG L WS HS LB s sp last bufp mb R ra gp tp s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (tfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) a1 (wz BV) a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x59c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros Ebdl EMH HBB MI LAY GB RDB Rl Rlm Rdm Rmb RBd RBV RPD HSB ER.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (lgo_sb _ _ _ _ (proj1 LAY)) as SEPsb. unfold apart in SEPsb. pose proof (dlay_rangesG _ _ _ _ (proj1 LAY)) as (Rs & _ & _ & _ & Rb & _).
  unfold dsB_cells in GB. unfold hd_calls in HSB, ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM1 & HSB). rewrite sbs_run_cons_flatG in ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM2 & HSB). rewrite sbs_run_cons_flatG in ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM3 & HSB). rewrite sbs_run_cons_flatG in ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM4 & HSB). rewrite sbs_run_cons_flatG in ER.
  pose proof (sbF_BV_rangeG BV 3 RBV ltac:(lia)) as RBV1. pose proof (sbF_BV_rangeG _ 5 RBV1 ltac:(lia)) as RBV2.
  pose proof (sbF_BV_rangeG _ 5 RBV2 ltac:(lia)) as RBV3. pose proof (sbF_BV_rangeG _ 4 RBV3 ltac:(lia)) as RBV4.
  assert (RPD1 : 0 <= sbF_PD PD BV 3) by (apply sbF_PD_nonnegG; exact RPD).
  assert (RPD2 : 0 <= sbF_PD (sbF_PD PD BV 3) (sbF_BV BV 3) 5) by (apply sbF_PD_nonnegG; exact RPD1).
  assert (RPD3 : 0 <= sbF_PD (sbF_PD (sbF_PD PD BV 3) (sbF_BV BV 3) 5) (sbF_BV (sbF_BV BV 3) 5) 5) by (apply sbF_PD_nonnegG; exact RPD2).
  assert (RPD4 : 0 <= sbF_PD (sbF_PD (sbF_PD (sbF_PD PD BV 3) (sbF_BV BV 3) 5) (sbF_BV (sbF_BV BV 3) 5) 5) (sbF_BV (sbF_BV (sbF_BV BV 3) 5) 5) 4) by (apply sbF_PD_nonnegG; exact RPD3).
  call (tfb_d1G L WS HS LB s sp last len bufp mb PB PD BB BV wbb).
  1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ intros; apply ROOM1; lia. }
  match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    call (tfb_d2G L WS HS LB s sp last len bufp mb pb pd bb bv0 (sbF_BV BV 3) wc wr hB1 hB2 hB3);
    [exact H| exact HB| eassumption| exact LAY| exact GB| exact Rlm| exact Rdm| exact RBV1| lia| intros; apply ROOM2; lia|] end.
  match goal with H : _ \/ _ |- _ => destruct H as [[-> X2]|[-> X2]] end.
  -
    match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (tfb_d3kG L WS HS LB s sp last bufp mb pb pd bb bv wc wr);
      [exact H| exact HB| eassumption| exact LAY| exact Rdm| lia| lia| exact Rmb|] end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X3]|[-> X3]] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4kG L WS HS LB s sp last bufp mb pb pd bb bv wc wr);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| exact Rmb|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 _ wc wr);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| exact Rmb| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4fG L WS HS LB s sp last bufp mb pb pd bb bv wc wr);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| apply ROOM4; lia| exact Rmb|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 _ wc wr);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| exact Rmb| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
  -
    match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (tfb_d3fG L WS HS LB s sp last bufp mb pb pd bb bv wc wr);
      [exact H| exact HB| eassumption| exact LAY| exact Rdm| lia| lia| apply ROOM3; lia| exact Rmb|] end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X3]|[-> X3]] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4kG L WS HS LB s sp last bufp mb pb pd bb bv wc wr);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| exact Rmb|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 _ wc wr);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| exact Rmb| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4fG L WS HS LB s sp last bufp mb pb pd bb bv wc wr);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| apply ROOM4; lia| exact Rmb|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wr mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 _ wc wr);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| exact Rmb| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
Qed.
