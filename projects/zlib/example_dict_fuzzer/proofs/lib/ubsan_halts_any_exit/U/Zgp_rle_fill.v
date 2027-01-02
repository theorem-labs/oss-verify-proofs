(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkStore.v are loaded; a
   comment that says nothing about the proof is taken out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_ukit Zgp_defl_iface Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit Zgp_rle_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section RFILL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.

Definition RKrun (Q : machine_state -> Prop) (pc : Z) (X1 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    RINV L flush rest0 lo r fj me X1 m' ->
    evt usegs Q (MS (rleR L flush r y1 y5 y6 y7 (wz (ds_lookahead X1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Lemma rle_fill : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_lookahead X < 2^32 -> (MAX_MATCH < ds_lookahead X -> ds_lookahead X <= 2 * dl_ws L) ->
  (ds_lookahead X <= MAX_MATCH -> fw_wf (dl_ws L) (dl_hs L) X) -> 0 <= flush <= 5 ->
  ds_wrap X <> 2 -> cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1, rl_fill X flush = (X1, Some (LRet need_more)) -> RKret L flush rest0 lo r fj F fc me Q 0 X1) ->
  (forall X1, rl_fill X flush = (X1, Some LBreak) -> RK L flush rest0 lo r fj F fc me Q Z_RLE_TAIL X1) ->
  (forall X1, rl_fill X flush = (X1, None) -> ds_lookahead X <= MAX_MATCH -> 1 <= ds_lookahead X1 <= 2 * dl_ws L -> RKrun Q Z_RLE_RUN X1) ->
  (rl_fill X flush = (X, None) -> MAX_MATCH < ds_lookahead X -> RKrun Q Z_RLE_RUN0 X) ->
  RK L flush rest0 lo r fj F fc me Q Z_RLE_HEAD X.
Proof.
  intros Q X RLA RLAn FWOK HFL WRAP AIN TIE RBS KRET KBRK KRUN KRUN0.
  unfold RK. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold rleR, Z_RLE_HEAD. unfold rle_frame in FR. unfold slow_W in MU.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold RKret, RK, RKrun, rleR, Z_RLE_EPI, Z_RLE_TAIL, Z_RLE_RUN, Z_RLE_RUN0 in KRET, KBRK, KRUN, KRUN0.
  change MAX_MATCH with 258 in *.
  assert (RL31 : - 2^31 <= ds_lookahead X < 2^31) by (destruct (Z_lt_le_dec 258 (ds_lookahead X)); lia).
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    assert (EF : rl_fill X flush = (X, None)).
    { unfold rl_fill. change MAX_MATCH with 258. replace (ds_lookahead X <=? 258) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. }
    eapply (KRUN0 EF ltac:(lia)).
    split; [exact DR0|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  -
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
    pose proof (fill_window_keep X) as KEEP. unfold fw_keep in KEEP.
    assert (EO : cs_out_rev (ds_strm (fill_window X)) = cs_out_rev (ds_strm X)) by (decompose [and] KEEP; assumption).
    clear KEEP.
    pose proof (fill_window_facts (dl_ws L) (dl_hs L) X (FWOK ltac:(lia)) ltac:(change MIN_LOOKAHEAD with 262; lia)) as FACTS. cbv zeta in FACTS.
    destruct FACTS as (_ & _ & _ & RLA1 & _).
    pose proof (unbox _ ROOM) as OL0.
    unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) OL0) as OL.
    clear GA ZS GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
    zstep. zstep.
    call (HFW L X inp (Z.of_nat (length rest0)) lo).
    1:{ exact DR0. } 1:{ apply (slow_din L inp rest0 lo r me CTX). unfold slow_W. exact MU. } 1:{ exact TIE. } 1:{ exact MI. }
    1:{ rewrite ESP. exact STK. } 1:{ unfold Z_FILLWIN_STACKG, Z_FILLWIN_STACK. rewrite ESP. lia. } 1:{ rewrite ESP. pose proof (unbox _ SP16). clear - H RSP LOsp. Z.div_mod_to_equations. lia. }
    1:{ unfold dlay_below. rewrite ESP. lia. } 1:{ exact IO. } 1:{ apply FWOK. lia. } 1:{ exact WRAP. } 1:{ exact AIN. } 1:{ exact RBS. } 1:{ reflexivity. }
    name_mem mA.
    lazymatch goal with H : stk usegs mA lo _ |- _ => rewrite ?ESP in H; rename H into STK1 end.
    lazymatch goal with H : ReturnFrame.window _ (Some _) (fill_window X) |- _ => destruct H as [DR1 ?] end.
    lazymatch goal with H : mem_inv usegs mA |- _ => rename H into MI1 end.
    assert (SI1 : RINV L flush rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact STK1|]. split; [exact MU|]. split; [exact WM| exact MI1]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : rl_fill X flush = (X1, if (ds_lookahead X1 <=? 258) && (flush =? Z_NO_FLUSH) then Some (LRet need_more)
                                        else if ds_lookahead X1 =? 0 then Some LBreak else None)).
    { unfold rl_fill. change MAX_MATCH with 258. replace (ds_lookahead X <=? 258) with true by (symmetry; apply Z.leb_le; lia).
      rewrite <- EX1. destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity. }
    destruct DR1 as [ZS ST]. open_DST ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    unfold Z_NO_FLUSH, Z_FINISH in *.
    zs.

    assert (CONT : (ds_lookahead X1 <=? 258) && (flush =? 0) = false ->
      forall a1 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31,
      evt usegs Q (MS (rleR L flush r a1 a5 a6 a7 (wz (ds_lookahead X1)) a11 a12 a13 a14 a15 a16 a17 a28 a29 a30 a31)
          F (wz 0x194d0) fc None mA (seg_rom usegs))).
    { intros EC. intros. unfold rleR. rewrite EC in EFm.
      zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
      -
        replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
        eapply (KBRK X1 EFm). exact SI1.
      - replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia).
        eapply (KRUN X1 EFm ltac:(lia) ltac:(lia)). exact SI1. }
    zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
    +
      eapply CONT. replace (flush =? 0) with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
    + zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
      *
        replace (flush =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
        replace (ds_lookahead X1 <=? 258) with true in EFm by (symmetry; apply Z.leb_le; lia).
        zs. zs. eapply (KRET X1 EFm). exact SI1.
      * eapply CONT. replace (ds_lookahead X1 <=? 258) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
Qed.
End RFILL.
