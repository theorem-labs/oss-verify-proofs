(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; the faster step tactics of asan_agrees_alloc_forced_only/Lib/WalkStore.v are loaded. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require ReturnFrame.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Zp_drep Zp_dkit Zp_trees_iface Zp_defl_iface Zp_slow_model Zp_slow_kit Zp_ukit Zgp_defl_iface Zgp_fast_kit Zgp_defl_iface3 Zgp_huff_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkStore.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HFILL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.
Hypothesis HFW : fill_window_stmtg.

Lemma huff_fill : forall (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_lookahead X < 2^32 -> (ds_lookahead X <> 0 -> ds_lookahead X <= 2 * dl_ws L) ->
  (ds_lookahead X = 0 -> fw_wf (dl_ws L) (dl_hs L) X) -> 0 <= flush <= 5 ->
  ds_wrap X <> 2 -> cs_avail_in (ds_strm X) < 2^31 -> din_tie inp X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 ->
  (forall X1, hf_fill X flush = (X1, Some (LRet need_more)) -> HKret L flush rest0 lo r fj F fc me Q 0 X1) ->
  (forall X1, hf_fill X flush = (X1, Some LBreak) -> HK L flush rest0 lo r fj F fc me Q Z_HUFF_TAIL X1) ->
  (forall X1, hf_fill X flush = (X1, None) -> 1 <= ds_lookahead X1 <= 2 * dl_ws L -> HK L flush rest0 lo r fj F fc me Q Z_HUFF_LIT X1) ->
  HK L flush rest0 lo r fj F fc me Q Z_HUFF_HEAD X.
Proof.
  intros Q X RLA RLAn FWOK HFL WRAP AIN TIE RBS KRET KBRK KLIT.
  unfold HK. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0. destruct DR as [ZS ST]. open_DST ST. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold huffR, Z_HUFF_HEAD. unfold huff_frame in FR. unfold slow_W in MU.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold HKret, HK, huffR, Z_HUFF_EPI, Z_HUFF_TAIL, Z_HUFF_LIT in KRET, KBRK, KLIT.
  assert (RL31 : - 2^31 <= ds_lookahead X < 2^31) by (destruct (Z.eq_dec (ds_lookahead X) 0); lia).
  zs. zstep.
  if_cases KLA; zify_cond KLA; rewrite ?unsigned_lit in KLA by lia.
  -
    assert (EF : hf_fill X flush = (X, None)).
    { unfold hf_fill. replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
    eapply (KLIT X EF ltac:(lia)).
    split; [exact DR0|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  -
    assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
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
    assert (SI1 : HINV L flush rest0 lo r fj me (fill_window X) mA).
    { split; [exact DR1|]. split; [unfold dout, outv; rewrite EO; exact DOUT|]. split; [rewrite EO; exact ROOM|].
      split; [exact FR|]. split; [exact STK1|]. split; [exact MU|]. split; [exact WM| exact MI1]. }
    remember (fill_window X) as X1 eqn:EX1.
    assert (EFm : hf_fill X flush = (X1, if ds_lookahead X1 =? 0 then (if flush =? Z_NO_FLUSH then Some (LRet need_more) else Some LBreak) else None)).
    { unfold hf_fill. replace (ds_lookahead X =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      rewrite <- EX1. destruct (_ =? 0); [|reflexivity]. destruct (_ =? Z_NO_FLUSH); reflexivity. }
    destruct DR1 as [ZS ST]. open_DST ST. open_A GA.
    clear DR0 DOUT OL OL0 EO.
    unfold Z_NO_FLUSH, Z_FINISH in *.
    zs. zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
    +
      replace (ds_lookahead X1 =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
      zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
      *
        replace (flush =? 0) with true in EFm by (symmetry; apply Z.eqb_eq; lia).
        zs. zs. eapply (KRET X1 EFm). exact SI1.
      *
        replace (flush =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia).
        eapply (KBRK X1 EFm). exact SI1.
    +
      replace (ds_lookahead X1 =? 0) with false in EFm by (symmetry; apply Z.eqb_neq; lia).
      eapply (KLIT X1 EFm ltac:(lia)). exact SI1.
Qed.
End HFILL.
