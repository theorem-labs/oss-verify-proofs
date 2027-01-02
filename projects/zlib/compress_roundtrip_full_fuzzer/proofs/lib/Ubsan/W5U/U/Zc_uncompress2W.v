(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.Zc_uncompress2W at zlib 1.4 (                  , DEV draft r0;                     ;           s1) - NEW:
    the U twin of plain                       (             / unit-d's c2fam at 1.4: the 48-byte wrapper over
    uncompress2_z) at the UBSan round-trip image:        's plain -> U renames, the U wrapper's prologue (       ; the
    four UBSan traps on destLen / sourceLen, discharged by the PL / PS premises), the return pc        , and the body's
    statement from W5U/U/Zc_uncompress2R. *)
(* unit-d            c2fam at 1.4 (                   from             's md5                                 ; unit-d is its one editor,           s2): the wrapper walk over c2fam's runcompress2_stmtR; the statement runcompress2_stmtW and the two constants now live in Zc_iface. *)
(*                         (          s1       ;           's        finding): zlib 1.4's uncompress2 is a 48-byte
   wrapper at         around uncompress2_z (       ).  W5P/P/Zc_uncompress2 proves runcompress2_stmtR at
   Zc_iface.ZC_UNCOMPRESS2 =        , the body; the round-trip harness calls the wrapper (jal at        ), and rt14's
   RtM2Defs r5 names        .  This file walks the wrapper over the body's statement, as Zc_compress2's
   compress2_wrap does for compress2 (        around compress2_z        ).  The statement is runcompress2_stmtR with the
   wrapper's pc and 48 more bytes of stack; nothing else changes.  NEW file; no other file is edited. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Codec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.SysStep ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.Decode
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.MonadX ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMallocTree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.MallocU.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.STree ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.Stdio ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZHarness ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiL
  ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC
  ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZApiOkC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5P.Z.ZLoopFactsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.F_stdio_exit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Printf_lib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zg_zlib_iface0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_wkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_drc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_u2facts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_ibridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5U.U.Zc_ifaceR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Zc_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Zc_zrdR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.U.Zc_uncompress2R.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation wz := MallocRep.wz.
Local Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Local Transparent the_zapi the_zapiC.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zc := the_zapiC.

Section U2W.
  Hypothesis U2Z : runcompress2_stmtR.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.

  (* 1.4 uncompress2 (       ): add sp,sp,-48; sd ra,40(sp); sd s0,32(sp); sd s1,24(sp); mv s0,a3; mv s1,a1;
     ld a1,0(a1); ld a3,0(a3); sd a1,16(sp); sd a3,8(sp); add a1,sp,16; add a3,sp,8; jal uncompress2_z;
     ld a1,8(sp); ld a2,16(sp); sd a1,0(s0); sd a2,0(s1); ld ra,40(sp); ld s0,32(sp); ld s1,24(sp); add sp,sp,48; ret.
     sp+0 is junk; the source length local is sp+8, the destination length local sp+16. *)
  Theorem uncompress2_wrap : runcompress2_stmtW.
  Proof.
    unfold runcompress2_stmtW. intros until canary.
    intros ENV INU KU UC UCL PLC PLLO PLHI PL8 INC CARR CCL CCF SLEN ESRC PSC PSLO PSHI PS8 PLPS NEQB DL CLB LOSP SP16 FRM -> -> -> ->.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof ENV as (HP0 & LXS0 & ZLS0 & SEW0 & SSP0 & AUX0 & SPB & B63 & ST0 & LOC & LOG & ERR0 & TP & MI0).
    pose proof LOSP as LOSP0. unfold ZC_U2W_STACK in LOSP0.
    unfold ZC_U2W_STACK, ZC_WRAP_STACK, Z_INFLATE_STACK, RMALLOC_STACK, GLOBALS_TOP in LOSP, LOG.
    pose proof (HBR _ _ _ _ HP0 INU) as (U0 & _ & _ & UCEIL & UIMG). cbn [blk_addr blk_size fst snd] in U0, UCEIL, UIMG.
    pose proof (HBR _ _ _ _ HP0 INC) as (C0 & _ & _ & CCEIL & CIMG). cbn [blk_addr blk_size fst snd] in C0, CCEIL, CIMG.
    assert (LU : Z.of_nat (length (to_bytes uc)) = dlen) by (rewrite to_bytes_len; unfold zlength in UCL; lia).
    assert (LC : Z.of_nat (length (to_bytes comprc)) = cl) by (rewrite to_bytes_len; unfold zlength in CCL; lia).
    apply box in UC. apply box in CARR.
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
    unfold implM. iprefix. unfold ZC_UNCOMPRESS2W. cbv beta delta [MallocRep.wz].
    zstep. carve_frame 48%nat ST0.
    apply (rw_cells_split_CB usegs _ _ [] 48 junk [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    (* [U]                / s0 / s1; beqz a1 -> unimp         (destLen = PL is not NULL) *)
    do 3 zstep.
    zstep. if_cases KL0; zify_cond KL0; rewrite ?unsigned_lit in KL0 by lia; [exfalso; lia|].
    (* [U] mv s1,a1; and a1,a1,7; bnez a1 -> unimp (PL is 8-aligned) *)
    zstep. zstep.
    zstep. if_cases KL8; zify_cond KL8; [exfalso; apply KL8; change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; exact PL8|].
    (* [U] mv s0,a3; ld a1,0(s1); sd a1,16(sp); beqz a3 -> unimp (sourceLen = PS is not NULL) *)
    zstep. zstep. zstep.
    zstep. if_cases KS0; zify_cond KS0; rewrite ?unsigned_lit in KS0 by lia; [exfalso; lia|].
    (* [U] and a1,s0,7; bnez a1 -> unimp (PS is 8-aligned) *)
    zstep.
    zstep. if_cases KS8; zify_cond KS8; [exfalso; apply KS8; change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; exact PS8|].
    (* ld a1,0(s0); sd a1,8(sp); add a1,sp,16; add a3,sp,8; jal uncompress2_z (       ) *)
    do 5 zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    assert (E48 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv canary).
    { eapply (lx_env_munch _ m m1); [exact HFRAME| exact ENV| exact MU| exact WM| assumption| rewrite E48; assumption| rewrite E48; lia| |].
      - constructor; [| constructor]. left. cbn [fst]. lia.
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MU WM) as AG1.
    assert (UC1 : u8arr usegs m1 U (to_bytes uc)).
    { eapply u8arr_agree; [exact AG1| exact (unbox _ UC)|]. intros a Ha. cbn [outside]. lia. }
    assert (CARR1 : u8arr usegs m1 C (to_bytes comprc)).
    { eapply u8arr_agree; [exact AG1| exact (unbox _ CARR)|]. intros a Ha. cbn [outside]. lia. }
    rename PLC into PLC1. rename PSC into PSC1.
    assert (PRES1 : lx_pres LB (bv_unsigned sp) [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] m m1).
    { eapply lx_pres_of_munch; [exact MU| exact WM|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; cbn [outside].
      - lia.
      - pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & _). lia.
      - lia. }
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx =>
      change (implM usegs tm s (runcompress2_postR ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB U dlen PL PS uc src slen lo B canary m) msx) end.
    lazymatch goal with FRx : rw_cells usegs m1 (bv_unsigned sp + -48) [CB 8 ?j; C8 ?vsl; C8 ?vdl; C8 ?vs1; C8 ?vs0; C8 ?vra] |- _ =>
      apply (rw_cells_app usegs m1 (bv_unsigned sp + -48) [CB 8 j] [C8 vsl; C8 vdl; C8 vs1; C8 vs0; C8 vra]) in FRx; destruct FRx as [FJ1 FRx];
      cbn [cells_size csize Nat.add] in FRx;
      apply (rw_cells_app usegs m1 (bv_unsigned sp + -48 + 8) [C8 vsl] [C8 vdl; C8 vs1; C8 vs0; C8 vra]) in FRx; destruct FRx as [FS1 FRx];
      cbn [cells_size csize Nat.add] in FRx;
      apply (rw_cells_app usegs m1 (bv_unsigned sp + -48 + 8 + 8) [C8 vdl] [C8 vs1; C8 vs0; C8 vra]) in FRx; destruct FRx as [FL1 FRA1];
      cbn [cells_size csize Nat.add] in FRA1 end.
    eapply implM_post_evt'.
    { eapply (U2Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 s LB up cpS U kU dlen
                  (bv_unsigned sp + -48 + 8 + 8) C cl slen (bv_unsigned sp + -48 + 8) uc comprc src lo B errv canary);
        rewrite ?E48;
        [ exact ENV1 | exact INU | exact KU | exact UC1 | exact UCL | exact FL1 | lia | lia | clear - SP16 RSP; Z.div_mod_to_equations; lia
        | exact INC | exact CARR1 | exact CCL | exact CCF | exact SLEN | exact ESRC
        | exact FS1 | lia | lia | clear - SP16 RSP; Z.div_mod_to_equations; lia
        | lia | exact NEQB | exact DL | exact CLB
        | lia | clear - SP16 RSP; Z.div_mod_to_equations; lia | exact FRM
        | reflexivity | first [reflexivity | f_equal; rewrite ?E48; lia] | reflexivity | first [reflexivity | f_equal; rewrite ?E48; lia] ]. }
    cbv beta. intros r s' ms' PO. destruct r as [[[rc out] tout] slen']. unfold runcompress2_postR in PO.
    cbv beta iota zeta delta [Codec.expanded Codec.destination] in PO. cbv beta iota in PO.
    destruct PO as (x0 & x1 & x2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & x3 & x4 & x5 & x6 & F' & fc' & m'
                    & -> & LPE & HA0 & UC' & LEN' & SR' & PLC' & PSC' & RCSR').
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_uncompress2 + 0x4c)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_uncompress2 + 0x4c)%Z)) by (symmetry; rpc).
    destruct LPE as ((errv' & ENV') & FRM' & PRES' & ESO' & EFA').
    pose proof ENV' as (HP' & _ & _ & _ & _ & _ & _ & _ & ST' & _ & _ & _ & _ & MI').
    rewrite E48 in ST', PRES'.
    assert (FRA' : rw_cells usegs m' (bv_unsigned sp + -48 + 8 + 8 + 8) [C8 s1; C8 s0; C8 ra]).
    { eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ PRES')| exact FRA1|].
      intros a Ha. cbn in Ha. split; [| left; lia]. cbn [rin_ivs fst snd]. lia. }
    lazymatch type of FJ1 with rw_cells _ _ _ [CB 8 ?j] =>
      assert (FJ' : rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 j])
        by (eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ PRES')| exact FJ1|];
            intros a Ha; cbn in Ha; split; [| left; lia]; cbn [rin_ivs fst snd]; lia);
      assert (PLC2 : rw_cells usegs m' PL [C8 (Z_to_bv 64 dlen)])
        by (eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ PRES')| exact PLC1|];
            intros a Ha; cbn in Ha; split; [| left; lia]; cbn [rin_ivs fst snd]; lia);
      assert (PSC2 : rw_cells usegs m' PS [C8 (Z_to_bv 64 slen)])
        by (eapply rw_cells_agree; [exact (agree_of_lx_pres _ _ _ _ _ PRES')| exact PSC1|];
            intros a Ha; cbn in Ha; split; [| left; lia]; cbn [rin_ivs fst snd]; lia);
      assert (FR2 : rw_cells usegs m' (bv_unsigned sp + -48)
                      [CB 8 j; C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 tout); C8 s1; C8 s0; C8 ra])
        by (apply (proj2 (rw_cells_app usegs m' (bv_unsigned sp + -48) [CB 8 j]
                            [C8 (Z_to_bv 64 slen'); C8 (Z_to_bv 64 tout); C8 s1; C8 s0; C8 ra]));
            split; [exact FJ'|]; cbn [cells_size csize Nat.add];
            apply (proj2 (rw_cells_app usegs m' (bv_unsigned sp + -48 + 8) [C8 (Z_to_bv 64 slen')]
                            [C8 (Z_to_bv 64 tout); C8 s1; C8 s0; C8 ra]));
            split; [exact PSC'| cbn [cells_size csize Nat.add]];
            apply (proj2 (rw_cells_app usegs m' (bv_unsigned sp + -48 + 8 + 8) [C8 (Z_to_bv 64 tout)]
                            [C8 s1; C8 s0; C8 ra]));
            split; [exact PLC'| cbn [cells_size csize Nat.add]; exact FRA']) end.
    clear FRA' FJ' PLC' PSC'.
    pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp); (PS, PS + 8); (PL, PL + 8)] m') as MU'.
    pose proof (wmono_refl usegs m') as WM'.
    apply box in UC'.
    (* ld a1,8(sp); ld a2,16(sp); sd a1,0(s0): *sourceLen := slen'; sd a2,0(s1): *destLen := the output length *)
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m2 end.
    assert (ENV2 : lx_env m2 s' [] LB (Z_to_bv 64 (bv_unsigned sp + -48)) tp B lo errv' canary).
    { eapply (lx_env_munch _ m' m2); [exact HFRAME| exact ENV'| exact MU'| exact WM'| assumption| rewrite E48; assumption| rewrite E48; lia| |].
      - constructor; [| constructor; [| constructor; [| constructor]]]; left; cbn [fst]; lia.
      - intros a Ha. cbn [outside]. lia. }
    assert (UC2 : u8arr usegs m2 U (to_bytes (zstore uc 0 out))).
    { eapply u8arr_agree; [exact (agree_on_of_munch _ _ _ MU' WM')| exact (unbox _ UC')|]. intros a Ha. cbn [outside].
      rewrite to_bytes_len in Ha. pose proof (zstore_length out uc 0) as ZL. unfold zlength in ZL, UCL. lia. }
    assert (PRESst : lx_pres LB (bv_unsigned sp) [(U, U + dlen); (PL, PL + 8); (PS, PS + 8)] m' m2).
    { eapply lx_pres_of_munch; [exact MU'| exact WM'|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha _]]]]; cbn [outside].
      - cbn [rin_ivs fst snd] in HX. lia.
      - pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & _). cbn [rin_ivs fst snd] in HX. lia.
      - cbn [rin_ivs fst snd] in HX. lia. }
    (* ld ra,40(sp); ld s0,32(sp); ld s1,24(sp); add sp,sp,48 *)
    zstep. zstep. zstep. zstep.
    release_frame FR2 ST' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold runcompress2_postR.
    cbv beta iota zeta delta [Codec.expanded Codec.destination]. cbv beta iota.
    do 15 eexists. exists F', fc', m2. split; [reflexivity|].
    split.
    { unfold lx_post_env. split; [exists errv'; eapply lx_env_sp; [exact ENV2| exact ST'| exact SPB]|].
      split; [exact FRM'|]. split; [| split; [exact ESO'| exact EFA']].
      eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_trans; [| exact PRESst].
      eapply lx_pres_sub; [exact PRES'|]. intros a [HX Hc]. split.
      - cbn [rin_ivs fst snd] in HX |- *. intros [H1|[H2|[H3|[]]]]; [apply HX; left; exact H1| |];
          destruct Hc as [Hc|[(b & Hb & Hr)|[Hc _]]]; try lia;
          pose proof (HBR _ _ _ _ HP0 Hb) as (_ & _ & _ & BC & _); lia.
      - destruct Hc as [Hc|Hc]; [left; lia| right; exact Hc]. }
    split; [exact HA0|]. split; [exact UC2|]. split; [exact LEN'|]. split; [exact SR'|].
    split; [exact PLC2|]. split; [exact PSC2| exact RCSR'].
  Qed.
End U2W.

(** the wrapper's statement, from uncompress2_z's (Zc_uncompress2.uncompress2_proof) *)
Theorem uncompress2w_proof : forall R : zreps, zlib_okCR R -> inflate_stmtG0 R ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  runcompress2_stmtW.
Proof.
  intros R ZOK INFL0 HFRAME HBR HND HBD.
  exact (uncompress2_wrap (Zc_uncompress2R.uncompress2_proof R ZOK INFL0 HFRAME HBR HND HBD) HFRAME HBR).
Qed.
End WithCeiling0.
