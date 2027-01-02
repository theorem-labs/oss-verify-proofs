(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the common stream state and cursor contracts. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private Dictionary.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface RCalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim STree Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Driver asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib F_vsnprintf Printf_pieces F_fprintf Printf_stdio_iface Zlib_iface Driver_iface Drv_kit F_memcmp Zh_kit Zg_zlib_iface Zg_zlib_ifaceN Zd_iface_infl Z_irep Zd_iglue Zd_stderr Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zd_h_ikit Zd_h_iexit Zd_h_iloop.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD ZInflDict ZInflCheck InflateCallsD ZApiOkD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Ltac nm n t := first [t | fail 100 "premise" n].
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Notation za := the_zapi.
Notation zd := the_zapiD.
#[local] Transparent the_zapi the_zapiD.

Section TI.
  Variable R : zreps.
  Hypothesis TL : tilib R.
  Variable X : ticx.
  Hypothesis HX : tihyp X.
  Local Notation ra := (ti_ra X). Local Notation sp := (ti_sp X). Local Notation gp := (ti_gp X). Local Notation tp := (ti_tp X).
  Local Notation S0 := (ti_S0 X). Local Notation S1 := (ti_S1 X). Local Notation S2 := (ti_S2 X). Local Notation S3 := (ti_S3 X).
  Local Notation S4 := (ti_S4 X). Local Notation S5 := (ti_S5 X). Local Notation S6 := (ti_S6 X). Local Notation S7 := (ti_S7 X).
  Local Notation S8 := (ti_S8 X). Local Notation S9 := (ti_S9 X). Local Notation S10 := (ti_S10 X). Local Notation S11 := (ti_S11 X).
  Local Notation LB := (ti_LB X). Local Notation D := (ti_D X). Local Notation C := (ti_C X). Local Notation cl := (ti_cl X).
  Local Notation d := (ti_d X). Local Notation cc := (ti_cc X). Local Notation cp := (ti_cp X). Local Notation dictId := (ti_dictId X).
  Local Notation lo := (ti_lo X). Local Notation B := (ti_B X). Local Notation canary := (ti_canary X).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -152).
  Notation n := (zlength d).
  Notation dict := (dictD d).

  Local Ltac tictx :=
    pose proof (tl_ER R TL) as ER; pose proof (tl_IINIT R TL) as IINIT; pose proof (tl_INFL R TL) as INFL; pose proof (tl_ISETD R TL) as ISETD;
    pose proof (tl_IEND R TL) as IEND; pose proof (tl_RCALLOC R TL) as RCALLOC; pose proof (tl_RFREE R TL) as RFREE; pose proof (tl_CHK R TL) as CHK;
    pose proof (tl_FWR R TL) as FWR; pose proof (tl_HFRAME R TL) as HFRAME; pose proof (tl_HBR R TL) as HBR; pose proof (tl_HND R TL) as HND;
    pose proof (tl_HBD R TL) as HBD;
    pose proof (th_INC X HX) as INC; pose proof (th_DLEN X HX) as DLEN; pose proof (th_DR X HX) as DR; pose proof (th_CCR X HX) as CCR;
    pose proof (th_CCL X HX) as CCL; pose proof (th_CL31 X HX) as CL31; pose proof (th_DID X HX) as DID; pose proof (th_SPB X HX) as SPB;
    pose proof (th_B63 X HX) as B63; pose proof (th_LOC X HX) as LOC; pose proof (th_LOG X HX) as LOG; pose proof (th_LOSP X HX) as LOSP;
    pose proof (th_TP X HX) as TP; pose proof (th_SP16 X HX) as SP16; pose proof (th_D0 X HX) as D0; pose proof (th_D63 X HX) as D63;
    pose proof (th_CR X HX) as CR; pose proof (th_DC X HX) as DC; pose proof (th_DBLK X HX) as DBLK; pose proof (th_LBR X HX) as LBR.

  Lemma frame_split_i : forall m (j0 p1 jti jno jao p2 jto jm js jr : list byte),
    rw_cells usegs m (usp + -160) [CB 8 j0; C8 (Z_to_bv 64 C); C4 (Z_to_bv 64 cl); CB 4 p1; CB 8 jti; CB 8 jno; CB 4 jao; CB 4 p2; CB 8 jto;
                                   CB 8 jm; CB 8 js; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 jr;
                                   C8 S3; C8 S2; C8 S1; C8 S0; C8 ra] ->
    FRLO X m /\ FRHI X m
    /\ exists ti no ao to (jmsg jstate : word),
         rw_cells usegs m SS (zs_pub C cl ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jr]).
  Proof using TL HX.
    intros m j0 p1 jti jno jao p2 jto jm js jr FR.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    apply (proj1 (rw_cells_app usegs _ _ [_] _)) in FR. destruct FR as [FRL FR].
    apply (proj1 (rw_cells_app usegs _ _ [_;_;_;_;_;_;_;_;_;_;_;_;_;_] _)) in FR. destruct FR as [FRS FRH].
    cbn [cells_size csize Nat.add] in FRS, FRH.
    replace (usp + -160 + Z.of_nat 8) with SS in FRS, FRH by lia. replace (SS + Z.of_nat 112) with (usp + -40) in FRH by lia.
    split; [exists j0; exact FRL|]. split; [exact FRH|].
    pose proof FRS as [[WFS _] _]. cbn [cells_wf cell_wf] in WFS. destruct WFS as (_ & _ & L1 & L2 & L2b & L3 & L4 & L5 & L6 & L7 & _ & _ & _ & L8 & _).
    destruct (le8_of_bytes _ L2) as (ti & _ & Eti). destruct (le8_of_bytes _ L2b) as (no & _ & Eno). destruct (le4_of_bytes _ L3) as (ao & _ & Eao).
    destruct (le8_of_bytes _ L5) as (to & _ & Eto).
    destruct (le8_of_bytes _ L6) as (zmsg & _ & Emsg). destruct (le8_of_bytes _ L7) as (zst & _ & Est).
    exists ti, no, ao, to, (Z_to_bv 64 zmsg), (Z_to_bv 64 zst).
    eapply rw_cells_recast; [exact FRS| |].
    - unfold zs_pub. cbn [app cells_wf cell_wf]. repeat split; assumption.
    - unfold zs_pub, wz. cbn [app cells_bytes cbytes]. rewrite Eti, Eno, Eao, Eto, Emsg, Est. reflexivity.
  Qed.

  Theorem ti_main : forall (fuel : nat) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) (s : PState) (errv : word),
    lx_env m0 s [] LB sp tp B lo errv canary -> zd_statics m0 D d dictId -> bytes_at usegs m0 D (to_bytes d) ->
    u8arr usegs m0 C (to_bytes cc) -> frm0 fc ->
    implM usegs
      (mbind (mbind (raw_malloc zd_isize) (fun r => match r with Some p => mret p | None => munr end)) (fun pst =>
       mbind (mbind (raw_malloc n) (fun r => match r with Some p => mret p | None => munr end)) (fun up =>
       mbind (iloopD lops zd fuel dict dictId (@mkIDS zd zi_init cc n []) None) (fun r =>
         match r with
         | ILDdone x w =>
             if id_end zd (ids_is x) =? Z_OK then
               mbind (Target.lib_free_opt raw_free w) (fun _ => mbind (Target.lib_free_opt raw_free (Some pst)) (fun _ =>
                 if zlist_eqb (norm8 (uncomprD zd n x)) d then Target.lib_free_opt raw_free (Some up) else stderr_fwrite MSG_BAD_INFLATE_DICT))
             else munr
         | ILDbaddict _ => stderr_fwrite MSG_UNEXPECTED_DICT
         | ILDerr rc _ => stderr_fprintf [msg_err N_inflate_dict rc]
         end)))) s
      (rtest_dict_inflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s LB lo B canary m0)
      (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz C) (wz cl) a2 a3 a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz ZDH_TEST_INFLATE) fc None m0 (seg_rom usegs)).
  Proof using TL HX.
    tictx.
    intros fuel. intros until errv. intros ENV0 ZST0 DBY0 CARR0 FRM.
    pose proof ENV0 as (HP0 & _ & ZLS0 & _ & _ & AUX0 & _ & _ & ST0 & _ & _ & ERR0 & _ & MI0).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & CL0 & CC & CI).
    destruct DBLK as (bd & INBD & BD1 & BD2). pose proof (LBR bd INBD) as (_ & _ & _ & BDC & _).
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG. unfold ZDH_MAX in DLEN.
    unfold ZDH_TEST_INFLATE. pose proof ZST0 as ZST0'. unfold zd_statics, ZDH_STATICS in ZST0. cbv beta delta [MallocRep.wz] in ZST0 |- *.
    assert (LD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; reflexivity).
    assert (LCC : Z.of_nat (length (to_bytes cc)) = cl) by (rewrite to_bytes_len; exact CCL).
    pose proof (munch_refl [(usp + -160, usp)] m0) as MU. pose proof (wmono_refl usegs m0) as WM.
    unfold implM. iprefix.
    zstep. carve_frame 160%nat ST0.
    apply (rw_cells_split_CB usegs _ _ [] 160 junk [] [8; 8; 4; 4; 8; 8; 4; 4; 8; 8; 8; 8; 8; 8; 24; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
    do 5 zstep. zs. zs. zs. zs. zs. do 4 zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m1 end.
    destruct (frame_split_i m1 _ _ _ _ _ _ _ _ _ _ FR) as (FRL1 & FRH1 & (ti & no & ao & to & jmsg & jstate & FRS1)). clear FR.
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (Z_to_bv 64 (usp + -160)) tp B lo errv canary).
    { eapply (lx_env_munch [(usp + -160, usp)] m0 m1); [exact HFRAME| exact ENV0| exact MU| exact WM| | rewrite E160| rewrite E160; lia| |].
      - lazymatch goal with |- mem_inv _ ?mm => idtac end. assumption.
      - assumption.
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }

    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s (rtest_dict_inflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s LB lo B canary m0) msx) end.
    set (POST := rtest_dict_inflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s LB lo B canary m0).
    apply implM_bind_assoc. eapply implM_bind.
    { eapply IINIT with (S := SS) (lo := lo) (B := B) (errv := errv) (canary := canary);
        [ exact ENV1 | exact FRS1
        | unfold strm_in_frame, ZS_SIZEOF; rewrite E160; repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia
        | rewrite E160; unfold Z_INFLATEINIT_STACK, RMALLOC_STACK; lia | rewrite E160; exact SPM | exact FRM
        | f_equal; lia | reflexivity | reflexivity ]. }
    cbv beta. intros r s2 ms2 PO. unfold inflateInit_post in PO.
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 & -> & PO).
    replace (ret_pc (Z_to_bv 64 0x16284)) with (Z_to_bv 64 0x16284) by (symmetry; rpc).
    destruct r as [pst|].
    2:{   unfold implM. rewrite mbind_munr. apply impl_ret_unr. }
    destruct PO as (As & ((errv2 & ENV2) & FRM2 & LXP2 & ESO2 & EFA2) & -> & PUB2 & ZR2).
    apply implM_ret_bind. cbv beta.
    rewrite E160 in LXP2. pose proof (agree_of_lx_pres _ _ _ _ _ LXP2) as AG2.
    pose proof ENV2 as (HP2 & _ & ZLS2 & _ & _ & AUX2 & _ & _ & ST2 & _ & _ & ERR2 & _ & MI2). rewrite E160 in ST2.
    destruct ZLS2 as (_ & _ & _ & MRP2). unfold ZL_MREPL in MRP2.

    assert (FRL2 : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRLO X m2).
    { destruct FRL1 as [j0 FRL1]. exists j0. eapply rw_cells_agree; [exact AG2| exact FRL1|]. intros a Ha. cbn in Ha. apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
    assert (FRH2 : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI X m2).
    { unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI in *. eapply rw_cells_agree; [exact AG2| exact FRH1|]. intros a Ha. cbn in Ha. apply stack_client; [lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
    assert (ZST2 : zd_statics m2 D d dictId).
    { unfold zd_statics, ZDH_STATICS. cbv beta delta [MallocRep.wz]. eapply rw_cells_agree; [exact AG2| exact ZST0|]. intros a Ha. cbn in Ha. split.
      - cbn [rin_ivs fst snd]. unfold ZS_SIZEOF. lia.
      - right; right. unfold ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia. }
    assert (DBY2 : bytes_at usegs m2 D (to_bytes d)).
    { eapply bytes_at_agree; [exact AG2| exact DBY0|]. intros a Ha. rewrite to_bytes_len in Ha.
      eapply block_client; [exact INBD| unfold zlength in *; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF, zlength in *; lia]. }
    assert (CARR2 : u8arr usegs m2 C (to_bytes cc)).
    { eapply u8arr_agree; [exact AG2| exact CARR0|]. intros a Ha. rewrite to_bytes_len in Ha.
      eapply block_client; [exact INC| cbn [blk_addr blk_size fst snd]; unfold zlength in *; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF, zlength in *; lia]. }
    assert (PRES2 : lx_pres LB usp [LXW_STDERR] m0 m2).
    { eapply lx_pres_trans; [eapply (pres_munch R TL X HX); [exact MU| exact WM| intros a Ha; cbn [outside]; lia]|].
      eapply lx_pres_sub; [exact LXP2|]. intros a Ha. apply (client_inner0 R TL X HX). exact Ha. }
    pose proof ZST2 as ZST2'. unfold zd_statics, ZDH_STATICS in ZST2. cbv beta delta [MallocRep.wz] in ZST2.
    change (wint Z_OK) with (Z_to_bv 64 0).

    unfold implM. iprefix. zstep. if_false. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s2 POST msx) end.
    apply implM_bind_assoc. eapply implM_bind.
    { eapply (RCALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F2 fc2 m2 s2 (iblocks None 0 pst As ++ LB) n lo B errv2);
        rewrite ?E160; unfold RCALLOC_STACK, RMALLOC_STACK, RMALLOC_REPLACED;
        [ exact HP2 | exact AUX2 | lia | exact ST2 | exact LOC | lia | exact ERR2 | exact MRP2 | exact MI2 | exact TP | reflexivity | reflexivity | lia ]. }
    cbv beta. intros r s3 ms3 PO. unfold rcalloc_post in PO.
    destruct PO as (y0 & y1 & y2 & f0 & f1 & f2 & f3 & f4 & f5 & f6 & f7 & y3 & y4 & y5 & y6 & m3 & errv3 & -> & MI3 & ST3 & ERR3 & AUX3 & HPR3 & EFA3 & ESO3 & RES).
    replace (ret_pc (Z_to_bv 64 0x162a0)) with (Z_to_bv 64 0x162a0) by (symmetry; rpc).
    rewrite ?E160 in ST3, HPR3.
    destruct r as [up|].
    2:{   unfold implM. rewrite mbind_munr. apply impl_ret_unr. }
    destruct RES as (U & -> & UR & HP3 & UZ3). pose proof UR as (U0 & _ & _ & UC & UI).
    apply implM_ret_bind. cbv beta.

    assert (HP3' : RHEAP s3 ((iblocks None 0 pst As ++ [(up, U, n)]) ++ LB) m3).
    { rewrite <- app_assoc. cbn [app]. eapply RHEAP_perm; [exact HP3|]. apply Permutation_middle. }
    assert (HPR3' : rheap_pres LB (usp + -160) m2 m3) by (eapply rheap_pres_weaken; [exact HPR3| lia| intros b Hb; apply in_or_app; right; exact Hb]).
    assert (ENV3 : lx_env m3 s3 (iblocks None 0 pst As) ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo errv3 canary).
    { eapply lx_env_blocks; [eapply (lx_env_heap m2 m3 s2 s3 _ (iblocks None 0 pst As ++ [(up, U, n)]) LB); rewrite ?E160;
        [exact ENV2| exact HPR3'| exact HP3'| exact MI3| exact ST3| exact ERR3| exact AUX3]|].
      rewrite <- app_assoc in HP3'. exact HP3'. }
    assert (SEPU : forall b, In b LB -> blk_addr b + blk_size b <= U \/ U + n <= blk_addr b).
    { intros b Hb. pose proof (heap_sep s3 [(up, U, n)] (iblocks None 0 pst As ++ LB) m3 (up, U, n) b HND HBD HP3 ltac:(left; reflexivity) ltac:(apply in_or_app; right; exact Hb)) as XX.
      cbn [blk_addr blk_size fst snd] in XX. lia. }
    pose proof (agree_of_heap_pres _ _ _ _ HPR3) as AG3.
    assert (FRL3 : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRLO X m3).
    { destruct FRL2 as [j0 FRL2']. exists j0. eapply rw_cells_agree; [exact AG3| exact FRL2'|]. intros a Ha. cbn in Ha. left. lia. }
    assert (FRH3 : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI X m3).
    { unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI in *. eapply rw_cells_agree; [exact AG3| exact FRH2|]. intros a Ha. cbn in Ha. left. lia. }
    assert (ZST3 : rw_cells usegs m3 252608 [C8 (Z_to_bv 64 D); C4 (Z_to_bv 64 (zlength (dictD (norm8 d)))); C4 (Z_to_bv 64 0); C8 (Z_to_bv 64 n); C8 (Z_to_bv 64 dictId)]).
    { eapply rw_cells_agree; [exact AG3| exact ZST2|]. intros a Ha. cbn in Ha. right; left. split; [lia|].
      unfold ralloc_static, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RCTX, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RERRNO, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RSSP_GUARD, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU.RMallocRep.RGOT_SSP. lia. }
    assert (DBY3 : bytes_at usegs m3 D (to_bytes d)).
    { eapply bytes_at_agree; [exact AG3| exact DBY2|]. intros a Ha. rewrite to_bytes_len in Ha. right; right. exists bd. split; [apply in_or_app; right; exact INBD| unfold zlength in *; lia]. }
    assert (CARR3 : u8arr usegs m3 C (to_bytes cc)).
    { eapply u8arr_agree; [exact AG3| exact CARR2|]. intros a Ha. rewrite to_bytes_len in Ha. right; right. exists (cp, C, cl). split; [apply in_or_app; right; exact INC| cbn [blk_addr blk_size fst snd]; unfold zlength in *; lia]. }
    lazymatch type of PUB2 with rw_cells _ _ _ ?pubcells =>
      assert (PUB3 : rw_cells usegs m3 SS pubcells) by (eapply rw_cells_agree; [exact AG3| exact PUB2|]; intros a Ha; cbn in Ha; left; lia) end.
    assert (PRES3 : lx_pres LB usp [LXW_STDERR] m0 m3).
    { eapply lx_pres_trans; [exact PRES2|]. eapply lx_pres_weaken; [apply (lx_pres_of_heap_pres LB _ [LXW_STDERR]); exact HPR3'| lia| auto| auto]. }
    assert (ZR3 : zr_i R m3 SS (iblocks None 0 pst As) (i_init za)).
    { refine (Private.keep SS (in_block (iblocks None 0 pst As))
        (Private.direct in_block (zr_i R) usegs (zr_i_frame R) SS (iblocks None 0 pst As) (i_init za)) m2 m3 (fun _ H => H) ZR2 _).
      intros a Ha Hin. refine (proj1 (AG3 a Ha _)).
      destruct Hin as [Hin|(b & Hb & Hr)]; [left; change (SS + 48 <= a < SS + 112) in Hin; lia| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Hr]]. }
    assert (UZ3' : u8arr usegs m3 U (to_bytes (zrepeat 0 n))) by (rewrite to_bytes_zrepeat0; apply (u8arr_of_rw_cells usegs _ _ (Z.to_nat n)); exact UZ3).

    assert (LUZ : Z.of_nat (length (to_bytes (zrepeat 0 n))) = n) by (rewrite to_bytes_len; unfold zrepeat; rewrite repeat_length; lia).
    pose proof (munch_refl [(SS, SS + 48)] m3) as MUz. pose proof (wmono_refl usegs m3) as WMz.
    unfold zs_pub in PUB3. cbv beta delta [MallocRep.wz] in PUB3 |- *.
    unfold implM. iprefix. zstep. zstep. zs. zs. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => rename mx into m4 end.
    assert (LBZR : forall b, In b (iblocks None 0 pst As) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. apply (HBR _ _ _ _ HP3). right. apply in_or_app. left. exact Hb. }
    assert (ZR4 : zr_i R m4 SS (iblocks None 0 pst As) (i_init za)) by (eapply (zri_pub R TL X HX); [exact LBZR| exact ZR3| exact MUz| exact WMz]).
    assert (ENV4 : lx_env m4 s3 (iblocks None 0 pst As) ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo errv3 canary).
    { eapply (lx_env_munch [(SS, SS + 48)] m3 m4); [exact HFRAME| exact ENV3| exact MUz| exact WMz| | rewrite E160| rewrite E160; lia| |].
      - lazymatch goal with |- mem_inv _ ?mm => idtac end. assumption.
      - assumption.
      - constructor; [left; cbn [fst]; lia| constructor].
      - intros a Ha. cbn [outside]. lia. }
    pose proof (agree_on_of_munch _ _ _ MUz WMz) as AG4.
    assert (UZ4 : u8arr usegs m4 U (to_bytes (zrepeat 0 n))).
    { first [ exact UZ3' | eapply u8arr_agree; [exact AG4| exact UZ3'|]; intros a Ha; rewrite to_bytes_len in Ha; unfold zrepeat in Ha; rewrite repeat_length in Ha; cbn [outside]; lia ]. }
    destruct (zo_iinit za the_zapi_ok) as [TI0 TO0]. cbn [i_total_in i_total_out the_zapi zinst] in TI0, TO0.

    set (V := mkTiv m0 s pst As up U).
    apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s3 POST msx) end.
    lazymatch goal with |- implM _ (Monad.mbind ?lp ?kk) _ _ _ => eapply (ti_loop R TL X HX V unit kk POST) end;
      [ intros; eapply (ti_done R TL X HX V); eassumption
      | intros; eapply (ti_baddict R TL X HX V); eassumption
      | intros; eapply (ti_err R TL X HX V); eassumption
      | ].

    split.
    {
      split; [exists errv3; exact ENV4|].
      split. { destruct FRL3 as [j0 FRL3']. exists j0. first [ exact FRL3' | eapply rw_cells_agree; [exact AG4| exact FRL3'|]; intros a Ha; cbn in Ha; cbn [outside]; lia ]. }
      split. { unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI in *. first [ exact FRH3 | eapply rw_cells_agree; [exact AG4| exact FRH3|]; intros a Ha; cbn in Ha; cbn [outside]; lia ]. }
      split. { unfold zd_statics, ZDH_STATICS. cbv beta delta [MallocRep.wz]. first [ exact ZST3 | eapply rw_cells_agree; [exact AG4| exact ZST3|]; intros a Ha; cbn in Ha; cbn [outside]; lia ]. }
      split. { first [ exact DBY3 | eapply bytes_at_agree; [exact AG4| exact DBY3|]; intros a Ha; rewrite to_bytes_len in Ha; cbn [outside]; unfold zlength in *; lia ]. }
      split. { first [ exact CARR3 | eapply u8arr_agree; [exact AG4| exact CARR3|]; intros a Ha; rewrite to_bytes_len in Ha; cbn [outside]; unfold zlength in *; lia ]. }
      split. { eapply lx_pres_trans; [exact PRES3|]. eapply (pres_munch R TL X HX); [exact MUz| exact WMz|]. intros a Ha. cbn [outside]. lia. }
      split; [cbn [iv_s0]; rewrite ESO3; exact ESO2|]. split; [cbn [iv_s0]; rewrite EFA3; exact EFA2|]. split; [exact FRM2|]. split; [exact UR| exact SEPU]. }
    split.
    { eexists. eexists. exists 0. cbn [ids_is ids_out ids_ao iz_z]. rewrite TI0, TO0. split; [lia|]. split; [lia|]. split.
      - replace (C + 0) with C by lia. replace (cl - 0) with cl by lia. change (zlength (@nil Z)) with 0. replace (U + 0) with U by lia.
        unfold zs_pub. cbv beta delta [MallocRep.wz]. exact PUB3.
      - cbn [ids_inp]. reflexivity. }
    cbn [ids_is ids_out ids_ao ids_inp]. change (zlength (@nil Z)) with 0. rewrite TO0.
    split; [lia|]. split; [lia|]. split; [reflexivity|]. split; [exact ZR4|]. split; [| exact JX_init].
    unfold uncomprD. cbn [ids_out app]. change (Prelim.zlength (@nil Z)) with 0. replace (n - 0) with n by lia. exact UZ4.
  Qed.
End TI.

Theorem rtest_dict_inflate_proof : forall R : zreps, tilib R -> rtest_dict_inflate_stmt.
Proof.
  intros R TL. unfold rtest_dict_inflate_stmt. intros until canary.
  intros ENV ZST POK DLEN DID INC CARR CCL CL31 DC LOSP SP16 FRM -> ->.
  pose proof ENV as (HP & _ & _ & _ & _ & _ & SPB & B63 & _ & LOC & LOG & _ & TP & _). cbn [app] in HP.
  destruct POK as (DBY & DR & D0 & D63 & _ & PIN).
  destruct PIN as [EP|DBLK]; [exfalso; rewrite EP in DLEN; unfold zlength in DLEN; cbn in DLEN; lia|].
  pose proof (tl_HBR R TL _ _ _ _ HP INC) as CR. cbn [blk_addr blk_size fst snd] in CR.
  assert (LBR : forall b, In b LB -> rblock_range (blk_addr b) (blk_size b)) by (intros b Hb; exact (tl_HBR R TL _ _ _ _ HP Hb)).
  set (X := mkTicx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB D C cl d (norm8 comprc) cp dictId lo B canary).
  assert (HX : tihyp X).
  { constructor; cbn; try assumption.
    - apply norm8_bytes.
    - cbv beta delta [ZIface.zlength Prelim.zlength] in CCL |- *. unfold norm8. rewrite length_map. exact CCL. }
  unfold test_dict_inflateD. cbn [bind ret lops Target.ops lib_malloc lib_free out_stderr out_stderr_fw unreachable must_malloc id_init the_zapiD zinstD tdd_dictId tdd_comprc tdd_cp tdd_cl].
  fold the_zapiD. rewrite (norm8_id d DR). change (ZApiInst.zi_init) with (@ZApiInst.zi_init) .
  pose proof (ti_main R TL X HX ZDI_FUEL t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m s errv) as M.

  unfold X in M. cbn [ti_ra ti_sp ti_gp ti_tp ti_S0 ti_S1 ti_S2 ti_S3 ti_S4 ti_S5 ti_S6 ti_S7 ti_S8 ti_S9 ti_S10 ti_S11 ti_LB ti_D ti_C ti_cl ti_d ti_cc ti_cp ti_dictId ti_lo ti_B ti_canary] in M.
  eapply M; [exact ENV| exact ZST| exact DBY| rewrite to_bytes_norm8; exact CARR| exact FRM].
Qed.
End WithCeiling0.
