(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)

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
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Exit Printf_lib F_vsnprintf Printf_pieces F_fprintf Printf_stdio_iface Zlib_iface Driver_iface Drv_kit F_memcmp Zh_kit Zg_zlib_iface Zg_zlib_ifaceN Zd_iface_infl Z_irep Zd_stderr Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zd_h_ikit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Inflate HarnessSmall
  ZApiInst ZApiInstD ZInflDict ZInflCheck InflateCallsD.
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
  Variable V : tiv.
  Local Notation ra := (ti_ra X). Local Notation sp := (ti_sp X). Local Notation gp := (ti_gp X). Local Notation tp := (ti_tp X).
  Local Notation S0 := (ti_S0 X). Local Notation S1 := (ti_S1 X). Local Notation S2 := (ti_S2 X). Local Notation S3 := (ti_S3 X).
  Local Notation S4 := (ti_S4 X). Local Notation S5 := (ti_S5 X). Local Notation S6 := (ti_S6 X). Local Notation S7 := (ti_S7 X).
  Local Notation S8 := (ti_S8 X). Local Notation S9 := (ti_S9 X). Local Notation S10 := (ti_S10 X). Local Notation S11 := (ti_S11 X).
  Local Notation LB := (ti_LB X). Local Notation D := (ti_D X). Local Notation C := (ti_C X). Local Notation cl := (ti_cl X).
  Local Notation d := (ti_d X). Local Notation cc := (ti_cc X). Local Notation cp := (ti_cp X). Local Notation dictId := (ti_dictId X).
  Local Notation lo := (ti_lo X). Local Notation B := (ti_B X). Local Notation canary := (ti_canary X).
  Local Notation m0 := (iv_m0 V). Local Notation s0 := (iv_s0 V). Local Notation pst := (iv_pst V). Local Notation As := (iv_As V).
  Local Notation up := (iv_up V). Local Notation U := (iv_U V).
  Notation usp := (bv_unsigned sp).
  Notation SS := (usp + -152).
  Notation n := (zlength d).
  Notation dict := (dictD d).
  Local Notation EINV := (EINV X V). Local Notation IINV := (IINV R X V). Local Notation IEXIT := (IEXIT R X V).
  Local Notation FRLO := (FRLO X). Local Notation FRHI := (FRHI X).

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

  Notation TIST pc x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m :=
    (MS (mkR x1 (wz (usp + -160)) gp tp t0 t1 t2 (wz U) (wz ZDH_STATICS) a0 a1 a2 a3 a4 a5 a6 a7 (wz 1) (wz 2) S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom usegs)).
  Notation POST := (rtest_dict_inflate_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 s0 LB lo B canary m0).

  Definition KONT (r : idlres zd) : M PState unit :=
    match r with
    | ILDbaddict w => stderr_fwrite MSG_UNEXPECTED_DICT
    | ILDerr rc w => stderr_fprintf [msg_err N_inflate_dict rc]
    | ILDdone x w =>
        if id_end zd (ids_is x) =? Z_OK then
          mbind (Target.lib_free_opt raw_free w) (fun _ => mbind (Target.lib_free_opt raw_free (Some pst)) (fun _ =>
            if zlist_eqb (norm8 (uncomprD zd n x)) d then Target.lib_free_opt raw_free (Some up) else stderr_fwrite MSG_BAD_INFLATE_DICT))
        else munr
    end.

  Lemma ti_err : forall rc x w Aw s (x1 t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m, IEXIT m s fc x w Aw ->
    - 2^31 <= rc < 2^31 ->
    implM usegs (KONT (ILDerr rc w)) s POST (TIST 0x162f8 x1 t0 t1 t2 a0 a1 a2 (wint rc) a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX V.
    tictx. intros until m. intros (EI & PUB & ZR & _) RCR. cbn [KONT].
    destruct (stream_cells R TL X HX m _ _ ZR PUB) as (scs & STR & SZ).
    eapply (ti_check R TL X HX V rc); [exact RCR| exact EI| exact STR| exact SZ| apply (iblocks_len R TL X HX V)].
  Qed.

  Lemma ti_baddict : forall x w Aw s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m, IEXIT m s fc x w Aw ->
    implM usegs (KONT (ILDbaddict w)) s POST (TIST 0x16368 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX V.
    tictx. intros until m. intros (EI & PUB & ZR & _). cbn [KONT].
    destruct (stream_cells R TL X HX m _ _ ZR PUB) as (scs & STR & SZ).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG.
    eapply (ti_fwrite R TL X HX V A_MSG_UNEXPECTED_DICT MSG_UNEXPECTED_DICT 0x16368);
      [ exact unexp_dict_bytes | apply forall_range_b; vm_compute; reflexivity | vm_compute; split; reflexivity
      | unfold A_MSG_UNEXPECTED_DICT; lia | unfold A_MSG_UNEXPECTED_DICT; change (zlength MSG_UNEXPECTED_DICT) with 21; lia
      | exact EI | exact STR | exact SZ | apply (iblocks_len R TL X HX V) |].
    intros Q mm (GS1 & GS2) MIm KK. unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GS1, GS2. cbv beta delta [MallocRep.wz] in GS1, GS2 |- *.
    do 7 zstep. change (Z_to_bv 64 21) with (Z_to_bv 64 (zlength MSG_UNEXPECTED_DICT)). unfold A_MSG_UNEXPECTED_DICT in KK. exact KK.
  Qed.

  Lemma ti_done : forall x w Aw s (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc m, IEXIT m s fc x w Aw ->
    implM usegs (KONT (ILDdone x w)) s POST (TIST 0x16318 x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
  Proof using TL HX V.
    tictx. intros until m. intros (EI & (ni & ai & ti & no & ao & to & p1 & p2 & PUB) & ZR & UARR & ON & JXx). cbn [KONT].
    destruct (id_end zd (ids_is x) =? Z_OK) eqn:EEND; [| apply implM_unr]. apply Z.eqb_eq in EEND.
    pose proof EI as ((errv & ENV) & _ & _ & _ & _ & _ & _ & _ & _ & FRM & UR & SEPU).
    pose proof ENV as (HP & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & MI).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof CR as (C0 & _ & _ & CC & CI). pose proof UR as (U0 & _ & _ & UC & UI).
    unfold ZDH_TEST_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP, LOG. unfold ZDH_MAX in DLEN.
    assert (E160 : bv_unsigned (Z_to_bv 64 (usp + -160)) = usp + -160) by (apply unsigned_lit; lia).
    assert (SPM : (usp + -160) mod 16 = 0) by (clear - SP16; Z.div_mod_to_equations; lia).
    unfold implM. iprefix. cbv beta delta [MallocRep.wz ZDH_STATICS].
    zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s POST msx) end.
    eapply implM_bind2.
    { eapply IEND with (S := SS) (is := ids_is x) (w := w) (Aw := Aw) (sp_ := pst) (As := As) (lo := lo) (B := B) (errv := errv) (canary := canary);
        unfold strm_in_frame, Z_INFLATEEND_STACK, RFREE_STACK, ZS_SIZEOF; rewrite ?E160;
        [ exact ENV | exact PUB | exact ZR | exact EEND
        | repeat split; try lia; clear - SP16; Z.div_mod_to_equations; lia
        | lia | exact SPM | exact FRM | reflexivity ]. }
    cbv beta. intros [] s6 ms6 PO6. unfold inflateEnd_post in PO6.
    destruct PO6 as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F6 & fc6 & m6 & -> & LPE6 & -> & (js & STR6)).
    pose proof LPE6 as ((errv6 & ENV6) & FRM6 & LXP6 & ESO6 & EFA6).
    replace (ret_pc (Z_to_bv 64 0x16320)) with (Z_to_bv 64 0x16320) by (symmetry; rpc).
    assert (LPE6' : lx_post_env m m6 s s6 [] ((up, U, n) :: LB) (Z_to_bv 64 (usp + -160)) tp B lo canary [(SS, SS + ZS_SIZEOF); (U + 0, U + 0 + 0)] fc6).
    { split; [exists errv6; exact ENV6|]. split; [exact FRM6|]. split; [| split; [exact ESO6| exact EFA6]].
      eapply lx_pres_weaken; [exact LXP6| lia| auto|]. intros a Ha. cbn [rin_ivs] in *. tauto. }
    pose proof (einv_step R TL X HX V _ _ _ _ _ _ _ _ 0 0 EI ltac:(lia) ltac:(lia) ltac:(lia) LPE6') as EI6.
    rewrite E160 in LXP6.
    assert (LOUT : Z.of_nat (length (uncomprD zd n x)) = n).
    { clear - ON. unfold uncomprD. cbv beta delta [Prelim.zrepeat ZIface.zrepeat Prelim.zlength ZIface.zlength] in *. rewrite length_app, repeat_length. lia. }
    assert (UARR6 : u8arr usegs m6 U (to_bytes (uncomprD zd n x))).
    { eapply u8arr_agree; [exact (agree_of_lx_pres _ _ _ _ _ LXP6)| exact UARR|]. intros a Ha. rewrite to_bytes_len, LOUT in Ha.
      eapply block_client; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia| cbn [rin_ivs fst snd]; unfold ZS_SIZEOF; lia]. }
    pose proof EI6 as ((errv7 & ENV7) & (j0 & FRL6) & FRH6 & ZST6 & DBY6 & CARR6 & _).
    pose proof ENV7 as (HP7 & (GS1 & GS2) & _ & SEW6 & SSP6 & AUX6 & _ & _ & ST6 & _ & _ & ERR6 & _ & MI6). rewrite E160 in ST6.
    unfold zd_statics, ZDH_STATICS in ZST6. cbv beta delta [MallocRep.wz] in ZST6.
    change (wint Z_OK) with (Z_to_bv 64 0).
    assert (LJS : Z.of_nat (length js) = 112) by (destruct STR6 as [[[LL _] _] _]; cbn in LL; lia).
    assert (LUC : Z.of_nat (length (to_bytes (uncomprD zd n x))) = n) by (rewrite to_bytes_len; exact LOUT).
    assert (LD : Z.of_nat (length (to_bytes d)) = n) by (rewrite to_bytes_len; reflexivity).
    unfold implM. iprefix.
    zstep. if_false. zstep. zstep. zstep. zstep.
    replace (Z_to_bv 64 n) with (Z_to_bv 64 (Z.of_nat (length (to_bytes (uncomprD zd n x))))) by (rewrite LUC; reflexivity).
    eapply evt_cut.
    { eapply (bcmp_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F6 fc6 m6 U D (to_bytes (uncomprD zd n x)) (to_bytes d));
        [ destruct UARR6 as [XB _]; exact XB | exact DBY6 | rewrite !to_bytes_len; unfold zlength in *; lia
        | lia | rewrite LUC; lia | lia | rewrite LD; lia | exact MI6 ]. }
    cbv beta. intros ms7 (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m7 & -> & MU7 & WM7 & MI7 & CMP).
    replace (ret_pc (Z_to_bv 64 0x16334)) with (Z_to_bv 64 0x16334) by (symmetry; rpc).
    assert (MU7' : munch [(lo, usp + -160); (RSTDERR, RSTDERR + 232)] m6 m7) by (eapply munch_weaken; [| exact MU7]; intros q _; exact I).
    pose proof (agree_on_of_munch _ _ _ MU7 WM7) as AG7.
    assert (ST7 : stk usegs m7 lo (usp + -160)) by (eapply stk_agree; [exact AG7| exact ST6| intros a Ha; exact I]).
    assert (SEW7 : stderr_wfile0 m7) by (eapply stderr_wfile0_agree; [exact AG7| intros a Ha; exact I| exact SEW6]).
    pose proof (einv_print R TL X HX V _ _ _ _ fc6 _ EI6 MU7' WM7 MI7 ST7 SEW7 FRM6) as EI7.
    assert (STR7 : rw_cells usegs m7 SS [CB 112 js]) by (eapply rw_cells_agree; [exact AG7| exact STR6| intros a Ha; exact I]).
    assert (EQV : zlist_eqb (norm8 (uncomprD zd n x)) d = true <-> to_bytes (uncomprD zd n x) = to_bytes d).
    { rewrite zlist_eqb_eq. split; [intros E; rewrite <- (to_bytes_norm8 (uncomprD zd n x)), E; reflexivity|].
      intros E. apply to_bytes_injD; [apply norm8_bytes| exact DR| rewrite to_bytes_norm8; exact E]. }
    pose proof EI7 as ((errv8 & ENV8) & _ & _ & _ & _ & _ & PRES7 & ESO7 & EFA7 & _).
    pose proof ENV8 as (HP8 & (GT1 & GT2) & _ & _ & SSP7 & AUX8 & _ & _ & _ & _ & _ & ERR8 & _).
    destruct CMP as [[EQL EA0]|[NEQ NZ]].
    -
      rewrite (proj2 EQV EQL). subst e0. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s6 POST msx) end.
      unfold implM. iprefix. zstep. if_false. zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s6 POST msx) end.
      cbn [Target.lib_free_opt].
      eapply (Printf_pieces.implM_post_evt usegs).
      { unfold RFREE_SYM in RFREE.
        eapply (RFREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F6 fc6 m7 s6 ((up, U, n) :: LB) up U n lo B errv8);
          rewrite ?E160; unfold RFREE_STACK;
          [ cbn [app] in HP8; exact HP8 | left; reflexivity | exact AUX8 | lia | exact ST7 | exact LOC | lia | exact ERR8 | exact MI7 | exact TP | reflexivity ]. }
      cbv beta. intros [] s9 ms9 PO9. unfold rfree_post in PO9.
      destruct PO9 as (g0 & g1 & g2 & h0 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & g3 & g4 & g5 & g6 & m9 & -> & MI9 & ST9 & ERR9 & AUX9 & HPR9 & EFA9 & ESO9 & HP9).
      rewrite ?E160 in ST9, HPR9.
      rewrite (lb_remove_head up U n LB (HND _ _ _ HP8)) in HPR9, HP9.
      replace (ret_pc (Z_to_bv 64 0x16340)) with (Z_to_bv 64 0x16340) by (symmetry; rpc).
      assert (ENV9 : lx_env m9 s9 [] LB (Z_to_bv 64 (usp + -160)) tp B lo errv8 canary).
      { eapply (lx_env_heap m7 m9 s6 s9 [(up, U, n)] [] LB); rewrite ?E160; [exact ENV8| | cbn [app]; exact HP9| exact MI9| exact ST9| exact ERR9| exact AUX9].
        eapply rheap_pres_weaken; [exact HPR9| lia| auto]. }
      pose proof (agree_of_heap_pres _ _ _ _ HPR9) as AG9.
      zstep.

      pose proof EI7 as (_ & (j7 & FRL7) & FRH7 & _ & _ & _ & _ & _ & _ & _ & UR7 & SEPU7).
      assert (FRL9 : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRLO X m9).
      { exists j7. eapply rw_cells_agree; [exact AG9| exact FRL7|]. intros a Ha. cbn in Ha. left. lia. }
      assert (FRH9 : OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI X m9).
      { unfold OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zd_h_ikit.FRHI in *. eapply rw_cells_agree; [exact AG9| exact FRH7|]. intros a Ha. cbn in Ha. left. lia. }
      assert (STR9 : rw_cells usegs m9 SS [CB 112 js]).
      { eapply rw_cells_agree; [exact AG9| exact STR7|]. intros a Ha. cbn in Ha. left. lia. }
      assert (PRES9 : lx_pres LB usp [LXW_STDERR] m0 m9).
      { eapply lx_pres_trans; [exact PRES7|]. eapply lx_pres_weaken; [apply (lx_pres_of_heap_pres LB _ [LXW_STDERR]); exact HPR9| lia| auto| auto]. }
      eapply (ti_tail_core R TL X HX V); [exact FRL9| exact FRH9| exact PRES9| rewrite ESO9; exact ESO7| rewrite EFA9; exact EFA7| exact FRM6| exact ENV9| exact STR9| reflexivity| cbn; lia].
    -
      replace (zlist_eqb (norm8 (uncomprD zd n x)) d) with false by (symmetry; apply not_true_is_false; intros XE; apply NEQ; apply (proj1 EQV XE)).
      unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GT1, GT2. cbv beta delta [MallocRep.wz] in GT1, GT2.
      zstep. if_cases KB; zify_cond KB; [| exfalso; apply NZ; lia].
      apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm s6 POST msx) end.
      eapply (ti_fwrite R TL X HX V A_MSG_BAD_INFLATE_DICT MSG_BAD_INFLATE_DICT 0x163ac);
        [ exact bad_dict_bytes | apply forall_range_b; vm_compute; reflexivity | vm_compute; split; reflexivity
        | unfold A_MSG_BAD_INFLATE_DICT; lia | unfold A_MSG_BAD_INFLATE_DICT; change (zlength MSG_BAD_INFLATE_DICT) with 22; lia
        | exact EI7 | exact STR7 | reflexivity | cbn; lia |].
      intros Q mm (GQ1 & GQ2) MIm KK. unfold LX_GOT_STDERR, LX_STDERR_PTR, LX_STDERR_FILE in GQ1, GQ2. cbv beta delta [MallocRep.wz] in GQ1, GQ2 |- *.
      do 6 zstep. change (Z_to_bv 64 22) with (Z_to_bv 64 (zlength MSG_BAD_INFLATE_DICT)). unfold A_MSG_BAD_INFLATE_DICT in KK. exact KK.
  Qed.
End TI.
End WithCeiling0.
