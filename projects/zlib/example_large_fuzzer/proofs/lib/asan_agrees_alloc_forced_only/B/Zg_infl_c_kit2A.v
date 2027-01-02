(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2 Z_infl_c_pure Z_infl_c_tab Zg_infl_defs Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_DIST1 RefInflateSafeH.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs RT_iface D_defs D_kit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.B Require Import ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA Z_zriA Z_infl_defsA Z_infl_c_kitA Zg_infl_defsA Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_Zg_infl_c_kit2A () := "K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums1N02I45stdpp9bitvector;definitions2bv00I47Corelib4Init9Datatypes6option00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zg_infl_c_kit2A5IMEMDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_rc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zg_infl_c_kit2A7iframeDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6isavedC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ifakeC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_loC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6ix_spbC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3stkC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ix_LC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_sC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState3w_cC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep4il_SC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6ZA_kit3zshC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3iinC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_rest0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_putC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ioutC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem7mem_invC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2CPC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_m0C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B5D_kit8agree_onC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame5wmonoI47Corelib4Init5Logic3and00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4IMEMC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA6iframeI47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA<iframe_cellsI47Corelib4Init5Logic2ex00K47Corelib4Init5Logic2ex01K47Corelib4Init5Logic3and01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A7ZG_irep4IREPK47Corelib4Init9Datatypes3nat02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_retC45stdpp9bitvector;definitions7Z_to_bvC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem3le8C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B7Z_iimgA4haIIC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5bsegsI47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA4ictx00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw00K47Corelib7Numbers7BinNums8positive03K47Corelib4Init9Datatypes3nat01K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState2iw01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5ir_inC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState6ir_outC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_nextC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState7ir_leftK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell05K47Corelib7Numbers7BinNums1Z02C56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_AsK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_FrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA8ix_flushK47Corelib7Numbers7BinNums1Z03K99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell01C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_NOC56Stdlib6ZArith6BinInt1Z6shiftrC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1P6Z_irep5il_NIK47Corelib4Init9Datatypes4list01I47Corelib4Init5Logic2eq00K47Corelib4Init9Datatypes4list02C47Corelib4Init5Logic8eq_ind_rC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBI99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState=inflate_state00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5icall00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1Z<InflateState5iregs00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells8cells_wfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells;cells_bytesC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells<cells_wf_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells7cell_wfC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem:length_le8C47Corelib4Init9Datatypes3appK47Corelib4Init5Logic2eq01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells?cells_bytes_appC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B6Zh_kit?rw_cells_recastK47Corelib4Init5Logic4True01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3rtsC4ELinuxProcessSemantics5Riscv7Prelude5bvmapC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_gpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_tpC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5ix_spC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B8RT_iface3ARTK99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA5iscrh01C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Frame3mkRK47Corelib4Init9Datatypes6option02C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only6Common8PropExec7seg_romC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6MState2MSc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B?Zg_infl_c_kit2A6ILOOPDC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h5C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h6C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2h7C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h10C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h11C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h12C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h13C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h14C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h15C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h16C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h17C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h19C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h21C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h22C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h23C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h24C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h26C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h28C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h29C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h30C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3h31C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA2hFC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1B<Z_infl_defsA3hfcI4ELinuxProcessSemantics?LinuxProcessSem>RiscvSemantics=machine_state00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation pullr := RefInflateArmLib.pullr.

Definition iframeD (v : Z) (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists j0 j8 j16 j232 j544 j552, rw_cells bsegs m (ix_spb X)
    (iframe_cells X r (wz (ir_ret r)) j0 j8 j16 j232 (le8 (wz v)) j544 j552).   (* 1.4 B: junk 8 -> 7; the spill slot 328 -> 320 *)
Definition IMEMD (v : Z) := IMEMg (iframeD v).
Definition IMEMD_intro (v : Z) := IMEMg_intro (iframeD v).

(* IMEM_of_IMEMD not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it, substrings and replay tables included) *)
(* IMEMD_regs not carried (large-only 1.3.1 replay of the 8-junk frame; no text cites it, substrings and replay tables included) *)
Lemma rw_cells_c8_cb8 : forall (m : mem) A pre w post,
  rw_cells bsegs m A (pre ++ C8 w :: post) -> rw_cells bsegs m A (pre ++ CB 8 (le8 w) :: post).
Proof.
  intros m A pre w post H. apply (rw_cells_recast m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [apply length_le8| exact W2].
  - rewrite !cells_bytes_app. reflexivity.
Qed.
Lemma rw_cells_cb8_c8 : forall (m : mem) A pre w post,
  rw_cells bsegs m A (pre ++ CB 8 (le8 w) :: post) -> rw_cells bsegs m A (pre ++ C8 w :: post).
Proof.
  intros m A pre w post H. apply (rw_cells_recast m A _ _ H).
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]]. apply cells_wf_app. split; [exact W1|]. split; [exact I| exact W2].
  - rewrite !cells_bytes_app. reflexivity.
Qed.
(* iframeD's pinned slot is 320 at 1.4 B, the frame's cell 40 (1.3.1: 328, cell 41);
   the two tactics keep their 1.3.1 names. *)
Ltac frame_recast328 FRM :=
  lazymatch type of FRM with rw_cells bsegs ?m ?A ?CS =>
    lazymatch eval cbn [nth_error] in (nth_error CS 40) with Some (C8 ?w) =>
      let H := fresh "FRM'" in
      assert (H : rw_cells bsegs m A (firstn 40 CS ++ CB 8 (le8 w) :: skipn 41 CS)) by (apply rw_cells_c8_cb8; exact FRM);
      cbn [firstn skipn app] in H; clear FRM; rename H into FRM
    end end.
Ltac frame_pin328 FRM :=
  lazymatch type of FRM with rw_cells bsegs ?m ?A ?CS =>
    lazymatch eval cbn [nth_error] in (nth_error CS 40) with Some (CB 8 (le8 ?w)) =>
      let H := fresh "FRM'" in
      assert (H : rw_cells bsegs m A (firstn 40 CS ++ C8 w :: skipn 41 CS)) by (apply rw_cells_cb8_c8; exact FRM);
      cbn [firstn skipn app] in H; clear FRM; rename H into FRM
    end end.

Ltac ma_close_imemd RT AF m c :=
  lazymatch goal with |- IMEMD ?v ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA (IMEMD_intro v)
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ =>
            frame_recast328 FRM; do 7 eexists; unfold iframe_cells, islots; cbv zeta; ired; close_cells FRM end)
  end end.

Section KD.
Variable RT : rt_sig.

Definition ILOOPD (v : Z) (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (h25 q) (h26 q) (wz (ix_Fr X)) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom bsegs)
    /\ IMEMD v X w m /\ ART RT Σ m.
Lemma ILOOPD_intro : forall v X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEMD v X w m -> ART RT Σ m ->
  ILOOPD v X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILOOPD. eexists. split; [reflexivity| split; assumption]. Qed.

Definition DECGq (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPh RT X (mkW s c rb) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition DECGh (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPh RT X (mkW s c r1) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').
End KD.
