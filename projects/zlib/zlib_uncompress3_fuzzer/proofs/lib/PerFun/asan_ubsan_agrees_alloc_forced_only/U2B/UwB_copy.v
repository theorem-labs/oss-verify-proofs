(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/UwB_copy.v, SHA-256
   1b9a9966639e4c0ba1cfece3b73426777cad9d53c0c68773055fad827e014295; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/UwB_copy.v, SHA-256
   845ede04356e74153fdd3d5d4ef5c1bb109ad6e55ffaa67cf6784f18d6ec06cd; with the module paths and addresses of this target.
   *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr MemAnd3More.
Import Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.

Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require Import U2AShadow U2AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  U2ABlobAndU2AStore
  U2AArrAnd3More.
Import U2ABlobAndU2AStore.U2ABlob U2AArrAnd3More.UwAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2BCall U2IfaceAnd2More U2BKit_p04.
Import U2BObj U2GlueAndU2Client.U2BClient U2BCall U2IfaceAnd2More.U2BIface U2IfaceAnd2More.U2BIfaceS U2BKit_p04.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UwA_copy_general.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Ltac key_assumption :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A _ => match goal with H : rw_cells segs m A _ |- _ => exact H end
  | |- shadow_bytes ?m ?A _ _ => match goal with H : shadow_bytes m A _ _ |- _ => exact H end
  | |- wr_at ?segs ?m ?A _ => match goal with H : wr_at segs m A _ |- _ => exact H end
  | |- stk ?segs ?m _ _ => match goal with H : stk segs m _ _ |- _ => exact H end
  | |- mem_inv ?segs ?m => match goal with H : mem_inv segs m |- _ => exact H end
  end.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load ::= first [ solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint ::= acc_hint_sh.
Local Ltac znorm ::= UwA_copy_general.UwA_copy.znorm_of_UwA_copy.

Ltac uw_side WB W8 SHW SHO MU DJW DJO WRO WRW WM RWH RISH RSTK RW RI WHULL lo :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- app_blk ?a _ => first [ eapply ablk_app_blk; [eapply ablk_sub; [exact WB| lia| lia]| lia]
                             | unfold app_blk, KLOW, KHIGH, KEND; lia ]
  | |- unpoisoned _ ?a _ =>
      first [ eapply (unp_of_sh0 _ _ 4096); [exact (sh0_mu _ _ _ _ _ SHW MU DJW)| exact W8| lia| lia| lia| lia| lia]
            | eapply (unp_of_sh0 _ 6341952 32768); [exact (sh0_mu _ _ _ _ _ SHO MU DJO)| reflexivity| lia| lia| lia| lia| lia] ]
  | |- wr_at _ _ (shad 6341952) _ => replace (shad (6341952 + 262144) - shad 6341952) with 32768 by (rewrite !shad_div; reflexivity);
                                      first [exact WRO| eapply wr_at_transport; [exact WRO| exact WM]]
  | |- wr_at _ _ (shad _) _ => first [exact WRW| eapply wr_at_transport; [exact WRW| exact WM]]
  | |- rng _ (shad 6341952) _ => replace (shad (6341952 + 262144) - shad 6341952) with 32768 by (rewrite !shad_div; reflexivity);
                                  eapply rng_sub'; [exact RISH| rewrite shad_div; unfold ASHOFF; lia]
  | |- rng _ (shad _) _ => exact RWH
  | |- rng _ ?l _ => first [ constr_eq l lo; eapply rng_sub'; [exact RSTK| lia]
                           | eapply rng_sub'; [exact RW| lia]
                           | eapply rng_sub'; [exact RI| lia] ]
  | |- _ /\ _ => first [ repeat split; first [reflexivity| lia]
                       | destruct WHULL as (H1 & H2 & H3 & H4 & H5 & H6); repeat split; first [lia| Z.div_mod_to_equations; lia] ]
  | |- _ => first [ assumption | unfold KHIGH, KEND in *; lia ]
  end.

Lemma uw_next_full : forall wn wh copy, 32768 <= copy -> uw_next 32768 wn wh copy = (0, 32768).
Proof. intros wn wh copy H. unfold uw_next. change (32768 =? 0) with false. cbv iota. destruct (Z.leb_spec 32768 copy); [reflexivity| lia]. Qed.
Lemma uw_next_wrap : forall wn wh copy, copy < 32768 -> 32768 - wn < copy ->
  uw_next 32768 wn wh copy = (copy - (32768 - wn), 32768).
Proof.
  intros wn wh copy H1 H2. unfold uw_next. change (32768 =? 0) with false. cbv iota.
  destruct (Z.leb_spec 32768 copy); [lia|]. rewrite Z.min_l by lia.
  destruct (Z.eqb_spec (copy - (32768 - wn)) 0); [lia| reflexivity].
Qed.
Lemma uw_next_nowrap : forall wn wh copy, copy < 32768 -> copy <= 32768 - wn ->
  uw_next 32768 wn wh copy = ((if wn + copy =? 32768 then 0 else wn + copy), (if wh <? 32768 then wh + copy else wh)).
Proof.
  intros wn wh copy H1 H2. unfold uw_next. change (32768 =? 0) with false. cbv iota.
  destruct (Z.leb_spec 32768 copy); [lia|]. rewrite Z.min_r by lia.
  rewrite Z.sub_diag. reflexivity.
Qed.

Lemma sel_val : forall x, 0 <= x < 4294967296 ->
  Z.land ((Z.b2z (Z.lxor x 32768 <? 1) + -1) mod 18446744073709551616) x = if x =? 32768 then 0 else x.
Proof.
  intros x Hx. destruct (Z.eqb_spec x 32768) as [->|NE].
  - reflexivity.
  - assert (L0 : 0 <= Z.lxor x 32768) by (apply Z.lxor_nonneg; lia).
    assert (L1 : Z.lxor x 32768 <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    destruct (Z.ltb_spec (Z.lxor x 32768) 1); [lia|]. cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64).
    rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32).
  Variables (Fu Zs S lo : Z) (RNG : footprint).
  Notation SP := (bv_unsigned sp).
  Hypothesis LOS : lo <= SP - (112 + 4096).
  Hypothesis LOC : ATOP + 4096 <= lo.
  Hypothesis SP16 : SP mod 16 = 0.
  Hypothesis SPT : SP + 16 < KEND.
  Hypothesis ZSE : Zs = Fu + 32.
  Hypothesis FU256 : Fu mod 256 = 0.
  Hypothesis FUB : ablk Fu (Fu + 256).
  Hypothesis SB : ablk S (S + 7176).
  Hypothesis S16 : S mod 16 = 0.
  Hypothesis RSTK : rng RNG lo (SP - lo).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RZ : rng RNG Zs 112.
  Hypothesis RSZ : rng RNG (Z.shiftr Zs 3 + 2147450880) 14.
  Hypothesis RS : rng RNG S 7176.
  Hypothesis RSS : rng RNG (Z.shiftr S 3 + 2147450880) 897.

  Variables (Wd WLO WHI : Z).
  Hypothesis WB : ablk Wd (Wd + 32768).
  Hypothesis W16 : Wd mod 16 = 0.
  Hypothesis RW : rng RNG Wd 32768.
  Hypothesis SEPW : S + 7176 <= Wd \/ Wd + 32768 <= S.
  Hypothesis WHULL : WLO <= Wd /\ Wd + 32768 <= WHI /\ WLO mod 64 = 0 /\ WHI mod 64 = 0 /\ 0 <= WLO /\ WHI <= KEND.
  Hypothesis RWH : rng RNG (shad WLO) (shad WHI - shad WLO).
  Hypothesis RISH : rng_aimg_sh RNG.

  Notation BODY pc x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 v4 v9 v10 v11 x28 x29 x30 x31 cout copy mm :=
    (MS (mkR x1 (Z_to_bv 64 (SP + -112)) gp tp x5 x6 x7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 (6341952 + cout)) x10 x11 x12 x13 x14 x15 x16 x17
             (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) v4 (Z_to_bv 64 2147450880) (Z_to_bv 64 S)
             (Z_to_bv 64 (Z.shiftr (S + 88) 3 + 2147450880)) (Z_to_bv 64 (Z.shiftr (S + 72) 3 + 2147450880)) v9 v10 v11 x28 x29 x30 x31)
        FR (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Definition uw_cW : list (Z * Z) := [(lo, SP); (S + 68, S + 96); (Wd, Wd + 32768)].
  Definition uw_FR : list cell := [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

  Lemma uw_copy : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 v4 v9 v10 v11 x28 x29 x30 x31 : word) m (cout copy mode wn wh : Z) (j8 : list byte)
      (last wrap havedict flags dmax check total head hold bits
       length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word) (wbytes obs : list byte),
    stk bsegs m lo (SP + -112) -> mem_inv bsegs m ->
    rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
    rw_cells bsegs m (SP + -112) (CB 8 j8 :: uw_FR) ->
    rw_cells bsegs m S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                     (Z_to_bv 64 32768) (Z_to_bv 64 wh) (Z_to_bv 64 wn)
                                     (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next) ->
    rw_cells bsegs m Wd [CB (Z.to_nat 32768) wbytes] ->
    rw_cells bsegs m 6341952 [CB (Z.to_nat 262144) obs] ->
    shadow_bytes m (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897) (fun _ => 0) ->
    shadow_bytes m (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096) (fun _ => 0) ->
    shadow_bytes m (Z.shiftr 6341952 3 + 2147450880) (Z.shiftr 6341952 3 + 2147450880 + 32768) (fun _ => 0) ->
    wr_at bsegs m (shad WLO) (shad WHI - shad WLO) ->
    wr_at bsegs m (shad 6341952) 32768 ->
    0 <= copy <= cout -> cout <= 262144 -> 0 <= wn < 32768 -> 0 <= wh <= 32768 ->
    evtF bsegs RNG (fun ms' => exists (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) m' (wbytes' : list byte),
        ms' = MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
                 FR (ret_pc ra) fc None m' (seg_rom bsegs)
        /\ munch uw_cW m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo SP
        /\ rw_cells bsegs m' S (istate_cells (Z_to_bv 64 Zs) (Z_to_bv 64 mode) last wrap havedict flags dmax check total head (Z_to_bv 64 15)
                                     (Z_to_bv 64 32768) (Z_to_bv 64 (snd (uw_next 32768 wn wh copy))) (Z_to_bv 64 (fst (uw_next 32768 wn wh copy)))
                                     (Z_to_bv 64 Wd) hold bits length offset extra lencode distcode lenbits distbits ncode nlen ndist have next)
        /\ rw_cells bsegs m' Wd [CB (Z.to_nat 32768) wbytes'])
      (BODY 0x94a9c x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 v4 v9 v10 v11 x28 x29 x30 x31 cout copy m).
  Proof using All.
    intros until obs. intros ST MI GOT RIC SHB INI LAY REAL FR0 SSC WBLK OBLK SHS SHW SHO WRW WRO CPY COUT WN WH.
    unfold uw_cW, uw_FR, istate_cells in *.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP. unfold KEND in SPT.
    atop_facts. pose proof (ablk_lin _ _ FUB) as (FB1 & FB2 & FB3 & FB4). unfold AIMG_HI in FB1.
    pose proof (ablk_lin _ _ SB) as (SB1 & SB2 & SB3 & SB4). unfold AIMG_HI in SB1.
    pose proof (ablk_lin _ _ WB) as (WB1 & WB2 & WB3 & WB4). unfold AIMG_HI in WB1.
    assert (S8 : S mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (W8 : Wd mod 8 = 0) by (Z.div_mod_to_equations; lia).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose (W := [(lo, SP); (S + 68, S + 96); (Wd, Wd + 32768)]).
    assert (DJS : disjoint_from W (Z.shiftr S 3 + 2147450880) (Z.shiftr S 3 + 2147450880 + 897 - (Z.shiftr S 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB, SB, WB. Z.div_mod_to_equations. lia. }
    assert (DJW : disjoint_from W (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096 - (Z.shiftr Wd 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ablk, AIMG_HI, KLS in FUB, SB, WB. Z.div_mod_to_equations. lia. }
    assert (DJO : disjoint_from W (Z.shiftr 6341952 3 + 2147450880) (Z.shiftr 6341952 3 + 2147450880 + 32768 - (Z.shiftr 6341952 3 + 2147450880))).
    { subst W. cbn [disjoint_from]. change (Z.shiftr 6341952 3) with 792744. unfold ablk, AIMG_HI, KLS in FUB, SB, WB. lia. }
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl bsegs m) as WM. subst W.
    zrung [0x94b2c; 0x94b64; 0x94bcc].
    zbr K.
    -
      zrung [0x94bcc].
      destruct (blob_src bsegs _ _ _ _ (cout - 32768) 32768 OBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (src & SRC & SRCL).
      replace (6341952 + (cout - 32768)) with (6341952 + cout - 32768) in SRC by lia.
      zs.
      callq (asan_memcpy_callz 6341952 (6341952 + 262144) WLO WHI RNG).
      all: lazymatch goal with
           | |- bytes_at _ _ _ _ => exact SRC
           | |- length _ = _ => exact SRCL
           | |- rw_cells _ _ _ [CB _ _] => exact WBLK
           | |- stk _ _ _ _ => exact ST
           | |- mem_inv _ _ => exact MI
           | |- _ => uw_side WB W8 SHW SHO MU DJW DJO WRO WRW WM RWH RISH RSTK RW RI WHULL lo
           end.
      zrung [0x94c4c].
      lazymatch goal with H : stk bsegs _ lo (SP + -112) |- _ => rename H into STK end.
      release_frame FR0 STK (bv_unsigned sp).
      zstep.
      apply evtF_done. do 14 eexists. eexists _, _. split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [first [key_assumption | eassumption]|]. split; [exact STK|].
      rewrite (uw_next_full wn wh copy K).
      split; [first [key_assumption | eassumption]| first [key_assumption | eassumption]].
    -
      zrung [0x94b2c; 0x94b64].
      zbr K2.
      +
        zrung [0x94b2c].
        destruct (blob_src bsegs _ _ _ _ (cout - copy) (32768 - wn) OBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (src & SRC & SRCL).
        replace (6341952 + (cout - copy)) with (6341952 + cout - copy) in SRC by lia.
        destruct (blob_split3 bsegs _ _ _ _ wn (32768 - wn) WBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (b1 & b2 & b3 & WPRE & WTGT & WSUF).
        clear WBLK.
        zs.
        callq (asan_memcpy_callz 6341952 (6341952 + 262144) WLO WHI RNG).
        all: lazymatch goal with
             | |- bytes_at _ _ _ _ => exact SRC
             | |- length _ = _ => exact SRCL
             | |- rw_cells _ _ _ [CB _ _] => exact WTGT
             | |- stk _ _ _ _ => exact ST
             | |- mem_inv _ _ => exact MI
             | |- _ => uw_side WB W8 SHW SHO MU DJW DJO WRO WRW WM RWH RISH RSTK RW RI WHULL lo
             end.
        pose proof (blob_join3 bsegs _ Wd 32768 wn (32768 - wn) _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) WPRE PC0 WSUF) as WBLK.
        clear WPRE PC0 WSUF POST.
        zrung [0x94b64].
        destruct (blob_src bsegs _ _ _ _ (cout - (copy - (32768 - wn))) (copy - (32768 - wn)) OBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (src2 & SRC2 & SRCL2).
        replace (6341952 + (cout - (copy - (32768 - wn)))) with (6341952 + cout - (copy - (32768 - wn))) in SRC2 by lia.
        destruct (blob_split3 bsegs _ _ _ _ 0 (copy - (32768 - wn)) WBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (c1 & c2 & c3 & WPRE & WTGT & WSUF).
        rewrite Z.add_0_r in WTGT. clear WBLK.
        zs.
        callq (asan_memcpy_callz 6341952 (6341952 + 262144) WLO WHI RNG).
        all: lazymatch goal with
             | |- bytes_at _ _ _ _ => exact SRC2
             | |- length _ = _ => exact SRCL2
             | |- rw_cells _ _ _ [CB _ _] => exact WTGT
             | |- stk _ _ _ _ => eassumption
             | |- mem_inv _ _ => eassumption
             | |- _ => uw_side WB W8 SHW SHO MU DJW DJO WRO WRW WM RWH RISH RSTK RW RI WHULL lo
             end.
        rewrite <- (Z.add_0_r Wd) in PC0 at 1.
        pose proof (blob_join3 bsegs _ Wd 32768 0 (copy - (32768 - wn)) _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) WPRE PC0 WSUF) as WBLK.
        clear WPRE PC0 WSUF.
        zrung [0x94c4c].
        lazymatch goal with H : stk bsegs _ lo (SP + -112) |- _ => rename H into STK end.
        release_frame FR0 STK (bv_unsigned sp).
        zstep.
        apply evtF_done. do 14 eexists. eexists _, _. split; [reflexivity|].
        split; [exact MU|]. split; [exact WM|]. split; [first [key_assumption | eassumption]|]. split; [exact STK|].
        rewrite (uw_next_wrap wn wh copy ltac:(lia) K2). cbn [fst snd].
        split; [first [key_assumption | eassumption]| exact WBLK].
      +
        zrung [0x94b2c].
        destruct (blob_src bsegs _ _ _ _ (cout - copy) copy OBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (src & SRC & SRCL).
        replace (6341952 + (cout - copy)) with (6341952 + cout - copy) in SRC by lia.
        destruct (blob_split3 bsegs _ _ _ _ wn copy WBLK ltac:(lia) ltac:(lia) ltac:(lia)) as (b1 & b2 & b3 & WPRE & WTGT & WSUF).
        clear WBLK.
        zs.
        callq (asan_memcpy_callz 6341952 (6341952 + 262144) WLO WHI RNG).
        all: lazymatch goal with
             | |- bytes_at _ _ _ _ => exact SRC
             | |- length _ = _ => exact SRCL
             | |- rw_cells _ _ _ [CB _ _] => exact WTGT
             | |- stk _ _ _ _ => eassumption
             | |- mem_inv _ _ => eassumption
             | |- _ => uw_side WB W8 SHW SHO MU DJW DJO WRO WRW WM RWH RISH RSTK RW RI WHULL lo
             end.
        pose proof (blob_join3 bsegs _ Wd 32768 wn copy _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) WPRE PC0 WSUF) as WBLK.
        clear WPRE PC0 WSUF POST.
        zrung [0x94c84].
        rewrite (sel_val (wn + copy)) by lia.
        zrung [0x94c4c].
        zbr K3.
        *
          zrung [0x94c4c].
          lazymatch goal with H : stk bsegs _ lo (SP + -112) |- _ => rename H into STK end.
          release_frame FR0 STK (bv_unsigned sp).
          zstep.
          apply evtF_done. do 14 eexists. eexists _, _. split; [reflexivity|].
          split; [exact MU|]. split; [exact WM|]. split; [first [key_assumption | eassumption]|]. split; [exact STK|].
          rewrite (uw_next_nowrap wn wh copy ltac:(lia) ltac:(lia)). cbn [fst snd].
          destruct (Z.ltb_spec wh 32768) as [C|C]; [exfalso; lia|].
          split; [first [key_assumption | eassumption]| exact WBLK].
        *
          zrung [0x94c4c].
          lazymatch goal with H : stk bsegs _ lo (SP + -112) |- _ => rename H into STK end.
          release_frame FR0 STK (bv_unsigned sp).
          zstep.
          apply evtF_done. do 14 eexists. eexists _, _. split; [reflexivity|].
          split; [exact MU|]. split; [exact WM|]. split; [first [key_assumption | eassumption]|]. split; [exact STK|].
          rewrite (uw_next_nowrap wn wh copy ltac:(lia) ltac:(lia)). cbn [fst snd].
          destruct (Z.ltb_spec wh 32768) as [C|C]; [| exfalso; lia].
          split; [first [key_assumption | eassumption]| exact WBLK].
  Qed.
End S.
End CANSEC1.
