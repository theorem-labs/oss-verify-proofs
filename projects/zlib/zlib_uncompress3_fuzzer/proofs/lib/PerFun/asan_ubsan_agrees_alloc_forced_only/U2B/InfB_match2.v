(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_match2.v, SHA-256
   995ede5bcd7e6e07ab5be0cad8dfd97a3c9c658e18a72f275f86f98cb3bc6614; loads name the new library's files; tactic settings
   that came from other files are Local lines; the fact about the array is taken by its address first; the search over
   all facts took 80 s; names the joined files without a walk for the modules that stand there now; names of files that
   are joined now. *)
(* Modified by Theorem Labs, 2026-12: one item that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/U2B/InfB_match2.v, SHA-256
   ae35b2b73a52e988138042ea2e4483896a0c62ff5e48f4d2df5fe7f015cb2c0d; with the module paths, addresses and sizes of this
   target. *)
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
  InitMem
  StoreFast.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_Iface_general KitCore_general.
Import C8_Iface_general.ABase KitCore_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
Import BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2A Require Import
  U2AObj.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require
  U2ABlobAndU2AStore
  InfAGlue InfPure_entryAnd3More InfPure_w7 InfPure_w7e InfPure_w7f InfAGlue_w7b.
Import U2ABlobAndU2AStore.U2AStore
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  InfPure_entryAnd3More.InfPure InfPure_w7 InfPure_entryAnd3More.InfPure_w7d InfPure_w7e InfPure_w7f
  U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require U2BObj
  U2GlueAndU2Client U2IfaceAnd2More InfBBase InfBKit InfBTables Inf_uwAnd6More InfB_w7tabAnd3More InfB_w7pull.
Import U2BObj U2GlueAndU2Client.U2BClient U2IfaceAnd2More.U2BIface InfBBase InfBKit InfBTables
  Inf_uwAnd6More.InfB_w7base InfB_w7tabAnd3More.InfB_w7tab InfB_w7pull.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require Import
  InfPure_w7g.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require
  InfGlueEAnd3More U2BCall InfB_w7distrAndInfB_match1.
Import InfGlueEAnd3More.InfBGlue_p04 U2BCall InfB_w7distrAndInfB_match1.InfB_match1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.U2B Require Import U2BKit U2BKit_p04 InfBTraps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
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
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac solve_load_hyp :=
  match goal with
  | |- context [ov_read_bytes ?segs ?m ?a ?n] => match goal with HR : ov_read_bytes segs m a n = Some _ |- _ => rewrite HR end
  end; load_post.
Local Ltac solve_load ::= first [ solve_load_hyp | solve_load_sh0 | solve_load_shlit | solve_load_base | solve_load_image ].
Local Ltac acc_hint_hyp := lazymatch goal with |- acc_in ?R ?x => match goal with HA : acc_in R x |- _ => exact HA end end.
Local Ltac acc_hint ::= first [ acc_hint_hyp | acc_hint_sh ].
Local Ltac ub_is_trap pc ::= ub_in_traps inf_traps pc.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= farr_store_extra m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= farr_call_extra segs W m m' MU WM.

Section CANSEC1. Context {rc : runConstT}.
Section S.
  Variable AI : AMallocIface.
  Variables (L : alayout) (RNG : footprint) (stA : astate) (LB : list ablock).
  Variables (gp tp : word) (FR : bvmap 5 word) (fc : bv 32) (POST : machine_state -> Prop).
  Variables (LBc : list ablock) (m0 : amem) (payload : list Z) (fw : Z -> Z) (saved fk fksh : list cell).

  Notation KALLB cx ly B := (KALL cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh B).
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v24 v240 v328 v512 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).

  Definition M_G (cx : ictx) (ly : ilay) (st : ist) (from c : Z) (x5 x6 x10 x11 x12 x16 x17 x19 x21 x22 x23 x26 x29 x30 x31 : word) (m : amem) : machine_state :=
    MS (mkR (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (l_SPA ly)) gp tp x5 x6 (Z_to_bv 64 (c_n cx - t_cin st)) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly)) x10 x11 x12
            (Z_to_bv 64 c) (Z_to_bv 64 from) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3 + 2147450880)) x16 x17
            (Z_to_bv 64 (l_Zs ly)) x19 x21 (Z_to_bv 64 2147450880) x22 (Z_to_bv 64 (t_hold st))
            (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) x23 x26 (Z_to_bv 64 (l_F0 ly)) (Z_to_bv 64 (t_bits st)) x29 x30 x31)
       FR (Z_to_bv 64 0x9258c) fc None m (seg_rom bsegs).

  Lemma m_go_o : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (fi c : Z) (x5 x6 x10 x11 x12 x16 x17 x19 x21 x22 x23 x26 x29 x30 x31 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    0 <= fi <= t_cout st ->
    1 <= c <= t_length st -> c <= c_osz cx - t_cout st ->
    evtF bsegs RNG POST (M_G cx ly st (6341952 + fi) c x5 x6 x10 x11 x12 x16 x17 x19 x21 x22 x23 x26 x29 x30 x31 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA HFI HC HCL.
    pose proof KA as (KD & KB & KL & KLV).
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1. destruct RN1 as (_ & _ & COUT0 & COUTN & _).
    unfold M_G. inf_arm_open. subst mode.
    destruct (pay_out_sep _ _ _ _ _ CTX0) as (cOD & COD0 & COD1 & COD2). cbn [c_q c_n] in COD1, COD2.
    clear R13.
    zrung [0x925b4].

    replace (6341952 + fi) with (6341952 + fi + 0) by (clear; lia).
    replace (6341952 + cout) with (6341952 + cout + 0) by (clear; lia).
    replace (Z_to_bv 64 c) with (Z_to_bv 64 (c - 0)) by (f_equal; clear; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (sh0_mu _ _ _ _ _ SHO MU DJO) as SHOc;
      callqd (m_loop_o RNG FR fc (Datatypes.S (Z.to_nat c)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mc mc osz cout fi c 0 fo) dropping OUT end.
    all: lazymatch goal with
         | |- evtF _ _ _ _ => idtac
         | |- munch _ _ _ => apply munch_refl
         | |- wmono _ _ _ => apply wmono_refl
         | |- mem_inv _ _ => eassumption
         | |- f8arr _ _ _ _ _ => exact OUT
         | |- shadow_bytes _ _ _ _ => exact SHOc
         | |- rng _ 6341952 _ => exact ROB
         | |- rng _ _ _ => exact ROBS
         | |- _ => clear - HFI HC HCL COUT0 COUTN OSZ LEN16; gcbn; lia
         end.

    lazymatch goal with PCX : f8arr bsegs _ 6341952 _ ?fx, PO : forall i : Z, 0 <= ?fx i < 256 |- _ =>
      assert (ARR' : inf_arr_ok (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) wf fx) by (split; [exact (proj1 ARR)| intros i _; apply PO]) end.
    zrung [0x92650].
    replace (6341952 + cout + c) with (6341952 + (cout + c)) in * by (clear; lia).
    replace (osz - cout - c) with (osz - (cout + c)) in * by (clear; lia).
    zs. zbr0 KLEN.
    -
      zrung [0x8e5ec].
      destruct (sinv_upd _ _ lf cf LEN c (len - c) SI (or_introl eq_refl) ltac:(clear - HC; lia) ltac:(clear - HCL; gcbn; lia) ltac:(clear - HC; lia) ltac:(clear - HC; gcbn; lia)
                  (or_intror eq_refl)) as (SI2 & ME2).
      unfold st_upd in SI2, ME2. st_norm SI2. st_norm ME2.
      lazymatch goal with PCX : f8arr bsegs _ 6341952 _ ?fx |- _ =>
        eapply (KD (IST LEN last flags cin (cout + c) hold bits out ret (len - c) offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fx);
          [exact SI2| exact ME2| exact ARR'| change LEN with 16200; inf_vis_close| inf_hid_close] end.
    -
      zrung [0x8e5ec].
      destruct (sinv_upd _ _ lf cf MATCH c (len - c) SI (or_introl eq_refl) ltac:(clear - HC; lia) ltac:(clear - HCL; gcbn; lia) ltac:(clear - HC; lia) ltac:(clear - HC; gcbn; lia)
                  ltac:(left; split; [reflexivity| split; [reflexivity| clear - KLEN HC R15; lia]])) as (SI2 & ME2).
      unfold st_upd in SI2, ME2. st_norm SI2. st_norm ME2.
      lazymatch goal with PCX : f8arr bsegs _ 6341952 _ ?fx |- _ =>
        eapply (KD (IST MATCH last flags cin (cout + c) hold bits out ret (len - c) offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fx);
          [exact SI2| exact ME2| exact ARR'| change MATCH with 16204; inf_vis_close| inf_hid_close] end.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.

  Lemma m_go_w : forall (cx : ictx) (ly : ilay) (st : ist) (lf cf wf fo : Z -> Z) (v0 v8 v16 v24 v240 v328 j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (wi c : Z) (x5 x6 x10 x11 x12 x16 x17 x19 x21 x22 x23 x26 x29 x30 x31 : word) (m : amem),
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = MATCH -> sinv cx st lf cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 v8 v16 v24 v240 v328 (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3)) j544 j552 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m -> HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    c_w cx <> 0 -> 0 <= wi -> wi + c <= 32768 ->
    1 <= c <= t_length st -> c <= c_osz cx - t_cout st ->
    evtF bsegs RNG POST (M_G cx ly st (c_w cx + wi) c x5 x6 x10 x11 x12 x16 x17 x19 x21 x22 x23 x26 x29 x30 x31 m).
  Proof.
    intros until m. intros CTX PAYR PLEN MODE SI ARR VIS HID KA WNZ HWI0 HWI1 HC HCL.
    pose proof KA as (KD & KB & KL & KLV).
    destruct (sinv_match_facts _ _ _ _ SI MODE) as (LEN1 & LEN16 & OFF).
    pose proof (proj1 SI) as RN1. unfold IDefs.RNG in RN1. destruct RN1 as (_ & _ & COUT0 & COUTN & _).
    pose proof HID as (AHW & _ & _ & _ & WINH & _). destruct (WINH WNZ) as (SHW & FW).
    pose proof CTX as (_ & _ & (ps & HPS & _) & (FuW & HFUW & ZSEW & _) & _).
    assert (WFACTS : 6675648 <= c_w cx /\ c_w cx + 32768 <= 140737488355328 /\ c_w cx mod 8 = 0 /\ rng RNG (c_w cx) 32768 /\ rng RNG (Z.shiftr (c_w cx) 3 + 2147450880) 4096
                     /\ (c_w cx + 32768 <= c_p cx \/ c_p cx + 7176 <= c_w cx) /\ c_w cx + 32768 <= ATOP).
    { destruct CTX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & WDC & _).
      destruct WDC as [W0E|(W16 & WAB & (pw & HPW) & RW & RWS)]; [exfalso; exact (WNZ W0E)|].
      pose proof (ablk_lin _ _ WAB) as (WB1 & _ & WB3 & WB4). unfold AIMG_HI in WB1. change (2 ^ 47) with 140737488355328 in WB4.
      pose proof (AI_blocks_disjoint AI _ _ _ _ _ (HB pw (c_w cx) 32768) (HB ps (c_p cx) 7176) AHW HPW HPS ltac:(intros Y; inversion Y)) as DWS. cbn [ab_addr ab_size] in DWS.
      split; [lia|]. split; [lia|]. split; [clear - W16; Z.div_mod_to_equations; lia|]. split; [exact RW|]. split; [exact RWS|]. split; [exact DWS| exact WB3]. }
    destruct WFACTS as (WLO & WHI & W8 & RW & RWS & DWS & WTOP).
    assert (CWS : exists cW : Z, 0 <= cW <= 1 /\ c_w cx + 32768 <= c_p cx + cW * 2 ^ 48 /\ c_p cx + 7176 <= c_w cx + (1 - cW) * 2 ^ 48).
    { destruct CTX as (_ & SBW & _). pose proof (ablk_lin _ _ SBW) as (_ & SW0 & _ & SW4). change (2 ^ 47) with 140737488355328 in SW4.
      destruct DWS as [DW|DW]; [exists 0| exists 1]; lia. }
    destruct CWS as (cW & CW0 & CW1 & CW2). clear DWS.
    unfold M_G. inf_arm_open. subst mode.
    destruct (pay_out_sep _ _ _ _ _ CTX0) as (cOD & COD0 & COD1 & COD2). cbn [c_q c_n] in COD1, COD2.
    clear R13.
    assert (DJW : disjoint_from [(lo, SPA + 568); (Zs, Zs + 112); (S, S + 7176); (6341952, 6341952 + osz)] (Z.shiftr Wd 3 + 2147450880) (Z.shiftr Wd 3 + 2147450880 + 4096 - (Z.shiftr Wd 3 + 2147450880))).
    { cbn [disjoint_from]. rewrite !Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 3) with 8.
      clear - WLO WHI LOC ZSE BU0 BU1 BU2 BS0 BS1 BS2 OSZ. pose proof atop_range. Z.div_mod_to_equations. lia. }
    zrung [0x925b4].
    replace (Wd + wi) with (Wd + wi + 0) by (clear; lia).
    replace (6341952 + cout) with (6341952 + cout + 0) by (clear; lia).
    replace (Z_to_bv 64 c) with (Z_to_bv 64 (c - 0)) by (f_equal; clear; lia).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (sh0_mu _ _ _ _ _ SHO MU DJO) as SHOc; pose proof (sh0_mu _ _ _ _ _ SHW MU DJW) as SHWc;
      callqd (m_loop_w RNG FR fc (Datatypes.S (Z.to_nat c)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mc mc osz cout Wd wi c 0 fo fw) dropping OUT end.
    all: lazymatch goal with
         | |- evtF _ _ _ _ => idtac
         | |- munch _ _ _ => apply munch_refl
         | |- wmono _ _ _ => apply wmono_refl
         | |- mem_inv _ _ => eassumption
         | |- f8arr _ _ 6341952 _ _ => exact OUT
         | H : f8arr _ _ ?A ?n ?f |- f8arr _ _ ?A ?n ?f => exact H
         | |- f8arr _ _ _ _ _ => eassumption
         | |- shadow_bytes _ 2148243624 _ _ => exact SHOc
         | |- shadow_bytes _ _ _ _ => exact SHWc
         | |- rng _ 6341952 _ => exact ROB
         | |- rng _ 2148243624 _ => exact ROBS
         | |- rng _ (Z.shiftr _ _ + _) _ => exact RWS
         | |- rng _ _ _ => exact RW
         | |- _ mod 8 = 0 => exact W8
         | |- _ => clear - HWI0 HWI1 HC HCL COUT0 COUTN OSZ LEN16 WLO WHI; gcbn; lia
         end.

    lazymatch goal with PCX : f8arr bsegs _ 6341952 _ ?fx, PO : forall i : Z, 0 <= ?fx i < 256 |- _ =>
      assert (ARR' : inf_arr_ok (ICX u S D n 6341952 osz Wd cin0 cout0 W0 K0 zc) wf fx) by (split; [exact (proj1 ARR)| intros i _; apply PO]) end.
    zrung [0x92650].
    replace (6341952 + cout + c) with (6341952 + (cout + c)) in * by (clear; lia).
    replace (osz - cout - c) with (osz - (cout + c)) in * by (clear; lia).
    zs. zbr0 KLEN.
    -
      zrung [0x8e5ec].
      destruct (sinv_upd _ _ lf cf LEN c (len - c) SI (or_introl eq_refl) ltac:(clear - HC; lia) ltac:(clear - HCL; gcbn; lia) ltac:(clear - HC; lia) ltac:(clear - HC; gcbn; lia)
                  (or_intror eq_refl)) as (SI2 & ME2).
      unfold st_upd in SI2, ME2. st_norm SI2. st_norm ME2.
      lazymatch goal with PCX : f8arr bsegs _ 6341952 _ ?fx |- _ =>
        eapply (KD (IST LEN last flags cin (cout + c) hold bits out ret (len - c) offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fx);
          [exact SI2| exact ME2| exact ARR'| change LEN with 16200; inf_vis_close| inf_hid_close] end.
    -
      zrung [0x8e5ec].
      destruct (sinv_upd _ _ lf cf MATCH c (len - c) SI (or_introl eq_refl) ltac:(clear - HC; lia) ltac:(clear - HCL; gcbn; lia) ltac:(clear - HC; lia) ltac:(clear - HC; gcbn; lia)
                  ltac:(left; split; [reflexivity| split; [reflexivity| clear - KLEN HC R15; lia]])) as (SI2 & ME2).
      unfold st_upd in SI2, ME2. st_norm SI2. st_norm ME2.
      lazymatch goal with PCX : f8arr bsegs _ 6341952 _ ?fx |- _ =>
        eapply (KD (IST MATCH last flags cin (cout + c) hold bits out ret (len - c) offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fx);
          [exact SI2| exact ME2| exact ARR'| change MATCH with 16204; inf_vis_close| inf_hid_close] end.
    (* v24 is a vestige binder at 1.4 (InfBBase's inf_locals no longer holds it), so eapply leaves
       it as a shelved word; any value does (as the ASan text does for v240) *)
    Unshelve. all: exact (Z_to_bv 64 0).
  Qed.
End S.
End CANSEC1.
