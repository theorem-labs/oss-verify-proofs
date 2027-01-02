(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_clfill.v, SHA-256
   f6795d9ae2736fa8b5f171754651930be798c027a2ff0e1d1acf3f813e177045; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/InfA_clfill.v, SHA-256
   541fc83082f53e4b9cc1b59312c8a43d40c82b7ebbb659f1211b9961134e6c93; with the module paths and addresses of this target.
   *)
(* inflate_state arrays at their 1.4 offsets (lens 168, work 808, codes 1384, sane 7160; 1.3.1: 152, 792, 1368, 7144) *)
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
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg
  Stdio_kitAndRtCells.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABase.

Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore_general.
Import KitCore_general.ABase AsanStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AShadow U2AKit
  U2AArrAnd3More U2AObj U2GlueAndU2Client U2ABlobAndU2AStore U2IfaceAnd2More InfABase InfAKit InfAGlue InfATables
  InfPure_entryAnd3More InfPure_type InfPure_w7 InfPure_w7e InfAGlue_w7b Inf_uwAnd6More InfA_w7tab InfA_w7pull
  InfPure_table InfPure_codelensAnd2More InfA_w6kit InfGlueEAnd3More Inf_clbase2AndInf_clbase InfA_clregAndInfA_cld1.
Import U2AShadow U2AKit U2AArrAnd3More.U2AArr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.U2AObj
  U2GlueAndU2Client.U2AClient U2ABlobAndU2AStore.U2AStore U2IfaceAnd2More.U2AIface InfABase InfAKit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfAGlue
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfATables
  InfPure_entryAnd3More.InfPure
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_type InfPure_w7
  InfPure_entryAnd3More.InfPure_w7d InfPure_w7e U2AArrAnd3More.InfAGlue_w7 InfAGlue_w7b Inf_uwAnd6More.InfA_w7base
  InfA_w7tab InfA_w7pull
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfPure_table
  InfPure_codelensAnd2More.InfPure_lenlens InfPure_codelensAnd2More.InfPure_codelens
  InfPure_codelensAnd2More.InfPure_codelens2 Inf_uwAnd6More.InfA_w6base
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A.InfA_w6kit
  InfGlueEAnd3More.InfA_cldone_base Inf_clbase2AndInf_clbase.InfA_clbase Inf_clbase2AndInf_clbase.InfA_clbase2
  InfA_clregAndInfA_cld1.InfA_clreg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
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
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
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
  Notation VIS cx ly st lf cf wf fo v0 v8 v16 v240 v504 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m :=
    (inf_vis cx ly st lf cf wf fo payload v0 v8 v16 v240 v504 vnext j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m).
  Notation HIDm cx ly m := (inf_hid cx ly AI L RNG stA LB LBc m0 fw saved fk fksh m).
  Notation CLN cx ly N := (clnext_stmt cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N).
  Notation CLK cx ly N := (clchk_stmt cx ly AI L RNG stA LB gp tp FR fc POST LBc m0 payload fw saved fk fksh N).

  (* the fill loop head, in InfA_clbase's 1.4 homes; lens comes from frame slot 400 each round (ld t1,400(s1)), not from
     a register *)
  Definition CLFILL_MS (cx : ictx) (ly : ilay) (st : ist) (ci H B k c rl : Z) (x6 x11 x22 x23 x28 x29 : word) (m : amem) : machine_state :=
    (MS (mkR (Z_to_bv 64 (c_p cx + 8)) (Z_to_bv 64 (l_SPA ly)) gp tp (Z_to_bv 64 (2 ^ t_lb st - 1)) x6 (Z_to_bv 64 rl) (Z_to_bv 64 (l_SP ly)) (Z_to_bv 64 (l_SPA ly))
             (Z_to_bv 64 (l_F0 ly)) x11 (Z_to_bv 64 (t_nlen st)) (Z_to_bv 64 c) (Z_to_bv 64 (Z.shiftr (c_p cx + 156) 3 + 2147450880)) (Z_to_bv 64 (t_nlen st + t_ndist st)) (Z_to_bv 64 (c_p cx + 1384))
             (Z_to_bv 64 k)
             (Z_to_bv 64 (l_Zs ly)) (Z_to_bv 64 B) (Z_to_bv 64 H) (Z_to_bv 64 2147450880)
             x22 x23 (Z_to_bv 64 (Z.shiftr (l_F0 ly) 3 + 2147450880)) (Z_to_bv 64 (l_F0 ly))
             (Z_to_bv 64 (Z.shiftr (c_p cx + 152) 3 + 2147450880)) (Z_to_bv 64 (c_n cx - ci)) x28 x29 (Z_to_bv 64 (Z.shiftr (c_p cx + 8) 3 + 2147450880)) (Z_to_bv 64 (c_p cx + 108)))
        FR (Z_to_bv 64 0x8f8bc) fc None m (seg_rom asegs)).

  Lemma cl_fill : forall (C N : nat) (cx : ictx) (ly : ilay) (st : ist) (lf0 lf cf wf fo : Z -> Z)
      (v0 v240 j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad : word)
      (x6 x11 x22 x23 x28 x29 : word) (m : amem) (ci H B k c rl : Z),
    CLN cx ly N ->
    (Z.to_nat (t_nlen st + t_ndist st - t_shave st) <= S N)%nat ->
    inf_ctx cx ly AI RNG LB -> Forall (fun c => 0 <= c < 256) payload -> Z.of_nat (length payload) = c_n cx ->
    t_mode st = CODELENS -> sinv cx st lf0 cf -> inf_arr_ok cx wf fo ->
    VIS cx ly st lf cf wf fo v0 (Z_to_bv 64 (c_osz cx - t_cout st)) (Z_to_bv 64 (Z.shiftr (c_p cx + 108) 3))
        v240 (Z_to_bv 64 (Z.shiftr (c_p cx + 148) 3 + 2147450880)) (Z_to_bv 64 (c_q cx + ci)) j512 j520 zni zai zti zno zao zto zmsg zopq zdt zadl zres zp1 zp2 zp3 havedict dmax check total shold sbits back was pad m ->
    HIDm cx ly m -> KALLB cx ly (meas cx st) ->
    buf_ok cx st ci H B -> 0 <= rl <= 15 ->
    (Z.to_nat c <= C)%nat -> 1 <= c -> t_shave st <= k -> k + c <= t_nlen st + t_ndist st ->
    (forall i, 0 <= i < 320 -> 0 <= lf i < 65536) -> (forall i, 0 <= i < k -> lf i <= 15) ->
    evtF asegs RNG POST (CLFILL_MS cx ly st ci H B k c rl x6 x11 x22 x23 x28 x29 m).
  Proof.
    induction C as [|C IH]; intros until rl; intros HNEXT HN CTX PAYR PLEN MODE SI ARR VIS HID KA BUF HLEN HC HC1 HK HKC RLF L15; [lia|].
    destruct (cl_facts _ _ _ _ SI MODE) as (NL1 & NL2 & ND1 & ND2 & SH0 & SH1 & _ & _ & _ & _ & _ & _ & _ & _ & _).
    unfold CLFILL_MS.
    revert IH HNEXT. inf_arm_open. intros IH HNEXT.
    match goal with HA : _ <= ATOP <= _ |- _ => rename HA into ATB end.
    eapply (cl_fill_a RNG POST) with (k := k); [clear - SH0 HK HKC HC1 NL2 ND2; lia|].
    zs. zs. (* ld t1,400(s1) (lens = S+168); add a1,t1,a1 *)
    pose proof (tab_sh0 m S 897 (S + 168 + 2 * k) SHS S8 ltac:(clear - SH0 HK HKC HC1 NL2 ND2; lia) ltac:(clear - S1; lia)) as RDS.
    pose proof (tab_sh_acc RNG S 897 (S + 168 + 2 * k) RSS S8 ltac:(clear - SH0 HK HKC HC1 NL2 ND2; lia) ltac:(clear - S1; lia)) as ACS.
    zs. zs. zs. zs.
    zs.
    assert (SOK : store_ok asegs m (Z_to_bv 64 (S + 168 + 2 * k)) 2 = true)
      by (eapply (f16arr_store_ok asegs m (S + 168) 320 lf k); [exact LENS| clear - SH0 HK HKC HC1 NL2 ND2; lia| reflexivity]).
    zstep.
    pose proof (f16arr_write asegs m (S + 168) 320 lf k (Z_to_bv 64 rl) rl LENS ltac:(clear - SH0 HK HKC HC1 NL2 ND2; lia) eq_refl) as LENS'.
    store_done.
    pose proof (lens_rng_upd lf k rl RLF ltac:(clear - HLEN; lia)) as RLF'.
    pose proof (lens15_upd lf k rl L15 ltac:(clear - HLEN; lia)) as L15'.
    zs. zs. zbr0 KC.
    -
      replace (c + -1) with (c - 1) by (clear; lia).
      eapply (IH N (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf0 (fupd lf k rl) cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ci H B (k + 1) (c - 1) rl);
        [exact HNEXT| exact HN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| inf_vis_close| inf_hid_close| exact KA| exact BUF| exact HLEN
        | clear - HC KC HC1; lia| clear - KC HC1; lia| clear - HK; gcbn; lia| clear - HKC; gcbn; lia| exact RLF'| exact L15'].
    -
      zs.
      lazymatch type of MU with munch _ _ ?mc =>
        pose proof (shadow_bytes_munch _ _ mc _ _ _ SHS MU DJS) as SHS1;
        pose proof (tab_sh0 mc S 897 (S + 156) SHS1 S8 ltac:(clear; lia) ltac:(clear - S1; lia)) as RDS4;
        pose proof (tab_sh_acc RNG S 897 (S + 156) RSS S8 ltac:(clear; lia) ltac:(clear - S1; lia)) as ACS4
      end.
      zs. zs. zs. zs. zs.
      destruct (sinv_clb _ _ lf0 cf ci H B (k + 1) (fupd lf k rl) SI MODE BUF ltac:(clear - SH0 HK; gcbn; lia) ltac:(clear - HKC KC HC1; gcbn; lia) RLF' L15') as (SI' & ME').
      unfold st_cl in SI', ME'. cbn [t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext] in SI', ME'.
      eapply (HNEXT (IST mode last flags ci cout H B out ret len offset extra lc dc lb db ncode nlen ndist (k + 1) nx whave wnext) (fupd lf k rl) cf wf fo);
        [clear - HN HK; gcbn; lia| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI'| exact ARR| inf_vis_close| inf_hid_close
        | eapply KALL_mono; [| exact KA]; exact ME'].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the free v0 / v16 VIS words *)
  Qed.
  Lemma cl_chk : forall (N : nat) (cx : ictx) (ly : ilay), CLN cx ly N -> CLK cx ly N.
  Proof.
    intros N cx ly HNEXT. unfold clchk_stmt, CLCHK_MS. intros until rl. intros HN HJN CTX PAYR PLEN MODE SI ARR VIS HID KA BUF HCP HRL.
    pose proof KA as (KD & KB & KL & KLV).
    destruct (cl_facts _ _ _ _ SI MODE) as (NL1 & NL2 & ND1 & ND2 & SH0 & SH1 & L15 & _ & _ & _ & _ & _ & _ & RLF & _).
    destruct (sinv_cl_bad _ _ _ _ ci H B SI MODE BUF) as (SIB & MEB).
    revert HNEXT. inf_arm_open. intros HNEXT.
    zs. zs. zbr0 KK.
    -
      eapply (cl_fill (Z.to_nat copy) N (ICX u S D n 6336512 osz Wd cin0 cout0 W0 K0 zc) (ILAY SP SPA Zs F0 lo)
                (IST mode last flags cin cout hold bits out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf lf cf wf fo
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ci H B shave copy rl);
        [exact HNEXT| exact HN| exact CTX0| exact PAYR| exact PLEN| exact MODE| exact SI| exact ARR| exact VISf| exact HID| exact KA| exact BUF| exact HRL
        | clear; lia| clear - HCP; lia| clear; gcbn; lia| clear - KK; gcbn; lia| exact RLF| exact L15].
    -
      zrunb [0x8e2dc].
      unfold bad_ofP, st_cl in SIB, MEB.
      cbn [t_mode t_last t_flags t_cin t_cout t_hold t_bits t_out t_ret t_length t_offset t_extra t_lc t_dc t_lb t_db t_ncode t_nlen t_ndist t_shave t_nx t_whave t_wnext] in SIB, MEB.
      eapply (KD (IST BAD last flags ci cout H B out ret len offset extra lc dc lb db ncode nlen ndist shave nx whave wnext) lf cf wf fo);
        [exact SIB| exact MEB| exact ARR| change BAD with 16209; inf_vis_close| inf_hid_close].
    Unshelve. all: try exact (Z_to_bv 64 0).   (* the v240 vestige binder *)
  Qed.
End S.
End CANSEC1.
