(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_runsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require CompareNotesA A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ASpKitFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA ASpCloseSA A_minvA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

Module O := A_runsiteSA.
Section Notes.
Context {rc : runConstT}.
Definition regs := SA_V2_SUB0_walk.sregsSA.
Definition post F SPE frame slots sv m sp ra trunc idx row empty (line : list Z) (d : DS) RNG
    (r : unit * DS) (st : PStateA) (R : ExecF.footprint) (ms : machine_state) : Prop :=
  AFpZone.fpk (ac_L F) RNG R /\ snd r = A_nsiteS.vnote_dA false line d /\
  exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m',
    ms = MS (regs F SPE sp ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 trunc idx row empty t3 t4 t5 t6) fr (ret_pc ra) fc None m' (seg_rom psegsAS)
    /\ frm0 fc /\ MemInvA LR HP AI F R (snd r) st m' /\ sprivSA F SPE frame slots sv m'
    /\ presFA AI F (winFSA F SPE) m m'.
Lemma note F K SPE RNG (d : DS) st c m frame slots sv sp A fmt args line stw
    ra x5 x6 x7 x12 x13 x14 x15 x16 x17 trunc idx row empty x28 x29 x30 x31 FR fc :
  spctx_okSA F K SPE -> fpA F RNG -> MemInvAc LR HP AI F RNG d st m c -> sprivSA F SPE frame slots sv m ->
  ac_sp F - 16 <= sp <= ac_sp F -> sp mod 16 = 0 -> zlength stw <= 2 -> bytes_at psegsAS m sp (u64s stw) ->
  A_nsiteS.fmt_staticA A fmt = true -> A_nsiteS.args_staticA ([x12;x13;x14;x15;x16;x17] ++ stw) args ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line -> A_nsiteS.PL.fp_calls (length fmt) fmt args = [] ->
  1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line -> d_out_bytes d + 239 < 2^63 -> frm0 fc ->
  ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (post F SPE frame slots sv m sp ra trunc idx row empty line d RNG)
    (MS (regs F SPE sp ra x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 trunc idx row empty x28 x29 x30 x31)
        FR (wz SA_DSL_VNOTE) fc None m (seg_rom psegsAS)).
Proof.
  intros SP FP MC SPR depth align argc bytes fmt_ok args_ok render calls len chars room fr0.
  pose proof (proj1 SP) as AO. close_ctxSA F K SPE SP.
  pose proof MC as Parts. apply MemInvAc_iff in Parts. destruct Parts as (la & lbl & err & Parts).
  pose proof Parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & SW & _).
  unfold ImplA.implMDA at 1. eapply SysStepF.implF_epost_evtF.
  - eapply (CompareNotesA.note (O.run_ctxSA F) RNG d st m c fmt line args A sp stw);
      try exact (O.run_ctx_siteSA F K SPE SP); try exact (O.fpA_runSA F K SPE RNG SP FP);
      try exact (O.minvc_to_runSA LR HP AI F K SPE frame slots sv RNG d st m c SP SPR MC); try assumption.
    + destruct SMF3 as (p & q & H & _ & _ & Hn & _). exists p; auto.
    + cbn [O.run_ctxSA ac_sp]; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia.
    + cbn [O.run_ctxSA ac_sp]; unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A; lia.
  - intros [[[] d'] st'] R' ms' P. cbn [fst snd] in P |- *.
    destruct P as (keep & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & fctl & ED & MI & PR & MU & WM & FIX).
    cbn [snd] in ED, MI.
    pose proof (O.minvc_from_runSA LR HP AI F K SPE R' d' st' m m' _ sp SP (proj2 depth) ST SZ SW MU WM MI) as MC'.
    pose proof (O.presFA_from_runSA AI F K SPE m m' sp SP (proj2 depth) PR MU WM FIX) as kept.
    apply ExecF.evtF_done. split; [exact keep|]. split; [exact ED|].
    exists t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr',fc',m'.
    split; [reflexivity|]. split; [exact fctl|]. split; [eexists; exact MC'|].
    split; [exact (sprivSA_presFA AI F K SPE (winVA F) frame slots sv m m' SP SPR kept (win_privSA_winVA F K SPE SP))|].
    eapply presFA_weaken; [exact kept|]. intros. eapply winVA_winFSA; eassumption.
Qed.
End Notes.
