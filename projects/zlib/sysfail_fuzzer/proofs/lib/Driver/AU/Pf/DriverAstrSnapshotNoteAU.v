(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SnapshotContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrSnapshotFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SnapshotWalkAU ObjectNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCompareAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslPrimD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSSAU ASpCloseSAU A_minvA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

Module O := ObjectNoteAU.ObjOutgoing96.
Section Notes.
Context {rc : runConstT}.
Definition regs F SPE sp := SnapshotWalkAU.snap_regs sp (ac_gp F) SPE (ac_sp F) SHB (shadow_of (ac_fr F)) (V_A F).
Definition post F SPE slots sv m sp ra idx row extra (line : list Z) (d : DS) RNG
    (r : unit * DS) (st : PStateA) (R : ExecF.footprint) (ms : machine_state) : Prop :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) RNG R /\ snd r = SAU_VNoteSite.vnote_dSAU false line d /\
  exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m',
    ms = MS (regs F SPE sp ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 idx row extra t3 t4 t5 t6) fr (ret_pc ra) fc None m' (seg_rom psegsAUS)
    /\ frm0 fc /\ MemInvA DriverAstrRepAU.rep HP AI F R (snd r) st m' /\ sprivSAU F SPE slots sv m'
    /\ presFA AI F (winFSAU F SPE) m m'.
Lemma note F K SPE RNG (d : DS) st c m slots sv sp A fmt args line stw
    ra x5 x6 x7 x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31 FR fc :
  spctx_okSAU F K SPE -> fpA F RNG -> MemInvAc DriverAstrRepAU.rep HP AI F RNG d st m c -> sprivSAU F SPE slots sv m ->
  ac_sp F - 16 <= sp <= ac_sp F -> sp mod 16 = 0 -> zlength stw <= 2 -> bytes_at psegsAUS m sp (u64s stw) ->
  SAU_VNoteSite.vnote_fmtSAU A fmt = true -> SAU_VNoteSite.vnote_argsSAU ([x12;x13;x14;x15;x16;x17] ++ stw) args ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_lines.renders fmt args line -> SAU_VNoteSite.PL.fp_calls (length fmt) fmt args = [] ->
  1 <= zlength line <= 239 -> Forall (fun ch => 0 <= ch < 256) line -> d_out_bytes d + 239 < 2^63 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (DslPrimD.dsl_vnote psa_so set_so_psa DslZlib.Lz line d) st
    (post F SPE slots sv m sp ra idx row extra line d RNG)
    (MS (regs F SPE sp ra x5 x6 x7 (wz (V_A F)) (wz A) x12 x13 x14 x15 x16 x17 idx row extra x28 x29 x30 x31)
        FR (wz SAU_DSL_VNOTE) fc None m (seg_rom psegsAUS)).
Proof.
  intros SP FP MC SPR depth align argc bytes fmt_ok args_ok render calls len chars room fr0.
  close_ctxSAU F K SPE SP.
  pose proof MC as Parts. apply MemInvAc_iff in Parts. destruct Parts as (la & lbl & err & Parts).
  pose proof Parts as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST & _ & _ & SZ & SW & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA at 1. eapply SysStepF.implF_epost_evtF.
  - eapply (DriverAstrCompareAU.note (O.run_ctxSAU F) RNG d st m c fmt line args A sp stw);
      try exact (O.run_ctx_siteSAU F K SPE SP); try exact (O.fpA_runSAU F K SPE RNG SP FP);
      try exact (O.minvc_to_runSAU DriverAstrRepAU.rep HP AI F K SPE slots sv RNG d st m c SP SPR MC); try assumption.
    + destruct SMF3 as (p & q & H & _ & _ & Hn & _). exists p; auto.
    + cbn [O.run_ctxSAU ac_sp]. lia.
    + cbn [O.run_ctxSAU ac_sp]. lia.
  - intros [[[] d'] st'] R' ms' P. cbn [fst snd] in P |- *.
    destruct P as (keep & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr' & fc' & m' & -> & fctl & ED & MI & PR & MU & WM & FIX).
    cbn [snd] in ED, MI.
    pose proof (O.minvc_from_runSAU DriverAstrRepAU.rep HP AI F K SPE R' d' st' m m' _ sp SP (proj2 depth) ST SZ SW MU WM MI) as MC'.
    pose proof (O.presFA_from_runSAU AI F K SPE m m' sp SP (proj2 depth) PR MU WM FIX) as frame.
    apply ExecF.evtF_done. split; [exact keep|]. split; [exact ED|].
    exists t0,t1,t2,a0,a1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr',fc',m'.
    split; [reflexivity|]. split; [exact fctl|]. split; [eexists; exact MC'|].
    split; [exact (sprivSAU_presFA AI F K SPE (winVA F) slots sv m m' SP SPR frame (win_privSAU_winVA F K SPE SP))|].
    eapply presFA_weaken; [exact frame|]. intros. eapply winVA_winFSAU; eassumption.
Qed.
End Notes.
