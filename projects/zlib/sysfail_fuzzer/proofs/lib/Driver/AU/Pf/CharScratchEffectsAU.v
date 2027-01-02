(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA GzZeroLiftF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require A.ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzOpenSAU GzCallInstSAU GzCallAU GzDpostMonoAU GzDpostSeqAU
  GzPostFoldAU GzKeepTransAU GzFpKeepSAU GzCallInstFkSAU GzRclientInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A44_write_pre.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteFrameAU PublicWriteModelAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharEffectsAU.
Import ListNotations.
Local Open Scope Z_scope.
Section Effects.
  Context {rc:runConstT}.
  #[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Abbreviation post := (@GzOpenSAU.cpostA rc (GzCallInstSAU.gzc_AHEAPA AI) (GzCallInstSAU.gzc_apresA AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA
    GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).
  #[local] Abbreviation fp d bs p g := (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) bs) p g).

  Lemma stored resv D T sp tp L R R1 LB bs bs1 FK p g g1 d d1 lo B m mm mw st1 ra fc addr :
    let X:=fp d bs p g in let changed:=fun a=>X a \/ a=addr in
    CharEffectsAU.effects D sp tp L R LB bs FK p g d lo m st1 d1 mm bs1 fc B R1 g1 ->
    write_prekit44 AI resv D T L R1 mw st1 d1 LB bs1 FK ra sp tp fc lo B ->
    wmono psegsAUS mm mw -> munch [(addr,addr+1)] mm mw ->
    CharEffectsAU.effects_at changed D sp tp L R LB bs FK g d lo m st1 d1 mw bs1 fc B R1 g1.
  Proof.
    intros X changed (CP & BK & LK & TICK & SELF & NEW)
      [(HE & LR & ND & RX & _ & SYS & ERR & SCH & _ & MI & RT & GL & SZ & SW & _) _] WM MU.
    destruct CP as [(PK & _ & _ & _ & _ & _ & AP & _ & _ & _ & KEEP & _) REST].
    pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ SYS) as (SC & ST & _).
    pose proof (GzCallInstSAU.gzc_errno_cell_lawA _ _ _ _ _ ERR) as EC.
    split.
    - split;[|exact REST]. split;[exact PK|]. split;[exact MI|]. split;[exact ST|].
      split;[exact RX|]. split;[exact HE|]. split;[exact LR|]. split.
      + intros a range client untouched. destruct (AP a range client) as [EQ WR].
        { intros [hit|sys];apply untouched;[left;now left|now right]. }
        split;[rewrite <- EQ;apply MU;rewrite wa_unsigned by lia;cbn [outside fst snd];
          assert (a<>addr) by (intro E;apply untouched;left;right;exact E);intuition lia|intro ok;apply WM,WR,ok].
      + split;[exact SC|]. split;[exact EC|]. split;[exact SCH|]. split.
        * intros k member. destruct (KEEP k member) as [now|gone];[now left|right;intros a inside;left;exact (gone a inside)].
        * exact (conj RT (conj GL (conj SZ SW))).
    - split.
      + intros id e was. destruct (BK id e was) as [still|gone];[now left|right].
        intros k member key a inside;left;exact (gone k member key a inside).
      + exact (conj LK (conj TICK (conj SELF NEW))).
  Qed.

  Lemma retained (m mw:word->option BvBase.byte) addr (P:Z->Prop) :
    munch [(addr,addr+1)] m mw -> wmono psegsAUS m mw -> DrvAgree.magree psegsAUS (fun a=>P a /\ a<>addr) m mw.
  Proof.
    intros MU WM a range [_ diff]. split;[apply MU;rewrite wa_unsigned by lia;cbn [outside fst snd];intuition lia|apply WM].
  Qed.
End Effects.
