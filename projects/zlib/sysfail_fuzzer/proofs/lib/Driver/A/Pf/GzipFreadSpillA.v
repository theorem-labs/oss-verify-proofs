(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Image Arr RunConst Frame Cells Mem Tac Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmSpillKitSA ArmFrameKitSA ASpKitSA ASpCloseSA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_fcell.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes AInstanceFSA.
Import ListNotations.
Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AInstanceFSA.AI_SA.
Definition ctx {rc:runConstT} F FB (sv:list word) := actx_okA F /\ ac_sp F=ac_s1 F+SA_DS_FRAME /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) /\ length sv=13%nat.
Definition state {rc:runConstT} F FB R (d:DS) s m c sv :=
 fpA F R /\ MemInvAc librep hp AI (arm_ctxA F FB) R d s m c /\ (exists lo mid,dframeA F FB lo mid sv m) /\ dfkA FB m.
Section Slots.
  Context {rc:runConstT}.
  Lemma bounds F R off : actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> fpA F R -> 0<=off<=80 ->
    0<=ac_s1 F<2^47 /\ ac_s1 F mod 8=0 /\ ExecF.rng R (ac_s1 F+off) 8 /\ ac_s1 F+off+8<=2^47.
  Proof.
    intros (align & low & depth & hi & ceil & _ & _ & bound & _) top (fp & _) ofs.
    pose proof (@ATOP_lo rc). unfold SA_DS_FRAME,ARM_STACK_A,ATOP_MIN in *. split;[lia|].
    split;[Z.div_mod_to_equations;lia|]. split;[eapply ExecF.rng_sub';[exact fp|lia]|lia].
  Qed.
  Lemma cell F FB RNG (d:DS) s m c sv off :
    ctx F FB sv -> state F FB RNG d s m c sv -> 0<=off<=80 ->
    0<=ac_s1 F<2^47 /\ ac_s1 F mod 8=0 /\ mem_inv psegsAS m /\
    wr_at psegsAS m (ac_s1 F+off) 8 /\ ExecF.rng RNG (ac_s1 F+off) 8 /\
    exists old, rw_cells psegsAS m (ac_s1 F+off) [C8 old].
  Proof.
    intros (OK & SP & BK & LEN) ((FS & _) & MC & DF & DK) O.
    apply MemInvAc_iff in MC. destruct MC as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _).
    change (stk psegsAS m (ac_lo F) (ac_sp F)) in ST.
    pose proof OK as (A32 & LO & ROOM & AB & HI & _ & _ & ATOPF & _). pose proof (@ATOP_lo rc) as AL.
    unfold SA_DS_FRAME,ARM_STACK_A,ATOP_MIN in *. destruct (FreeFrameBand.stack_bytes psegsAS m _ _ (ac_s1 F+off) 8 ST ltac:(lia) ltac:(lia)) as (bs & C).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.c8_of_CB _ _ _ C) as (old & CW & _).
    split;[lia|]. split;[Z.div_mod_to_equations;lia|]. split;[exact MI|]. split;[exact (proj2 CW)|].
    split;[eapply ExecF.rng_sub';[exact FS|lia]|exists old;exact CW].
  Qed.
  Lemma store F FB RNG (d:DS) s m c sv off v :
    ctx F FB sv -> state F FB RNG d s m c sv -> 0<=off<=80 ->
    let a:=ac_s1 F+off in let mx:=write_to_mem m (wa a) (le8 v) in
    state F FB RNG d s mx c sv /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m mx /\
    rw_cells psegsAS mx a [C8 v] /\ munch [(a,a+8)] m mx /\ wmono psegsAS m mx.
  Proof.
    intros CTX ST OFS. cbv zeta. set (a:=ac_s1 F+off). set (mx:=write_to_mem m (wa a) (le8 v)).
    destruct (cell F FB RNG d s m c sv off CTX ST OFS) as (R & AL8 & MI & WR & RG & old & OC).
    destruct CTX as (OK & ESP & BK & LEN). destruct ST as (FP & MC & (lo & mid & DF) & DK).
    fold a in OC,WR,RG. pose proof WR as (L & H & _).
    assert (MU:munch [(a,a+8)] m mx).
    { apply munch_write;[apply munch_refl|lia|rewrite length_le8;lia|rewrite length_le8;left;split;lia]. }
    assert (WM:wmono psegsAS m mx) by (apply wmono_write,wmono_refl).
    pose proof (rw_cells_write psegsAS m a [C8 old] 0 (C8 old) (C8 v) OC eq_refl eq_refl I) as C.
    rewrite Z.add_0_r in C. change (rw_cells psegsAS mx a [C8 v]) in C.
    assert (MI':mem_inv psegsAS mx).
    { apply (mem_inv_store_cbytes psegsAS m (wa a) (C8 v));[exact MI|exact I|].
      pose proof (wr_at_store_ok psegsAS m a 8 0 8 WR ltac:(lia) ltac:(lia)) as W. rewrite Z.add_0_r in W. exact W. }
    pose proof OK as (_ & _ & room & _). unfold ARM_STACK_A,SA_DS_FRAME in *.
    assert (site:actx_siteA (arm_ctxA F FB)) by exact (proj1 (ArmFrameKitSA.arm_site_ofSA F FB OK BK)).
    assert (lower:ac_lo (arm_ctxA F FB)+4096<=a) by (change (ac_lo F+4096<=a);unfold a;lia).
    assert (upper:a+8<=ac_sp (arm_ctxA F FB)) by (change (a+8<=ac_sp F);unfold a;lia).
    pose proof (SA_A29_fcell.minv_fcell29 librep hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) (arm_ctxA F FB) RNG d s m mx c a v site MC lower upper MU WM MI' C) as MC'.
    assert (DK':dfkA FB mx) by (eapply (SA_A29_fcell.dfk_fcell29 F FB m mx a);try eassumption;unfold a;lia).
    destruct (proj1 (MemInvAc_iff librep hp AI _ _ _ _ _ _) MC') as (LA & LBL & er & MO).
    pose proof MO as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST' & _).
    change (stk psegsAS mx (ac_lo F) (ac_sp F)) in ST'.
    destruct (FreeFrameBand.stack_bytes psegsAS mx (ac_lo F) (ac_sp F) (ac_s1 F) 88 ST' ltac:(lia) ltac:(lia)) as (lo' & low).
    assert (frame':dframeA F FB lo' mid sv mx).
    { eapply ArmSpillKitSA.dframeA_respillSA;[exact DF|exact MU| |exact low].
      cbn [disjoint_from]. split;[right;unfold a;lia|exact I]. }
    split;[exact (conj FP (conj MC' (conj (ex_intro _ lo' (ex_intro _ mid frame')) DK')))|].
    split;[|exact (conj C (conj MU WM))].
    destruct (proj1 (MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (la & lb & err & original).
    pose proof original as (_ & _ & _ & _ & _ & heap & _).
    assert (warm:ASpKitSA.win_vs (arm_ctxA F FB) (ac_lo (arm_ctxA F FB)+4096) [(a,a+8)]).
    { constructor;[right;cbn [fst snd];exact (conj lower upper)|constructor]. }
    eapply ArmFrameKitSA.presFA_weakenSA;[intros x client;right;exact client|].
    eapply (presF_armA AI (arm_ctxA F FB) RNG s la lb m mx _ [] heap site MU WM);
      [apply ASpCloseSA.warmA_of_vsSA with (LOW:=ac_lo (arm_ctxA F FB)+4096);[exact warm|lia]|intros iv []].
  Qed.
End Slots.
