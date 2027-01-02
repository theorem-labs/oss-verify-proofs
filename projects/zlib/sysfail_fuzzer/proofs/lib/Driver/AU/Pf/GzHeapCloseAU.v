(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState GzBoundS SysAbsentOk AstrOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU SchedRepSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Stdio_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzArmCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzArmCallFsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
Local Notation footprint := ExecF.footprint.
Local Notation ivl := Frame.ivl.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSRefileA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU ZtRepA GzStateAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU LibRepAP LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GzRefileMachSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wh := (GzCallAU.gz_whinvA psegsAUS).
Local Notation emptyrep := (fun (_ : mem) (_ : DS) (_ : list Z) (_ _ : list ablk3) => True).
Section Refile.
  Context {rc : runConstT}.
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Lemma covered lo hi : GlobalShadowAU.covb CI lo hi = true -> exists iv, In iv CI /\ fst iv <= lo /\ hi <= snd iv.
  Proof. apply GlobalShadowAU.covb_ok. Qed.

  Lemma open_post : GzArmCallFsAU.minv_of_gz_call_post_stmtA emptyrep HP AI rt.
  Proof.
    apply GzArmCallFsAU.minv_of_gz_call_postA; first [exact (fun m (H : rt m) => H)
      | operation_frame | operation_cell | apply covered; rewrite AInstanceFSAU.AI_SA_aci; vm_compute; reflexivity].
  Qed.

  Lemma machine_refile : GzRefileMachSAU.refile_mach_stmtA LR HP AI rt.
  Proof. apply GzRefileMachSAU.refile_machA. operation_cell. Qed.
  Lemma change_rep (oldrep newrep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) errv,
    MemInvAo oldrep HP AI F RNG d s m c LA LBL errv ->
    newrep m d (pws c) LA LBL ->
    MemInvAo newrep HP AI F RNG d s m c LA LBL errv.
  Proof using Type.
    intros F RNG d s m c LA LBL errv MO LR'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & REST).
    unfold MemInvAo.
    split; [exact V|]. split; [exact REL|]. split; [exact WF|].
    split; [exact CH|]. split; [exact SCR|]. split; [exact HP|]. split; [exact LR'|].
    exact REST.
  Qed.

   
  Lemma apply_store (oldrep newrep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop) : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (hs : list (handle zobj)) (s : PStateA) (m : mem) (c : vmc) (LA LBL : list ablk3) errv,
    MemInvAo oldrep HP AI F RNG d s m c LA LBL errv ->
    vm_rel HP (ac_pay F) (ac_cfg F) (sd_h d hs) c -> vm_wf (sd_h d hs) ->
    newrep m (sd_h d hs) (pws c) LA LBL ->
    (forall i g, (i < 16)%N -> h_p (nthN i hs h_empty) = Some (ZO_gz g) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g) ->
    MemInvAo newrep HP AI F RNG (sd_h d hs) s m c LA LBL errv.
  Proof using Type.
    intros F RNG d hs s m c LA LBL errv MO REL' WF' LR' GZ'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                    & AUX & RTC & SZ0 & SW & SHZV & GLOB & VH & PEN & ERRV & SYS & SBUF & GZ).
    destruct d.
    unfold MemInvAo.
    split; [exact V|]. split; [exact REL'|]. split; [exact WF'|].
    split; [exact CH|]. split; [exact SCR|]. split; [exact HP|]. split; [exact LR'|].
    split; [exact AEF|]. split; [exact SO|]. split; [exact PAY|]. split; [exact CFG|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [exact ERR|]. split; [exact SPC|].
    split; [exact MI|]. split; [exact STK|]. split; [exact AUX|]. split; [exact RTC|].
    split; [exact SZ0|]. split; [exact SW|]. split; [exact SHZV|]. split; [exact GLOB|].
    split; [exact VH|]. split; [exact PEN|].
    split; [exact ERRV|]. split; [exact SYS|]. split; [exact SBUF|].
    exact GZ'.
  Qed.


  Lemma library_store (F : actxA) (FB : Z) RNG (d : DS) (s : PStateA) (m m' : mem)
      (c : vmc) (LA LBL : list ablk3) er i g g' p (D : Z) sp fc :
    MemInvAo LR HP AI (arm_ctxA F FB) RNG d s m c LA LBL er -> dinv d -> (i < 16)%N ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> nthN i (pws c) 0 = p ->
    GzStateBlkA.blk_isA (LibBlkMapA.bmapA (d_blocks d) LBL) (gz_self g) p 248 ->
    gz_mode g' = gz_mode g -> gz_blks g' = gz_blks g ->
    GzStateAU.gz_handle_invA gd gi rh wh m' (LibBlkMapA.bmapA (d_blocks d) LBL) p g' ->
    GzHeapWriteAU.call_post D sp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP) (ac_L F) RNG (ac_lb F ++ LA) LBL
      (ac_fk (arm_ctxA F FB)) (fun a => p + 44 <= a < p + 48) (ac_lo F) m s d m' LBL fc (ac_ab F) RNG ->
    LR m' (GzSlotUpdatesA.store d i g') (pws c) LA LBL.
  Proof.
    intros MO DI SL HG PW SELF MODE BL HI POST.
    pose proof MO as (_ & _ & WF & _ & _ & HEAP & OLD & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_BLKS_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi rh _ _ _ _ _ OLD) as (PB & LB).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.LR_ZTINV_lawA_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi rh _ _ _ _ _ OLD) as ZT.
    pose proof (GzSlotUpdatesA.refile_facts d i g g' DI SL HG BL PB) as FACTS.
    pose proof (proj2 (di_ids _ DI)) as ND.
    pose proof (machine_refile (arm_ctxA F FB) RNG RNG d d s s m m' c LA LBL LBL er
       (fun a => p + 44 <= a < p + 48) D sp (ac_lo F) (ac_ab F) fc i g g' p 0 0 MO POST) as MF.
    destruct (MF ltac:(intros a A; cbv beta in A; left; left; lia) ltac:(lia) SELF SL HG PB ND LB FACTS) as (M2 & M3).
    destruct FACTS as (del & add & _ & _ & _ & PB' & _).
    assert (NE : (forall b t, gz_in g' = Some (b,t) -> t <> []) /\ (forall b t, gz_out g' = Some (b,t) -> t <> [])).
    { pose proof HI as (REP & RI & WI). destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao &
        p1 & p2 & z1 & z2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & MD & _).
      destruct MD as [R|W].
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bufs_neA_rhinv. exact (proj1 (RI R)).
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.bufs_neA_wok. exact (proj1 (proj1 (proj2 (WI W)))). }
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LR_REFILE_GZ_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA gd gi rh
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.rep_lawsA_full m m' d (GzSlotUpdatesA.store d i g') (pws c) LA LBL LBL i g g'
       (zt_sys (d_t d)) (zt_errno (d_t d)) [] [] [] OLD SL HG eq_refl ltac:(change (d_t d = zt_set_errno (zt_set_sys (d_t d) (zt_sys (d_t d))) (zt_errno (d_t d))); destruct (d_t d); reflexivity) eq_refl (incl_nil_l _) eq_refl eq_refl I
       ND ND ltac:(rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.slots_blksA_LibInvD; exact PB') (GzSlotUpdatesA.stored_ztinv _ _ _ _ DI ZT SL HG MODE) ltac:(rewrite PW; exact HI) NE M2 M3).
  Qed.
End Refile.
