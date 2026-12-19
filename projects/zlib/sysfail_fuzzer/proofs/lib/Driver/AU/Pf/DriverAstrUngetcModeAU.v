(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Spec Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk FP RunConst ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcOperation GzRdOpsM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA QueryStackAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrOperationsAU BufferContractAU GzRdOpsNrLeafPfAU GzipFreadInertAU DriverAstrUngetcDriverAU SAU_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Module Site := DriverAstrUngetcSiteAU.
Section Mode.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Lemma result ch g (d:DS) st : gz_mode g<>GZ_READ ->
  Site.push resv ch g d st = Monad.mret ((-1,g),d) st.
Proof.
  intros mode. unfold Site.push. rewrite ZliftSKitP.zliftS_gs0.
  pose proof (GzipUngetc.Results.wrong_mode g ch GzReadM.GZ_RD_FUEL (GzRdSFuel.GZ_RD_SFUEL g)
    (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) mode) as rejected.
  unfold GzipUngetc.Spec.model in rejected.
  cbn [GzipUngetc.Spec.handle GzipUngetc.Spec.character] in rejected. rewrite rejected.
  change (Monad.mret ((-1,g),ZliftSKitP.zexit (ZHooksS.gs0 d) d) st=Monad.mret ((-1,g),d) st).
  now rewrite ZliftSKitP.zexit_gs0.
Qed.

Theorem call : Site.call resv (fun _ g=>gz_mode g<>GZ_READ).
Proof.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp mem (lo & mid & frame) fake inv cursor alloc frm range src steps hand file reserved kit mode.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  pose proof (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) mem)) as ordinary.
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok sp block fp ordinary inv src)
    as (mapping & represented & mem0 & st & geometry & footprint & below & shadow & bounds & gzfp & lit & pl).
  pose proof ok as (_ & _ & deep & _).
  assert (space:ac_lo F+4096<=ac_s1 F-64) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  eapply (BufferContractAU.implMDA_run37 R _ (fun x:DS=>((-1,g),x)));[intros;apply result;exact mode|].
  unfold arm_regsSAU. eapply ExecF.evtF_cut.
  { eapply (GzRdOpsNrLeafPfAU.gzungetc_nr_walkAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA) with (p:=p)(g:=g)(lo:=ac_lo F);
      try solve [exact pl|exact mode|exact represented|exact mem0|rewrite lit;assumption
        |rewrite lit;left;lia|right;exact (conj shadow gzfp)]. }
  intros ms (b1 & b2 & mm & -> & changed & mem' & stack' & writes).
  rewrite lit in changed,stack'. replace (ret_pc (wz SAU_A42_walk.SA42_RET_UNG)) with (wz SAU_A42_walk.SA42_RET_UNG)
    by (apply bv_eq;vm_compute;reflexivity).
  assert (changes:munch [(ac_s1 F-64,ac_s1 F)] m mm).
  { intros x outside. apply changed. exact (proj1 outside). }
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.QueryStackAU.arm_minv_stackSA lr hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame)
    ltac:(operation_cell) ltac:(operation_cell) F FB R d s m mm c lo mid sv 64 ok sp block len fp mem frame fake
    ltac:(lia) space changes writes mem' stack') as (memory & frame' & fake' & kept).
  assert (ident:GzipUngetcOperation.filed d idx (DslState.h_n e) g=d).
  { unfold GzipUngetcOperation.filed.
    assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
      by (destruct e;cbn in *;subst;reflexivity).
    rewrite entry,<-selected,MokGzLiftSA.set_nthN_nthN by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  apply ExecF.evtF_done. unfold Site.after;rewrite ident.
  exists 0,c,mm,fc,fr,(wz SAU_A42_walk.SA42_RET_UNG),t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply Site.FP.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[exists lo,mid;exact frame'|]. split;[exact fake'|].
  split;[exact kept|]. split;[apply ArmKitPA.mf_reflA;lia|]. split;[lia|]. exact (conj inv ptr).
Qed.
Theorem operation d : DriverAstrUngetcDriverAU.accesses d (fun _ g=>gz_mode g<>GZ_READ) ->
  DriverAstrUngetcDriverAU.on_input resv d.
Proof. exact (DriverAstrUngetcDriverAU.operation_on resv _ call d). Qed.
Theorem read_suffices (read:Site.call resv (fun _ g=>gz_mode g=GZ_READ)) :
  DriverAstrOperationsAU.operation resv 42%N.
Proof.
  apply DriverAstrUngetcDriverAU.public.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor room frm range src steps bound file reserved kit _.
  destruct (Z.eq_dec (gz_mode g) GZ_READ).
  - eapply read;eassumption.
  - eapply call;eassumption.
Qed.
End Mode.
