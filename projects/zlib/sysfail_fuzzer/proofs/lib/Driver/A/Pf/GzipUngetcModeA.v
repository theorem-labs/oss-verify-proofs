(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipUngetc Require Spec Results.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdSFuel.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA RTlsA SASpFrame ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA ArmGzLeafRetSA ArmReadKitSA DriverOperationsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Spec Require GzipUngetcSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzRdOpsNrLeafPfA GzipGetcCallerA GzErrorCallA
  GzipUngetcDriverA SA_A37_proof SA_A42_walk.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Module Site := GzipUngetcSiteA.
Module Walk := GzRdOpsNrLeafPfA.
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
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem (lo & mid & frame) fake inv cursor alloc frm range src steps hand file absent reserved kit mode.
  pose proof src as (pos & slot & number & kind & payload & selected & ptr).
  assert (point:DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty)=Some (ZO_gz g)) by (rewrite selected;exact payload).
  destruct (GzipGetcCallerA.source F FB R d s m c idx e g p mem inv src) as (la & lib & opened & represented).
  destruct (GzErrorCallA.handle_cells F FB R d s m c idx g p block mem inv (proj1 pos) slot point ptr)
    as (_ & shadow & geom & gzfp & below & _ & _ & stack).
  pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mem0 & _).
  pose proof ok as (align & low & deep & high & ceil & _ & _ & atop & _).
  pose proof fp as (rstack & _ & image & _). pose proof (@ATOP_lo rc) as floor.
  assert (space:ac_lo F+4096<=ac_s1 F-192) by (unfold ARM_STACK_A,SA_DS_FRAME in *;lia).
  assert (lit:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ATOP_MIN in floor;unfold SA_DS_FRAME in sp;lia).
  assert (pl:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  assert (st:stk psegsAS m (ac_lo F) (ac_s1 F)) by (eapply ArmGzLeafRetSA.stk_subGL;[exact stack|unfold SA_DS_FRAME in sp;lia]).
  assert (geometry:Walk.nrl_geoA 192 (ac_s1 F) (ac_lo F)).
  { unfold Walk.nrl_geoA. unfold SA_DS_FRAME in sp. unfold HIGHMEM_LO,ATOP_MIN in *.
    assert (image_hi:AddrAS.img_hi < 17594333495296) by (vm_compute;congruence).
    Z.div_mod_to_equations;lia. }
  assert (footprint:Walk.nrl_fpA R 192 (ac_s1 F)).
  { split;[exact image|]. eapply ExecF.rng_sub';[exact rstack|unfold SA_DS_FRAME in sp;lia]. }
  eapply (SA_A37_proof.implMDA_run37 R _ (fun x:DS=>((-1,g),x)));[intros;apply result;exact mode|].
  unfold arm_regsSA. eapply ExecF.evtF_cut.
  { eapply (Walk.gzungetc_nr_walkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA) with (p:=p)(g:=g)(lo:=ac_lo F);
      try solve [exact pl|exact mode|exact (proj1 (proj1 represented))|exact mem0|rewrite lit;assumption
        |rewrite lit;left;lia|right;exact (conj shadow gzfp)]. }
  intros ms (b1 & mm & -> & changed & mem' & stack' & writes).
  rewrite lit in changed,stack'. replace (ret_pc (wz SA_A42_walk.SA42_RET_UNG)) with (wz SA_A42_walk.SA42_RET_UNG)
    by (apply bv_eq;vm_compute;reflexivity).
  assert (changes:munch [(ac_s1 F-192,ac_s1 F)] m mm).
  { intros x outside. apply changed. exact (proj1 outside). }
  destruct (ArmReadKitSA.arm_minv_stackSA lr hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
    ltac:(operation_frame) ltac:(operation_frame) F FB R d s m mm c lo mid sv 192 ok sp block len fp mem frame fake
    ltac:(lia) space changes writes mem' stack') as (memory & frame' & fake' & kept).
  assert (ident:GzipUngetcOperation.filed d idx (DslState.h_n e) g=d).
  { unfold GzipUngetcOperation.filed.
    assert (entry:{| DslState.h_kind:=K_GZ;DslState.h_p:=Some (ZO_gz g);DslState.h_n:=DslState.h_n e |}=e)
      by (destruct e;cbn in *;subst;reflexivity).
    rewrite entry,<-selected,MokGzLiftSA.set_nthN_nthN by (rewrite (vw_h_len _ (di_wf _ inv));lia).
    destruct d;reflexivity. }
  apply ExecF.evtF_done. unfold Site.after;rewrite ident.
  exists 0,c,mm,fc,fr,(wz SA_A42_walk.SA42_RET_UNG),t0,t1,t2,b1,a2,a3,a4,a5,a6,a7,s8,t3,t4,t5,t6.
  split;[reflexivity|]. split;[exact frm|]. split;[lia|]. split;[apply Site.FP.fpk_refl|].
  split;[exact fp|]. split;[exact memory|]. split;[exists lo,mid;exact frame'|]. split;[exact fake'|].
  split;[exact kept|]. split;[apply ArmKitPA.mf_reflA;lia|]. split;[lia|]. exact (conj inv ptr).
Qed.
Theorem operation d : GzipUngetcDriverA.accesses d (fun _ g=>gz_mode g<>GZ_READ) ->
  GzipUngetcDriverA.on_input resv d.
Proof. exact (GzipUngetcDriverA.operation_on resv _ call d). Qed.
Theorem read_suffices (read:Site.call resv (fun _ g=>gz_mode g=GZ_READ)) :
  DriverOperationsA.operation resv 42%N.
Proof.
  apply GzipUngetcDriverA.public.
  intros F FB R d s m c sv idx e g p ch t0 t1 t2 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    ok sp block len fp mem frame fake inv cursor room frm range src steps bound file absent reserved kit _.
  destruct (Z.eq_dec (gz_mode g) GZ_READ).
  - eapply read;eassumption.
  - eapply call;eassumption.
Qed.
End Mode.
