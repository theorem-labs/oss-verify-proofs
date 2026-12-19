(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA GzRhinvCA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Factor.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipState Require Fields Slot.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation image := psegsAS.

Section Table.
Context {rc : runConstT}.

Lemma lookup F R d s m c idx g p :
  MemInvAc lr hp AI F R d s m c -> dinv d -> (idx < 16)%N ->
  DslState.h_p (DslBytes.nthN idx (d_h d) DslState.h_empty) = Some (ZO_gz g) ->
  DslBytes.nthN idx (pws c) 0 = p -> Slot.resident image m p g.
Proof.
  intros (la & lib & er & _ & _ & _ & _ & _ & heap & library & _) inv idx_ok payload ptr.
  pose proof (Id.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as ids.
  pose proof (Lib.LR_GZ_REP_LAW_A_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh
    _ _ _ _ _ _ _ library idx_ok (proj2 (di_ids _ inv)) ids payload) as hand.
  rewrite ptr in hand. destruct hand as [[Rep _] _].
  let ty := type of Rep in
  let f := constr:(ltac:(unfold Slot.resident, GzStateA.gzrepA; Fields.parts) :
    Factor.factor ty (Slot.resident image m p g)) in
  exact (proj2 (proj1 (Factor.split_iff f) Rep)).
Qed.
End Table.
