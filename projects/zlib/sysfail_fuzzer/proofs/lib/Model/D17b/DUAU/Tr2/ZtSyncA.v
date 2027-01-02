(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require ZtLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ZtRepA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

 
Definition buf_keptA (o o' : option (list Z)) : Prop :=
  match o' with None => True | Some l' => exists l, o = Some l /\ length l' = length l end.
Definition bufs_keptA (g g' : gz_header) : Prop :=
  buf_keptA (gzh_extra g) (gzh_extra g') /\ buf_keptA (gzh_name g) (gzh_name g') /\ buf_keptA (gzh_comment g) (gzh_comment g')
  /\ gzh_extra_max g' = gzh_extra_max g /\ gzh_name_max g' = gzh_name_max g /\ gzh_comm_max g' = gzh_comm_max g.

 
Definition put_syncA (t : DslZlib.zt) (id : Z) (g' : gz_header) : DslZlib.zt :=
  let t1 := DslZlib.zt_set_heads t (DslZlib.hd_update (DslZlib.zt_heads t) id g') in
  DslZlib.zt_set_ibufs t1
    (DslZlib.ib_update (DslZlib.zt_ibufs t1) id (DslZlib.ib_sync (DslZlib.ib_lookup (DslZlib.zt_ibufs t1) id) g')).

Definition TREP_HEAD_PUT_SYNC_A : Prop :=
  forall (m m' : mem) (t : DslZlib.zt) (LA : list ablk3) (HA : Z -> option Z) (id : Z) (g' : gz_header),
    trepA m t LA HA -> ZtLawsA.ihdr_apartA LA -> In id (map fst (DslZlib.zt_heads t)) ->
     
    (DslZlib.zt_ihdr t = id -> In id (map fst (DslZlib.zt_ibufs t))) ->
    bufs_keptA (DslZlib.hd_lookup (DslZlib.zt_heads t) id) g' ->
    head_repA m' LA HA (id, g') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.LibRepA.keepsA m m'
      (fun a => tfpA t LA HA a /\ forall r, In r (head_rangesA HA (id, g')) -> ~ (fst r <= a < fst r + snd r)) ->
    trepA m' (put_syncA t id g') LA HA.
