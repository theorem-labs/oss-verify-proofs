(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState GzHeader DeflateInv RefDeflateRel
  DeflInvCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateDeqLz AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeflInvGU.
Local Open Scope Z_scope.

Lemma mi0_U : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (DW & D0 & _ & HW & AD & _).
  exact (conj (DW G) (conj (D0 G) (conj HW AD))).
Qed.

Lemma mi0_zc : forall (m : word -> option byte) L HA pv z ds,
  ZdRepU.srep_def_hz AddrUS.f_zcalloc AddrUS.f_zcfree 0 m L HA pv z ds ->
  ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (DW & D0 & _ & HW & AD & _).
  exact (conj (DW G) (conj (D0 G) (conj HW AD))).
Qed.

Lemma mig_U : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds -> ds_gzhead ds <> 0 ->
  ZdDeflInvGU.DIG ds /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) /\ DeflateDeqLz.HWI ds
  /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (_ & _ & DG & HW & AD & _).
  destruct (DG G) as (DGs & W & _). exact (conj DGs (conj W (conj HW AD))).
Qed.



Lemma byx_U : forall (m : word -> option byte) (t : DslZlibS.zt) (LA : list block) HA g, ZtRepU.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match gzh_extra (DslZlib.hd_lookup (DslZlibS.zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _). revert HR. generalize (DslZlibS.zt_heads t) as l.
  induction l as [| [i h] r IH]; intros HR; cbn [DslZlib.hd_lookup].
  - cbn. constructor.
  - apply Forall_cons_iff in HR as (Hx & Hr). destruct (i =? g).
    + cbn [ZtRepU.head_rep] in Hx. destruct Hx as (_ & _ & OB & _ & _). unfold ZtRepU.obuf_cells in OB.
      destruct (gzh_extra h) as [l|]; [destruct OB as (p & _ & _ & _ & _ & _ & _ & FB); exact FB | constructor].
    + exact (IH Hr).
Qed.

Lemma adler_U : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) W. destruct RD as (_ & _ & _ & _ & (_ & AC) & _).
  exact (AC W).
Qed.
