(*              (the RDI text's projections, item (c),           ): the UBSan top's RDI binders as projections of
   srep_def r17's last conjunct, ZdRdiDefU.dsk_rdi (r2). Each statement is word for word the binder it discharges, so
   the instantiation is by conversion:
   - mi0_U: ZdDeflUnionU.mi0_stmtU (MI0); mi0_zc: ZdC1U.mi0_stmtZc (C1U_MI0, the zc hooks);
   - mig_U: ZdDeflUnionU.mig_stmtU (MIG);
   - adler_U: ZdLib3DUok's ADLER_SD.
   BS_ROOM_SD and BSLIBV0 read DI's coverage bound, which        's A1 reshapes; they follow A1. Model facts only. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateInv RefDeflateRel
  DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqLz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeflInvGU.
Local Open Scope Z_scope.

Lemma mi0_U : forall (m : word -> option byte) L HA pv z ds, ZdRepU.srep_def m L HA pv z ds ->
  ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (DW & D0 & _ & HW & AD & _).
  exact (conj (DW G) (conj (D0 G) (conj HW AD))).
Qed.

Lemma mi0_zc : forall (m : word -> option byte) L HA pv z ds,
  ZdRepU.srep_def_hz AddrU.f_zcalloc AddrU.f_zcfree 0 m L HA pv z ds ->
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

(** BYX (ZdDeflUnionU.byx_stmtU, D2U_BYX): a header's extra field is bytes. trep's head_rep files each header's extra
    buffer through obuf_cells, whose last clause is exactly that; a missing id looks up gz_header_zero (no extra) *)
Lemma byx_U : forall (m : word -> option byte) (t : DslZlib.zt) (LA : list block) HA g, ZtRepU.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _). revert HR. generalize (DslZlib.zt_heads t) as l.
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
