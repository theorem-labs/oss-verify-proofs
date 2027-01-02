(*              (the RDI text's projections, item (c),           ): the P twin of                 , over
   ZdRepP.srep_def r17 (dsk_rdi last, the same model conjunct as U):
   - mi0_P: ZdDeflUnionP.mi0_stmtP (D2P_MI0); mi0_zcP: ZdC1P.mi0_stmtZcP (C1P_MI0);
   - mig_P: ZdDeflUnionP.mig_stmtP (D2P_MIG);
   - adler_P: ZdLib3DPok's ADLER_SD.
   Each statement is word for word its binder. Model facts only. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState GzHeader DeflateInv RefDeflateRel
  DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqLz AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdDeflInvGU.
Local Open Scope Z_scope.

Lemma mi0_P : forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds ->
  ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (DW & D0 & _ & HW & AD & _).
  exact (conj (DW G) (conj (D0 G) (conj HW AD))).
Qed.

Lemma mi0_zcP : forall (m : word -> option byte) L HA pv z ds,
  ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0 m L HA pv z ds ->
  ds_gzhead ds = 0 -> dwf ds /\ DI ds /\ DeflateDeqLz.HWI ds /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (DW & D0 & _ & HW & AD & _).
  exact (conj (DW G) (conj (D0 G) (conj HW AD))).
Qed.

Lemma mig_P : forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds -> ds_gzhead ds <> 0 ->
  ZdDeflInvGU.DIG ds /\ (ds_status ds <> FINISH_STATE -> ds_wrap ds = 2) /\ DeflateDeqLz.HWI ds
  /\ DADLER2 (ds_wrap ds) (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) G. destruct RD as (_ & _ & DG & HW & AD & _).
  destruct (DG G) as (DGs & W & _). exact (conj DGs (conj W (conj HW AD))).
Qed.

(** BYX (ZdDeflUnionP.byx_stmtP, D2P_BYX): as ZdRdiProjU.byx_U, over ZtRepP.trep *)
Lemma byx_P : forall (m : word -> option byte) (t : DslZlib.zt) (LA : list block) HA g, ZtRepP.trep m t LA HA ->
  Forall (fun b => 0 <= b < 256)
    (match gzh_extra (DslZlib.hd_lookup (DslZlib.zt_heads t) g) with Some l => l | None => [] end).
Proof.
  intros m t LA HA g (_ & _ & HR & _). revert HR. generalize (DslZlib.zt_heads t) as l.
  induction l as [| [i h] r IH]; intros HR; cbn [DslZlib.hd_lookup].
  - cbn. constructor.
  - apply Forall_cons_iff in HR as (Hx & Hr). destruct (i =? g).
    + cbn [ZtRepP.head_rep] in Hx. destruct Hx as (_ & _ & OB & _ & _). unfold ZtRepP.obuf_cells in OB.
      destruct (gzh_extra h) as [l|]; [destruct OB as (p & _ & _ & _ & _ & _ & _ & FB); exact FB | constructor].
    + exact (IH Hr).
Qed.

Lemma adler_P : forall (m : word -> option byte) L HA pv z ds, ZdRepP.srep_def m L HA pv z ds ->
  ds_wrap ds = 1 -> AdlerModel.adler_canon (zs_adler z).
Proof.
  intros m L HA pv z ds (ds' & _ & _ & _ & _ & _ & RD) W. destruct RD as (_ & _ & _ & _ & (_ & AC) & _).
  exact (AC W).
Qed.
