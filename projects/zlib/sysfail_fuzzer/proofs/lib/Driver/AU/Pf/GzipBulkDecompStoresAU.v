(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchLoopSetupAU GzipFetchGzipDispatchAU
  GzipFetchGzipRepresentationAU GzipLookReturnedAU GzipAvailOuterAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module O:=GzipAvailOuterAU. Module F:=GzipAvailFrameAU.
Module Dispatch:=GzipFetchGzipDispatchAU. Module H:=GzipFetchGzipRepresentationAU.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU).
Theorem ready {rc:runConstT} resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g dst n :
  let table:=bmapA (DState.d_blocks d) lib in
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  rep m table p g -> GzReadM.gz_rhinv g -> gz_how g=GZIP ->
  munch (Dispatch.writes p) m mf -> wmono image m mf -> mem_inv image mf ->
  rw_cells image mf (p+160) [C8 (wz dst)] -> rw_cells image mf (p+168) [C4 (wz n)] ->
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp /\ rep mf table p g /\
  F.post D sp tp L R lb lib fk (fun a=>p+160<=a<p+172) lo m st d mf lib fc B R.
Proof.
  intros table depth pre0 pinned original rh gzip changes mono valid next count.
  pose proof pre0 as [(hp & _ & _ & _ & _ & sys_pre & errno & _ & floor & _) (thread & _)].
  pose proof original as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
      (self & selfhit & addr & hsize) & _).
  assert (listed:In self lib) by (eapply bmapA_In;exact selfhit).
  assert (member:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk))
    by (apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as above;change (AddrAUS.img_hi<=ab3_addr self) in above.
  pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member))) as below;
    change (ab3_addr self+ab3_size self<=ATOP) in below. change (ATOP+4096<=lo) in floor.
  assert (effect:F.post D sp tp L R lb lib fk (fun x=>p+160<=x<p+160+12) lo m st
      (F.state d (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))) mf lib fc B R).
  { destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys_pre) as (system & stack & _).
    eapply (F.restore resv D T L R m mf st d lb lib fk ra sp tp fc lo B lo (bv_unsigned sp) (p+160) 12 self);
      first [exact pre0|assumption|lia|idtac].
    - eapply munch_weaken;[|exact changes]. intros a away;cbn [Dispatch.writes F.writes outside] in *;intuition lia.
    - eapply WriterCommitAU.stack_up;[exact stack|exact mono|lia].
    - eapply ASpPresSAU.sys_cells_munchSAU;[exact system|exact changes|].
      assert (TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
      cbn [Dispatch.writes disjoint_from];intuition lia.
    - eapply rw_cells_transport;[exact (proj1 errno)|exact changes|exact mono|].
      rewrite thread;assert (C.gzc_errno_addrA (wz C.gzc_RATPA)+4<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
      cbn [Dispatch.writes disjoint_from cells_size csize];intuition lia. }
  destruct (F.next resv D T L R m mf st d lb lib fk ra sp tp fc lo B (p+160) 12 self
     (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) depth pre0 (proj1 pinned) listed
     ltac:(lia) ltac:(lia) effect) as (pre1 & _ & keep_pin).
  rewrite O.state_same in pre1,effect. replace (p+160+12) with (p+172) in effect by ring.
    assert (inactive:GzStateP.gz_has_def g=false).
    { pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & streams & _).
      destruct (streams gzip) as (z & ist & stream);unfold GzStateP.gz_has_def;rewrite stream;reflexivity. }
  exact (conj pre1 (conj (keep_pin pinned) (conj (H.restore L R m mf (ModelA.psa_m st) (DState.d_blocks d)
     lb lib fk p g dst n hp original inactive changes mono next count) effect))).
Qed.
