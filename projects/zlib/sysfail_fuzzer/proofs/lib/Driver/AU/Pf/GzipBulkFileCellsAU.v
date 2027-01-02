(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzCallAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipRuntimePinAU GzipAvailOuterAU
    GzipAvailStartAU WriterDirectAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation wz:=(Z_to_bv 64).
Section Store.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem keep D T L R m mf st d lb lib fk ra sp tp fc lo B low p a n self
   (base:Z) (bytes:list byte) errno :
  let cap:=Z.of_nat (length bytes) in let X:=[(low,bv_unsigned sp);(a,a+n);TrampSysStmt.errno_ivl tp] in
  0<D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp -> lo<=low ->
  In self lib -> ab3_addr self=p -> 248<=ab3_size self -> AddrAUS.img_hi<=p -> p+248<=ATOP ->
  p<=a -> 0<=n -> a+n<=p+248 -> 0<base -> base+cap<=errno_addr (wz C.gzc_RATPA) -> base+cap<=ATOP ->
  (p+248<=base \/ base+cap<=p) -> gz_blkA m p ->
  rw_cells psegsAUS m base [CB (length bytes) bytes] -> shz psegsAUS m base cap -> amem_rng base cap ->
  munch X m mf -> wmono psegsAUS m mf -> mem_inv psegsAUS mf ->
  rw_cells psegsAUS mf (C.gzc_errno_addrA tp) [C4 (wz errno)] ->
  F.pre resv D T L R mf st (F.state d (DslZlibS.zt_sys (DState.d_t d)) errno) lb lib fk ra sp tp fc lo B /\
  weak mf tp /\ (strong m tp->strong mf tp) /\ gz_blkA mf p /\
  rw_cells psegsAUS mf base [CB (length bytes) bytes] /\ shz psegsAUS mf base cap /\
  (forall x cs, p<=x -> x+Z.of_nat (cells_size cs)<=p+248 -> (x+Z.of_nat (cells_size cs)<=a \/ a+n<=x) ->
     rw_cells psegsAUS m x cs -> rw_cells psegsAUS mf x cs).
Proof.
  intros cap X depth call pin lowbound member start size first last lower positive upper image below_errno end_ apart
    block data shadow region changes mono valid err.
  pose proof call as [(_ & _ & _ & _ & _ & _ & _ & _ & floor & _) (thread & _)].
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (fixed:0<AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=SHB)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  destruct (GzipAvailOuterAU.heap_store resv D T L R st d lb lib fk lo B ra sp tp fc m mf low a n self errno
     depth call pin lowbound member ltac:(lia) ltac:(lia) ltac:(lia) changes mono valid err) as (pre & pinned & strong_).
  split;[exact pre|]. split;[exact pinned|]. split;[exact strong_|].
  assert (off:forall y,SHB<=y<HIGHMEM_LO -> outside X y).
  { pose proof (proj2 (proj2 block)) as place. intros y band. unfold X,TrampSysStmt.errno_ivl;rewrite thread.
    cbn [outside];unfold amem_rng,SHB,HIGHMEM_LO in *;intuition lia. }
  split;[eapply gz_blkA_munch;[intuition lia|exact off|exact block|exact changes]|]. split.
  - eapply rw_cells_transport;[exact data|exact changes|exact mono|]. unfold X,TrampSysStmt.errno_ivl;rewrite thread.
    cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;unfold cap in *;intuition lia.
  - split.
    + eapply GzLeafStateAU.shz_agreeA;[lia|exact shadow| |].
      all:try (intros x bounds);apply changes;rewrite wa_unsigned;try apply off;
        match goal with |- context [shadow_of ?y]=>pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 y ltac:(lia)) end;
        unfold SHB,HIGHMEM_LO in *;intuition lia.
    + intros x cs begin finish away cells. eapply rw_cells_transport;[exact cells|exact changes|exact mono|].
      unfold X,TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from];intuition lia.
Qed.
End Store.
