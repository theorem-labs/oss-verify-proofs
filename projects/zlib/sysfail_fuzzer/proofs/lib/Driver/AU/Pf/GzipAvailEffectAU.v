(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipErrorDeniedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailPrepareAU GzipAvailFinishAU GzipAvailFrameAU
  GzCloseRInstAU GlobalShadowAU.
Import ListNotations. Local Open Scope Z_scope.
Module P:=GzipAvailPrepareAU. Module K:=GzipAvailFinishAU. Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU.
Local Notation mem:=(word->option byte). Local Notation wz:=(Z_to_bv 64).
Definition writes low top p base cap tp := (p+76,p+80)::K.stores p++F.writes low top tp base cap.
Section Effect.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Ltac cover := rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity.
Lemma restore D T L R m mf st d lb lib fk ra sp tp fc lo B p g bi obj self cap sy er :
  let table:=bmapA (DState.d_blocks d) lib in let base:=ab3_addr obj in
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> P.blocks table lib p g bi obj self ->
  table bi=Some obj -> 0<cap<=ab3_size obj ->
  F.pre resv D T L R mf st (F.state d sy er) lb lib fk ra sp tp fc lo B ->
  munch (writes (bv_unsigned sp-D) (bv_unsigned sp) p base cap tp) m mf -> wmono psegsAUS m mf ->
  F.post D sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA table p g a \/ False) lo m st (F.state d sy er) mf lib fc B R.
Proof.
  intros table base entry region hit fit next mu wm.
  destruct region as [member above below selfhit hmem addr full hbase hend apart owned].
  assert (different:bi<>gz_self g).
  { intros eqn. rewrite eqn,selfhit in hit. injection hit as ident. subst obj. unfold base in *;lia. }
  assert (named:In bi (gz_blks g)) by (change (In bi (gz_self g::GzStateBlkA.gz_ownedA g));right;exact owned).
  assert (listed:forall k,In k lib -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
    by (intros k there;apply in_or_app;left;apply in_map,in_or_app;now right).
  pose proof next as [(_ & _ & _ & _ & _ & sys & errno & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (cells & stack & room).
  eapply (GzCloseRInstAU.gzc_sys_postA AI AInstanceIshzSAU.AI_SA_free_ishz ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv))
    with (ra:=ra)(T:=T)(W:=writes (bv_unsigned sp-D) (bv_unsigned sp) p base cap tp)(s':=sy)(e':=er).
  all:first [exact entry|exact mu|exact wm|exact valid|exact stack|exact cells|exact (proj1 errno)|reflexivity|
      exact GlobalShadowAU.gs_frame_AI_SA|solve [cover]|solve [split;cover]|idtac].
  unfold writes,K.stores,F.writes. cbn [List.app]. repeat match goal with |- Forall _ (_::_)=>apply Forall_cons end;try apply Forall_nil.
  all:try solve [right;left;split;[exists self;split;[exact (listed self hmem)|cbn;lia]|intros x inside;left;left;cbn in *;lia]].
  - left;cbn;lia.
  - right;right;left;split;[apply Z.ltb_lt;reflexivity|auto].
  - right;left;split;[exists obj;split;[exact (listed obj member)|cbn;unfold base;lia]|].
    intros x inside;left;right;exists bi,obj. split;[exact named|]. split;[exact different|]. split;[exact hit|]. cbn [fst snd] in inside;unfold base in inside;lia.
  - right;right;right;split;reflexivity.
Qed.
End Effect.
