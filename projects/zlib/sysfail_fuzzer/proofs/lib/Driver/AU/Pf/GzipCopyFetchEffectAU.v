(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Tac Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AInstanceIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipCopyHandleAU GzipCopyObjectAU
  GzCloseRInstAU GlobalShadowAU WriterCommitAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module F:=GzipAvailFrameAU. Module P:=TrampSysStmt.
Module H:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation wz:=(Z_to_bv 64).
Definition owned table lib p g iv :=
  (exists k,In k lib /\ ab3_addr k<=fst iv /\ snd iv<=ab3_addr k+ab3_size k) /\
  forall a,fst iv<=a<snd iv -> gzfpA table p g a.
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem finish D T childD childT L R m mx st d lb lib fk ra sp tp fc lo B p g cap self obj child childsp sy err :
  let top:=bv_unsigned sp in let out:=ab3_addr obj in let table:=bmapA (DState.d_blocks d) lib in
  4624<=D -> GzipCopyObjectAU.alloc lib self obj p cap -> (forall x,out<=x<out+cap -> gzfpA table p g x) ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  F.pre resv childD childT L R mx st (F.state d sy err) lb lib fk child childsp tp fc lo B ->
  munch (GzipCopyHandleAU.writes top tp p out cap) m mx -> wmono psegsAUS m mx ->
  F.post D sp tp L R lb lib fk (fun a=>gzfpA table p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a)
     lo m st (F.state d sy err) mx lib fc B R.
Proof.
  intros top out table depth (member & addr & hs & outmem & extent & above & outabove & _) window entry returned changes wm.
  pose proof entry as [(_ & _ & _ & _ & _ & oldsys & _ & _ & floor & _) _].
  pose proof returned as [(_ & _ & _ & _ & _ & sysp & errno & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ oldsys) as (_ & original & room).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (system & _).
  change (ATOP+4096<=lo) in floor. fold top in room.
  assert (stack:stk psegsAUS mx lo top) by (eapply WriterCommitAU.stack_up;[exact original|exact wm|pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;lia]).
  assert (fields:Forall (owned table lib p g) (GzipCopyHandleAU.fields p out cap)).
  { constructor;[split;[exists obj;split;[exact outmem|cbn [fst snd];unfold out;lia]|exact window]|].
    assert (inside:forall a b,p<=a -> b<=p+248 -> owned table lib p g (a,b)).
    { intros a b lower upper. split;[exists self;split;[exact member|cbn;lia]|intros x z;left;cbn in z;lia]. }
    repeat (constructor;[apply inside;lia|]);constructor. }
  eapply (GzCloseRInstAU.gzc_sys_postA AI AInstanceIshzSAU.AI_SA_free_ishz ArmStmtSAU.atraces_okA (fun l=>H.aresv_ok l resv))
    with (ra:=ra)(T:=T)(W:=GzipCopyHandleAU.writes top tp p out cap)(s':=sy)(e':=err).
  all:first [exact entry|exact changes|exact wm|exact valid|exact system|exact stack|exact (proj1 errno)|reflexivity|
    exact GlobalShadowAU.gs_frame_AI_SA|solve [rewrite AInstanceFSAU.AI_SA_aci;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]|
    solve [rewrite AInstanceFSAU.AI_SA_aci;split;apply GlobalShadowAU.covb_ok;vm_compute;reflexivity]|idtac].
  constructor;[left;cbn [fst snd];fold top;lia|].
  constructor;[right;right;left;split;[apply Z.ltb_lt;reflexivity|auto]|].
  constructor;[right;right;right;split;reflexivity|].
  eapply Forall_impl;[|exact fields]. intros [a b] ((blk & listed & lower & upper) & covered).
  right;left;split.
  - exists blk;split;[apply in_or_app;left;apply in_map,in_or_app;now right|exact (conj lower upper)].
  - intros x taken;left;now apply covered.
Qed.
End Public.
