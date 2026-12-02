(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Cells Tac PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuel StrError GzErrorS ZHooksS GzBoundS
 DslZlibS GzStateBlkA GzipReadTurnProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadComposeP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzReadSA GzReadSAW2 GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipBulkReadHeadA GzipGetcInvokeA GzipAvailFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadBufferLoopFrameA GzipReadRetryReportA GzipReadModeA
  GzRdOpsNrPfA GzRdOpsKNrPfA WriterCommitA.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameA. Module C:=GzCallA. Module W:=GzReadSAW2. Module Cases:=GzReadLoopInvP.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation img:=psegsAS.
Local Notation table d lib:=(bmapA (d_blocks d) lib).
Local Notation hand:=(GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinA.pin img AciLocaleSA.LOCP_SA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Module I:=GzCallInstSA. Local Notation AI:=AInstanceFSA.AI_SA.
Theorem run {rc:runConstT} resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  munch [(lo,bv_unsigned sp)] m mf -> wmono img m mf -> mem_inv img mf ->
  (forall X,F.post D sp tp L R lb lib fk X lo m st d mf lib fc B R) /\
  F.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ pin mf tp /\ hand mf d lib p g.
Proof.
  intros depth parent pinned held writes mono valid.
  pose proof parent as [(hp & _ & _ & _ & _ & sys & _ & _ & floor & _) (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  destruct (I.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room).
  change (ATOP+4096<=lo) in floor.
  destruct (GzipReadBufferLoopFrameA.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent held)
    as (lower & upper & _ & _ & _).
  assert (stack1:stk img mf lo (bv_unsigned sp)) by (eapply WriterCommitA.stack_up;[exact stack|exact mono|lia]).
  assert (changed:C.gz_stk_chgA img lo (bv_unsigned sp) m mf).
  { split;[exact mono|]. intros x outside_frame;apply writes;cbn [outside];lia. }
  assert (effect:forall X,F.post D sp tp L R lb lib fk X lo m st d mf lib fc B R).
  { intro X. eapply GzRdOpsNrPfA.nr_callpostA with (RNG:=R);first [eassumption|GzipReadModeA.frame_law]. }
  assert (range:forall k,In k lib -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros k member. assert (listed:In (C.to_ablockS k) (C.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
    exact (I.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp listed). }
  assert (p0:0<=p) by (assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia).
  destruct (GzRdOpsNrPfA.nr_reppostA _ _ ltac:(GzipReadModeA.frame_law) ltac:(GzipReadModeA.frame_law)
    m mf _ p g lib lo (bv_unsigned sp) (proj1 (proj1 held)) (proj2 held) range p0 upper ltac:(lia) changed) as (rep1 & writer).
  subst tp. destruct (GzipReadRetryReportA.next_budget resv D T T L R R m mf st st d d lb lib lib fk ra sp fc fc lo B p g 0 ra
    even ltac:(lia) ltac:(lia) parent pinned held (effect _) eq_refl eq_refl (Z.le_refl _) ticks) as (parent1 & pinned1).
  split;[exact effect|]. split;[exact parent1|]. split;[exact pinned1|].
  destruct held as [[_ [read write]] lived]. split;[|exact lived]. split;[exact rep1|]. split;[exact read|].
  intro mode;exact (conj (proj1 (write mode)) (writer (proj2 (write mode)))).
Qed.
