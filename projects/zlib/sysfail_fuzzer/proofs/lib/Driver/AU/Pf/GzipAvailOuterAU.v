(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostSeqAU LocPin0InstSAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipRuntimePinAU WriterCommitAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz:=(Z_to_bv 64).
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation strong:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Section Outer.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI:=AInstanceFSAU.AI_SA.

Lemma push D T depth L R st d lb lib fk lo B ra sp tp fc m q site :
  GzipAvailFrameAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  0<depth -> bv_unsigned sp-D<=q-depth -> q<=bv_unsigned sp -> (bv_unsigned sp-q) mod 16=0 ->
  bv_unsigned site mod 2=0 ->
  GzipAvailFrameAU.pre resv depth T L R m st d lb lib fk site (wz q) tp fc lo B.
Proof.
  intros entry pos room upper align even.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & valid & _) _].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & enough).
  eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI)
    GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA
    GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)
    (GzCallInstSAU.gzc_pre_frameA AI _ _) GzCallInstSAU.gzc_sys_pre_lawA GzCallInstSAU.gzc_sys_pushA GzCallInstSAU.gzc_errno_pushA D T).
  all: first [exact entry|assumption|solve [split;[apply wmono_refl|reflexivity]]|
    solve [apply (proj1 (stk_split _ _ lo q _ stack ltac:(lia)))]|lia].
Qed.

Lemma restore D T depth L R st d lb lib fk lo B ra sp tp fc child m mf inner low hi a n obj sy err :
  0<D -> GzipAvailFrameAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  lo<=low -> hi<=bv_unsigned sp -> In obj lib -> ab3_addr obj<=a -> a+n<=ab3_addr obj+ab3_size obj ->
  munch (GzipAvailFrameAU.writes low hi tp a n) m mf -> wmono psegsAUS m mf ->
  GzipAvailFrameAU.pre resv depth T L R mf st (GzipAvailFrameAU.state d sy err) lb lib fk child (wz inner) tp fc lo B ->
  GzipAvailFrameAU.pre resv D T L R mf st (GzipAvailFrameAU.state d sy err) lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m tp -> strong mf tp).
Proof.
  intros deep call pinned lower upper member left right changed mono after.
  pose proof call as [(_ & _ & _ & _ & _ & sysp & _ & _ & floor & _) _].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (_ & stack0 & _).
  pose proof after as [(_ & _ & _ & _ & _ & sysp' & errno' & _ & _ & valid & _) _].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sysp') as (cells & _).
  assert (stack:stk psegsAUS mf lo (bv_unsigned sp)).
  { eapply WriterCommitAU.stack_up;[exact stack0|exact mono|].
    change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc).
    assert (AddrAUS.img_hi<2147450880) by (apply Z.ltb_lt;reflexivity);lia. }
  eapply (GzipAvailFrameAU.next resv D T L R m mf st d lb lib fk ra sp tp fc lo B a n obj sy err deep call pinned member left right).
  eapply GzipAvailFrameAU.restore;[exact call|exact member|exact lower|exact upper|exact left|exact right|exact changed|exact mono|exact valid|
    exact stack|exact cells|exact (proj1 errno')].
Qed.
Lemma local_store D T L R st d lb lib fk lo B ra sp tp fc m mf a n :
  GzipAvailFrameAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  lo<=a -> a+n<=bv_unsigned sp -> munch [(a,a+n)] m mf -> wmono psegsAUS m mf -> mem_inv psegsAUS mf ->
  GzipAvailFrameAU.pre resv D T L R mf st d lb lib fk ra sp tp fc lo B /\ weak mf tp /\ (strong m tp -> strong mf tp).
Proof.
  intros call pin floor end_ changed mono valid.
  pose proof call as [(_ & _ & _ & _ & _ & sys & _ & _ & high & _) (thread & _)].
  pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (stack:GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m mf).
  { split;[exact mono|]. intros x out;apply changed;cbn [outside];intuition lia. }
  split;[exact (GzCallInstSAU.gzc_pre_frameA AI ArmStmtSAU.atraces_okA (fun L=>AMalloc_iface.aresv_ok L resv)
    D T L R m mf st d lb lib fk ra sp tp fc lo B call room valid stack)|].
  change (ATOP+4096<=lo) in high. rewrite thread in pin |- *. split.
  - eapply GzCallInstSAU.gzc_locpin_frameA with (lo:=lo)(sp:=bv_unsigned sp);[split;apply Z.leb_le;reflexivity|exact pin|lia|exact stack].
  - intros before. exact (GzipRuntimePinAU.across_stack GzCallInstSAU.gzc_RATPA AciLocaleSAU.LOCP_SAU
      ltac:(apply LocPin0InstSAU.gzc_locpin0_frameA;split;apply Z.leb_le;reflexivity) m mf lo (bv_unsigned sp) before ltac:(lia) stack).
Qed.
Lemma heap_store D T L R st d lb lib fk lo B ra sp tp fc m mf low a n obj err :
  0<D -> GzipAvailFrameAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  lo<=low -> In obj lib -> AddrAUS.img_hi<=a -> ab3_addr obj<=a -> a+n<=ab3_addr obj+ab3_size obj ->
  munch [(low,bv_unsigned sp);(a,a+n);TrampSysStmt.errno_ivl tp] m mf ->
  wmono psegsAUS m mf -> mem_inv psegsAUS mf ->
  rw_cells psegsAUS mf (GzCallInstSAU.gzc_errno_addrA tp) [C4 (wz err)] ->
  GzipAvailFrameAU.pre resv D T L R mf st (GzipAvailFrameAU.state d (DslZlibS.zt_sys (DState.d_t d)) err) lb lib fk ra sp tp fc lo B /\
  weak mf tp /\ (strong m tp -> strong mf tp).
Proof.
  intros deep call pin floor listed image begin end_ mu wm valid errno.
  pose proof call as [(_ & _ & _ & _ & _ & sysp & _ & _ & high & _) (thread & _)].
  pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (system & stack & _).
  change (ATOP+4096<=lo) in high. pose proof (@ATOP_lo rc) as low_bound.
  assert (fixed:TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\
    TrampSysStmt.SYS_END AddrAUS.d_fabsent<=errno_addr (wz GzCallInstSAU.gzc_RATPA) /\ AddrAUS.img_hi<2147450880)
    by (repeat split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]).
  eapply GzipAvailFrameAU.next;[exact deep|exact call|exact pin|exact listed|exact begin|exact end_|].
  eapply GzipAvailFrameAU.restore;[exact call|exact listed|exact floor|apply Z.le_refl|exact begin|exact end_| |exact wm|exact valid| | |exact errno].
  - eapply munch_weaken;[|exact mu]. intros x out;unfold GzipAvailFrameAU.writes in out;cbn [outside] in *;tauto.
  - eapply WriterCommitAU.stack_up;[exact stack|exact wm|lia].
  - eapply ASpPresSAU.sys_cells_munchSAU;[exact system|exact mu|].
    unfold TrampSysStmt.errno_ivl;rewrite thread;cbn [disjoint_from];intuition lia.
Qed.

Lemma state_same {ptr obj:Type} (d:DState.dstate ptr DslZlibS.zt obj) :
  GzipAvailFrameAU.state d (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))=d.
Proof. destruct d;match goal with t:DslZlibS.zt |- _=>destruct t end;reflexivity. Qed.
End Outer.
