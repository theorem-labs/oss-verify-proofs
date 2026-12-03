(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk ZBridge Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadSkipNx GzRdSFuel GzStateBlkA LibBlkMapA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzDpostSeqA GzReadSAW2 GzWriteSA GzRepsCA GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcInvokeA GzipReadCallFrameA GzipSkipGlobalsA
  GzipSkipCallStateA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module U := GzipSkipCallStateA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Local Notation pin := (GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA).
Local Notation db := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation fuel := GzReadM.GZ_RD_FUEL.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (d_blocks d) lib).
Section Call.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (U.pre resv C.gzc_glob_shzA).
Lemma prepare size link D child L R m st d lb lib fk ra sp tp fc lo B :
  0<=size -> size mod 16=0 -> bv_unsigned link mod 2=0 -> 0<child<=D-size -> db<=child -> pre D 0 L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> d_alloc_n d+15<2^31 -> mem_inv image m -> stk image m lo (bv_unsigned sp-size) ->
  U.pre resv GzipSkipGlobalsA.globals (Z.max child db) 15 L R m st d lb lib fk link (wz (bv_unsigned sp-size)) tp fc lo B.
Proof.
  intros nonnegative aligned even fits depth prepared pinned budget valid stack. rewrite Z.max_l by exact depth.
  assert (parent:pre D 15 L R m st d lb lib fk ra sp tp fc lo B).
  { destruct prepared as [data (a & b & c & h & e & f & j & i & _ & rest)].
    exact (conj data (conj a (conj b (conj c (conj h (conj e (conj f (conj j (conj i (conj budget rest)))))))))). }
  pose proof (proj1 parent) as (_ & _ & _ & _ & cap & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  assert (inner:pre child 15 L R m st d lb lib fk link (wz (bv_unsigned sp-size)) tp fc lo B).
  { eapply (GzDpostSeqA.gz_call_pre_pushA image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
      atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D 15 child 15 L R m m st d lb lib fk ra link sp tp fc (bv_unsigned sp-size) lo B);
      first [exact parent|exact even|lia|reflexivity|exact valid|exact stack|split;[apply wmono_refl|reflexivity]]. }
  destruct inner as [(a & b & c & h & e & f & j & i & k & l & rt & glob & rest) meta].
  rewrite (proj1 meta) in pinned. split;[|exact meta].
  exact (conj a (conj b (conj c (conj h (conj e (conj f (conj j (conj i (conj k (conj l (conj rt (conj (conj glob pinned) rest)))))))))))).
Qed.

Lemma inputs m d lib p g lb :
  handle m d lib p g -> gz_mode g=GZ_READ -> GzipGetcInvokeA.conditions g -> GzReadSAW2.rd_f2sA g d ->
  GzReadSkipNx.skip_nx fuel (GzRdSFuel.GZ_RD_SFUEL g) g (ZHooksS.gs0 d) /\ GzUngetcInvP.INV g /\
  GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib).
Proof.
  intros hand mode [eof fresh] state.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  pose proof (GzipGetcInvokeA.msgok m d lib p g hand) as msg.
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 hand)))) as ranges.
  split;[eapply GzReadSkipNx.skip_nx_entry;[exact (conj rh msg)|exact (conj wb (conj wq ui))|
    exact (proj1 (proj2 state))|exact copy|exact eof|exact (proj1 state)|apply Nat.le_refl|apply Nat.le_refl]|].
  split;[exact (conj rh (conj (conj wb (conj wq ui)) (conj msg (conj copy (conj eof (conj fresh ranges))))))|].
  destruct (proj2 hand) as (ids & listed & unique). split;[exact ids|]. split;[|exact unique].
  intros b hit. destruct (listed b hit) as (k & mapped & member). exists k;split;[exact mapped|apply in_or_app;now right].
Qed.
End Call.
