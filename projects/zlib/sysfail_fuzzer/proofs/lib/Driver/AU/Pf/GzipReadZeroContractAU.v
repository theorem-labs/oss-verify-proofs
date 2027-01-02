(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzReadSAU GzReadSAUW2 GzRepsCAU
  GzCallAU GzCallInstSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadModeAU GzRdOpsNrPfAU GzRdOpsKNrPfAU GzipReadEmptyAU GzipReadFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module S := GzReadSAUW2.
Module F := GzipReadFrameAU.
Local Notation AI := AInstanceFSAU.AI_SA.
Section Contract.
Context {rc:runConstT} (resv:list (Z*Z)) (loc:Z).
Local Notation spec depth := (@S.gz_read_stmtSAUW2K rc (C.gzc_AHEAPA AI) (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_RATPA
    C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv) (C.gzc_aclientA AI)
    loc resv GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA depth).

Definition at_length (depth len:Z) : Prop.
Proof.
  let statement := eval hnf in (spec depth) in
  lazymatch statement with
  | forall (p:Z) (g:gzst) (a1 a2:word) (b n:Z), @?body p g a1 a2 b n =>
      exact (forall p g a1 a2 b, body p g a1 a2 b len)
  end.
Defined.

Theorem zero depth : F.frame_size<=depth -> at_length depth 0.
Proof.
  intros fits p g b1 b2 b address zero_len _ fuel skip_fuel _ _ L R d st lb lib fk m ra sp gp tp
    t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc lo B (file & -> & ->) pre rep owned (_ & rh & wq & ui & msg & wb & copy & _) _ (_ & ([junk dst] & _) & _) _ _.
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (([]:list Z),g) d st).
  { reflexivity. }
  destruct (GzRdOpsNrPfAU.nr_entryA (C.gzc_AHEAPA AI) C.gzc_sched_repA C.gzc_rauxv_okA
      C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA
      C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L => AMalloc_iface.aresv_ok L resv)
      GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA
      ltac:(apply C.gzc_sys_pre_lawA) ltac:(apply C.gzc_aheap_below_lawA)
      ltac:(apply C.gzc_aheap_fp_lawA) ltac:(apply C.gzc_rt_shbase_lawA)
      depth GzReadPW2.GZREAD_TICKS_W F.frame_size L R m st d lb lib fk ra sp tp fc lo B p g
      ltac:(unfold F.frame_size in *;lia) pre rep owned)
      as (inv & stack & geo & fp & _ & _ & (lower & upper) & floor & room & blocks).
  eapply evtF_mono.
  { eapply GzipReadEmptyAU.native;[exact zero_len|exact (conj inv (conj stack (conj geo fp)))]. }
  intros ms (mf & -> & changes & valid & restored & writable).
  assert (changed:GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp) m mf).
  { split;[exact writable|]. intros x away. apply changes. clear -away geo. destruct geo as (deep & _).
    cbn [outside]. intuition lia. }
  exists t0,t1,t2,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr,fc,mf,lib. split;[reflexivity|].
  split;[eapply GzRdOpsNrPfAU.nr_callpostA with (RNG:=R);first [eassumption|GzipReadModeAU.frame_law]|].
  split;[intros id e k _ _ mapped;eapply bmapA_In;exact mapped|].
  split.
  { destruct owned as (uniq & listed & ids). split;[exact uniq|]. split;[|exact ids].
    intros id member. destruct (listed id member) as (k & mapped & _). exists k;split;[exact mapped|eapply bmapA_In;exact mapped]. }
  split;[intros id e lookup;left;exact lookup|].
  pose proof (proj1 (GzRdOpsKNrPfAU.nr_reppost _ _ ltac:(GzipReadModeAU.frame_law) ltac:(GzipReadModeAU.frame_law)
      m mf _ p g (lb++lib) lo (bv_unsigned sp) rep owned blocks lower upper floor changed)) as rep'.
  assert (empty:rw_cells psegsAUS mf b [CB 0 []]).
  { assert (nil:junk=[]) by (destruct dst as [[[size _] _] _];destruct junk;[reflexivity|discriminate]).
    subst junk. eapply GzStateP.rw_cells_agree;[exact dst|exact writable|].
    intros x impossible. change (b<=x<b+0) in impossible. lia. }
  split;[exact (conj (conj rep' rh) (conj wq (conj ui copy)))|].
  split;[exact empty|]. split;[unfold S.blk_mkeepA;intros;reflexivity|]. split;[now exists []|cbn;lia].
Qed.
Theorem positive_suffices depth :
  F.frame_size <= depth ->
  (forall n, 0 < n <= GzReadM.GZ_RD_LEN_MAX -> at_length depth n) -> spec depth.
Proof.
  intros fits positive p g a1 a2 b n address length bound.
  destruct (Z.eq_dec n 0) as [->|nonzero].
  - exact (zero depth fits p g a1 a2 b address length bound).
  - exact (positive n ltac:(lia) p g a1 a2 b address length bound).
Qed.
End Contract.
