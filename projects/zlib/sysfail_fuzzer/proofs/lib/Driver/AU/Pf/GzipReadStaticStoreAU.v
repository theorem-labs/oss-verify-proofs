(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Walk Mem Cells Arr FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU SchedRepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GlobalShadowAU BufferSourceAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation io := AddrAUS.d_sc_io.
Local Notation wz := (Z_to_bv 64).
Definition outside_io (x:Z) := x<io \/ io+32769<=x.

Lemma apart a b : (b<=io \/ io+32769<=a) -> forall x,a<=x<b -> outside_io x.
Proof. unfold outside_io;intros;lia. Qed.
Local Ltac fixed := first [left;apply Z.leb_le;reflexivity|right;apply Z.leb_le;reflexivity].

Section Frame.
Context {rc:runConstT}.
Lemma preserve D L R m m' st d lb lib fk sp lo B n :
  0<=n<=32769 -> 0<D -> B<=2^47 ->
  GzHeapWriteAU.call_pre D L R m st d lb lib fk sp (wz C.gzc_RATPA) lo B ->
  munch [(io,io+n)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  GzHeapWriteAU.call_pre D L R m' st d lb lib fk sp (wz C.gzc_RATPA) lo B.
Proof.
  intros width depth ceiling (heap & map & ids & aux & cap & sys & errno & sched & floor & valid & rt & glob & shz & writable & foot & errfp) mu wm valid'.
  destruct sys as (cells & stack & deep & _ & sep & thread).
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc) as atop.
  assert (above:io+32769<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  assert (mg:DrvAgree.magree psegsAUS outside_io m m').
  { intros x range allowed. split;[apply mu;rewrite wa_unsigned by lia;unfold outside_io in allowed;cbn [outside];intuition lia|apply wm]. }
  assert (heap':H.AHEAP AI L R (ModelA.psa_m st) (GzCallAU.gz_blocksA lb lib fk) m').
  { eapply H.AI_frame;[exact heap|exact mu|exact wm|]. constructor;[|constructor]. cbn [fst snd].
    left;right;left. rewrite AInstanceFSAU.AI_SA_aci.
    lazymatch goal with |- exists iv, In iv ?rows /\ _ =>
      destruct (GlobalShadowAU.covb_ok rows io (io+32769) ltac:(vm_compute;reflexivity)) as (iv & inside & first & last)
    end.
    exists iv;split;[exact inside|];split;lia. }
  split;[exact heap'|]. split;[exact map|]. split;[exact ids|]. split.
  - destruct aux as (av & vs & r & rnd & head & vv & rr & rest).
    exists av,vs,r,rnd. split;[|split;[|split;[|exact rest]]].
    + eapply DrvAgree.rw_cells_magree;[exact mg|exact head|]. intros a loc.
      eapply (apart RAUXV_CELL (RAUXV_CELL+8));[fixed|exact loc].
    + eapply DrvAgree.bytes_at_magree;[exact mg|exact vv|]. intros a loc. right.
      destruct rest as (bounds & tail). clear -above floor atop deep cap bounds loc tail. intuition lia.
    + eapply DrvAgree.bytes_at_magree;[exact mg|exact rr|]. intros a loc. right.
      destruct rest as (bounds & tail). clear -above floor atop deep cap bounds loc tail. intuition lia.
  - split;[exact cap|]. split.
    + split.
      * eapply SysCellsP.sys_cells_magree;[exact mg| |exact cells]. intros a loc. eapply (apart (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) (TrampSysStmt.SYS_END AddrAUS.d_fabsent));[fixed|exact loc].
      * split;[|exact (conj deep (conj valid' (conj sep thread)))]. eapply ASpPresSAU.stk_munchA;[exact stack|exact mu|exact wm|].
        cbn [disjoint_from];intuition lia.
    + split.
      * destruct errno as (cell & rest). split;[|exact rest].
        eapply DrvAgree.rw_cells_magree;[exact mg|exact cell|]. intros a loc.
        eapply (apart (C.gzc_errno_addrA (wz C.gzc_RATPA)) (C.gzc_errno_addrA (wz C.gzc_RATPA)+4));[fixed|exact loc].
      * split.
        -- eapply SchedRepSAU.sched_repSAU_magree;[exact mg| |exact sched]. intros a [loc|loc];
           lazymatch type of loc with ?x <= _ < ?y => eapply (apart x y);[fixed|exact loc] end.
        -- split;[exact floor|]. split;[exact valid'|]. split.
           ++ eapply RtCellsHeapA.rt_cellsA_heap;[exact heap|exact heap'|exact rt].
           ++ split.
              ** eapply GlobShzTopSAU.glob_shzSAU_magree;[exact mg| |exact glob]. intros a (y & lower & ->).
                 unfold outside_io. right. change (io+32769<=AsanEmbed.shad y). rewrite Shadow.shad_div.
                 change (io+32769<=2147450880+y/8). change (0<=y<140737488355328) in lower.
                 assert (io+32769<=2147450880) by (apply Z.leb_le;reflexivity). lia.
              ** split.
                 --- eapply ASpPresSAU.shz0_munchA;[exact shz|exact mu|]. cbn [disjoint_from]. split;[right|exact I].
                     unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia.
                     assert (io+32769<=2147450880) by (apply Z.leb_le;reflexivity). lia.
                 --- split;[eapply wr_at_transport;[exact writable|exact wm]|exact (conj foot errfp)].
Qed.
End Frame.
