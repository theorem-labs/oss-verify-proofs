(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA LayoutA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AFakeOkAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt A_tmallocStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU UncompressDecodeLayoutA UncompressImageA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetPreAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module G := GzInflCallSAU.
Module M := AMalloc_iface.
Module I := AInstanceFSAU.
Local Notation AI := I.AI_SA.
Local Notation segs := psegsAUS.
Local Notation wz := (Z_to_bv 64).

Section Runtime.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre := (@GzCallAU.gz_call_preA rc segs AddrAUS.img_lo AddrAUS.img_hi
  (M.AHEAP AI) C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA
  C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun L=>M.aresv_ok L resv)).

Theorem runtime D T L R m st d lb lib fk ra sp tp fc lo B depth :
  0<depth<=D -> 1<=T -> pre D T L R m st d lb lib fk ra sp tp fc lo B ->
  G.gzi_hook_preAU AI resv L R d st lb lib fk m ra sp tp fc lo depth /\
  rw_cells segs m A_tmallocStmt.tm_errno [C4 (wz (DslZlibS.zt_errno (DState.d_t d)))] /\
  uar_on segs m /\ shbase_ok segs m /\ AFake_iface.afake_rng L R /\
  ABase.ablk (ABase.al_fake L) (ABase.al_fake L+AFake_iface.FAKESZ) /\
  bv_unsigned sp+16<ABase.al_top L /\ UncompressImageA.image m.
Proof.
  intros stack ticks call.
  destruct (GzipLookResetPreAU.hook resv D T L R m st d lb lib fk ra sp tp fc lo B depth stack ticks call)
    as (heap & reserved & (_ & sched1 & sched2) & related & cells & sched & tick & room & cfg & (ids & unique)
      & inv & rt & space & page & high & enough & top & align & shadow & thread & even & frm & footprint).
  assert (client : A_tmallocStmt.tmalloc_ciA (M.aci AI)).
  { split;[exact sched1|]. split;[exact sched2|].
    exact UncompressDecodeLayoutA.errno. }
  split.
  - unfold G.gzi_hook_preAU.
    repeat first [assumption | match goal with |- _ /\ _ => split end].
  - destruct call as [(_ & _ & _ & _ & _ & _ & errno & _ & _ & _ & _ & globals & _)
       (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ceiling & _)].
    pose proof (C.gzc_errno_cell_lawA _ _ _ _ _ errno) as err_cell.
    rewrite thread in err_cell.
    pose proof heap as native. rewrite I.AI_SA_E in native.
    pose proof (AFakeOkAU.afake_factsAU _ _ _ _ _ _ native) as [rng _].
    pose proof (I.AHI_fake_geo _ _ _ _ _ native) as (_ & geo & _).
    exact (conj err_cell (conj (proj1 (proj2 rt)) (conj (proj1 rt) (conj rng
      (conj geo (conj ceiling (UncompressImageA.globals m globals))))))).
Qed.

Lemma fake_slot L lb lib fk :
  FrameOccA.sm_free L fk 0 -> FrameOccA.sm_free L (GzCallAU.gz_blocksA lb lib fk) 0.
Proof.
  intros (pos & index & free). exists pos;split;[exact index|].
  intros listed. apply in_app_or in listed as [mapped|busy];[|now apply free].
  apply in_map_iff in mapped as ([[id base] length] & eq & _). discriminate.
Qed.
End Runtime.
