(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Arr Frame Mem SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileFrameA GzipReadFileEntryA GzipReadFileFinishA
  GzipReadFileTurnsA GzipReadFrameA GzipReadFileLoopA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module F := GzipReadFrameA.
Module Turns := GzipReadFileTurnsA.
Module P := TrampSysStmt.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation depth := TrampSysStmt2SA.READ_DEPTH_A.
Local Notation tab := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation fin := (P.SYS_END AddrAS.d_fabsent).
Local Ltac number := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].
Section After.
Context {rc:runConstT}.

Theorem finish resv T L R st d lb lib fk lo B p fd n ps caller sp gp tp fr fc before
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 E r bytes sy err ms :
  let SP:=bv_unsigned sp in
  let frame:=GzipReadFileEntryA.grd_spill3A j0 p E++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller in
  0<n<=32768 -> 0<r -> AddrAS.img_hi<=p -> p+248<=ATOP ->
  F.grd_st_preA p before R SP lo frame -> rw_cells psegsAS before (p+16) [C8 (wz ps)] ->
  Turns.exit resv T L R st d lb lib fk lo B p fd n SP (wz n) (wz 0) gp tp fr fc before r bytes sy err ms ->
  evtF psegsAS R (fun ret=>exists i0 i1 i2 y1 y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 final,
    ret=MS (mkR caller sp gp tp i0 i1 i2 s0 s1 (wz n) y1 y2 y3 y4 y5 y6 y7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc caller) fc None final (seg_rom psegsAS) /\
    rw_cells psegsAS final io [CB (length bytes) (map (Z_to_bv 8) bytes)] /\
    rw_cells psegsAS final (p+16) [C8 (wz (ps+n))] /\
    C.gzc_sys_cellsA final sy /\ rw_cells psegsAS final (C.gzc_errno_addrA tp) [C4 (wz err)] /\
    munch [(io,io+n);(SP-4416,SP);(tab,fin);P.errno_ivl tp;(p+16,p+24)] before final /\
    wmono psegsAS before final /\ mem_inv psegsAS final /\ stk psegsAS final lo SP) ms.
Proof.
  intros SP frame width pos above bound (_ & (saved & _ & _ & geo & footprint) & apart & hfp) position
    (mx & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & -> & memory & _ & total).
  rewrite (proj2 (Z.leb_gt r 0) pos). specialize (total pos). rewrite total.
  destruct memory as (ready & pin & loop & erange & data & unused & changes & wm).
  destruct loop as (_ & _ & _ & _ & _ & block & _).
  pose proof geo as (room & alg & ceiling & high & image).
  assert (word:bv_unsigned (wz (SP-272))=SP-272) by (apply unsigned_lit;unfold HIGHMEM_LO in high;lia).
  destruct ready as [(_ & _ & _ & _ & _ & syst & eno & _ & floor & valid & _) (thread & _)].
  destruct syst as (cells & stack & stackroom & _). destruct eno as (errcell & _).
  change (C.gzc_sys_cellsA mx sy) in cells. change (rw_cells psegsAS mx (C.gzc_errno_addrA tp) [C4 (wz err)]) in errcell.
  rewrite word in stack,stackroom. change (ATOP+4096<=lo) in floor.
  unfold Turns.writes in changes;rewrite word in changes. change depth with 4144 in changes,stackroom.
  assert (fixed:fin<=AddrAS.img_hi /\ io+32768<=AddrAS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAS.img_hi)
     by (repeat split;number).
  assert (frame_len:cells_size frame=272%nat) by reflexivity.
  assert (saved':rw_cells psegsAS mx (SP+ -272) frame).
  { eapply rw_cells_transport;[exact saved|exact changes|exact wm|]. rewrite frame_len.
    unfold P.errno_ivl;rewrite thread;cbn [disjoint_from];intuition lia. }
  assert (position':rw_cells psegsAS mx (p+16) [C8 (wz ps)]).
  { eapply rw_cells_transport;[exact position|exact changes|exact wm|]. unfold P.errno_ivl;rewrite thread;cbn [disjoint_from cells_size csize];intuition lia. }
  eapply evtF_mono.
  - eapply (GzipReadFileFinishA.finish caller sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      _ i0 i1 i2 (wz 0) (wz r) y2 y3 y4 y5 y6 y7 i3 i4 i5 i6 fr fc mx p n ps R lo j0 E);[|exact position'|lia].
    exact (conj block (conj (conj saved' (conj stack (conj valid (conj geo footprint)))) (conj apart hfp))).
  - intros ret (v1 & v2 & mf & -> & updated & delta & mono & valid' & full).
    exists i0,i1,i2,v1,v2,y3,y4,y5,y6,y7,i3,i4,i5,i6,mf;split;[reflexivity|].
    assert (ag:DrvAgree.magree psegsAS (fun a=>~(p+16<=a<p+24)) mx mf).
    { intros a range off. split;[apply delta;rewrite wa_unsigned by lia;change (~(p+16<=a<p+24) /\ True);tauto|apply mono]. }
    split.
    + eapply rw_cells_transport;[exact data|exact delta|exact mono|]. cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,total;intuition lia.
    + split;[exact updated|]. split.
      * eapply SysCellsP.sys_cells_magree;[exact ag| |exact cells]. intros a range;lia.
      * split.
        -- eapply rw_cells_transport;[exact errcell|exact delta|exact mono|]. rewrite thread;cbn [disjoint_from cells_size csize];intuition lia.
        -- split.
           ++ intros x off. transitivity (mx x);[apply delta|apply changes];unfold P.errno_ivl in *;cbn [outside] in *;intuition lia.
           ++ split;[eapply wmono_trans;[exact wm|exact mono]|exact (conj valid' full)].
Qed.
End After.
