(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame Arr ZBridge SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzStateA GzWriteSA GzRepsCA TrampSysStmt2SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShzBandSA ASpKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileCallA GzipFetchFileFrameA
  GzipReadFileStartFrameA GzipReadFileFrameA GzipReadFilePostA GzipReadRetryReportA GzipReadFrameA
  GzipRuntimePinA WriterCommitA.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchFileFramesA.
Module FC := GzipFetchFileFramesA.
Module F := GzipReadFrameA.
Module C := GzCallInstSA.
Module P := TrampSysStmt.
Module Start := GzipReadFileStartFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).
Local Notation back := (wz (AddrAS.f_gz_fetch+808)).
Local Notation depth := TrampSysStmt2SA.READ_DEPTH_A.
Local Notation low := (P.PLAN_TAB AddrAS.d_fabsent).
Local Notation high := (P.SYS_END AddrAS.d_fabsent).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Theorem prepare_with_eof {rc:runConstT} incoming kind resv D T L R st d lb lib fk p g len cap fd out ra sp tp fc lo B
    outer saved j before mid original :
  let SP:=bv_unsigned sp in let top:=SP + -FC.size kind in let q:=top + -208 in let E:=C.gzc_errno_addrA tp in
  FC.fetch_depth kind<=D -> 0<len<=32768 -> 0<cap -> AddrAS.img_hi<=p -> p+248<=ATOP -> AddrAS.img_hi<=out -> out+cap<=ATOP ->
  (p+248<=out \/ out+cap<=p) -> Start.pre resv D T L R before st d lb lib fk ra sp tp fc lo B ->
  pin before tp -> handle before d lib p g -> FC.saved kind p before R SP lo outer -> Z.of_nat (cells_size outer)=FC.size kind ->
  GzStateA.blk_shA before out cap -> rw_cells psegsAS before out [CB (Z.to_nat cap) original] ->
  rw_cells psegsAS before (p+28) [C4 (wz fd)] -> rw_cells psegsAS before (p+88) [C4 (wz incoming)] ->
  GzipFetchFileCallA.first_memory p out top q E before mid saved j ->
  GzipFetchFileFrameA.pre resv depth T L R mid st (GzipReadFileFrameA.state d (sy d) 0) lb lib fk back (wz q) tp fc lo B /\
  pin mid tp /\ FC.saved kind p mid R SP lo outer /\ GzStateA.blk_shA mid out cap /\
  rw_cells psegsAS mid out [CB (Z.to_nat cap) original] /\ rw_cells psegsAS mid (p+28) [C4 (wz fd)] /\
  rw_cells psegsAS mid (p+88) [C4 (wz incoming)].
Proof.
  intros SP top q E deep width cap_pos hhigh hlow ohigh olow apart entry pinned hand
    (block & (caller & stack & _ & geo & fp) & disjoint & fields) size owned data descriptor eof
    (local & ptr & flag & zero & have & changed & wm & valid).
  pose proof (FC.size_ok kind) as (outer_width & align & inner_align & minimum). unfold FC.fetch_depth in deep.
  pose proof entry as [(_ & _ & _ & _ & _ & syscall & _ & _ & floor & _)
    (thread & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ syscall) as (system & stack0 & room). fold SP in room,stack0.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc) as alo. pose proof (@ATOP_hi rc) as ahi.
  assert (bounds:0<=E /\ E+4<=AddrAS.img_hi /\ E+4<=SHB /\ (E+4<=low \/ high<=E) /\ high<=AddrAS.img_hi /\
      0<AddrAS.img_hi /\ HIGHMEM_LO<=q /\ SP<=2^47).
  { pose proof geo as (_ & _ & ceiling & _ & _). unfold E;rewrite thread.
    repeat split;first [num|left;num|right;num|unfold q,top,HIGHMEM_LO,ATOP_MIN in *;lia]. }
  assert (sys:C.gzc_sys_cellsA mid (sy d)).
  { eapply SysCellsP.sys_cells_magree;[exact (DrvAgree.magree_of_munch psegsAS _ _ _ changed wm)| |exact system].
    intros a inside. change (low<=a<high) in inside. clear -inside bounds hhigh hlow room floor deep outer_width;unfold q,top in *;cbn [outside];intuition lia. }
  assert (full:stk psegsAS mid lo SP) by (eapply WriterCommitA.stack_up;[exact stack0|exact wm|unfold ATOP_MIN in *;lia]).
  assert (wider:munch [(AddrAS.d_sc_io,AddrAS.d_sc_io+len);(SP-(FC.size kind+208),SP);(low,high);P.errno_ivl tp;
    (p+8,p+16);(p+76,p+80);(p,p+4)] before mid).
  { intros x off;apply changed;clear -off outer_width;unfold q,top,E,P.errno_ivl in *;cbn [outside] in *;intuition lia. }
  pose proof (GzipReadFilePostA.restore resv D T L R before mid st d lb lib fk ra sp tp fc lo B len p g (FC.size kind+208)
    [(p+8,p+16);(p+76,p+80);(p,p+4)] _ 0 ltac:(lia) ltac:(lia) entry (proj1 pinned) hand
    ltac:(repeat constructor;cbn;lia) wider wm valid full sys zero) as after.
  subst tp. destruct (GzipReadRetryReportA.next_budget resv D T T L R R before mid st st d _ lb lib lib fk ra sp fc fc
    lo B p g len ra even ltac:(lia) ltac:(lia) entry pinned hand after eq_refl eq_refl (Z.le_refl _) ticks) as (parent & strong).
  split.
  - replace q with (SP-(FC.size kind+208)) by (unfold q,top;ring).
    eapply Start.push_pre with (D:=D)(ra:=ra);first [exact parent|exact valid|exact full|reflexivity|change (FC.size kind+208+4144<=D);lia|lia].
  - split;[exact strong|].
    assert (legal:ASpKitSA.win_amem [(q,top);(p+8,p+16);(p+76,p+80);(p,p+4);(E,E+4)]).
    { pose proof block as (_ & _ & h). clear -h bounds room deep floor outer_width. constructor;[cbn [fst snd];right;unfold q,top in *;lia|].
      do 3 (constructor;[cbn [fst snd];unfold amem_rng in *;intuition lia|]).
      constructor;[cbn [fst snd];left;lia|constructor]. }
    assert (keep:forall a cs,AddrAS.img_hi<=a -> (top<=a \/ a+Z.of_nat (cells_size cs)<=q) ->
      (a+Z.of_nat (cells_size cs)<=p \/ p+4<=a) -> (a+Z.of_nat (cells_size cs)<=p+8 \/ p+16<=a) ->
      (a+Z.of_nat (cells_size cs)<=p+76 \/ p+80<=a) ->
      rw_cells psegsAS before a cs -> rw_cells psegsAS mid a cs).
    { intros a cs above s x y z c;eapply rw_cells_transport;[exact c|exact changed|exact wm|];clear -above s x y z bounds;cbn [disjoint_from];intuition lia. }
    split.
    + split;[eapply gz_blkA_munch;[lia| |exact block|exact changed];intros a band;pose proof block as (_ & _ & h);
        clear -h band bounds;unfold amem_rng in *;cbn [outside];intuition lia|].
      split;[|exact (conj disjoint fields)]. split;[apply keep;first [exact caller|rewrite size;unfold q,top;clear -room floor hlow deep outer_width;lia|unfold q,top;clear -room floor hlow deep outer_width;lia]|].
      split;[eapply WriterCommitA.stack_up;[exact stack|exact wm|unfold ATOP_MIN in *;lia]|exact (conj valid (conj geo fp))].
    + split.
      * split;[eapply ShzBandSA.shz_munch_bandSA;[exact (proj1 owned)|exact changed|exact legal|lia|lia|lia]|exact (proj2 owned)].
      * split;[apply keep;first [exact data|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;unfold q,top in *;intuition lia|lia]|].
        split;apply keep;first [exact descriptor|exact eof|cbn [cells_size csize];unfold q,top in *;intuition lia|lia].
Qed.

Definition prepare_for {rc:runConstT} := @prepare_with_eof rc 0.

Definition prepare {rc:runConstT} := @prepare_for rc FC.gz_read.
