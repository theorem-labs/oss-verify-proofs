(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU GzipBulkFileFrameAU GzipReadBufferPostAU
  GzipOpenSystemAU GzipOpenAfterAU WriterCommitAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module P:=TrampSysStmt. Module C:=GzCallInstSAU.
Local Notation wz:=(Z_to_bv 64). Local Notation io:=AddrAUS.d_sc_io.
Local Notation weak:=(GzCallAU.gz_locale_pinA psegsAUS AciLocaleSAU.LOCP_SAU).

Theorem restore {rc:runConstT} resv D T depth L R st d lb lib fk lo B ra sp tp fc child m mf inner low offset n sy err :
  0<D -> 0<=offset -> 0<=n -> offset+n<=32768 -> bv_unsigned sp-D<=low ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> weak m tp ->
  munch (F.writes low (bv_unsigned sp) tp (io+offset) n) m mf -> wmono psegsAUS m mf ->
  F.pre resv depth T L R mf st (F.state d sy err) lb lib fk child (wz inner) tp fc lo B ->
  F.pre resv D T L R mf st (F.state d sy err) lb lib fk ra sp tp fc lo B /\ weak mf tp.
Proof.
  intros deep from len fits lower entry pinned writes mono after.
  pose proof entry as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & valid0 & _)
                       (_ & _ & even & _ & _ & _ & _ & _ & ticks & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack0 & room).
  pose proof after as [(_ & _ & _ & _ & _ & sysp & errno & _ & _ & valid & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sysp) as (cells & _).
  set (rest:=[(bv_unsigned sp-D,bv_unsigned sp);(P.PLAN_TAB AddrAUS.d_fabsent,P.SYS_END AddrAUS.d_fabsent);P.errno_ivl tp]).
  assert (split_write:munch ((io+offset,io+offset+n)::rest) m mf).
  { intros x away;apply writes;unfold F.writes,rest,P.errno_ivl in *;cbn [outside] in *;intuition lia. }
  destruct (GzipReadBufferPostAU.split_writes_at (io+offset) n m mf rest split_write mono) as (copy & system & wm & wm').
  set (mp:=GzipReadBufferPostAU.copied_at (io+offset) n m mf) in *.
  assert (valid':mem_inv psegsAUS mp) by (apply stage_siteSA_io_proof.split_mem_invA;assumption).
  destruct (GzipBulkFileFrameAU.buffer_at resv D T L R m mp st d lb lib fk ra sp tp fc lo B offset n
    deep from len ltac:(lia) entry pinned copy wm valid') as (entry' & pinned').
  assert (stack:stk psegsAUS mf lo (bv_unsigned sp)).
  { eapply WriterCommitAU.stack_up;[exact stack0|exact mono|].
    change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc).
    assert (AddrAUS.img_hi<2147450880) by (apply Z.ltb_lt;reflexivity);lia. }
  pose proof (GzipOpenSystemAU.restore resv D T D L R st d lb lib fk lo B ra sp tp fc mp mf (bv_unsigned sp) sy err
    deep room (Z.le_refl _) entry' system wm' valid stack cells (proj1 errno)) as physical.
  exact (GzipOpenAfterAU.next resv D T D T L R R mp st d lb lib fk ra sp tp fc lo B st (F.state d sy err)
    mf lib fc ra entry' pinned' physical ltac:(lia) even eq_refl eq_refl (Z.le_refl _) ticks).
Qed.
