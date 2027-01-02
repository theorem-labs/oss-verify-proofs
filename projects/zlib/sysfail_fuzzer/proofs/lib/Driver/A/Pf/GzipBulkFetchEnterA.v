(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Frame Cells Step Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFetchA GzipReadEofA GzipBulkReadHeadA GzipBulkReadFieldsA.
Import ListNotations. Local Open Scope Z_scope.
Module M:=GzipReadFrameA. Module W:=GzipReadFetchA. Module E:=GzipReadEofA.
Local Notation img:=psegsAS. Local Notation wz:=(Z_to_bv 64).
Local Notation rep:=(GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation slots p a b c regs:=(M.grd_spill2A a b c p++regs).
Section Head.
Context (R:footprint) (m:word->option byte) (lo p dst got n:Z)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (fc:bv 32).
Local Notation top:=(bv_unsigned sp). Local Notation regs:=(M.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Definition at_mode ms:=exists j0 j8 j56 r4 link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  ms=M.grd_ms2A (AddrAS.f_gz_read+1108) p (wz n) (wz dst) r4 (wz n) (wz got) (wz 0) link gp tp
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\ M.grd_st_preA p m R top lo (slots p j0 j8 j56 regs).
Definition at_fetch ms:=exists j0 j8 j56 r4 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
  ms=M.grd_ms2A AddrAS.f_gz_fetch p (wz n) (wz dst) r4 (wz n) (wz got) (wz 0) (wz (AddrAS.f_gz_read+1176)) gp tp
    t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\ M.grd_st_preA p m R top lo (slots p j0 j8 j56 regs).

Lemma empty g tab ms : rep m tab p g -> GzReadM.gz_rhinv g -> 0<n<=32768 -> gz_have g=0 ->
  ~(gz_eof g<>0 /\ gz_avail_in g=0) ->
  GzipBulkReadHeadA.at_head R m lo p dst got n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
  evtF img R at_mode ms.
Proof.
  intros repr read width none live (j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & saved).
  destruct (GzipBulkReadFieldsA.dispatch m tab p g repr read) as (have & eof & pending & _ & _ & _ & er & ar & _).
  rewrite none in have. destruct (Z.eq_dec (gz_eof g) 0) as [end_|end_].
  - rewrite end_ in eof. eapply evtF_mono.
    + eapply E.gz_read_loop_nohave_noeof_walkA;first [exact saved|eassumption|lia].
    + intros last ->. unfold at_mode;repeat match goal with |- exists _,_ => eexists end;split;[reflexivity|exact saved].
  - eapply evtF_mono.
    + eapply E.gz_read_loop_nohave_pend_walkA;first [exact saved|eassumption|lia].
    + intros last ->. unfold at_mode;repeat match goal with |- exists _,_ => eexists end;split;[reflexivity|exact saved].
Qed.
Lemma run g tab ms : rep m tab p g -> GzReadM.gz_rhinv g -> 0<n<=32768 -> GzReadLoopInvP.C_FETCH n g ->
  GzipBulkReadHeadA.at_head R m lo p dst got n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
  evtF img R at_fetch ms.
Proof.
  intros repr read width [none [live branch]] start.
  eapply evtF_cut;[exact (empty g tab ms repr read width none live start)|].
  intros mid (j0 & j8 & j56 & r4 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & saved).
  destruct (GzipBulkReadFieldsA.dispatch m tab p g repr read) as (_ & _ & _ & mode & size & _ & _ & _ & sz & how).
  destruct (Z.eq_dec (gz_how g) 0) as [look|notlook].
  - rewrite look in mode. eapply evtF_mono.
    + eapply W.gz_read_mode_fetch_look_walkA;first [exact saved|exact mode].
    + intros last ->. unfold at_fetch;repeat match goal with |- exists _,_ => eexists end;split;[reflexivity|exact saved].
  - unfold LOOK in branch;rewrite Z.min_l in branch by lia. eapply evtF_mono.
    + eapply W.gz_read_mode_fetch_small_walkA;first [exact saved|eassumption|lia].
    + intros last (tmp & ->). unfold at_fetch;repeat match goal with |- exists _,_ => eexists end;split;[reflexivity|exact saved].
Qed.
End Head.
