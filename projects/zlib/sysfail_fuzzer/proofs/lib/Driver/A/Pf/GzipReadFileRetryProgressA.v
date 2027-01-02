(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadFileErrorModel GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzReadSA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadUpdateA GzipReadFileEntryA
  GzipReadFileFinishA GzipReadFileEofA GzipReadFileHandleA GzipReadFileErrorFinishA GzipReadFileReportKeepA GzipGetcBufferedFrameA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Theorem run_at {rc:runConstT} L R st d lb lib fk p g n prior bytes suffix m top lo j0 E
    caller_ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let offset:=Z.of_nat (length prior) in let got:=Z.of_nat (length bytes) in let gf:=gz_set_again 1 g in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra in
  let frame:=GzipReadFileEntryA.grd_spill3A j0 p E++saved in
  0<got<n -> offset+n<=32768 -> gz_mode g=GZ_READ -> GzipReadFileHandleA.room g got -> ATOP<=top-272 ->
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p gf ->
  F.grd_st_preA p m R top lo frame -> GzReadSA.buf_bytesA io (prior++bytes) m ->
  rw_cells psegsAS m (io+offset+got) [CB (Z.to_nat (n-got)) suffix] ->
  evtF psegsAS R (fun ms=>exists r9 y1 y2 mf,
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz n) (wz (io+offset+got)) (wz n) (wz (n-got)) (wz (offset+got)) r9
      link gp tp t0 t1 t2 (wz 0) y1 y2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf top /\
    handle mf d lib p (GzipReadFileModel.advance gf got) /\ F.grd_st_preA p mf R top lo frame /\
    (exists j8 j56,F.grd_st_preA p mf R top lo (F.grd_spill2A j0 j8 j56 p++saved)) /\
    GzReadSA.buf_bytesA io (prior++bytes) mf /\ rw_cells psegsAS mf (io+offset+got) [CB (Z.to_nat (n-got)) suffix] /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] /\ munch [(p+16,p+24)] m mf /\ wmono psegsAS m mf)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz (io+offset)) (wz n) (wz n) (wz offset) (wz got)
      link gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros offset got gf saved frame short width mode bound floor heap hand ready prefix tail.
  pose proof ready as (blk & (stack_cells & stack & inv & geo & area) & away & ptr_area).
  destruct (GzipReadFileFinishA.spill m (top + -272) j0 p E saved stack_cells) as (j8 & j56 & cells).
  set (spills:=F.grd_spill2A j0 j8 j56 p++saved) in *.
  assert (entry:F.grd_st_preA p m R top lo spills) by
    exact (conj blk (conj (conj cells (conj stack (conj inv (conj geo area)))) (conj away ptr_area))).
  destruct (GzipReadFileReportKeepA.fields m _ p gf (proj1 (proj1 hand)) mode) as (_ & position & _).
  eapply evtF_mono.
  - eapply GzipReadUpdateA.gz_read_update_more_walkA with (a0:=wz 0)(n:=got)(len:=n)(got:=offset)(ps:=gz_pos g)(lo:=lo)
      (j0:=j0)(j8:=j8)(j56:=j56).
    + split;[exact entry|]. split;[exact position|lia].
    + exact (proj2 short).
  - intros ms (r9 & y1 & y2 & mf & -> & advanced & writes & after).
    destruct after as (cells' & inv' & stack' & mono).
    assert (exact_frame:rw_cells psegsAS mf (top + -272) frame).
    { eapply rw_cells_transport;[exact stack_cells|exact writes|exact mono|].
      change (disjoint_from [(p+16,p+24)] (top + -272) 272);cbn [disjoint_from];intuition lia. }
    pose proof (GzipReadFileEofA.after_field _ _ _ _ _ _ frame frame (p+16) (p+24) ready ltac:(lia) ltac:(lia) writes
      (conj exact_frame (conj inv' (conj stack' mono)))) as ready'.
    pose proof (GzipReadFileErrorFinishA.handle_advance L R st d lb lib fk m mf p gf top got heap hand mode bound
      floor ltac:(unfold offset in width;lia) writes mono advanced) as resumed.
    destruct (GzipGetcBufferedFrameA.block m d lib p gf hand) as (k & member & address & _).
    assert (listed:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;now right).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as lower.
    change (AddrAS.img_hi<=ab3_addr k) in lower. assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
    exists r9,y1,y2,mf. split;[reflexivity|]. split;[exact resumed|]. split;[exact ready'|].
    split.
    + exists j8,j56. destruct ready' as (blk' & (_ & _ & _ & geo' & area') & away' & ptr_area').
      exact (conj blk' (conj (conj cells' (conj stack' (conj inv' (conj geo' area')))) (conj away' ptr_area'))).
    + split.
      * eapply rw_cells_transport;[exact prefix|exact writes|exact mono|].
        cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,length_app,Nat2Z.inj_add;fold offset got;intuition lia.
      * split.
        -- eapply rw_cells_transport;[exact tail|exact writes|exact mono|].
           cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia.
        -- exact (conj advanced (conj writes mono)).
Qed.

Theorem run {rc:runConstT} L R st d lb lib fk p g n bytes suffix m top lo j0 E
    caller_ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let got:=Z.of_nat (length bytes) in let gf:=gz_set_again 1 g in
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra in
  let frame:=GzipReadFileEntryA.grd_spill3A j0 p E++saved in
  0<got<n -> n<=32768 -> gz_mode g=GZ_READ -> gz_eof g=0 -> GzBoundS.gz_bndU g -> ATOP<=top-272 ->
  H.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p gf ->
  F.grd_st_preA p m R top lo frame -> GzReadSA.buf_bytesA io bytes m ->
  rw_cells psegsAS m (io+got) [CB (Z.to_nat (n-got)) suffix] ->
  evtF psegsAS R (fun ms=>exists r9 y1 y2 mf,
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz n) (wz (io+got)) (wz n) (wz (n-got)) (wz got) r9
      link gp tp t0 t1 t2 (wz 0) y1 y2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf top /\
    handle mf d lib p (GzipReadFileModel.advance gf got) /\ F.grd_st_preA p mf R top lo frame /\
    (exists j8 j56,F.grd_st_preA p mf R top lo (F.grd_spill2A j0 j8 j56 p++saved)) /\
    GzReadSA.buf_bytesA io bytes mf /\ rw_cells psegsAS mf (io+got) [CB (Z.to_nat (n-got)) suffix] /\
    rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos g+got))] /\ munch [(p+16,p+24)] m mf /\ wmono psegsAS m mf)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz io) (wz n) (wz n) (wz 0) (wz got)
      link gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros got gf saved frame short width mode eof bounded floor heap hand ready prefix tail.
  pose proof (run_at L R st d lb lib fk p g n [] bytes suffix m top lo j0 E caller_ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc short ltac:(cbn;lia) mode
    (GzipReadFileHandleA.initial_room g got bounded ltac:(lia)) floor heap hand ready prefix tail) as step.
  cbn [length Z.of_nat app] in step. rewrite Z.add_0_l in step. exact step.
Qed.
