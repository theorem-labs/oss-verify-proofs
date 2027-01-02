(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadFileErrorModel GzBoundS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA GzipReadFileFinishA
  GzipReadUpdateA GzipReadEofA GzipReadEntryA GzipReadFileEofA GzipReadFileHandleA GzipGetcReadTraceA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation AI := AInstanceFSA.AI_SA.

Theorem finish_at caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p offset n got ps R lo j0 E :
  let SP:=bv_unsigned sp in
  F.grd_st_preA p m R SP lo (GzipReadFileEntryA.grd_spill3A j0 p E ++
    F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  0<=got<n -> n<2^31 -> rw_cells psegsAS m (p+16) [C8 (wz ps)] -> rw_cells psegsAS m (p+88) [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>exists y1 y2 mf,
    ms=MS (mkR caller_ra sp gp tp t0 t1 t2 s0 s1 (wz (offset+got)) y1 y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+got))] /\ munch [(p+16,p+24)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz (io+offset)) (wz n) (wz n) (wz offset) (wz got)
       live_ra gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP ready short width pos eof. pose proof ready as (block & (frame & stack & inv & geo & fp) & away & handle_fp).
  destruct (GzipReadFileFinishA.spill _ _ _ _ _ _ frame) as (j8 & j56 & saved).
  assert (pre:F.grd_st_preA p m R SP lo (F.grd_spill2A j0 j8 j56 p ++
      F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra))
    by (exact (conj block (conj (conj saved (conj stack (conj inv (conj geo fp)))) (conj away handle_fp)))).
  eapply evtF_cut.
  - eapply GzipReadUpdateA.gz_read_update_stop_walkA with (a0:=wz (-1))(n:=got)(len:=n)(got:=offset)(ps:=ps)(lo:=lo);
      [split;[exact pre|split;[exact pos|lia]]|lia].
  - intros ms (r9 & y1 & y2 & mf & -> & newpos & writes & post).
    pose proof (GzipReadFileEofA.after_field _ _ _ _ _ _ _ _ (p+16) (p+24) pre ltac:(lia) ltac:(lia) writes post) as ready'.
    destruct post as (frame' & inv' & stack' & mono).
    assert (eof':rw_cells psegsAS mf (p+88) [C4 (wz 0)]) by
      (eapply rw_cells_transport;[exact eof|exact writes|exact mono|cbn [disjoint_from cells_size csize];intuition lia]).
    eapply evtF_cut;[eapply GzipReadEofA.gz_read_tail_noeof_walkA;[exact ready'|exact eof']|].
    intros ms ->. destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ frame') as (j & merged).
    eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj merged (conj stack' (conj inv' (conj geo fp))))|].
    intros ms (-> & restored). unfold SP. rewrite Z_to_bv_bv_unsigned.
    exists y1,y2,mf. exact (conj eq_refl (conj newpos (conj writes (conj mono (conj inv' restored))))).
Qed.

Theorem handle_advance {rc:runConstT} L R st d lb lib fk m mf p h top got :
  AMalloc_iface.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  handle m d lib p h -> gz_mode h=GZ_READ -> GzipReadFileHandleA.room h got ->
  ATOP<=top-272 -> 0<=got<=32768 -> munch [(p+16,p+24)] m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos h+got))] ->
  handle mf d lib p (GzipReadFileModel.advance h got).
Proof.
  intros heap [[rep [rd wr]] owned] mode space floor width change mono pos.
  destruct (rd mode) as (rh & wq & ui & wb & copy).
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  assert (listed:gz_in_heapA lm h (lb++lib)).
  { destruct owned as (unique & locate & ids). split;[exact unique|]. split;[|exact ids].
    intros id belongs;destruct (locate _ belongs) as (k & found & member);exists k;split;[exact found|apply in_or_app;now right]. }
  assert (writes:munch (GzipReadFileHandleA.writes (top-272) top got p) m mf).
  { eapply munch_weaken;[|exact change]. intros x away;clear -away;unfold GzipReadFileHandleA.writes,TrampSysStmt.errno_ivl in away;cbn [outside] in *;tauto. }
  destruct (GzipReadFileHandleA.result_window L R st d lb lib fk m mf p h got got (top-272) top
    (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [] heap rep listed rh wq ui copy space
    ltac:(lia) ltac:(lia) floor writes mono pos) as (represented & in_heap & _).
  eapply (GzipGetcReadTraceA.returned_handle d lib mf p [] (GzipReadFileModel.advance h got));
    [exact represented|exact in_heap|exact wb].
Qed.

Theorem finish caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p n got ps R lo j0 E :
  let SP:=bv_unsigned sp in
  F.grd_st_preA p m R SP lo (GzipReadFileEntryA.grd_spill3A j0 p E ++
    F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  0<=got<n -> n<2^31 -> rw_cells psegsAS m (p+16) [C8 (wz ps)] -> rw_cells psegsAS m (p+88) [C4 (wz 0)] ->
  evtF psegsAS R (fun ms=>exists y1 y2 mf,
    ms=MS (mkR caller_ra sp gp tp t0 t1 t2 s0 s1 (wz got) y1 y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+got))] /\ munch [(p+16,p+24)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz io) (wz n) (wz n) (wz 0) (wz got)
       live_ra gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP ready short width pos eof.
  pose proof (finish_at caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     live_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p 0 n got ps R lo j0 E ready short width pos eof) as done.
  now rewrite Z.add_0_r,Z.add_0_l in done.
Qed.

Theorem handle_after {rc:runConstT} L R st d lb lib fk m mf p h top n got :
  AMalloc_iface.AHEAP AI L R (ModelA.psa_m st) (GzCallA.gz_blocksA lb lib fk) m ->
  handle m d lib p h -> gz_mode h=GZ_READ -> gz_eof h=0 -> GzBoundS.gz_bndU h ->
  ATOP<=top-272 -> 0<=got<n -> n<=32768 -> munch [(p+16,p+24)] m mf -> wmono psegsAS m mf ->
  rw_cells psegsAS mf (p+16) [C8 (wz (gz_pos h+got))] ->
  handle mf d lib p (GzipReadFileErrorModel.after_error h n got).
Proof.
  intros heap hand mode eof bounded floor short width writes mono pos.
  unfold GzipReadFileErrorModel.after_error. change (gz_eof (GzipReadFileModel.advance h got)) with (gz_eof h).
  rewrite eof,Z.eqb_refl;cbn [negb];rewrite Bool.andb_false_r.
  eapply handle_advance;first [eassumption|apply GzipReadFileHandleA.initial_room;[exact bounded|lia]|lia].
Qed.
