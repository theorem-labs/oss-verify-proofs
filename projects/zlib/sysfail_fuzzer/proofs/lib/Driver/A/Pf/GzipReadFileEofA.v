(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Walk Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFileEntryA
  GzipReadFileFinishA GzipReadFileEofWalkA GzipReadUpdateA GzipReadEofA GzipReadEntryA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module File := GzipReadFileEntryA.
Module Eof := GzipReadEofA.
Local Notation wz := (Z_to_bv 64).

Lemma after_field p m mf R SP lo saved saved' a b :
  F.grd_st_preA p m R SP lo saved -> p<=a -> b<=p+248 ->
  munch [(a,b)] m mf -> F.grd_st_postA m mf SP lo saved' -> F.grd_st_preA p mf R SP lo saved'.
Proof.
  intros (block & (_ & _ & _ & geo & foot) & away & fp) lower upper writes (frame & inv & stack & wm).
  pose proof block as (_ & _ & range). unfold amem_rng in range.
  split;[|exact (conj (conj frame (conj stack (conj inv (conj geo foot)))) (conj away fp))].
  eapply gz_blkA_munch;[unfold HIGHMEM_LO in range;lia| |exact block|exact writes].
  intros x band;cbn [outside];intuition lia.
Qed.

 
Theorem finish_at caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p offset n got ps R lo j0 E ef pa :
  let SP:=bv_unsigned sp in
  F.grd_st_preA p m R SP lo (File.grd_spill3A j0 p E ++
    F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  0<=got<n -> n<2^31 ->
  rw_cells psegsAS m (p+16) [C8 (wz ps)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+144) [C4 (wz 0)] ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  evtF psegsAS R (fun ms=>exists y2 mf,
    ms=MS (mkR caller_ra sp gp tp t0 t1 t2 s0 s1 (wz (offset+got)) (wz 1) y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+got))] /\ rw_cells psegsAS mf (p+88) [C4 (wz 1)] /\
    rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ munch [(p+16,p+24);(p+88,p+96)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1308) p (wz n) (wz (AddrAS.d_sc_io+offset)) (wz n) (wz n)
       (wz offset) (wz got) live_ra gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP ready short width position eof have avail how past.
  pose proof ready as (_ & (_ & _ & _ & geo & foot) & _).
  eapply evtF_cut;[eapply GzipReadFileEofWalkA.gz_read_read_eof_walkA;[exact ready|exact eof]|].
  intros ms (m1 & -> & eof1 & writes1 & frame1 & inv1 & stack1 & wm1).
  destruct (GzipReadFileFinishA.spill _ _ _ _ _ _ frame1) as (j8 & j56 & saved).
  pose proof (after_field _ _ _ _ _ _ _ _ (p+88) (p+92) ready ltac:(lia) ltac:(lia) writes1
    (conj saved (conj inv1 (conj stack1 wm1)))) as ready1.
  eapply evtF_cut.
  - eapply GzipReadUpdateA.gz_read_update_more_walkA with (a0:=wz 0) (n:=got) (len:=n) (got:=offset) (ps:=ps) (lo:=lo);[|lia].
    split;[exact ready1|]. split;[|lia].
    eapply rw_cells_transport;[exact position|exact writes1|exact wm1|cbn [disjoint_from cells_size csize];intuition lia].
  - intros ms (r9 & b1 & b2 & m2 & -> & pos2 & writes2 & post2).
    pose proof (after_field _ _ _ _ _ _ _ _ (p+16) (p+24) ready1 ltac:(lia) ltac:(lia) writes2 post2) as ready2.
    destruct post2 as (_ & _ & _ & wm2).
    assert (w12:munch [(p+16,p+24);(p+88,p+92)] m m2).
    { eapply munch_trans; eapply munch_weaken;[|exact writes1| |exact writes2];
        intros x outside';cbn [outside] in *;intuition lia. }
    pose proof (wmono_trans _ _ _ _ wm1 wm2) as wm12.
    assert (eof2:rw_cells psegsAS m2 (p+88) [C4 (wz 1)]).
    { eapply rw_cells_transport;[exact eof1|exact writes2|exact wm2|cbn [disjoint_from cells_size csize];intuition lia]. }
    eapply evtF_cut.
    + eapply Eof.gz_read_loop_nohave_end_walkA with (ef:=1);first
        [exact ready2|exact eof2|lia|eapply rw_cells_transport;[eassumption|exact w12|exact wm12|cbn [disjoint_from cells_size csize];intuition lia]].
    + intros ms ->. eapply evtF_cut.
      * eapply Eof.gz_read_end_plain_how_walkA with (hw:=1);first [exact ready2|lia|
          eapply rw_cells_transport;[exact how|exact w12|exact wm12|cbn [disjoint_from cells_size csize];intuition lia]].
      * intros ms (x0 & x1 & x2 & ->). eapply evtF_cut.
        -- eapply Eof.gz_read_tail_eof_walkA with (ef:=1) (pa:=pa);first [exact ready2|exact eof2|lia|
             eapply rw_cells_transport;[exact past|exact w12|exact wm12|cbn [disjoint_from cells_size csize];intuition lia]].
        -- intros ms (mf & -> & past3 & writes3 & saved' & valid & stk' & wm3).
           destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ saved') as (j & merged).
           eapply evtF_mono.
           ++ eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj merged (conj stk' (conj valid (conj geo foot)))).
           ++ intros ms (-> & restored). unfold SP. rewrite Z_to_bv_bv_unsigned. exists x2,mf.
              split;[reflexivity|]. split;[eapply rw_cells_transport;[exact pos2|exact writes3|exact wm3|cbn;intuition lia]|].
              split;[eapply rw_cells_transport;[exact eof2|exact writes3|exact wm3|cbn;intuition lia]|].
              split;[exact past3|]. split.
              ** eapply munch_trans; eapply munch_weaken;[|exact w12| |exact writes3];
                   intros x outside';cbn [outside] in *;intuition lia.
              ** exact (conj (wmono_trans _ _ _ _ wm12 wm3) (conj valid restored)).
Qed.

Theorem finish caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p n got ps R lo j0 E ef pa :
  let SP:=bv_unsigned sp in
  F.grd_st_preA p m R SP lo (File.grd_spill3A j0 p E ++
    F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 caller_ra) ->
  0<=got<n -> n<2^31 ->
  rw_cells psegsAS m (p+16) [C8 (wz ps)] -> rw_cells psegsAS m (p+88) [C4 (wz ef)] ->
  rw_cells psegsAS m p [C4 (wz 0)] -> rw_cells psegsAS m (p+144) [C4 (wz 0)] ->
  rw_cells psegsAS m (p+72) [C4 (wz 1)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  evtF psegsAS R (fun ms=>exists y2 mf,
    ms=MS (mkR caller_ra sp gp tp t0 t1 t2 s0 s1 (wz got) (wz 1) y2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc caller_ra) fc None mf (seg_rom psegsAS) /\
    rw_cells psegsAS mf (p+16) [C8 (wz (ps+got))] /\ rw_cells psegsAS mf (p+88) [C4 (wz 1)] /\
    rw_cells psegsAS mf (p+92) [C4 (wz 1)] /\ munch [(p+16,p+24);(p+88,p+96)] m mf /\
    wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1308) p (wz n) (wz AddrAS.d_sc_io) (wz n) (wz n)
       (wz 0) (wz got) live_ra gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  pose proof (finish_at caller_ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    live_ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m p 0 n got ps R lo j0 E ef pa) as theorem.
  now rewrite Z.add_0_l,Z.add_0_r in theorem.
Qed.
