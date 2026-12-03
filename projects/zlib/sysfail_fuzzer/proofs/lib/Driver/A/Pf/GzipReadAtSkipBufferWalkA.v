(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Cells Mem FP Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadSkipA GzipReadCopyA GzipReadBufferedA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).

Definition writes sp p := [(sp-272,sp);(p,p+4);(p+8,p+24);(p+112,p+120)].

Definition after have sk := AddrAS.f_gz_read+(if sk<=?have then 668 else 260).
Definition fields p := [(p,p+4);(p+8,p+16);(p+16,p+24);(p+112,p+120)].

Lemma turn R SP lo p have sk cursor pos dest len link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m j
    s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :
  let saved:=F.grd_spill1A j p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  let k:=Z.min have sk in
  0<have<2^31 -> 0<sk<2^63 -> 0<=p ->
  F.grd_st_preA p m R SP lo saved -> rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+112) [C8 (wz sk)] ->
  rw_cells psegsAS m (p+8) [C8 (wz cursor)] -> rw_cells psegsAS m (p+16) [C8 (wz pos)] ->
  evtF psegsAS R (fun ms=>exists b0 b1 b2 b3 b4 mid,
    ms=F.grd_ms1A (after have sk) p dest len link gp tp t0 t1 t2 b0 b1 b2 b3 b4 a5 a6 a7 t3 t4 t5 t6 fr fc mid SP /\
    rw_cells psegsAS mid p [C4 (wz (have-k))] /\ rw_cells psegsAS mid (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAS mid (p+16) [C8 (wz (pos+k))] /\ rw_cells psegsAS mid (p+112) [C8 (wz (sk-k))] /\
    munch (fields p) m mid /\ F.grd_st_preA p mid R SP lo saved /\ wmono psegsAS m mid)
    (F.grd_ms1A (AddrAS.f_gz_read+260) p dest len link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros saved k width seek low ready count skip pointer offset.
  eapply evtF_mono with (P:=fun ms=>exists b0 b1 b2 b3 b4 mid,
    ms=F.grd_ms1A (after have sk) p dest len link gp tp t0 t1 t2 b0 b1 b2 b3 b4 a5 a6 a7 t3 t4 t5 t6 fr fc mid SP /\
    rw_cells psegsAS mid p [C4 (wz (have-k))] /\ rw_cells psegsAS mid (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAS mid (p+16) [C8 (wz (pos+k))] /\ rw_cells psegsAS mid (p+112) [C8 (wz (sk-k))] /\
    munch (fields p) m mid /\ F.grd_st_postA m mid SP lo saved).
  - unfold after,k. destruct (Z.leb_spec sk have) as [covered|short].
    + rewrite Z.min_r,Z.sub_diag by lia. destruct (Z.eq_dec sk have) as [->|strict].
      * rewrite Z.sub_diag;eapply GzipReadSkipA.gz_read_skip_done_eq_walkA;first [eassumption|lia].
      * eapply GzipReadSkipA.gz_read_skip_done_lt_walkA;first [eassumption|lia].
    + rewrite Z.min_l,Z.sub_diag by lia. eapply GzipReadSkipA.gz_read_skip_part_walkA;first [eassumption|lia].
  - intros ms (b0 & b1 & b2 & b3 & b4 & mid & -> & count' & next' & pos' & rest & changes & spill & valid & stack & wm).
    destruct ready as (block & (_ & _ & _ & geo & fp) & apart & footprint).
    assert (block':gz_blkA mid p).
    { pose proof block as (_ & _ & region);eapply gz_blkA_munch;[exact low| |exact block|exact changes].
      intros a band;unfold fields;cbn [outside];unfold amem_rng in region;intuition lia. }
    exists b0,b1,b2,b3,b4,mid. split;[reflexivity|]. do 5 (split;[assumption|]). split;[|exact wm].
    exact (conj block' (conj (conj spill (conj stack (conj valid (conj geo fp)))) (conj apart footprint))).
Qed.

Lemma main R SP lo p dest len link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m j
    s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra :
  let saved:=F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  0<=p -> F.grd_st_preA p m R SP lo (F.grd_spill1A j p++saved) ->
  evtF psegsAS R (fun ms=>exists b0 b1 b2 b3 b4 b5 j0 j8 j56 mid,
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p (wz (shadow_of p)) dest (wz (shadow_of p+14)) len (wz 0)
      (wz (shadow_of p+11)) link gp tp t0 t1 t2 b0 b1 b2 b3 b4 b5 a6 a7 t3 t4 t5 t6 fr fc mid SP /\
    munch [(SP-272,SP)] m mid /\ F.grd_st_preA p mid R SP lo (F.grd_spill2A j0 j8 j56 p++saved) /\ wmono psegsAS m mid)
    (F.grd_ms1A (AddrAS.f_gz_read+668) p dest len link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros saved low (block & (spill & stack & valid & geo & fp) & apart & footprint).
  destruct (F.grd_spill1_to0A _ _ _ _ _ spill) as (j1 & j136 & cells).
  eapply evtF_mono.
  - unfold F.grd_ms1A;eapply GzipReadCopyA.gz_read_main_setup_walkA.
    exact (conj block (conj (conj cells (conj stack (conj valid (conj geo fp)))) (conj apart footprint))).
  - intros ms (b0 & b1 & b2 & b3 & b4 & b5 & j0 & j8 & j56 & mid & -> & changes & saved' & valid' & stack' & wm).
    pose proof (GzipReadBufferedA.stack_keeps_block p SP lo m mid low geo block changes) as block'.
    do 10 eexists. split;[reflexivity|]. split;[exact changes|]. split;[|exact wm].
    exact (conj block' (conj (conj saved' (conj stack' (conj valid' (conj geo fp)))) (conj apart footprint))).
Qed.

Lemma start ra sp gp tp t0 t1 t2 s0 s1 a0 dest a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  t3 t4 t5 t6 fr fc m p n sk have cursor pos R lo :
  let SP:=bv_unsigned sp in
  F.grd_entry_preA a0 sp p sk m R lo -> 0<sk<=have -> have<2^31 -> 0<n<2^31 ->
  rw_cells psegsAS m p [C4 (wz have)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m (p+16) [C8 (wz pos)] ->
  evtF psegsAS R (fun ms=>exists r2 r4 r9 b0 b1 b2 b3 b4 b5 j0 j8 j56 mid,
    ms=F.grd_ms2A (AddrAS.f_gz_read+848) p r2 dest r4 (wz n) (wz 0) r9 ra gp tp t0 t1 t2 b0 b1 b2 b3 b4 b5 a6 a7
      t3 t4 t5 t6 fr fc mid SP /\
    F.grd_st_preA p mid R SP lo (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) /\
    rw_cells psegsAS mid p [C4 (wz (have-sk))] /\ rw_cells psegsAS mid (p+8) [C8 (wz (cursor+sk))] /\
    rw_cells psegsAS mid (p+16) [C8 (wz (pos+sk))] /\ rw_cells psegsAS mid (p+112) [C8 (wz 0)] /\
    munch (writes SP p) m mid /\ wmono psegsAS m mid)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 dest (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros SP entry skip size width count pointer offset.
  pose proof entry as (address & _ & skipcell & block & _ & _ & geo & fp & apart & _ & hfp).
  pose proof (F.word_rangeL a0 p address) as low. fold SP in geo,fp,apart |- *.
  eapply evtF_cut;[eapply GzipReadEntryA.gz_read_entry_skip_walkA;[exact entry|lia|lia]|].
  intros ms (v0 & v1 & v2 & j & m1 & -> & write1 & stack1 & inv1 & short1 & wm1).
  pose proof (GzipReadBufferedA.stack_keeps_block p SP lo m m1 (proj1 low) geo block write1) as block1.
  eapply evtF_cut.
  - eapply turn with (have:=have)(sk:=sk)(cursor:=cursor)(pos:=pos)(lo:=lo);
      first [exact (conj block1 (conj (conj stack1 (conj short1 (conj inv1 (conj geo fp)))) (conj apart hfp)))
        |solve [lia]|eapply rw_cells_transport;[eassumption|exact write1|exact wm1|fold SP;cbn [disjoint_from cells_size csize];intuition lia]].
  - intros ms (x0 & x1 & x2 & x3 & x4 & m2 & -> & count2 & cursor2 & pos2 & zero2 & write2 & ready2 & wm2).
    unfold after;rewrite (proj2 (Z.leb_le sk have) ltac:(lia)). rewrite Z.min_r in count2,cursor2,pos2,zero2 by lia.
    rewrite Z.sub_diag in zero2.
    eapply evtF_mono;[eapply main;[lia|exact ready2]|].
    intros ms (b0 & b1 & b2 & b3 & b4 & b5 & j0 & j8 & j56 & mid & -> & write3 & ready3 & wm3).
    do 13 eexists. split;[reflexivity|]. split;[exact ready3|].
      do 4 (split;[eapply rw_cells_transport;[eassumption|exact write3|exact wm3|fold SP;cbn [disjoint_from cells_size csize];intuition lia]|]).
      split.
      * intros a outside_;transitivity (m2 a);[apply write3|transitivity (m1 a);[apply write2|apply write1]];
          fold SP;unfold writes in outside_;unfold fields;cbn [outside] in *;intuition lia.
      * exact (wmono_trans _ _ _ _ wm1 (wmono_trans _ _ _ _ wm2 wm3)).
Qed.
