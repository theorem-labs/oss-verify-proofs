(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadEofA
  GzipReadAtEofWalkA GzipReadPrefixUpdateA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module E := GzipReadEofA.
Module U := GzipReadPrefixUpdateA.
Local Notation wz := (Z_to_bv 64).

Section Finish.
Variables (p lo ef pa:Z) (R:footprint) (j0 j8 j56:list byte)
  (sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6:word)
  (fr:bvmap 5 word) (fc:bv 32).
Local Notation top := (bv_unsigned sp).
Local Notation saved := (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Local Notation ready m := (F.grd_st_preA p m R top lo saved).
Definition finished m got (ms:machine_state) := exists b1 b2 b3 b4 b5 mf,
  ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 got b1 b2 b3 b4 b5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) fr (ret_pc ra) fc None mf (seg_rom psegsAS) /\
  rw_cells psegsAS mf (p+92) [C4 (wz (if ef=?0 then pa else 1))] /\ munch [(p+92,p+96)] m mf /\
  wmono psegsAS m mf /\ mem_inv psegsAS mf /\ stk psegsAS mf lo top.

Lemma tail m v2 dest v4 left got v9 link a0 a1 a2 a3 a4 a5 :
  ready m -> rw_cells psegsAS m (p+88) [C4 (wz ef)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  -2^31<=ef<2^31 -> evtF psegsAS R (finished m got)
    (F.grd_ms2A (AddrAS.f_gz_read+1876) p v2 dest v4 left got v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc m top).
Proof.
  intros entry eof past signed. pose proof entry as (_ & (cells & stack & valid & geometry & foot) & _).
  unfold finished. destruct (Z.eqb_spec ef 0) as [->|nz].
  - eapply evtF_cut;[eapply E.gz_read_tail_noeof_walkA;[exact entry|exact eof]|].
    intros ms ->. destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ cells) as (j & restored).
    eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj restored (conj stack (conj valid (conj geometry foot))))|].
    intros ms (-> & back). rewrite Z_to_bv_bv_unsigned. exists a1,a2,a3,a4,a5,m.
    exact (conj eq_refl (conj past (conj (munch_refl _ m) (conj (wmono_refl _ m) (conj valid back))))).
  - eapply evtF_cut;[eapply E.gz_read_tail_eof_walkA;[exact entry|exact eof|exact past|exact signed|exact nz]|].
    intros ms (mf & -> & last & writes & cells' & valid' & stack' & wm).
    destruct (F.grd_spill2_mergeA _ _ _ _ _ _ _ cells') as (j & restored).
    eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;exact (conj restored (conj stack' (conj valid' (conj geometry foot))))|].
    intros ms (-> & back). rewrite Z_to_bv_bv_unsigned. exists (wz 1),a2,a3,a4,a5,mf.
    exact (conj eq_refl (conj last (conj writes (conj wm (conj valid' back))))).
Qed.

Lemma stop m n err avail how v2 dest v4 got v9 link a0 a1 a2 a3 a4 a5 :
  ready m -> 0<n<2^31 -> rw_cells psegsAS m p [C4 (wz 0)] ->
  rw_cells psegsAS m (p+88) [C4 (wz ef)] -> rw_cells psegsAS m (p+92) [C4 (wz pa)] ->
  rw_cells psegsAS m (p+144) [C4 (wz avail)] -> rw_cells psegsAS m (p+72) [C4 (wz how)] ->
  rw_cells psegsAS m (p+120) [C4 (wz err)] -> -2^31<=ef<2^31 -> -2^31<=how<2^31 -> -2^31<=err<2^31 ->
  (err<>0 \/ (ef<>0 /\ avail=0 /\ how<>2)) ->
  evtF psegsAS R (finished m got)
    (F.grd_ms2A (U.target err) p v2 dest v4 (wz n) got v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      t3 t4 t5 t6 fr fc m top).
Proof.
  intros entry size empty eof past input mode error ef32 how32 err32 stops.
  unfold U.target. destruct (Z.eqb_spec err 0) as [->|nonzero].
  - destruct stops as [bad|(end_of_file & -> & plain)];[contradiction|].
    eapply evtF_mono.
    + eapply GzipReadAtEofWalkA.finish with (hw:=how)(pa:=pa)(ef:=ef)(er:=0);
      first [eassumption|left;exact plain].
    + intros ms (y2 & y3 & y4 & y5 & mf & -> & field & writes & wm & valid & stack).
      unfold finished. rewrite (proj2 (Z.eqb_neq _ _) end_of_file). exists (wz 1),y2,y3,y4,y5,mf.
      exact (conj eq_refl (conj field (conj writes (conj wm (conj valid stack))))).
  - eapply tail; eassumption.
Qed.
End Finish.
