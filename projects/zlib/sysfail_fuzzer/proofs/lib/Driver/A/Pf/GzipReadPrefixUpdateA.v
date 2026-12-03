(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadUpdateA GzipReadCopyA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).

Lemma frame p m m' R sp lo saved writes :
  F.grd_st_preA p m R sp lo saved -> F.grd_st_postA m m' sp lo saved ->
  munch writes m m' -> (forall x,~(p<=x<p+248) -> outside writes x) ->
  F.grd_st_preA p m' R sp lo saved.
Proof.
  intros (block & (_ & _ & _ & geo & area) & apart & fields)
    (fr & valid & stack & wm) changed narrow. split;[|exact (conj (conj fr (conj stack (conj valid (conj geo area)))) (conj apart fields))].
  pose proof block as (_ & _ & app). eapply gz_blkA_munch;[| |exact block|exact changed].
  - unfold amem_rng,HIGHMEM_LO in app;lia.
  - intros x band;apply narrow;unfold amem_rng in app;lia.
Qed.

Section Update.
Variables (p sp lo n k cursor dest pos got err:Z) (R:footprint) (j0 j8 j56:list byte)
  (lr z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11:word).
Local Notation saved := (F.grd_spill2A j0 j8 j56 p ++ F.grd_savedA z11 z10 z9 z8 z7 z6 z5 z4 z3 z2 z1 z0 lr).
Local Notation ready m := (F.grd_st_preA p m R sp lo saved).
Definition target (error:Z) := AddrAS.f_gz_read + if error =? 0 then 848 else 1876.
Definition status (error:Z) := if error =? 0 then 0 else -1.

Lemma run m link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  ready m -> rw_cells psegsAS m p [C4 (wz k)] -> rw_cells psegsAS m (p+8) [C8 (wz cursor)] ->
  rw_cells psegsAS m (p+16) [C8 (wz pos)] -> rw_cells psegsAS m (p+120) [C4 (wz err)] ->
  -2^31<=err<2^31 -> 0<k<n -> n<2^31 ->
  evtF psegsAS R (fun ms=>exists r9 b1 b2 mf,
    ms=F.grd_ms2A (target err) p (wz n) (wz (dest+k)) (wz k) (wz (n-k)) (wz (got+k)) r9
      link gp tp t0 t1 t2 (wz (status err)) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc mf sp /\
    ready mf /\ rw_cells psegsAS mf p [C4 (wz 0)] /\ rw_cells psegsAS mf (p+8) [C8 (wz (cursor+k))] /\
    rw_cells psegsAS mf (p+16) [C8 (wz (pos+k))] /\ munch [(p,p+4);(p+8,p+24)] m mf /\ wmono psegsAS m mf)
    (F.grd_ms2A (AddrAS.f_gz_read+936) p (wz n) (wz dest) (wz k) (wz n) (wz got) (wz k)
      link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m sp).
Proof.
  intros entry count ptr poscell error signed short width.
  eapply evtF_cut with (P:=fun ms=>exists b1 b2 m1,
    ms=F.grd_ms2A (AddrAS.f_gz_read+1000) p (wz n) (wz dest) (wz k) (wz n) (wz got) (wz k)
      link gp tp t0 t1 t2 (wz (status err)) b1 b2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m1 sp /\
    rw_cells psegsAS m1 (p+8) [C8 (wz (cursor+k))] /\ rw_cells psegsAS m1 p [C4 (wz (k-k))] /\
    munch [(p+8,p+16);(p,p+4)] m m1 /\ F.grd_st_postA m m1 sp lo saved).
  - unfold status. destruct (Z.eqb_spec err 0) as [->|errnz].
    + eapply GzipReadCopyA.gz_read_copy_ret_ok_walkA;first [eassumption|lia].
    + eapply GzipReadCopyA.gz_read_copy_ret_err_walkA with (e:=err);first [eassumption|lia].
  - intros ms (b1 & b2 & m1 & -> & ptr1 & count1 & writes1 & mid). rewrite Z.sub_diag in count1.
    assert (entry1:ready m1) by (eapply frame;[exact entry|exact mid|exact writes1|intros x off;cbn [outside];intuition lia]).
    pose proof (proj2 (proj2 (proj2 mid))) as wm1.
    assert (updated:F.grd_upd_preA p k n pos m1 R sp lo saved).
    { split;[exact entry1|]. split;[|lia]. eapply rw_cells_transport;[exact poscell|exact writes1|exact wm1|cbn;intuition lia]. }
    eapply evtF_mono with (P:=fun ms=>exists r9 c1 c2 m2,
      ms=F.grd_ms2A (target err) p (wz n) (wz (dest+k)) (wz k) (wz (n-k)) (wz (got+k)) r9
        link gp tp t0 t1 t2 (wz (status err)) c1 c2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m2 sp /\
      F.grd_upd_postA p k pos m1 m2 sp lo saved).
    + unfold target,status. destruct (err=?0).
      * eapply GzipReadUpdateA.gz_read_update_more_walkA with (a0:=a0);[exact updated|lia].
      * eapply GzipReadUpdateA.gz_read_update_stop_walkA with (a0:=a0);[exact updated|lia].
    + intros ms (r9 & c1 & c2 & m2 & -> & pos2 & writes2 & last).
      pose proof (proj2 (proj2 (proj2 last))) as wm2.
      exists r9,c1,c2,m2. split;[reflexivity|]. split.
      * eapply frame;[exact entry1|exact last|exact writes2|intros x off;cbn [outside];intuition lia].
      * split;[eapply rw_cells_transport;[exact count1|exact writes2|exact wm2|cbn;intuition lia]|].
        split;[eapply rw_cells_transport;[exact ptr1|exact writes2|exact wm2|cbn;intuition lia]|].
        split;[exact pos2|]. split;[|exact (wmono_trans _ _ _ _ wm1 wm2)].
        eapply munch_trans; eapply munch_weaken;[|exact writes1| |exact writes2];intros x off;cbn [outside] in *;intuition lia.
Qed.
End Update.
