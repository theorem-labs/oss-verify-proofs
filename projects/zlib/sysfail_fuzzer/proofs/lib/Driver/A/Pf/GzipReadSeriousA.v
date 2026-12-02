(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Walk RunConst FP ZBridge Cells Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadWrapperA GzipReadWrapperStatusA
  GzRdOpsNrLeafPfA GzRdOpsKNrLeafPfA GzipReadCallFrameA GzipReadWrongModeA GzipReadSiteA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Module Wr := GzipReadWrapperA.
Module Status := GzipReadWrapperStatusA.
Module Rejected := GzipReadWrongModeA.

Lemma native : Rejected.rejected_machine Rejected.serious.
Proof.
  intros len g m L p R lo ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc
    (bad & idle & empty) width pos rep valid stack geo footprint below shadow block gzfp.
  assert (ptr:bv_unsigned (wz p)=p) by (apply unsigned_lit;lia).
  destruct (Z.eq_dec (gz_mode g) GZ_READ) as [reading|wrong].
  2:{ eapply (GzRdOpsKNrLeafPfA.gzread_nr_walkA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA) with (g:=g)(p:=p);
        try solve [eassumption|left;lia|right;split;assumption]. }
  destruct (GzipReadCallFrameA.status_fields m L p g rep)
    as (ranges & _ & mode & err0 & again0 & have0). rewrite reading in mode.
  pose proof (rdk_ranges_err g ranges) as err_range.
  assert (end_pc:Status.destination (gz_err g) 0 0=412).
  { unfold GzReadM.gz_serious in bad. apply negb_true_iff in bad.
    apply orb_false_iff in bad as [ok buf]. unfold Status.destination. rewrite buf,ok. reflexivity. }
  eapply evtF_cut.
  { eapply Wr.enter with (p:=p)(lo:=lo);try solve [eassumption|lia|left;lia]. }
  intros ms (m1 & -> & saved & st1 & valid1 & wm & changed).
  assert (block1:gz_blkA m1 p).
  { eapply gz_blkA_munch;[lia| |exact block|exact changed].
    pose proof geo as (_ & _ & _ & high & _). intros x band;cbn [outside];intuition lia. }
  assert (keep:forall k v, 0<=k<=244 -> rw_cells psegsAS m (p+k) [C4 v] -> rw_cells psegsAS m1 (p+k) [C4 v]).
  { intros k v within old. eapply rw_cells_transport;[exact old|exact changed|exact wm|].
    change (disjoint_from [(bv_unsigned sp-80,bv_unsigned sp)] (p+k) 4).
    clear -within below;cbn [disjoint_from];intuition lia. }
  assert (have:rw_cells psegsAS m1 p [C4 (wz 0)]).
  { replace p with (p+0) by lia;apply keep;[lia|]. rewrite Z.add_0_r,<-empty;assumption. }
  assert (again:rw_cells psegsAS m1 (p+76) [C4 (wz 0)]) by (rewrite <-idle;apply keep;[lia|assumption]).
  assert (err:rw_cells psegsAS m1 (p+120) [C4 (wz (gz_err g))]) by (apply keep;[lia|assumption]).
  eapply evtF_cut.
  { eapply Status.inspect with (err:=gz_err g)(again:=0)(have:=0);try solve [eassumption|exact (proj1 footprint)|lia]. }
  intros ms (v & ->). rewrite end_pc. eapply evtF_mono.
  { eapply Wr.leave with (lo:=lo) (orig_ra:=ra) (len:=-1);try solve [eassumption|lia]. }
  intros ms (-> & restored). unfold GzRdOpsKNrLeafPfA.gzread_nr_postA.
  rewrite Z_to_bv_bv_unsigned. do 3 eexists. split;[reflexivity|].
  split;[intros x outside_stack;apply changed;cbn [outside];intuition lia|auto].
Qed.

Theorem call {rc:runConstT} resv : GzipReadSiteA.call resv Rejected.serious.
Proof. exact (Rejected.rejected_call resv Rejected.serious (Rejected.serious_model resv) native). Qed.
