(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Walk Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadFetchA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Fetch := GzipReadFetchA.
Module N := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).

Lemma returned p len hv ret dest r4 total link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m R SP :
  0<len<2^31 -> (ret=0 \/ ret= -1) ->
  (ret= -1 -> gz_blkA m p /\ gz_fpA R p /\ rw_cells psegsAS m p [C4 (wz hv)] /\ 0<=hv<2^31) ->
  N.nrl_fpA R 272 SP ->
  evtF psegsAS R (fun ms=>exists b0,
     ms=F.grd_ms2A (AddrAS.f_gz_read+(if ((ret=? -1) && (hv=?0))%bool then 1876 else 848))
       p (wz len) dest r4 (wz len) total (wz 0) link gp tp t0 t1 t2
       b0 (wz (-1)) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP)
    (F.grd_ms2A (AddrAS.f_gz_read+1176) p (wz len) dest r4 (wz len) total (wz 0) link
       gp tp t0 t1 t2 (wz ret) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros width [success|failure] failed foot;subst ret.
  - cbn [Z.eqb andb]. eapply evtF_mono;[eapply Fetch.gz_read_fetch_ret_ok_walkA with (a0:=wz 0);eassumption|].
    intros ms ->. eexists;reflexivity.
  - destruct (failed eq_refl) as (block & fp & have & range).
    destruct (Z.eqb_spec hv 0) as [->|nz];cbn [Z.eqb andb].
    + eapply Fetch.gz_read_fetch_ret_none_walkA with (a0:=wz 0);eassumption.
    + eapply Fetch.gz_read_fetch_ret_have_walkA with (hv:=hv)(a0:=wz 0);first [eassumption|lia].
Qed.
