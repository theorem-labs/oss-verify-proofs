(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadRun GzReadRunPd GzReadFuel StrError SysState ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
Local Open Scope Z_scope.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Definition decompress fuel g (hk:ZHooksS.gzhooks ZHooksS.zgS):=
  GzReadFuel.rd_decomp StrError.strerror_m fuel hk g GzReadM.GzToOut (2*gz_size g).
Theorem bind {rc:runConstT} resv R f n g d st Q P ms :
  gz_how g=GZIP -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g ->
  impl R (lift resv (decompress f g) d) st Q ms ->
  (forall r dx sx Rx mx,Q (r,dx) sx Rx mx -> impl Rx (lift resv (GzFetchModelP.frest_decomp f n r) dx) sx P mx) ->
  impl R (lift resv (GzFetchModelP.floop f (S n) g) d) st P ms.
Proof.
  intros gzip wf read work child tail.
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (decompress f g hk) (fun r=>GzFetchModelP.frest_decomp f n r hk)).
  - cbv beta;rewrite GzFetchModelP.floop_decomp by (rewrite gzip;reflexivity);reflexivity.
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (decompress f g)
      (GzFetchModelP.frest_decomp f n) d 2 2 5 (4*Z.of_nat n) (gz_blks g) (GzReadRun.rrelW g)
      (fun r=>gz_blks (snd r)) (fun r=>GzReadRun.rrelW (snd r)) st Q P ms).
    + exact wf.
    + exact (GzReadRunPd.gz_decomp_out_runW g f read work gzip).
    + intros r kept valid;exact (GzFetchModelP.frest_decomp_run f n g r kept valid).
    + exact (GzFetchModelP.frest_decomp_lfr ZHooksD.G0 f n).
    + exact child.
    + exact tail.
Qed.

Definition look g (hk:ZHooksS.gzhooks ZHooksS.zgS):=GzReadFuel.rd_look StrError.strerror_m hk g.
Theorem bind_look {rc:runConstT} resv R f n g d st Q P ms :
  gz_how g=LOOK -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> GzReadRun.gz_rinvE g -> GzReadRun.gz_rdW g ->
  impl R (lift resv (look g) d) st Q ms ->
  (forall r dx sx Rx mx,Q (r,dx) sx Rx mx -> impl Rx (lift resv (GzFetchModelP.frest_look f n r) dx) sx P mx) ->
  impl R (lift resv (GzFetchModelP.floop f (S n) g) d) st P ms.
Proof.
  intros raw wf read work child tail.
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (look g hk) (fun r=>GzFetchModelP.frest_look f n r hk)).
  - cbv beta;rewrite GzFetchModelP.floop_look by (rewrite raw;reflexivity);reflexivity.
  - eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (look g)
      (GzFetchModelP.frest_look f n) d 4 4 5 (4*Z.of_nat n) (gz_blks g) (GzReadRun.rrelW g)
      (fun r=>gz_blks (snd r)) (fun r=>GzReadRun.rrelW (snd r)) st Q P ms).
    + exact wf.
    + exact (GzReadRunPd.gz_look_runW g read work).
    + intros r kept valid;exact (GzFetchModelP.frest_look_run f n g r kept valid).
    + exact (GzFetchModelP.frest_look_lfr ZHooksD.G0 f n).
    + exact child.
    + exact tail.
Qed.
