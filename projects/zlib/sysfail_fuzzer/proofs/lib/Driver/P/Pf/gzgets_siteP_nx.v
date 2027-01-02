(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState GzReadM GzReadRun GzReadCP0 GzRdSFuel GzEAKeepLoad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadSkipNx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix.
Open Scope Z_scope.

 
Lemma nx_bridge : forall (f n : nat) (g : gzst) (gh : ZHooksS.zgS),
  GzReadSkipNx.skip_nx f n g gh -> gzgets_siteP_prefix.skipnx f n g gh.
Proof.
  intros f n g gh H.
  induction H as [n g gh N C2 IH2 C3 IH3].
  apply gzgets_siteP_prefix.skipnx_turn.
  - exact N.
  - intros HV S0. exact (IH2 HV S0).
  - intros HV NE rc g1 gh1 E RE S1. exact (IH3 HV NE rc g1 gh1 E RE S1).
Qed.

 
Lemma nx_skip : forall (f n : nat) (g : gzst) (gh : ZHooksS.zgS),
  GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> GzReadCP0.gz_cp0 g ->
  GzEAKeepLoad.gz_ea g ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GzReadM.GZ_RD_FILE_MAX) ->
  (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= n)%nat -> gzgets_siteP_prefix.skipnx f n g gh.
Proof.
  intros f n g gh RHE RW W CP EA F2 LF LN.
  exact (nx_bridge f n g gh (GzReadSkipNx.skip_nx_entry f n g gh RHE RW W CP EA F2 LF LN)).
Qed.
