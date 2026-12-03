(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState ZHooksS GzErrorS StrError GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC8mU.
Open Scope Z_scope.
#[local] Abbreviation HK := (ZHooksS.hooksS ZHooksD.G0).

Definition F2G8_stmt : Prop :=
  forall g gh a gh', GzWriteRun.gz_wokw g -> 8 <= gz_size g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    gz_comp_m HK (GzErrorS.gz_error_h HK) StrError.strerror_m g ZW_NO_FLUSH gh = Prog.MRet (a, gh') ->
    fst a = 0 -> gz_avail_in (snd a) = 0.

Lemma f2g8_of_f2g : GzZrC8mU.F2G_stmt -> F2G8_stmt.
Proof. intros H g gh a gh' WW Hs _ E H0. exact (H g gh a gh' WW ltac:(lia) E H0). Qed.
