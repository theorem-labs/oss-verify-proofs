(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM GzBoundS GzRunNoWf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysOkGzB SysOkGzI SysOkGzKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsFactsS44_58 SysOkD OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokGzLiftSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require GzipGrant.
Local Open Scope Z_scope.
Local Ltac seek_run d a gh W S E nowf wf absent :=
  destruct (MokGzLiftSA.runat_of_nowf _ _ _ _ _ (ZHooksS.gs0 d) _ _ nowf eq_refl E) as (EE & EV & T & NT & RQ & P);
  split; [exact (conj EE (conj EV (conj T (conj NT (conj RQ (fun _ => P))))))|];
  exact (conj (wf (ZHooksS.gs0 d) a gh W E) (absent (ZHooksS.gs0 d) a gh S E)).
Lemma rewind g : GzipGrant.returns 0 g (fun hk => GzSeekM.gzrewind_m hk g) snd.
Proof. intros d a gh O [W S] E. seek_run d a gh W S E (ZArmsFactsS44_58.gzrewind_run_nowf g O) (SysOkGzB.rewind_wfk g) (SysOkGzI.K51_AOK g). Qed.
Lemma seek g off wh : (GzStateS.gz_mode g = GzStateS.GZ_READ -> GzBoundS.gz_bndU g) -> off < 2^63 ->
  GzipGrant.returns 0 g (fun hk => GzSeekM.gzseek_m hk g off wh) snd.
Proof. intros R U d a gh O [W S] E. seek_run d a gh W S E (ZArmsFactsS44_58.gzseek_run_nowfB g off wh O R U) (SysOkGzB.seek_wfk g off wh) (SysOkGzI.K50_AOK g off wh). Qed.
