(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipParamsDeflateSpecAU GzipParamsStartAU
  GzipParamsSkipAU GzipParamsTailAU GzipSettingsSiteAU GzipSettingsOperationAU.
Local Open Scope Z_scope.

Section Settings.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable comp:PinnedGzipCloseAU.compress resv.
Variable init:PinnedGzipCloseAU.initialize resv.
Variable params:forall ni,GzipParamsDeflateSpecAU.native (@AInstanceFSAU.AI_SA rc) ni.

Local Lemma tail : GzipParamsSkipAU.tail resv.
Proof. intro budget;exact (GzipParamsTailAU.run resv budget comp). Qed.

Local Lemma changed : GzipParamsStartAU.changed resv.
Proof.
  intros L R m st d LB bs FK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc fr
    link t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 junk lo B p lv sv g positive level strategy entry writer pin saved direct differs.
  eapply (GzipParamsSkipAU.run resv comp init) with (junk:=junk);
    first [exact tail|exact positive|exact level|exact strategy|exact entry|exact writer|exact pin|exact saved|exact direct|exact differs|exact params].
Qed.

Lemma native : GzipSettingsSiteAU.native resv.
Proof.
  intros L R ra sp gp tp t0 t1 t2 s0 s1 p level strategy a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc m s d LB bs FK g lo top pointer level_range strategy_range handle pin entry.
  change (0 < p < 2^64) in pointer.
  change (-2^31 <= level < 2^31) in level_range.
  change (-2^31 <= strategy < 2^31) in strategy_range.
  eapply (GzipParamsStartAU.run resv changed) with (p := p) (lv := level) (sv := strategy);
    first [exact (proj1 pointer)|exact handle|exact pin|exact entry|exact level_range|exact strategy_range|solve [apply MState.unsigned_lit;lia]|
      solve [apply SFModel.signed_of_Z;lia]|lia].
Qed.

Theorem operation : DriverOperationsA.operation resv 38%N.
Proof. apply GzipSettingsOperationAU.operation. exact (GzipSettingsSiteAU.link resv native). Qed.
End Settings.
