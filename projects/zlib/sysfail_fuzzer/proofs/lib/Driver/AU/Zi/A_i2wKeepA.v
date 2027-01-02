(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma stk_shz0_patchA : forall (W : list ivl) (m m' : mem) (sp n a k : Z),
  stk_shz0 psegsAUS m sp n -> munch W m m' -> stk_shz0 psegsAUS m' (sp - a) k ->
  (forall x, sp - n <= x < sp - a - k \/ sp - a <= x < sp -> outside W (shadow_of x)) ->
  sp mod 8 = 0 -> a mod 8 = 0 -> k mod 8 = 0 -> n mod 8 = 0 -> 0 < a -> 0 < k -> a + k < n -> n <= sp -> sp <= 2 ^ 47 ->
  stk_shz0 psegsAUS m' sp n.
Proof.
  intros W m m' sp n a k H MU HK O S8 A8 K8 N8 A0 K0 AK NS SP47.
  unfold stk_shz0 in *.
  assert (SHR : forall x, 0 <= x < 2 ^ 47 -> 0 <= shadow_of x < 2 ^ 64)
    by (intros x Hx; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).

  assert (LOW : shz0 psegsAUS m' (sp - n) (n - a - k)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| Z.div_mod_to_equations; lia| lia| |].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (sp - n) n); [lia| lia| lia| lia| lia| exact H].
    - intros x Hx. apply MU. rewrite Mem.wa_unsigned by (apply SHR; lia). apply O. left. lia. }
  assert (HIGH : shz0 psegsAUS m' (sp - a) a).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepLawsA.shz0_keepK; [lia| Z.div_mod_to_equations; lia| lia| |].
    - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m (sp - n) n); [lia| lia| lia| lia| lia| exact H].
    - intros x Hx. apply MU. rewrite Mem.wa_unsigned by (apply SHR; lia). apply O. right. lia. }
  replace (shz0 psegsAUS m' (sp - n) n) with (shz0 psegsAUS m' (sp - n) ((n - a - k) + (k + a))) by (f_equal; lia).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact LOW|].
  replace (sp - n + (n - a - k)) with (sp - a - k) by lia.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact HK|].
  replace (sp - a - k + k) with (sp - a) by lia. exact HIGH.
Qed.
