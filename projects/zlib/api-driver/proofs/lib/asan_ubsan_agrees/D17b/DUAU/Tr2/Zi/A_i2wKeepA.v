(*                               r2 port (ASan pin         ) of 11-15 D17b/DUA/Zi/A_i2wKeepA.v (       , md5                                 ) by               (no change) +             ; bundle claim                (                 ). No literals; every import is in        *)
(* pc-inflate            (                   ): this text held two clauses of A_i2wA.inflateInit2_A's post on Z_OK
   (i2w_keepA, i2w_stkA), stated over A_i2wA's whole proof context at inflateReset's return as zlib 1.3.1 had it (a
   96-byte frame, the grant's bytes, one shadow-writing call).
   zlib 1.4 (                 ): that context is gone (inflateInit2_ has a 112-byte frame with 13 saves and calls
   __asan_memset itself before inflateReset, whose frame is 144 bytes: two calls write stack shadow), and the per-file
   cap that moved the clauses out (240 s) is 900 s now. A_i2wA proves both clauses in place again, over the one law
   this text now states:
   - stk_shz0_patchA: the zero shadow of a stack range [sp - n, sp) across a store whose shadow writes all lie in
     the shadow of [sp - a - k, sp - a), when the callee hands that part back zero (a callee's stack window).
   Its only citer was A_i2wA (                    i2w_keepA / i2w_stkA: A_i2wA and this text). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** [m] to [m'] by a store W; every shadow byte of [sp - n, sp - a - k) and of [sp - a, sp) is off W; the part
    [sp - a - k, sp - a) is zero again at m' (the callee's own post) *)
Lemma stk_shz0_patchA : forall (W : list ivl) (m m' : mem) (sp n a k : Z),
  stk_shz0 psegs m sp n -> munch W m m' -> stk_shz0 psegs m' (sp - a) k ->
  (forall x, sp - n <= x < sp - a - k \/ sp - a <= x < sp -> outside W (shadow_of x)) ->
  sp mod 8 = 0 -> a mod 8 = 0 -> k mod 8 = 0 -> n mod 8 = 0 -> 0 < a -> 0 < k -> a + k < n -> n <= sp -> sp <= 2 ^ 47 ->
  stk_shz0 psegs m' sp n.
Proof.
  intros W m m' sp n a k H MU HK O S8 A8 K8 N8 A0 K0 AK NS SP47.
  unfold stk_shz0 in *.
  assert (SHR : forall x, 0 <= x < 2 ^ 47 -> 0 <= shadow_of x < 2 ^ 64)
    by (intros x Hx; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  (* the part below the callee's window and the part above it, from m *)
  assert (LOW : shz0 psegs m' (sp - n) (n - a - k)).
  { eapply ZiRepLawsA.shz0_keepK; [lia| Z.div_mod_to_equations; lia| lia| |].
    - eapply (ShadowKitA.shz0_sub psegs m (sp - n) n); [lia| lia| lia| lia| lia| exact H].
    - intros x Hx. apply MU. rewrite Mem.wa_unsigned by (apply SHR; lia). apply O. left. lia. }
  assert (HIGH : shz0 psegs m' (sp - a) a).
  { eapply ZiRepLawsA.shz0_keepK; [lia| Z.div_mod_to_equations; lia| lia| |].
    - eapply (ShadowKitA.shz0_sub psegs m (sp - n) n); [lia| lia| lia| lia| lia| exact H].
    - intros x Hx. apply MU. rewrite Mem.wa_unsigned by (apply SHR; lia). apply O. right. lia. }
  replace (shz0 psegs m' (sp - n) n) with (shz0 psegs m' (sp - n) ((n - a - k) + (k + a))) by (f_equal; lia).
  apply ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact LOW|].
  replace (sp - n + (n - a - k)) with (sp - a - k) by lia.
  apply ShadowKitA.shz0_app; [lia| lia| lia| Z.div_mod_to_equations; lia| Z.div_mod_to_equations; lia| lia| exact HK|].
  replace (sp - a - k + k) with (sp - a) by lia. exact HIGH.
Qed.
