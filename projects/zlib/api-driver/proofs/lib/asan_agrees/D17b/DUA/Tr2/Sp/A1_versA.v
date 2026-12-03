(*                      (api r2         , ASan pin         , lps         ; row A_A01):           's e12 base of the
   11-15         D17b/DUA/Sp/A1_versA (       ), text unchanged: A1_callA's Section hypothesis VERSC at the instance
   glob_shzA = GlobShzA.glob_shz_tabA, over r2's image (the string names are AddrA's; their bytes are checked by
   vm_compute on the r2 image, the globals rows by r2's GlobShzA.ASAN_GLOBALS_A). The e12 header follows. *)
(* reloc14 49be77a732e740c8f4630f2fb2e14dff *)
(*         (ASan arm 1 [compress], r0 PROOF           ): the instance of A1_callA's Section hypothesis VERSC at the
   instance's glob_shzA = GlobShzA.glob_shz_tabA, as       's GlobInstA.vers_globA does for arms 14 / 24: compress.c's
   version string "1.3.1" (ZcStmtA.ZC_VER_C = [a1115], read-only .rodata) starts with '1' (mem_inv and the image's
   byte), and its shadow byte is the one row ([a1115], 6) of ASAN_GLOBALS_A gives (one granule, shz's last byte).
   [versu_globA] is the same fact for uncompr.c's string (ZC_VER_U = [a1115], row ([a1115], 6)). NEW. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcStmtA.
Import ListNotations.
Local Open Scope Z_scope.

Ltac in_globs1_tac :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A; cbn [In];
  repeat (first [left; reflexivity | right]).

Section A1Vers.
  Context {rc : runConstT}.

  (** one version-string row of the globals table: its first byte and its one shadow byte.
      zlib 1.4 (      ,           ): the string is "1.4", FOUR bytes with its NUL ("1.3.1" was six): the rows of
      GlobShzA.ASAN_GLOBALS_A at 1.4 are ([a1115], 4) and ([a1115], 4) *)
  Lemma vers_rowA : forall m P, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    In (P, 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A -> AddrA.img_lo <= P < (AddrA.seg1_lo + 0x1000) -> P mod 8 = 0 ->
    exists vk, u8ro psegs m (shadow_of P) [Z_to_bv 8 vk] /\ addr_ok P vk /\ 0 <= vk < 256.
  Proof.
    intros m P MI G I HP H8.
    assert (S : shz psegs m P 4).
    { refine (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_okA m P 4 G I _)).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.relro_globA. lia. }
    destruct S as (r & Hr & Hu).
    assert (NS : nshz P 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (P + 4 - 1) / 8 = P / 8) by (Z.div_mod_to_equations; lia).
      rewrite E. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
    unfold shz_bytes in Hu. rewrite NS in Hu. cbn [Nat.pred repeat app] in Hu.
    exists r. split; [exact Hu|]. unfold shz_last_ok in Hr. unfold addr_ok.
    assert (E5 : (P + 4 - 1) mod 8 = 3) by (Z.div_mod_to_equations; lia).
    destruct Hr as [-> | (R1 & R2)]; [split; [left; reflexivity| lia]|].
    split; [right; split; [exact R1| lia]| lia].
  Qed.

  Lemma versc_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold ZcStmtA.ZC_VER_C. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - apply (vers_rowA m AddrA.d_compress____str MI G); [in_globs1_tac| lia| reflexivity].
  Qed.

  Lemma versu_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegs m ZcStmtA.ZC_VER_U [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk] /\ addr_ok ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold ZcStmtA.ZC_VER_U. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - apply (vers_rowA m AddrA.d_uncompr____str MI G); [in_globs1_tac| lia| reflexivity].
  Qed.
End A1Vers.
