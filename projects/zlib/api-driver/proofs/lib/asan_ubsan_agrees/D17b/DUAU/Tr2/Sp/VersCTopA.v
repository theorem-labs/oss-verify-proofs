(*                      (             ;                     "write a versU_topA-style lemma as a NEW small text Sp/VersCTopA
   under your AU_A01 claim"): D17b/DUAU/Tr2/Sp/VersCTopA.v, the AU arm 1 premise VERSC (         's ASan A_A01 VERSC form, word
   for word, at the AU names) closed at the instance glob_shzA := Sp.GlobShzTopA.glob_shzTopA: compress.c's own version copy
   ZcStmtA.ZC_VER_C = AddrAU.d_compress____str starts with the byte '1' (49), from the read-only image (mem_inv and the image's
   byte), and its shadow byte is addressable, by its row (AddrAU.d_compress____str, 4) of D6A/GlobShzA.ASAN_GLOBALS_A ("1.4" with
   its NUL, one granule: shz's last byte).          's Sp/VersUTopA.versU_topA (        ) with ZC_VER_U -> ZC_VER_C: the proof is
   Sp/GlobInstA.vers_globA's at this row (GlobInstA.glob_row_shz), then GlobShzTopA.gs_tabTopA for the top's predicate. Symbol
   plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobInstA GlobShzTopA.
Import ListNotations.
Local Open Scope Z_scope.

Section VersCTop.
  Context {rc : runConstT}.

  (** at the image table's predicate (GlobInstA.vers_globA's form) *)
  Lemma versC_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - (* compress.c's "1.4" (4 bytes with its NUL): the row (AddrAU.d_compress____str, 4) of GlobShzA.ASAN_GLOBALS_A *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobInstA.glob_row_shz m AddrAU.d_compress____str 4 G
                  ltac:(apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.row_in_of_existsb; vm_compute; reflexivity)
                  ltac:(lia)) as (r & Hr & Hu).
      replace (shz_bytes AddrAU.d_compress____str 4 r) with [Z_to_bv 8 r] in Hu by reflexivity.
      exists r. split; [exact Hu|]. unfold shz_last_ok in Hr. unfold addr_ok.
      (* one granule: the string's first and last byte share it *)
      assert (EG : AddrAU.d_compress____str mod 8 + 3 = (AddrAU.d_compress____str + 4 - 1) mod 8) by reflexivity.
      destruct Hr as [-> | (R1 & R2)]; [split; [left; reflexivity| lia]|].
      split; [right; split; [exact R1| lia]| lia].
  Qed.

  (** THE ARM'S VERSC at glob_shzA := GlobShzTopA.glob_shzTopA *)
  Lemma versC_topA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_C vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. exact (versC_globA m MI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.gs_tabTopA m G)).
  Qed.
End VersCTop.
