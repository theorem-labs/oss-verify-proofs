(*                      (                   ;                   ): D17b/DUAU/Tr2/Sp/VersUTopA.v, a NEW small text of GlobInstA's
   family (             is placed and          's): the CALL site's premise VERSU (               ,                              ;
            's ASan A_A02_call VERSU form, word for word) closed at the instance glob_shzA := Sp.GlobShzTopA.glob_shzTopA:
   uncompr.c's own version copy ZcStmtA.ZC_VER_U = AddrAU.d_uncompr____str starts with the byte '1' (49), from the read-only
   image (mem_inv and the image's byte), and its shadow byte is addressable, by its row (AddrAU.d_uncompr____str, 4) of
   D6A/GlobShzA.ASAN_GLOBALS_A ("1.4" with its NUL, one granule: shz's last byte). The proof is Sp/GlobInstA.vers_globA's at this
   row (GlobInstA.glob_row_shz), then GlobShzTopA.gs_tabTopA for the top's predicate. Symbol plus offset only. *)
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

Section VersUTop.
  Context {rc : runConstT}.

  (** at the image table's predicate (GlobInstA.vers_globA's form) *)
  Lemma versU_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - (* uncompr.c's "1.4" (4 bytes with its NUL): the row (AddrAU.d_uncompr____str, 4) of GlobShzA.ASAN_GLOBALS_A *)
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobInstA.glob_row_shz m AddrAU.d_uncompr____str 4 G
                  ltac:(apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.row_in_of_existsb; vm_compute; reflexivity)
                  ltac:(lia)) as (r & Hr & Hu).
      replace (shz_bytes AddrAU.d_uncompr____str 4 r) with [Z_to_bv 8 r] in Hu by reflexivity.
      exists r. split; [exact Hu|]. unfold shz_last_ok in Hr. unfold addr_ok.
      assert (E0 : AddrAU.d_uncompr____str mod 8 = 0) by reflexivity.
      assert (E5 : (AddrAU.d_uncompr____str + 4 - 1) mod 8 = 3) by reflexivity.
      destruct Hr as [-> | (R1 & R2)]; [split; [left; reflexivity| lia]|].
      split; [right; split; [exact R1| lia]| lia].
  Qed.

  (** THE CALL SITE'S VERSU at glob_shzA := GlobShzTopA.glob_shzTopA *)
  Lemma versU_topA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_VER_U vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. exact (versU_globA m MI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.gs_tabTopA m G)).
  Qed.
End VersUTop.
