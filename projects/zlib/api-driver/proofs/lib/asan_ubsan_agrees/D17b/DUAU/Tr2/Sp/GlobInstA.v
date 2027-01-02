(*                      (                      ; api r2          ASAN+UBSAN, pin                     , lps         ):
   D17b/DUAU/Tr2/Sp/GlobInstA.v, the AU port of the 11-15 text D17b/Both/DUA/Sp/GlobInstA.v (      unreplayed copy, md5
                                   ) by            (                , TOOLS         ,            ): module paths only.
   RETARGET (         ; statements to            ,    ):
   - glob_row_shz / glob_row_shz0's range premise [a1115 R segment literals] is the laws' canonical R row
     AddrAU.seg0_lo <= P < AddrAU.seg0_hi + 0x1000 (sites/au/AsanLawsA_r2 ed.2 (6), GlobShzA.asan_globals_whereA's first
     case; the AU value is the 11-15 one);
   - the version string's row of GlobShzA.ASAN_GLOBALS_A is (AddrAU.d___str__43, 4): "1.4" with its NUL BY CONTENT (the
     AU pin numbers dsl.c's strings after .str.38 one lower; A_i2wStmt ed.2          has A_ZLIB_VERSION_A =
     AddrAU.d___str__43,          's     find). This file needs that edition (queued in       's l0bm);
   - infback.c's fixed tables are AU ZiBackStmtA's IB_LENFIX_A = AddrAU.d_lenfix, IB_DISTFIX_A = AddrAU.d_distfix (the
     11-15 names d_infback__fixedtables__* are aliases of those; AU has no alias names);
   - proof only (   ): a row's membership by GlobShzA.row_in_of_existsb and vm_compute (GlobShzA's own row_in), in place of
     the left / right search over the 171 rows.
   Statements of vers_globA and ibtab_globA unchanged. *)
(* reloc14 14685305af2beda99220c99e872d3336 *)
(*        (ASan arms 14 / 24, r0 PROOF           ): the instances of two Section hypotheses at the instance's
   glob_shzA = GlobShzA.glob_shz_tabA (EkitPresA's instance):
   - [vers_globA]: VERS of arm 14 (DUA/Sp/A_new14TA) and arm 24 (DUA/Sp/A24A), word for word: the version string
     (A_i2wStmt.A_ZLIB_VERSION_A, read-only .rodata) starts with '1' (mem_inv and the image's byte), and its shadow byte
     is the one row of ASAN_GLOBALS_A gives (one granule, shz's last byte);
   - [ibtab_globA]: IBTAB_A of arm 24, word for word: infback.c's fixed tables and order[], and inftrees.c's four base /
     extra tables, are rows of ASAN_GLOBALS_A outside RELRO, so GlobShzA.glob_okA / glob_shz0A give their shadow (shz0
     where the size is whole granules). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
Import ListNotations.
Local Open Scope Z_scope.

(** a literal row of the table, by a boolean search (GlobShzA's row_in) *)
Ltac in_globs_tac :=
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.row_in_of_existsb; vm_compute; reflexivity.

Section GlobInst.
  Context {rc : runConstT}.

  (** one row: its shadow, given the row is in the table and outside RELRO *)
  Lemma glob_row_shz : forall m P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    In (P, n) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A ->
    AddrAU.seg0_lo <= P < AddrAU.seg0_hi + 0x1000 ->
    shz psegs m P n.
  Proof.
    intros m P n G I HP. refine (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_okA m P n G I _)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.relro_globA. lia.
  Qed.
  Lemma glob_row_shz0 : forall m P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    In (P, n) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A ->
    AddrAU.seg0_lo <= P < AddrAU.seg0_hi + 0x1000 -> n mod 8 = 0 ->
    shz0 psegs m P n.
  Proof.
    intros m P n G I HP HN. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz0A m P n G I); [| exact HN].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.relro_globA. lia.
  Qed.

  Lemma vers_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - (* the AU "1.4" (4 bytes with its NUL): the row (AddrAU.d___str__43, 4) of GlobShzA.ASAN_GLOBALS_A *)
      destruct (glob_row_shz m AddrAU.d___str__43 4 G ltac:(in_globs_tac) ltac:(lia)) as (r & Hr & Hu).
      replace (shz_bytes AddrAU.d___str__43 4 r) with [Z_to_bv 8 r] in Hu by reflexivity.
      exists r. split; [exact Hu|]. unfold shz_last_ok in Hr. unfold addr_ok.
      assert (E0 : AddrAU.d___str__43 mod 8 = 0) by reflexivity.
      assert (E5 : (AddrAU.d___str__43 + 4 - 1) mod 8 = 3) by reflexivity.
      destruct Hr as [-> | (R1 & R2)]; [split; [left; reflexivity| lia]|].
      split; [right; split; [exact R1| lia]| lia].
  Qed.

  Lemma ibtab_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    shz0 psegs m ZiBackStmtA.IB_LENFIX_A 2048 /\ shz0 psegs m ZiBackStmtA.IB_DISTFIX_A 128
    /\ shz psegs m ZiBackStmtA.IB_ORDER_A 38
    /\ shz psegs m AddrAU.d_inflate_table__lbase 62 /\ shz psegs m AddrAU.d_inflate_table__lext 62
    /\ shz0 psegs m AddrAU.d_inflate_table__dbase 64 /\ shz0 psegs m AddrAU.d_inflate_table__dext 64.
  Proof.
    intros m _ G. unfold ZiBackStmtA.IB_LENFIX_A, ZiBackStmtA.IB_DISTFIX_A, ZiBackStmtA.IB_ORDER_A.
    split; [apply (glob_row_shz0 m AddrAU.d_lenfix 2048 G); [in_globs_tac| lia| reflexivity]|].
    split; [apply (glob_row_shz0 m AddrAU.d_distfix 128 G); [in_globs_tac| lia| reflexivity]|].
    split; [apply (glob_row_shz m AddrAU.d_inflateBack__order 38 G); [in_globs_tac| lia]|].
    split; [apply (glob_row_shz m AddrAU.d_inflate_table__lbase 62 G); [in_globs_tac| lia]|].
    split; [apply (glob_row_shz m AddrAU.d_inflate_table__lext 62 G); [in_globs_tac| lia]|].
    split; [apply (glob_row_shz0 m AddrAU.d_inflate_table__dbase 64 G); [in_globs_tac| lia| reflexivity]|].
    apply (glob_row_shz0 m AddrAU.d_inflate_table__dext 64 G); [in_globs_tac| lia| reflexivity].
  Qed.
End GlobInst.
