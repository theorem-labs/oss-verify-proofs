(*                         (claim              , VERSU; RULING     names kept): r2 port of the 11-15        
   D17b/DUA/Sp/GlobInstA.v (replay-free) to D17b/DUA/Tr2/Sp/GlobInstA.v = relabel_a1 + repath_a1 (          's tools) with
   these edits by meaning, not by value:
   - the "outside RELRO" bound of glob_row_shz / glob_row_shz0 is (AddrA.seg1_lo + 0x1000), the end of the read-only
     window GlobShzA.glob_windowsA registers (the relabel tool had named that value by the nearest code symbol);
   - the version string's row: the 11-15 base named it by its 11-15 address, which in r2 is another string (.str.43 =
     "def_new lvl=..."); by CONTENT "1.4" (3 bytes + NUL) is r2's AddrA.d___str__42 = A_i2wStmt.A_ZLIB_VERSION_A, row
     (AddrA.d___str__42, 4) of GlobShzA.ASAN_GLOBALS_A (                 over both ELFs);
   - infback's fixed tables keep their names: r2 AddrA aliases d_infback__fixedtables__lenfix / __distfix to d_lenfix /
     d_distfix (one copy of the tables in 1.4), rows (AddrA.d_lenfix, 2048) and (AddrA.d_distfix, 128);
   - speed (    , proof only): in_globs_tac proves a table row by computation through the new helper in_globs_b. *)
(* reloc14 14685305af2beda99220c99e872d3336 *)
(*        (ASan arms 14 / 24, r0 PROOF           ): the instances of two Section hypotheses at the instance's
   glob_shzA = GlobShzA.glob_shz_tabA (EkitPresA's instance):
   - [vers_globA]: VERS of arm 14 (DUA/Sp/A_new14TA) and arm 24 (DUA/Sp/A24A), word for word: the version string
     "1.3.1" (A_i2wStmt.A_ZLIB_VERSION_A = [a1115], read-only .rodata) starts with '1' (mem_inv and the image's byte),
     and its shadow byte is the one row ([a1115], 6) of ASAN_GLOBALS_A gives (one granule, shz's last byte);
   - [ibtab_globA]: IBTAB_A of arm 24, word for word: infback.c's fixed tables and order[], and inftrees.c's four base /
     extra tables, are rows of ASAN_GLOBALS_A outside RELRO, so GlobShzA.glob_okA / glob_shz0A give their shadow (shz0
     where the size is whole granules). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_i2wStmt ZiBackStmtA.
Import ListNotations.
Local Open Scope Z_scope.

(**              r2 (     speed, proof only): a row of the table by computation. The 11-15 tactic searched the 171 rows
    with left / right, which made ibtab_globA's Qed 2.8 s user in r2 (round rtf1) *)
Lemma in_globs_b : forall P n : Z,
  existsb (fun pr => Z.eqb (fst pr) P && Z.eqb (snd pr) n) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A = true ->
  In (P, n) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A.
Proof.
  intros P n H. apply existsb_exists in H. destruct H as ((a & b) & I & E). cbn [fst snd] in E.
  destruct (Z.eqb a P) eqn:E1; [| cbn in E; discriminate E].
  destruct (Z.eqb b n) eqn:E2; [| cbn in E; discriminate E].
  apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst a b. exact I.
Qed.

Ltac in_globs_tac := apply in_globs_b; vm_compute; reflexivity.

Section GlobInst.
  Context {rc : runConstT}.

  (** one row: its shadow, given the row is in the table and outside RELRO *)
  Lemma glob_row_shz : forall m P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    In (P, n) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A -> AddrA.img_lo <= P < (AddrA.seg1_lo + 0x1000) ->
    shz psegs m P n.
  Proof.
    intros m P n G I HP. refine (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_okA m P n G I _)).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.relro_globA. lia.
  Qed.
  Lemma glob_row_shz0 : forall m P n, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    In (P, n) OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.ASAN_GLOBALS_A -> AddrA.img_lo <= P < (AddrA.seg1_lo + 0x1000) -> n mod 8 = 0 ->
    shz0 psegs m P n.
  Proof.
    intros m P n G I HP HN. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz0A m P n G I); [| exact HN].
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.relro_globA. lia.
  Qed.

  Lemma vers_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    bytes_at psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A [Z_to_bv 8 49]
    /\ exists vk, u8ro psegs m (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A) [Z_to_bv 8 vk]
                  /\ addr_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A vk /\ 0 <= vk < 256.
  Proof.
    intros m MI G. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_i2wStmt.A_ZLIB_VERSION_A. split.
    - apply ro_bytes_at; [exact MI| lia| cbn [length]; lia|].
      apply ro_bytes_b_sound. vm_compute. reflexivity.
    - (* zlib 1.4 (      ,           ): the version string is "1.4" (4 bytes with its NUL; "1.3.1" was 6): the row of
         GlobShzA.ASAN_GLOBALS_A at 1.4 is (AddrA.d___str__42, 4) in r2 (by content; see the header) *)
      destruct (glob_row_shz m AddrA.d___str__42 4 G ltac:(in_globs_tac) ltac:(lia)) as (r & Hr & Hu).
      replace (shz_bytes AddrA.d___str__42 4 r) with [Z_to_bv 8 r] in Hu by reflexivity.
      exists r. split; [exact Hu|]. unfold shz_last_ok in Hr. unfold addr_ok.
      assert (E0 : AddrA.d___str__42 mod 8 = 0) by reflexivity. assert (E5 : (AddrA.d___str__42 + 4 - 1) mod 8 = 3) by reflexivity.
      destruct Hr as [-> | (R1 & R2)]; [split; [left; reflexivity| lia]|].
      split; [right; split; [exact R1| lia]| lia].
  Qed.

  Lemma ibtab_globA : forall m, mem_inv psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    shz0 psegs m ZiBackStmtA.IB_LENFIX_A 2048 /\ shz0 psegs m ZiBackStmtA.IB_DISTFIX_A 128
    /\ shz psegs m ZiBackStmtA.IB_ORDER_A 38
    /\ shz psegs m AddrA.d_inflate_table__lbase 62 /\ shz psegs m AddrA.d_inflate_table__lext 62
    /\ shz0 psegs m AddrA.d_inflate_table__dbase 64 /\ shz0 psegs m AddrA.d_inflate_table__dext 64.
  Proof.
    intros m _ G. unfold ZiBackStmtA.IB_LENFIX_A, ZiBackStmtA.IB_DISTFIX_A, ZiBackStmtA.IB_ORDER_A.
    split; [apply (glob_row_shz0 m AddrA.d_infback__fixedtables__lenfix 2048 G); [in_globs_tac| lia| reflexivity]|].
    split; [apply (glob_row_shz0 m AddrA.d_infback__fixedtables__distfix 128 G); [in_globs_tac| lia| reflexivity]|].
    split; [apply (glob_row_shz m AddrA.d_inflateBack__order 38 G); [in_globs_tac| lia]|].
    split; [apply (glob_row_shz m AddrA.d_inflate_table__lbase 62 G); [in_globs_tac| lia]|].
    split; [apply (glob_row_shz m AddrA.d_inflate_table__lext 62 G); [in_globs_tac| lia]|].
    split; [apply (glob_row_shz0 m AddrA.d_inflate_table__dbase 64 G); [in_globs_tac| lia| reflexivity]|].
    apply (glob_row_shz0 m AddrA.d_inflate_table__dext 64 G); [in_globs_tac| lia| reflexivity].
  Qed.
End GlobInst.
