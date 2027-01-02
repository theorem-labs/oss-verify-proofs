(*                      (                             ;                   ; api r2          ASAN+UBSAN, pin                     ,
   lps         ): NEW small composition discharge, D17b/DUAU/Tr2/Sp/CkTabsTopA.v, in the style of Sp/GlobRowsTopA /
   Sp/VersCTopA: the AU premise GS_CK closed at the instance glob_shzA := Sp.GlobShzTopA.glob_shzTopA (I1's ASpMachI4c
   stub PS_GS_CK,          's 4c). The crc tables' shadow is all zero: each of crc32.c's three tables is a whole-granule
   row of D6A/GlobShzA.ASAN_GLOBALS_A ((AddrAU.d_crc_table, 1024), (AddrAU.d_crc_braid_table, 4096), (AddrAU.d_x2n_table,
   128)) below the RELRO globals, so GlobShzA.glob_shz0A gives its shz0 from glob_shz_tabA (GlobShzTopA.gs_tabTopA).
   Two consumer forms, each the consumer's Section hypothesis word for word with glob_shzA := GlobShzTopA.glob_shzTopA:
   - [ck_tabs_topA]: Pf/AU_A26_proof's GS_CK (l.171 / l.661), at Sites/CkCallA_r2.ck_tabsA;
   - [ck_tabs_shz0_topA]: Sites/inflate_push_siteA_r2_proof's GS_CK (l.265), at AUB21/Ck6aStmt.ck_tabs_shz0.
   Statements and proofs only; no image literal (the rows by name). *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require CkCallA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Local Open Scope Z_scope.

Section CkTabsTop.
  Context {rc : runConstT}.

  (** the three tables at the image table's predicate *)
  Lemma ck_tabs_globA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz_tabA m ->
    shz0 psegs m AddrAU.d_crc_table 1024 /\ shz0 psegs m AddrAU.d_crc_braid_table 4096 /\ shz0 psegs m AddrAU.d_x2n_table 128.
  Proof.
    intros m G.
    split; [| split];
      (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.glob_shz0A m _ _ G);
       [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.row_in_of_existsb; vm_compute; reflexivity
       | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.GlobShzA.relro_globA; lia
       | reflexivity ]).
  Qed.

  (** AU_A26's GS_CK at glob_shzA := GlobShzTopA.glob_shzTopA *)
  Lemma ck_tabs_topA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.CkCallA_r2.ck_tabsA m.
  Proof.
    intros m G. exact (ck_tabs_globA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.gs_tabTopA m G)).
  Qed.

  (** inflate_push_siteA_r2_proof's GS_CK at glob_shzA := GlobShzTopA.glob_shzTopA *)
  Lemma ck_tabs_shz0_topA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.glob_shzTopA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m.
  Proof.
    intros m G. exact (ck_tabs_globA m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.GlobShzTopA.gs_tabTopA m G)).
  Qed.
End CkTabsTop.
