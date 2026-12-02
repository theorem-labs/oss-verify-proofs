(*                      (                   writer;                       /              ;            Sp/GlobShz* rows): D17b/DUAU/Tr2/Sp/GlobShzImgA.v =
   relabel_au r14 (                         ) of the PLACED DUA r2 text                               md5                                  (0 replay lines, walk-free; the tool wrote REVIEW lines 0;                      no complement, no LAYOUT literal;                        every AddrAU name the text uses exists). Statements as A's up to AU names, with ONE hand edit (                ): A's AddrA.d_inflate__fixedtables__lenfix / __distfix are parsing aliases with no AddrAU twin, so this text writes AddrAU.d_lenfix / AddrAU.d_distfix (= AU                            / INF_DISTFIX_A by delta; AU GlobShzA rows (d_lenfix, 2048) and (d_distfix, 128)). gs_ckTopA is 4a ed.2's PS_gs_ckTopA word for word; gs_infimgTopA is IMG_FACTS of the AU ZCL sub-laws (the AU inflate statement's three fixed-table premises and ck_tabs_shz0, by delta).                            (round zcl2, rc 0) type-casts the lemmas against their AU consumers. The comments below are the A text's (the tool relabeled them). *)
(*                         (                  ;           's ask          ): D17b/DUA/Tr2/Sp/GlobShzImgA.v, the r2 port of        
   D17b/DUA/Sp/GlobShzImgA.v (0 replay lines) by           's relabel_a1 + repath_a1 + declines_a1, for the census premise GS_CK
   (gs_ckTopA : glob_shzTopA m -> Ck6aStmt.ck_tabs_shz0 m). No hand edit: relabel_a1 reported the two inflate fixed tables
   d_inflate__fixedtables__lenfix / __distfix UNMAPPED-NAME, but r2 AddrA keeps both as parsing aliases of d_lenfix / d_distfix,
   so the 11-15 names stand. Statements as          *)
(* reloc14 a1156612e5bb141afd10053841a7aa87 *)
(*           (unit-d       , ZcStmtA r5b's rider; A4A's GS_CK): the composition's glob_shzA
   (GlobShzTopA.glob_shzTopA) gives the image facts ASan's inflate call reads (ZcStmtA r5's INF_IMG_A: inflate.c's
   fixed tables' zero shadow and order's shz, the checksum tables' zero shadow), and the checksum tables alone (A4A's
   Section hypothesis GS_CK). Each table is an ASan global of GlobShzA.ASAN_GLOBALS_A outside the RELRO globals, at
   its C size: lenfix ([a1115], 2048), distfix ([a1115], 128), order ([a1115], 38), crc_table ([a1115], 1024),
   crc_braid_table ([a1115], 4096), x2n_table ([a1115], 128). AddrA's dz_ sizes (2560 / 160 / 96 / 1280 / 5120 / 160)
   include the right redzones, whose shadow is poisoned. Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Local Open Scope Z_scope.

Section GlobShzImgA.
Context {rc : runConstT}.

(** A4A's GS_CK at the composition's glob_shzA *)
Lemma gs_ckTopA : forall m, GlobShzTopA.glob_shzTopA m -> Ck6aStmt.ck_tabs_shz0 m.
Proof.
  intros m G. pose proof (GlobShzTopA.gs_tabTopA m G) as T. unfold Ck6aStmt.ck_tabs_shz0.
  change s6a_segs with psegs.
  repeat match goal with |- _ /\ _ => split end;
    (apply GlobShzA.glob_shz0A; [exact T| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity]).
Qed.

(** ZcStmtA r5's INF_IMG_A, term for term up to A_infwStmt's names (INF_LENFIX_A := AddrAU.d_lenfix
    and so on, by delta), at the composition's glob_shzA *)
Lemma gs_infimgTopA : forall m, GlobShzTopA.glob_shzTopA m ->
  shz0 psegs m AddrAU.d_lenfix 2048 /\ shz0 psegs m AddrAU.d_distfix 128
  /\ shz psegs m AddrAU.d_inflate__order 38 /\ Ck6aStmt.ck_tabs_shz0 m.
Proof.
  intros m G. pose proof (GlobShzTopA.gs_tabTopA m G) as T.
  split; [apply GlobShzA.glob_shz0A; [exact T| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity]|].
  split; [apply GlobShzA.glob_shz0A; [exact T| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity]|].
  split; [exact (proj1 (GlobShzA.glob_okA m AddrAU.d_inflate__order 38 T ltac:(GlobShzA.row_in)
                          ltac:(unfold GlobShzA.relro_globA; lia)))|].
  exact (gs_ckTopA m G).
Qed.

End GlobShzImgA.
