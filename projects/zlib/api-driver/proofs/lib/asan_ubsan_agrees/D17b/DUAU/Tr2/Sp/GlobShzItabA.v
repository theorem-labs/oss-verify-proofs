(*                      (                   writer;                       /              ;            Sp/GlobShz* rows): D17b/DUAU/Tr2/Sp/GlobShzItabA.v =
   relabel_au r14 (                         ) of the PLACED DUA r2 text                                md5                                  (0 replay lines, walk-free; the tool wrote REVIEW lines 0;                      no complement, no LAYOUT literal;                        every AddrAU name the text uses exists). Statements as A's up to AU names, no hand edit. gs_itabTopA is IMG_TREES of the AU ZCL sub-laws (                  it replaces the name gs_treesTopA), word for word the AU              's four inftrees premises (lbase, lext, dbase, dext).                            (round zcl2, rc 0) type-casts the lemmas against their AU consumers. The comments below are the A text's (the tool relabeled them). *)
(* reloc14 3addfa3ca0ce1600a2762bcd1855f5c4 *)
(* r2 (         , claim                ,                             (2)): D17b/DUA/Tr2/Sp/GlobShzItabA.v = the r2 port of
           D17b/DUA/Sp/GlobShzItabA.v (replay 0) by           's relabel_a1 + repath_a1 (                   , base
                                                                                                                       
   row A_A20's GS_IT word for word; the four tables are rows of r2's GlobShzA.ASAN_GLOBALS_A at the 11-15 sizes. *)
(*         (          item 3 /        item 5; GlobShzImgA / GlobShzImg2A's template): inftrees.c's four static tables
   read through their shadow, the four premises g-residue's inflate_stmtA amendment adds (          item 2), at the
   composition's glob_shzA (GlobShzTopA.glob_shzTopA). Each is a row of GlobShzA.ASAN_GLOBALS_A outside the RELRO
   globals at its C size: lbase ([a1115], 62) and lext ([a1115], 62) by glob_okA (shz), dbase ([a1115], 64) and dext
   ([a1115], 64) by glob_shz0A (shz0). AddrA's dz_ sizes (96) include the right redzones. [gs_itabTopA] gives the four
   at once; the single-table lemmas are for a law stated table by table. Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Local Open Scope Z_scope.

Section GlobShzItabA.
Context {rc : runConstT}.

Lemma gs_lbaseTopA : forall m, GlobShzTopA.glob_shzTopA m -> shz psegs m AddrAU.d_inflate_table__lbase 62.
Proof.
  intros m G. exact (proj1 (GlobShzA.glob_okA m AddrAU.d_inflate_table__lbase 62 (GlobShzTopA.gs_tabTopA m G)
                               ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA; lia))).
Qed.

Lemma gs_lextTopA : forall m, GlobShzTopA.glob_shzTopA m -> shz psegs m AddrAU.d_inflate_table__lext 62.
Proof.
  intros m G. exact (proj1 (GlobShzA.glob_okA m AddrAU.d_inflate_table__lext 62 (GlobShzTopA.gs_tabTopA m G)
                               ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA; lia))).
Qed.

Lemma gs_dbaseTopA : forall m, GlobShzTopA.glob_shzTopA m -> shz0 psegs m AddrAU.d_inflate_table__dbase 64.
Proof.
  intros m G. apply GlobShzA.glob_shz0A;
    [exact (GlobShzTopA.gs_tabTopA m G)| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity].
Qed.

Lemma gs_dextTopA : forall m, GlobShzTopA.glob_shzTopA m -> shz0 psegs m AddrAU.d_inflate_table__dext 64.
Proof.
  intros m G. apply GlobShzA.glob_shz0A;
    [exact (GlobShzTopA.gs_tabTopA m G)| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity].
Qed.

(** the four premises at once, in the amendment's order (lbase, lext, dbase, dext) *)
Lemma gs_itabTopA : forall m, GlobShzTopA.glob_shzTopA m ->
  shz psegs m AddrAU.d_inflate_table__lbase 62 /\ shz psegs m AddrAU.d_inflate_table__lext 62
  /\ shz0 psegs m AddrAU.d_inflate_table__dbase 64 /\ shz0 psegs m AddrAU.d_inflate_table__dext 64.
Proof.
  intros m G. exact (conj (gs_lbaseTopA m G) (conj (gs_lextTopA m G) (conj (gs_dbaseTopA m G) (gs_dextTopA m G)))).
Qed.

End GlobShzItabA.
