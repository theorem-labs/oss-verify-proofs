(*                      (                   writer;                       /              ;            Sp/GlobShz* rows): D17b/DUAU/Tr2/Sp/GlobShzImg2A.v =
   relabel_au r14 (                         ) of the PLACED DUA r2 text                                md5                                  (0 replay lines, walk-free; the tool wrote REVIEW lines 0;                      no complement, no LAYOUT literal;                        every AddrAU name the text uses exists). Statements as A's up to AU names, with TWO hand edits (                ): (i) gs_strTopA's list is row 00's AU_A00_core.ZSTRS_A by delta, ONE row, the version string (A listed 11-15 A_infoA.ZSTRS_A's 10 zutil strings), so 4a ed.2's PS_gs_strA00 is exact gs_strTopA; (ii) gs_fl20TopA: r2 A's d_dsl_step__flushes__61 is AddrAU.d_dsl_step__flushes__62 (AU GlobShzA row (d_dsl_step__flushes__62, 20)). DATA CHECK (                  , read only on the pins): the AU symbol dsl_step.flushes.62 and the r2 ASan dsl_step.flushes.61 both start with the same 20 bytes, the five int32 0, 2, 4, 5, 6 (dsl_step's static flushes[5]; nm size 64 on both = 20 + the redzone), while dsl_step.flushes is the 7-entry 0 .. 6 table on both (AU row (d_dsl_step__flushes, 28)): the same table row.                            (round zcl2, rc 0) type-casts the lemmas against their AU consumers. The comments below are the A text's (the tool relabeled them). *)
(* reloc14 6d8ba5fa22aea5be57535131d0817a2d *)
(* r2 (         , claim                ,                  ): port of         D17b/DUA/Sp/GlobShzImg2A.v (replay 0) by
             's relabel_a1 + repath_a1 (                   , base         ), statements as 11-15 by symbol. The relabel
   mapped nothing (13 string literals UNMAPPED: r2 has several `.str.N` of each name; 1 name UNMAPPED). By hand, by MEANING:
   - strings BY CONTENT (                       , relabel_a1's l.246 method on raw literals): the 11-15 zutil strings
     .str.9 "1.4", .str "need dictionary", .str.1 .. .str.8 (z_errmsg) -> r2 AddrAU.d_zutil____str__9, d_zutil____str,
     d_zutil____str__1 .. __8 (same bytes, same sizes; r2's row A_A00 names the same version string, A_A00_walk.A0R_VER);
   - dsl_step's static flushes[5]: 11-15 AddrA.d_dsl_step__flushes__62 (not in r2's AddrA) -> r2 AddrA.d_dsl_step__flushes__61
     (= A_tr_20A.A_FLUSHES20, GS_FL20's form in A20_topA / A20_topCA);
   all of them rows of r2's GlobShzA.ASAN_GLOBALS_A with the 11-15 sizes. *)
(*         (forall-law census block D,           /       ;          's GlobShzImgA is the template): the image-table laws
   of the arms at the composition's glob_shzA (GlobShzTopA.glob_shzTopA). Each table or string is a row of
   GlobShzA.ASAN_GLOBALS_A outside the RELRO globals, closed by glob_okA / glob_shz0A through gs_tabTopA:
   - [gs_crcTopA]: A_infoA's GS_CRC (A_tr_IA.A_CRC_TABLE = AddrAU.d_crc_table, row ([a1115], 1024));
   - [gs_strTopA]: A_infoA's GS_STR (A_infoA.ZSTRS_A, the version string and zutil's messages, by delta);
   - [gs_fl20TopA]: A_ipushA's GS_FL20 (A_tr_20A.A_FLUSHES20 = AddrAU.d_dsl_step__flushes__62, row ([a1115], 20));
   - [mstrTopA]: A_defnewA's MSTR (the 20-byte message at [a1115]);
   - [gs_ttTopA]: A4A's GS_TT, which needs artcells besides glob_shzA: the three static_tree_desc records are RELRO
     globals, whose shadow only the heap's runtime cells give (GlobRelroA.relro_desc_shz_artA; GS_ZTAB's r2 had the
     same cause). At glob_shzTopA alone GS_TT does not follow; [gs_ttHeapA] gives it from AHEAP (AI_rtcells).
   Statements and proofs only. NEW. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a GlobShzA TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Local Open Scope Z_scope.

Section GlobShzImg2A.
Context {rc : runConstT}.

(** A_infoA's GS_CRC: the crc table's zero shadow *)
Lemma gs_crcTopA : forall m, GlobShzTopA.glob_shzTopA m -> shz0 psegs m AddrAU.d_crc_table 1024.
Proof.
  intros m G. apply GlobShzA.glob_shz0A;
    [exact (GlobShzTopA.gs_tabTopA m G)| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity].
Qed.

(** A_infoA's GS_STR, over A_infoA.ZSTRS_A's rows (that list by delta) *)
Lemma gs_strTopA : forall m P n, GlobShzTopA.glob_shzTopA m ->
  (* zlib 1.4 (      ,           ): the version string is "1.4" (4 bytes with its NUL; "1.3.1" was 6): the row of
     GlobShzA.ASAN_GLOBALS_A at 1.4 is ([a1115], 4), as A_infoA.ZSTRS_A *)
  (* AU (         ): row 00's AU_A00_core.ZSTRS_A by delta (one row, the version string), so 4a ed.2's PS_gs_strA00
     is this lemma; 11-15 A_infoA.ZSTRS_A had the 10 zutil strings *)
  In (P, n) [(AddrAU.d_zutil____str__9, 4)] ->
  shz psegs m P n /\ Callee6a.asan_win m P n.
Proof.
  intros m P n G I. pose proof (GlobShzTopA.gs_tabTopA m G) as T.
  cbn [In] in I.
  repeat (destruct I as [I|I];
          [injection I as <- <-; apply (GlobShzA.glob_okA m); [exact T| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia]|]).
  all: contradiction.
Qed.

(** A_ipushA's GS_FL20: dsl_step's static flushes[5] *)
Lemma gs_fl20TopA : forall m, GlobShzTopA.glob_shzTopA m -> shz psegs m AddrAU.d_dsl_step__flushes__62 20.
Proof.
  intros m G. exact (proj1 (GlobShzA.glob_okA m AddrAU.d_dsl_step__flushes__62 20 (GlobShzTopA.gs_tabTopA m G)
                               ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA; lia))).
Qed.

(** A_defnewA's MSTR: the 20-byte message at [a1115] *)
Lemma mstrTopA : forall m, Mem.mem_inv psegs m -> GlobShzTopA.glob_shzTopA m ->
  shz psegs m AddrAU.d_zutil____str__6 20 /\ Callee6a.asan_win m AddrAU.d_zutil____str__6 20.
Proof.
  intros m _ G. exact (GlobShzA.glob_okA m AddrAU.d_zutil____str__6 20 (GlobShzTopA.gs_tabTopA m G)
                         ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA; lia)).
Qed.

(** A4A's GS_TT, given the heap's runtime cells besides the global shadow *)
Lemma gs_ttTopA : forall m, GlobShzTopA.glob_shzTopA m -> ABase.artcells m -> TreesApiF6a.trees_tab_shz m.
Proof.
  intros m G AC. exact (GlobShzA.trees_tab_shz_bodyA m (GlobShzTopA.gs_tabTopA m G) AC).
Qed.

(** the same from AHEAP (AMalloc_iface.AI_rtcells), the form GS_TT would take as GS_ZTAB's r2 did *)
Lemma gs_ttHeapA : forall (AI : AMalloc_iface.AMallocIface) L RNG st LB m,
  AMalloc_iface.AHEAP AI L RNG st LB m -> GlobShzTopA.glob_shzTopA m -> TreesApiF6a.trees_tab_shz m.
Proof.
  intros AI L RNG st LB m H G. exact (gs_ttTopA m G (AMalloc_iface.AI_rtcells AI L RNG st LB m H)).
Qed.

End GlobShzImg2A.
