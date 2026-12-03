(*                      (           row Sp/GlobShzImg3A;                      ; lent to AU by the      until about       ):
   D17b/DUAU/Tr2/Sp/GlobShzImg3A.v, NEW, walk-free: the AU instance rows that row / site proofs take as Section hypotheses
   and no text proves yet, at the composition's glob_shzA (GlobShzTopA.glob_shzTopA), in          's GlobShzImg2A form:
   - [GS_TT_I]: AU_A01's GS_TT and          's deflateParams-site GS_TT, from AHEAP (           's route:
     GlobShzA.trees_tab_shz_bodyA + GlobShzTopA.gs_tabTopA + the artcells from AHEAP, AMalloc_iface.AI_rtcells); AI_I is a
     Section Variable, as in Tr2/AsanLawsAIH (closed there as AInstanceF.AI_of AInstanceF.AHI_free);
   - [GS_FL10_I] / [GS_RC10_I]: AU_A10's GS_FL10 / GS_RC10 (Pf/AU_A10_proof 32b95bd8, its Section l.289 / l.312:
     forall m, glob_shzA m -> shz psegs m AU_A10_base.P10_FLUSHES 28 / .. P10_RCMAP 28), here at glob_shzTopA; each a row
     of GlobShzA.ASAN_GLOBALS_A outside the RELRO globals, closed by glob_okA through gs_tabTopA:
     P10_FLUSHES = AddrAU.d_dsl_step__flushes (dsl.c's deflate flushes[7], row (d_dsl_step__flushes, 28)),
     P10_RCMAP = AddrAU.d_switch__table__target_run (target_run's rc map, row (d_switch__table__target_run, 28)).
   Statements and proofs only. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Pf Require AU_A10_base.
Import ListNotations.
Local Open Scope Z_scope.

Section GlobShzImg3A.
Context {rc : runConstT}.
Variable AI_I : AMalloc_iface.AMallocIface.

(** AU_A01's / the deflateParams site's GS_TT at the instance: the trees' static tables' shadow, from the heap's runtime
    cells and the global shadow *)
Lemma GS_TT_I : forall L RNG st LB m, AMalloc_iface.AHEAP AI_I L RNG st LB m -> GlobShzTopA.glob_shzTopA m ->
  TreesApiF6a.trees_tab_shz m.
Proof.
  intros L RNG st LB m H G.
  exact (GlobShzA.trees_tab_shz_bodyA m (GlobShzTopA.gs_tabTopA m G) (AMalloc_iface.AI_rtcells AI_I L RNG st LB m H)).
Qed.

(** AU_A10's GS_FL10: dsl.c's deflate flushes[7] *)
Lemma GS_FL10_I : forall m, GlobShzTopA.glob_shzTopA m -> shz psegs m AU_A10_base.P10_FLUSHES 28.
Proof.
  intros m G. unfold AU_A10_base.P10_FLUSHES.
  exact (proj1 (GlobShzA.glob_okA m AddrAU.d_dsl_step__flushes 28 (GlobShzTopA.gs_tabTopA m G)
                  ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA; lia))).
Qed.

(** AU_A10's GS_RC10: target_run's rc map *)
Lemma GS_RC10_I : forall m, GlobShzTopA.glob_shzTopA m -> shz psegs m AU_A10_base.P10_RCMAP 28.
Proof.
  intros m G. unfold AU_A10_base.P10_RCMAP.
  exact (proj1 (GlobShzA.glob_okA m AddrAU.d_switch__table__target_run 28 (GlobShzTopA.gs_tabTopA m G)
                  ltac:(GlobShzA.row_in) ltac:(unfold GlobShzA.relro_globA; lia))).
Qed.

End GlobShzImg3A.
