(*                         (                   ;                    /               (b)): D17b/DUAU/Tr2/Sp/GlobRowsTopA.v,
   EDITION 2 (SUPERSEDES         , never placed:        held it; nothing imports it): the relabel of ASan GlobRowsTopA
   ed.2 a482d3aa MINUS versc_TopA / versu_TopA; on the AU their facts live in Sp/VersCTopA / VersUTopA; A1_versA has no
   AU twin. Relabelled by            's               (walk-free text: 6 path rewrites, AddrA. -> AddrAU. 3, 0 REVIEW
   lines); then the two lemmas, their header items and the Requires of A1_versA / ZcStmtA dropped. Nothing else changed.
   Edition 1 also had mstr_TopA: mstr_TopA dropped as on ASan ed.2 (   ); AU MSTR home = a future AU GlobShzImg2A relabel
   (no AU user today;                   ).
   The ASan header, as it applies to the kept discharge: *)
(*                       (api r2         , ASan pin         , lps         ; NEW, composition discharges): Section
   hypotheses of the ASan rows and tops at the composition's glob_shzA = GlobShzTopA.glob_shzTopA, each one line over
   PLACED texts (GlobShzA, GlobShzTopA):
   - GS_SW (the SD / SI ser tops,            , the same form as AU's SerKindsA r4): ser_win's zero shadow,
     GlobShzA.glob_okA at the row (AddrAU.d_ser_win, 32768).
   Each statement is the consumer's Section hypothesis word for word with glob_shzA := GlobShzTopA.glob_shzTopA.
   The row does not lie in GlobShzA.relro_globA's range [d_configuration_table, the libunwind vtable). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Mem Arr Image RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require GlobShzTopA.
Import ListNotations.
Local Open Scope Z_scope.

(** a row of the globals table, found by a boolean search the proof runs by vm_compute (a left / right walk down
    the 108 rows took 1.9 s for the ser_win row) *)
Lemma in_rowA : forall P n,
  existsb (fun g => Z.eqb (fst g) P && Z.eqb (snd g) n) GlobShzA.ASAN_GLOBALS_A = true ->
  In (P, n) GlobShzA.ASAN_GLOBALS_A.
Proof.
  intros P n B. apply existsb_exists in B. destruct B as ((p & k) & I & E). cbn [fst snd] in E.
  apply andb_true_iff in E. destruct E as (E1 & E2). apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. subst. exact I.
Qed.

Local Ltac in_rows_tac := apply in_rowA; vm_compute; reflexivity.

Section GlobRowsTopA.
  Context {rc : runConstT}.

  (** GS_SW at glob_shzTopA *)
  Lemma ser_win_shzTopA : forall m, GlobShzTopA.glob_shzTopA m -> shz psegs m AddrAU.d_ser_win 32768.
  Proof.
    intros m G.
    refine (proj1 (GlobShzA.glob_okA m AddrAU.d_ser_win 32768 (GlobShzTopA.gs_tabTopA m G) _ _)).
    - in_rows_tac.
    - unfold GlobShzA.relro_globA. lia.
  Qed.
End GlobRowsTopA.
