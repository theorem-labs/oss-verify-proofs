(** * MgEq.MgS9Top — S9, minigzip_fuzzer 0003 r2's plain equivalence row, CLOSED at both of the entry's limits
      (       , 2026-11-04; TL 00:14Z item 1, 00:20Z item 5)

           's MgEq/MgCanonNM [canon_row_nm_sound] at
    - gfuel := [Z.to_nat (2^62 + 4)] ([s9_gfuel],        's MgH/MgHaltsG [mg_gfuel] pattern);
    - nameok :=        's [nameok_mg];
    - HVI :=        's MgLB/LBHVInst [hvi_mg] (H_NOMEM's P2);
    - SIMW :=        's MgEq/MgSoundTop [sound_P_so_mg_top] at [ne_room] (its NE_NOMEM is the first half);
    - R2L := [conj MgR2J2.r2j2_ok MgR2RT.r2rt] (       's R2J2 corollary of             's J2Top; pc-inflate's R2RT);
    - HLIM at the entry's two source limits (             00:17Z; gzio's GzLB/LBRow pattern): [s9_lim_san]
      (SanitizerBudgets.lim_source, 2 GiB: the asan and both statements) and [s9_lim_ship] (ShippedBudgets.lim_source,
      16 GiB: ubsan).
    [s9_row_at]: the row at any limit of at least KLIM + SMALLREQ; [s9_row_sanitizer] / [s9_row_shipped]: the row at the
    two limits, for every vsnprintf, with no premise.  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require MgR2RT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgR2J2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LBDrv LBRunMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require LBHVInst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgEqStmt MgPDW MgPDNodes MgPDPaths MgRef MgPDDriver MgCanon MgSoundStmt MgCanonRow MgPDHarness MgNoExit MgCanonInst MgCanonNM.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require MgNameOk MgSoundTop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation PC := Src_zlib_minigzip_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_minigzip_fuzzer_repro.M.phdrs.

(** The model's call fuel: no call reaches it. *)
Definition GFUEL_S9 : nat := Z.to_nat (2 ^ 62 + 4).

Lemma s9_gfuel : 2 ^ 62 + 4 <= Z.of_nat GFUEL_S9.
Proof. unfold GFUEL_S9. rewrite Z2Nat.id by lia. lia. Qed.

(** The entry's two source limits meet the live-budget bound. *)
Lemma s9_lim_san : KLIM + SMALLREQ <= SanitizerBudgets.lim_source.
Proof. unfold SanitizerBudgets.lim_source, sanitizer_source_limit, KLIM, SMALLREQ. lia. Qed.

Lemma s9_lim_ship : KLIM + SMALLREQ <= ShippedBudgets.lim_source.
Proof. unfold ShippedBudgets.lim_source, source_alloc_limit, KLIM, SMALLREQ. lia. Qed.

(** R2L: the round trip's two halves. *)
Lemma s9_r2l : R2L.
Proof. exact (conj MgR2J2.r2j2_ok MgR2RT.r2rt). Qed.

Section S9.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).

Theorem s9_row_at : forall lim, KLIM + SMALLREQ <= lim ->
  CANON_ROW MgNameOk.nameok_mg (ctrace_of gm_strerrorW vsnprintf GFUEL_S9) psegs PC PH lim.
Proof.
  intros lim HLIM.
  apply (canon_row_nm_sound vsnprintf GFUEL_S9 lim MgNameOk.nameok_mg s9_gfuel s9_r2l HLIM
           (fun CE => LBHVInst.hvi_mg vsnprintf GFUEL_S9 CE)).
  intros CE. exact (@MgSoundTop.sound_P_so_mg_top CE vsnprintf GFUEL_S9 ne_room
                      (fun n mo H => proj1 H)).
Qed.

End S9.

(** S9 at the asan / both statements' limit (2 GiB). *)
Theorem s9_row_sanitizer : forall (vsnprintf : list Z -> list gz_arg -> option (list Z)),
  CANON_ROW MgNameOk.nameok_mg (ctrace_of gm_strerrorW vsnprintf GFUEL_S9) psegs PC PH SanitizerBudgets.lim_source.
Proof. intros vsnprintf. exact (s9_row_at vsnprintf _ s9_lim_san). Qed.

(** S9 at the ubsan statement's limit (16 GiB). *)
Theorem s9_row_shipped : forall (vsnprintf : list Z -> list gz_arg -> option (list Z)),
  CANON_ROW MgNameOk.nameok_mg (ctrace_of gm_strerrorW vsnprintf GFUEL_S9) psegs PC PH ShippedBudgets.lim_source.
Proof. intros vsnprintf. exact (s9_row_at vsnprintf _ s9_lim_ship). Qed.
