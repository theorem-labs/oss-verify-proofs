(** * GzInst.GzOblMgK — what minigzip's write-error consumers need of GzInst.GzOblMg, without its walks
      (             S1, 2026-11-12)

    GzInst/GzOblMg applies the read side's walks (gz_look, gz_fetch, gz_decomp, gz_read ..), so a text that imports
    it waits for all of them.  GzInst/GzOblMgE, GzErrMgE and GzErrMgE2 (the write side with lps's write answers)
    need only three things of it, none of which reads a walk: [grM_own_write], [grM_client_write] and the budget
    tactic [grM_num].  They are real copies of GzOblMg's (its Section Laws and its Ltac, word for word), as
    S2's GzInst/GzOpsMg holds [gr_opsMg] / [gr_csMg] for the same reason.  A text that imports both this and GzOblMg
    sees the same statements under both names. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzEnv GzEnvW GzModelsRS GzModelsRSW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzLawsW GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Export GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContractsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall.
Import ListNotations.
Open Scope Z_scope.

Section Laws.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** GzLeaf / PLeafG's [client_write] at GzEnvW and [api_okG] (GzOblMg's, a real copy). *)
Lemma grM_client_write : forall c s m m' (f : option (gzst gptr GDS GISR)) file sp tp lo E n,
  genvW c s m (owned gr_dblocks gr_iblocks f) sp tp lo -> api_okG f ->
  gzf psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m file f ->
  gclientW c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genvW c s m' (owned gr_dblocks gr_iblocks f) sp tp lo
  /\ gzf psegs gaddr gr_zrd gr_zri gr_d_tin gr_d_tout gr_i_tin gr_i_tout gr_dblocks gr_iblocks s m' file f
  /\ gframeW c s s m m' sp [(E, E + n)].
Proof.
  intros c s m m' f file sp tp lo E n Henv API GZF CL MU WM MI'.
  destruct (grW_client_write c s m m' _ sp tp lo E n Henv CL MU WM MI') as [Henv' Hfr].
  split; [exact Henv'|]. split; [|exact Hfr].
  destruct f as [g|].
  - eapply GzKeep.gzf_keeps; [exact grW_zrd_keeps | exact grW_zri_keeps | exact GZF | exact (proj1 (API g eq_refl)) |].
    apply (munch_keeps psegs [(E, E + n)] _ m m' MU WM).
    apply outside_one_of. eapply Forall_impl; [| exact (grW_client_sep c s m _ sp tp lo E n Henv CL)].
    intros iv Hiv. cbv beta in Hiv. lia.
  - destruct GZF as [REL OK]. split; [exact REL | exact OK].
Qed.

(** GzLeaf / PLeafG's [env_own_write] (a write inside the owned allocations) from GzEnvW's [law_own_write]
    (GzOblMg's, a real copy). *)
Lemma grM_own_write : forall c s m m' O sp tp lo,
  genvW c s m O sp tp lo ->
  munch (fp_of gaddr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genvW c s m' O sp tp lo /\ gframeW c s s m m' sp [].
Proof.
  intros c s m m' O sp tp lo Henv MU WM MI'. apply (grW_own_write c s m m' O sp tp lo Henv); [| exact WM | exact MI'].
  eapply munch_weaken; [| exact MU]. intros x [_ Hx]. exact Hx.
Qed.

End Laws.

(** A budget fact at [gr_csMg] / [gr_xs], by computation (GzOblMg's, a real copy). *)
Ltac grM_num := first [ apply Z.leb_le; vm_compute; reflexivity
                      | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].
