(** * MgH.MgHaltsG — minigzip_fuzzer's plain halts row ASSEMBLED on the 0003 r2 model (       , 2026-11-03; TL 20:13Z
      item 5 / 20:32Z item 2: C3;              20:55Z item 4;         21:38Z: B6)

    MgH/MgHaltsC's [mg_halts_plain_bc] with:
    - HMODELB :=             's MgP/MgHcallGC [prog_mg_model_ok_GBC] (       's B3 TD facts and        's [outb_ok]
      plugged in; no HFILE after the 0003 r2 gzclose), taken at the run's ceiling and the entry's own draw;
    - OUT :=        's MgH/MgOut [mg_out_ok];
    - FIN1 / FIN2 in session form (       's B6: Mg3/MgWClose [FIN1T] / [FIN2T]) := Mg3/MgS3Fin [fin1T_ok] / [fin2T_ok];
    - SE := GzStrerrorW's 46-byte bound ([mg_se]); GFUEL := [Z.to_nat (2^62 + 4)] ([mg_gfuel]).
    What is left: R2L (pc-inflate's B5). [mg_halts_plain_r2l]. NEW.
    MgP/MgHcallGC's tops take three launch clauses of the input (Lib/WalkSafe's [cwd_off_rootb],
    [links_off_proc_sysb], [links_off_devb]): [LC_MG] states them for every input, and [mg_halts_plain_g] /
    [mg_halts_plain_r2l] take it.  [lc_mg_ok] proves [LC_MG] from Run.valid_image's launch clauses, by the read-back
    lemmas [Run.valid_image_cwd_off_root], [Run.valid_image_links_off_proc_sys] and
    [Run.valid_image_links_off_devices].  WalkSafe's first two booleans are Run's [cwd_off_rootb] and
    [links_off_proc_sysb] up to unfolding; its third, [links_off_devb], comes from Run's [links_off_devicesb] by
    Lib/WalkDevKeep's [links_off_devb_of_run]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF
  Decode Image WalkSafe WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpsMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver MSafeFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call MgWClose MgS3J MgS3Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs MgOut MgHaltsC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgHcallGC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Import ListNotations.
Local Open Scope Z_scope.

(** The three launch clauses, of every input. *)
Definition LC_MG : Prop :=
  forall inp, valid_input_either inp ->
    cwd_off_rootb (in_cwd inp) = true /\ links_off_proc_sysb (in_fs inp) = true /\ links_off_devb (in_fs inp) = true.

Section G.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** MgHcallGC's Section at [gm_strerrorW]. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (gm_strerrorW e) < 2 ^ 62.
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis R2 : R2L.
Hypothesis LC : LC_MG.

Theorem mg_halts_plain_g :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  apply (mg_halts_plain_bc vsnprintf gfuel).
  intros CE__ segs pc ph lim en inp Hsegs Hve Hvi Htop.
  destruct (LC inp Hvi) as (Hc & Hp & Hd).
  exact (@prog_mg_model_ok_GBC CE__ (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en)) vsnprintf gfuel gm_strerrorW GFUEL SE FIN1
           FIN2 R2 pstage emit_out_mg (@mg_out_ok CE__) segs pc ph lim en inp Hsegs Hve Hvi Hc Hp Hd Htop).
Qed.
End G.

(** SE's plug: gm_strerrorW's messages are at most 46 bytes (GzInst/GzStrerrorW). *)
Lemma mg_se : forall e, zlen (gm_strerrorW e) < 2 ^ 62.
Proof. intros e. pose proof (gm_strerrorW_len e). lia. Qed.

(** GFUEL's plug: any fuel of at least 2^62 + 4 (no call reaches it). *)
Lemma mg_gfuel : 2 ^ 62 + 4 <= Z.of_nat (Z.to_nat (2 ^ 62 + 4)).
Proof. rewrite Z2Nat.id by lia. lia. Qed.

(** The row with GFUEL, SE, FIN1 and FIN2 plugged: what is left is R2L (pc-inflate's B5). The model's vsnprintf is
    never called by minigzip's harness (no gzprintf); any one serves, and none is taken. *)
Theorem mg_halts_plain_r2l : forall (vsnprintf : list Z -> list gz_arg -> option (list Z)),
  R2L -> LC_MG ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  intros vsnprintf R2 LC.
  exact (mg_halts_plain_g vsnprintf (Z.to_nat (2 ^ 62 + 4)) mg_gfuel mg_se fin1T_ok fin2T_ok R2 LC).
Qed.

(** ** [LC_MG] from Run.valid_image *)

(** THE LAUNCH CLAUSES, from Run.valid_image: [LC_MG] holds (Run's read-back lemmas, and Lib/WalkDevKeep's
    [links_off_devb_of_run] for the device-link clause). *)
Lemma lc_mg_ok : LC_MG.
Proof.
  intros inp Hvi. destruct Hvi as (_ & _ & Hv & _).
  refine (conj _ (conj _ _)).
  - exact (Run.valid_image_cwd_off_root inp Hv).
  - exact (Run.valid_image_links_off_proc_sys inp Hv).
  - exact (links_off_devb_of_run _ (Run.valid_image_links_off_devices inp Hv)).
Qed.
