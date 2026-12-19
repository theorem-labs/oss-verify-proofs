(** The plain and UBSan proofs use the same trace function. [s9_row_shipped]
    proves the plain case. [s9u_row_shipped] uses [IMPL_U_STMT] to establish
    the UBSan case with the target budget. [mg_ubsan_equiv_row_inst] combines
    the two cases with [eq_row_of_canon]. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3J.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LBDrv LBRunMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require LBHVInst.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgEqStmt MgCanon MgSoundStmt MgCanonRow MgS9Top.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require MgNameOk MgSoundTop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEqU Require Import MgCanonInstU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation PC := Src_zlib_minigzip_fuzzer_repro.M.init_pc.
Local Notation PH := Src_zlib_minigzip_fuzzer_repro.M.phdrs.
Local Notation UPC := Tgt_minigzip_fuzzer_ubsan.M.init_pc.
Local Notation UPH := Tgt_minigzip_fuzzer_ubsan.M.phdrs.

(** H-ubsan's U6 (       ): MgH/ImplMgClosed's [impl_mg_closed] at the UBSan image, stated at the plain model's
    constants (        01:23Z: the MgU copies are machine-side only). *)
Definition IMPL_U_STMT : Prop :=
  forall (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat) (en : ExecEntry) (inp : ProcInput)
         (mo : Model),
  gfd_ok (gs_init usegs mo) ->
  valid_entry (mkImage usegs UPC UPH) en inp ->
  valid_input inp ->
  impl usegs (at_node usegs)
    (@prog_mg (ceiling_of_sp (bv_unsigned (en_sp en))) _ _
       (@gr_opsMg (ceiling_of_sp (bv_unsigned (en_sp en))) vsnprintf) gfuel gm_strerrorW emit_out_mg
       usegs ustage_mg mo (in_argv inp))
    (epost (fun (_ : unit) (_ : machine_state) => True)) (ms0 usegs UPC UPH en inp).

(** The target limit leaves the live budget's room (gzio's GzUE/EqLinkU [lim_target_ok]). *)
Lemma lim_target_ok_mg : KLIM + SMALLREQ <= ShippedBudgets.lim_target.
Proof. vm_compute. discriminate. Qed.

Section LinkU.
(** The one vsnprintf both halves are stated at (S9 holds at every one). *)
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Hypothesis IMPL_U : IMPL_U_STMT.

(** S9 at the UBSan image and the UBSan statement's target limit, with MgS9Top's discharges. *)
Theorem s9u_row_shipped :
  CANON_ROW MgNameOk.nameok_mg (ctrace_of gm_strerrorW vsnprintf GFUEL_S9) usegs UPC UPH ShippedBudgets.lim_target.
Proof.
  apply (canon_row_nm_sound_u vsnprintf GFUEL_S9 ShippedBudgets.lim_target MgNameOk.nameok_mg s9_gfuel s9_r2l
           lim_target_ok_mg (fun CE => LBHVInst.hvi_mg vsnprintf GFUEL_S9 CE) (IMPL_U vsnprintf GFUEL_S9)).
  intros CE. exact (@MgSoundTop.sound_P_so_mg_top CE vsnprintf GFUEL_S9 ne_room
                      (fun n mo H => proj1 H)).
Qed.

(** THE UBSAN ROW, H_IMPL_U named: the plain image's and the UBSan image's canonical rows, by [eq_row_of_canon]. *)
Theorem mg_ubsan_equiv_row_v :
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    (mkImage psegs PC PH) (mkImage usegs UPC UPH).
Proof.
  exact (eq_row_of_canon MgNameOk.nameok_mg (ctrace_of gm_strerrorW vsnprintf GFUEL_S9) psegs PC PH
           ShippedBudgets.lim_source usegs UPC UPH ShippedBudgets.lim_target MgNameOk.nameok_valid
           (s9_row_shipped vsnprintf) s9u_row_shipped).
Qed.
End LinkU.

(** THE UBSAN ROW at the graded images, from H-ubsan's U6 alone (any vsnprintf serves; the plain one's is fixed by
    nothing in the row). *)
Theorem mg_ubsan_equiv_row_inst : IMPL_U_STMT ->
  strong_universal_error_free_T_scfg_budgets alloc_forced_cfg ShippedBudgets.lim_source ShippedBudgets.lim_target
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs)
    (mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc
             Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  intros IMPL_U. exact (mg_ubsan_equiv_row_v (fun _ _ => None) IMPL_U).
Qed.
