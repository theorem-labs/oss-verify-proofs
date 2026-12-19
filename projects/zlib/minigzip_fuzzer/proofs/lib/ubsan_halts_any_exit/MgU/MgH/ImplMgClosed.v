(** * MgU.MgH.ImplMgClosed — H-ubsan U6 statement-first (       , 2026-11-04): the plain MgH/ImplMgClosed copied to the
      UBSan image MU, its group (B) callee contracts taken as ONE premise [HU6 : U6_PREM] (MgU/MgH/MgUPrem).  The model
      side is the plain one ([prog_mg], [gr_opsMg], [gm_strerrorW], the plain [emit_out_mg]), as        's
      MgEqU/MgEqLinkU [IMPL_U_STMT] states it.  The plain file's comment follows.

    * MgH.ImplMgClosed — minigzip_fuzzer's program refines its machine, closed (       , 2026-11-03; TL 19:05Z item 1,
              18:57Z item 1: the twin of GzD/ImplGzClosed,               's, moved to minigzip's image)

    The kit's malloc / free / stdio contracts are closed by their proofs, and        's MgH/MgDrvTarget closes the
    adapter's target_run ([rtarget_run_mg_ok], the harness call discharged by MgFuzzOk's [fuzz_one_mg_ok]), so:
    - [rtarget_run_mg_closed]: [rtarget_run_mg_stmt] at [MG_STACK], from the closed callees (ImplGzClosed's
      [rtarget_run_gz_closed], less FUZZ);
    - [rmain_mg_closed]:        's MgH/MgDrvMain [main_gz_proof] with the closed callees and that; its conclusion is
      MgH/ImplMg's [main_stmt_mm] at             's [prog_mg]'s main model;
    - [mainc_closed]: that at every ceiling and draw, which is MgH/MgHalts' (and MgHaltsB's) [MAINC];
    - [impl_mg_closed]: MgH/ImplMg's [impl_mg_from_main] from it, with no premise on the harness. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RF_malloc_spec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RF_free_spec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_closed.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_towrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_fprintf.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpsMg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgDrvTarget.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgDrvMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import ImplMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgUPrem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma mg_stack_le : MG_STACK <= 4194304.
Proof. unfold MG_STACK. lia. Qed.

Section Mg.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
(** U6 (       ): the group (B) callee contracts at MU, at every ceiling (MgU/MgH/MgUPrem's [U6_PREM]); U2 / U5
    discharge them. *)
Hypothesis HU6 : U6_PREM.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma rtarget_run_mg_closed : rtarget_run_mg_stmt (gr_opsMg vsnprintf) gfuel gm_strerrorW MG_STACK.
Proof.
  exact (rtarget_run_mg_ok vsnprintf gfuel (HU6 CE__ RN__) rmalloc_spec rfree_spec_proof rfree_null_spec
           (emit_printf_proof PState ps_so set_so_ps) (emit_printf_m1_proof PState ps_so set_so_ps) fwritex_stdout_ok
           RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof).
Qed.

(** MgDrvMain's main is over the sealed [main_model_mg]; on a valid argv it is [main_model] (            's MgP/MgMain
    [main_model_mg_ok], argv[1] has no slash: MDriver's [md_argv_Z_paths]). *)
Lemma rmain_mg_closed :
  main_stmt_mm (main_model io_g drv_malloc_g drv_free_g ustage_mg (fun _ => mret tt)
                  (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg) (mret 0)).
Proof.
  intros sp0 argv envp uid ms g0 G0 GFD VSP CEIL VARGV VENVP FITS GEOM AM.
  pose proof (main_gz_proof vsnprintf gfuel MG_STACK rmalloc_spec rfree_spec_proof (fprintf_diag_proof PState)
                fwritex_stderr_ok stdio_write_flush_ok (fwrite_diag_proof towrite_proof) rtarget_run_mg_closed mg_stack_le
                sp0 argv envp uid ms g0 G0 GFD VSP CEIL VARGV VENVP FITS GEOM AM) as H.
  unfold main_model_g in H.
  (* U6: MgU's MgDrvMain is over the MgU copy of MgMainModel (copied with MuslSealMg); its [main_model_mg] is the
     plain one up to unfolding, and             's [main_model_mg_ok] is about the plain one *)
  change (@OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH.MgMainModel.main_model_mg)
    with (@OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH.MgMainModel.main_model_mg) in H.
  rewrite main_model_mg_ok in H by (apply md_argv_Z_paths; exact VARGV).
  exact H.
Qed.
End WithCeiling0.

(** MgH/MgHalts' (and MgHaltsB's) [MAINC], closed. *)
Theorem mainc_closed : forall (CE__ : Ceiling) (RN__ : RunRnd),
  main_stmt_mm (main_model io_g drv_malloc_g drv_free_g ustage_mg (fun _ => mret tt)
                  (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg) (mret 0)).
Proof. intros CE__ RN__. exact rmain_mg_closed. Qed.

Theorem impl_mg_closed : forall (en : ExecEntry) (inp : ProcInput) (mo : Model),
    gfd_ok (gs_init usegs mo) ->
    valid_entry (mkImage usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs)
         (@prog_mg (ceiling_of_sp (bv_unsigned (en_sp en))) _ _
            (@gr_opsMg (ceiling_of_sp (bv_unsigned (en_sp en))) vsnprintf) gfuel gm_strerrorW emit_out_mg
            usegs ustage_mg mo (in_argv inp))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs en inp).
Proof.
  intros en inp mo.
  exact (impl_mg_from_main en inp mo (fun CE__ => @gr_opsMg CE__ vsnprintf) gfuel gm_strerrorW emit_out_mg
           (mainc_closed (ceiling_of_sp (bv_unsigned (en_sp en))))).
Qed.
End Mg.
