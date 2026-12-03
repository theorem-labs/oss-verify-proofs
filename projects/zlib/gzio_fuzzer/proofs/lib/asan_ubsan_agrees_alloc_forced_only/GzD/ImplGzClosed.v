(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMalloc_iface RMalloc_ifaceP RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Stdio_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import Printf_stdio_iface Printf_closed F_towrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import F_fwrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.P Require Import F_fprintf F_vfprintf_stdout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Driver_iface Drv_kit Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import EmitM1 DrvGzDefs DrvTargetGz DrvMainGz ImplGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Gz.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Variable gfuel : nat.
Variable GZS : Z.
Hypothesis GZS0 : 0 <= GZS.
Hypothesis GZSB : GZS <= 4194304.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma rtarget_run_gz_closed :
  fuzz_one_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS ->
  rtarget_run_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS.
Proof.
  intros FUZZ.
  exact (rtarget_run_gz_proof strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end
           gfuel GZS GZS0 rmalloc_spec rfree_spec_proof rfree_null_spec FUZZ
           (emit_printf_proof PState ps_so set_so_ps) (emit_printf_m1_proof PState ps_so set_so_ps) fwritex_stdout_ok
           RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof).
Qed.

Lemma rmain_gz_closed :
  fuzz_one_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS ->
  rmain_gz_stmt strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel.
Proof.
  intros FUZZ.
  exact (main_gz_proof strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS
           rmalloc_spec rfree_spec_proof (fprintf_diag_proof PState) fwritex_stderr_ok stdio_write_flush_ok
           (fwrite_diag_proof towrite_proof) (rtarget_run_gz_closed FUZZ) GZSB).
Qed.
End WithCeiling0.

Theorem impl_gz_closed : forall (en : ExecEntry) (inp : ProcInput) (mo : Model),
  (forall RN__ : RunRnd,
     @fuzz_one_gz_stmt (ceiling_of_sp (bv_unsigned (en_sp en))) RN__ DS IS strerror vsnprintf d_init2 d_deflate d_reset
       d_params d_end i_init2 i_inflate i_reset i_end gfuel GZS) ->
    gfd_ok (gs_init psegs mo) ->
    valid_entry (mkImage psegs Src_zlib_gzio_fuzzer_repro.M.init_pc Src_zlib_gzio_fuzzer_repro.M.phdrs) en inp ->
    valid_input inp ->
    impl psegs (at_node psegs)
         (@prog_g (ceiling_of_sp (bv_unsigned (en_sp en))) DS IS
            (@ggops (ceiling_of_sp (bv_unsigned (en_sp en))) DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params
               d_end i_init2 i_inflate i_reset i_end)
            ghops gfuel psegs pstage mo (in_argv inp))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 psegs Src_zlib_gzio_fuzzer_repro.M.init_pc Src_zlib_gzio_fuzzer_repro.M.phdrs en inp).
Proof.
  intros en inp mo FUZZ.
  exact (impl_gz_from_main strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset i_end gfuel
           en inp mo (fun RN__ => rmain_gz_closed (FUZZ RN__))).
Qed.
End Gz.
