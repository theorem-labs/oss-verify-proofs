(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Exec Step Frame Tac ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Startup Exit F_stdio_exit Driver_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUD Require Import UDrvGzDefs UDrvMainGz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.World Require Import Tgt_gzio_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section Compose.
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

(** [MAIN] is needed only at the entry's ceiling (the instance's allocating model functions take the ceiling, so
    the caller fixes them at that one). *)
Theorem impl_gz_from_main : forall (en : ExecEntry) (inp : ProcInput) (mo : Model),
    (forall RN__ : RunRnd,
       @rmain_gz_stmt (ceiling_of_sp (bv_unsigned (en_sp en))) RN__ DS IS strerror vsnprintf d_init2 d_deflate d_reset
         d_params d_end i_init2 i_inflate i_reset i_end gfuel) ->
    gfd_ok (gs_init usegs mo) ->
    valid_entry (mkImage usegs Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs) en inp ->
    valid_input inp ->
    impl usegs (at_node usegs)
         (@prog_g (ceiling_of_sp (bv_unsigned (en_sp en))) DS IS
            (@ggops (ceiling_of_sp (bv_unsigned (en_sp en))) DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params
               d_end i_init2 i_inflate i_reset i_end)
            ghops gfuel usegs ustage mo (in_argv inp))
         (epost (fun (_ : unit) (_ : machine_state) => True))
         (ms0 usegs Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs en inp).
Proof.
  intros [sp0 brk mbase draw] inp mo MAIN GFD VE VI.
  pose proof (valid_input_launch inp VI) as VLAUNCH.
  rewrite (valid_entry_sv48 _ _ _ (valid_input_va_size _ VI)) in VE.
  destruct VE as (VSP & _ & _ & FITS & LOK). destruct VI as (VARGV & VENVP & _). cbn [en_sp en_brk en_draw en_mmap_base] in *.

  set (RN0 := run_rnd_of inp sp0 mbase draw).

  set (CE0 := ceiling_of_sp (bv_unsigned sp0)).
  assert (CEIL : @ceil_ok CE0 sp0).
  { unfold ceil_ok. subst CE0. destruct VSP as (SPL & SPH & SP16). unfold sp_window_lo, sp_window_hi in *.
    rewrite (ceiling_of_sp_eq (bv_unsigned sp0)) by lia. lia. }
  unfold ms0. cbn [en_sp en_draw en_mmap_base].
  unfold prog_g.
  set (s0 := gs_init usegs mo).
  eapply (impl_ebind _ _ _ _ _ (fun (_ : Empty_set * GSt) (_ : machine_state) => True)).
  2:{ intros [v ?] ms' _. destruct v. }
  unfold prog_with_g. unfold Monad.mbind at 1.
  eapply (impl_ebind _ _ _ _ _ (fun (p : unit * GSt) ms' => @at_main sp0 (in_argv inp) (in_envp inp) (in_uid inp) RN0 ms' /\ snd p = s0)).
  - unfold startup_g, Monad.mbind.
    eapply (impl_ebind _ _ _ _ _ (fun (p : Z * GSt) ms' => @at_main sp0 (in_argv inp) (in_envp inp) (in_uid inp) RN0 ms' /\ snd p = s0)).
    + exact (impl_msys_of_enode usegs _ _ _ _ _ (startup_spec sp0 brk mbase inp draw VSP VARGV VLAUNCH LOK)).
    + intros [a s] ms' [H Hs]. cbn in H, Hs. cbn [fst snd]. apply impl_ret_ok. apply evt_done. cbn. auto.
  - intros [u s] ms' [AM Hs]. cbn in Hs. subst s. cbn [fst snd].
    change (implM usegs
              (Monad.mbind (@main_model_g CE0 DS IS strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2
                              i_inflate i_reset i_end gfuel (argv_Z (in_argv inp)))
                           (fun code => exit_model io_g code))
              s0 (fun _ _ _ => True) ms').
    eapply (implM_bind usegs).
    +
      exact (MAIN RN0 sp0 (in_argv inp) (in_envp inp) (in_uid inp) ms' s0 eq_refl GFD VSP CEIL VARGV VENVP FITS
               (run_launch_ok sp0 brk mbase inp draw LOK) AM).
    + intros code s' ms'' AE. apply exit_impl_g. exact AE.
Qed.
End Compose.
