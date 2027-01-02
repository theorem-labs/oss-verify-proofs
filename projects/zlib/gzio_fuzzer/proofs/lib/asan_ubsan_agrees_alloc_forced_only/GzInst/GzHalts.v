(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodesFO GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg GzTop.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs ImplGzClosed.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.World Require Import Src_zlib_gzio_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** Every exit node exits with an allowed status and is not killed. *)
Lemma gz_nodes_exits_ok : forall segs, @exits_ok node (at_node segs) nexit minv nsafe AnyExit.codes.
Proof.
  intros segs n ms mo code mo' _ Hh _ _ Hex.
  destruct n; cbn [nexit] in Hex; try contradiction.
  destruct Hex as [-> ->]. split; [apply any_exit_covers_masked_status| apply m_killed_with_halted].
Qed.

(** A node tree's three facts over the filtered relation give [must_exit_in_scfg] at [forced_only_cfg]. *)
Theorem must_exit_in_scfg_of_tree_fo : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep_fo t (mo0 segs lim en inp) ->
  tsafe nstep_fo nsafe t (mo0 segs lim en inp) ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hrdr Himpl Hleaves Hsafe.
  destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq segs pc ph lim (mkEntry sp brk mb rnd) inp) as EC.
  cbn [en_sp en_brk en_mmap_base en_draw] in EC. rewrite EC. clear EC.
  unfold run_segments.
  apply must_exit_in_at_cfg_init_ms.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) sp mb) t Q (ms0 segs pc ph (mkEntry sp brk mb rnd) inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_mmap_base en_draw] in Himpl'.
  exact (tree_at_must_exit_in_cfg forced_only_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep_fo nexit minv nsafe
           (nodes_sound_forced (segs ++ vdso_segments (in_kernel inp) sp mb)) AnyExit.codes
           (gz_nodes_exits_ok (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe))))).
Qed.

(** The stack top the kernel places is the ceiling the run is taken with. *)
Lemma gz_run_ceiling_eq : forall segs pc ph en inp,
  in_va_size inp = Sv48 ->
  valid_entry (mkImage segs pc ph) en inp ->
  bv_unsigned (en_sp en) - stack_max_size = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))).
Proof.
  intros segs pc ph en inp Hsv48 Hve. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hve.
  destruct en as [sp brk mb rnd]. destruct Hve as (Hsp & _ & _ & _). destruct Hsp as (H1 & H2 & H3).
  cbn [en_sp]. unfold sp_window_lo, sp_window_hi, stack_max_size in *.
  rewrite ceiling_of_sp_eq; [reflexivity| lia| exact H3].
Qed.

(** gzio_fuzzer's segments satisfy the model side's layout facts. *)
Lemma gz_segs_ok : MDriver.segs_ok psegs.
Proof.
  unfold MDriver.segs_ok. split; [| split]; vm_compute; first [reflexivity | intro H; discriminate H].
Qed.

Section Halts.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
(** The model functions that allocate or free take the ceiling, as the instance's allocator does. *)
Variable d_init2 : Ceiling -> Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : Ceiling -> DS -> M GSt Z.
Variable i_init2 : Ceiling -> M GSt (IS + Z).
Variable i_inflate : Ceiling -> IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : Ceiling -> IS -> M GSt Z.
Variable gfuel : nat.
Variable cs : gz_callee -> Z.
Variable xs : gz_xcallee -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).

(** The machine side's open work (GzInst/GzTop), at every ceiling and run draw. *)
Hypothesis OBL : forall (CE__ : Ceiling) (RN__ : RunRnd),
  gz_machine_obligations strerror vsnprintf (d_init2 CE__) d_deflate d_reset d_params (d_end CE__) (i_init2 CE__)
    (i_inflate CE__) i_reset (i_end CE__) gfuel cs xs zrd zri d_tin d_tout i_tin i_tout dblocks iblocks.
(** The model side's open work: the harness's model spec at forced_only (GzM/MDriver's [Hrun]), at every
    ceiling, under the named initial-fs premises, for a payload of bytes. *)
Hypothesis HRUN : forall (CE__ : Ceiling) X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS ->
  Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s)
    (run_g (ggops strerror vsnprintf (d_init2 CE__) d_deflate d_reset d_params (d_end CE__) (i_init2 CE__) (i_inflate CE__)
              i_reset (i_end CE__)) ghops gfuel cfg payload)
    (fun _ => lownA own_w X).
Hypothesis NAME_OK : forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp).
(** The harness's stack budget fits the driver's stack (GzD/ImplGzClosed's GZSB). *)
Hypothesis GZSB : gzio_gz_stack cs xs <= 4194304.

Lemma gz_stack_nonneg : 0 <= gzio_gz_stack cs xs.
Proof. pose proof (gzio_STK cs xs FGzopen). lia. Qed.

Theorem gzio_halts_core :
  halts_core forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage psegs Src_zlib_gzio_fuzzer_repro.M.init_pc Src_zlib_gzio_fuzzer_repro.M.phdrs).
Proof.
  intros en inp Hve Hvi.
  set (lim := ShippedBudgets.lim_source).
  set (mo := mo0 psegs lim en inp).
  (* the run's ceiling, where the model functions are taken *)
  pose (CE0 := ceiling_of_sp (bv_unsigned (en_sp en))).
  pose proof (impl_gz_closed strerror vsnprintf (d_init2 CE0) d_deflate d_reset d_params (d_end CE0) (i_init2 CE0)
                (i_inflate CE0) i_reset (i_end CE0) gfuel (gzio_gz_stack cs xs) gz_stack_nonneg GZSB en inp mo
                (fun RN__ => fuzz_one_gz_ok strerror vsnprintf (d_init2 CE0) d_deflate d_reset d_params (d_end CE0)
                               (i_init2 CE0) (i_inflate CE0) i_reset (i_end CE0) gfuel cs xs zrd zri d_tin d_tout i_tin
                               i_tout dblocks iblocks (OBL CE0 RN__))
                (gfd_ok_init psegs (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)
                Hve Hvi) as HIMPL.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvie.
  pose proof (valid_input_va_size _ Hvi) as HSv.
  pose proof (@prog_g_model_ok CE0 pstage DS IS
                (ggops strerror vsnprintf (d_init2 CE0) d_deflate d_reset d_params (d_end CE0) (i_init2 CE0) (i_inflate CE0)
                   i_reset (i_end CE0))
                ghops gfuel (fun FS => gzio_name_ok FS /\ gzio_name_canon FS) (HRUN CE0) psegs _ _ lim en inp
                gz_segs_ok Hve Hvie (NAME_OK inp Hvi)
                (gz_run_ceiling_eq _ _ _ en inp HSv Hve)) as [HL HS].
  eapply must_exit_in_scfg_of_tree_fo;
    [exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL | exact HS].
Qed.

(** The issued row (its gate: Checker_zlib_gzio_fuzzer_halts_plain's [SPEC_HALTS_ALLOWED_SCFG_BUDGETS]). *)
Theorem gzio_halts_plain :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_gzio_fuzzer_repro.M.loaded_segments Src_zlib_gzio_fuzzer_repro.M.init_pc
             Src_zlib_gzio_fuzzer_repro.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core. exact gzio_halts_core. Qed.

End Halts.
