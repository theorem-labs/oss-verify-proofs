(* SPDX-License-Identifier: MIT *)
(** * HaltsOkr — gzio_fuzzer's UBSan halts row with the exit set {0, 2} (twin of [GzUD.UHalts])

    [gzio_halts_ubsan_okr] is [GzUD.UHalts.gzio_halts_ubsan] with [AnyExit.codes] replaced by
    [ExitsIn.okr_codes] (statuses 0 and 2).  The walk is the same: the machine side [GzUD.UImplGzClosed], the
    model side [GzM.MDriver.prog_g_model_ok] over the filtered relation [nstep_fo], and the forced-only node
    relation [GzH.GzioNodesFO.nodes_sound_forced].  It is taken under the node predicate
    [ExitsIn.nsafe_in okr_code]: the program tree is safe for it because it is safe for [Nodes.nsafe] and every
    exit node it holds exits with 0 or 2 ([ProgExits.prog_g_exits_okr]); under it every exit is in [okr_codes]
    ([ExitsIn.exits_ok_okr]).

    Its hypotheses are [UHalts]' four (OBL, HRUN, NAME_OK, GZSB), word for word, and five more: the zlib calls
    the instance takes as parameters make no exit node ([MOK_*]; [ModelsOk] proves them at the UBSan models). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUInst Require Import UStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUD Require Import UDrvGzDefs UImplGzClosed UTop UHalts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_gzio_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts Require Import ExitsIn ProgExits.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** A node tree's three facts over the filtered relation, its safety under [nsafe_in okr_code] included, give
    [must_exit_in_scfg] at [forced_only_cfg] with the exit set [okr_codes]: [UHalts.must_exit_in_scfg_of_tree_fo]
    line for line. *)
Theorem must_exit_in_scfg_of_tree_okr : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  in_channel_reader inp = true ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep_fo t (mo0 segs lim en inp) ->
  tsafe nstep_fo (nsafe_in okr_code) t (mo0 segs lim en inp) ->
  must_exit_in_scfg forced_only_cfg okr_codes (mkImage segs pc ph) lim en inp.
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
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep_fo nexit minv (nsafe_in okr_code)
           (node_sound_cfg_in forced_only_cfg (segs ++ vdso_segments (in_kernel inp) sp mb) nstep_fo okr_code
              (nodes_sound_forced (segs ++ vdso_segments (in_kernel inp) sp mb)))
           okr_codes (exits_ok_okr (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe))))).
Qed.

Section HaltsOkr.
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
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : Ceiling -> IS -> M GSt Z.
Variable gfuel : nat.
Variable cs : gz_callee -> Z.
Variable xs : gz_xcallee -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).

(** [UHalts]' hypotheses, word for word. *)
Hypothesis OBL : forall (CE__ : Ceiling) (RN__ : RunRnd),
  gz_machine_obligations_u strerror vsnprintf (d_init2 CE__) d_deflate d_reset d_params (d_end CE__) (i_init2 CE__)
    i_inflate i_reset (i_end CE__) gfuel cs xs zrd zri d_tin d_tout i_tin i_tout dblocks iblocks.
Hypothesis HRUN : forall (CE__ : Ceiling) X cfg payload FS, gzio_name_ok FS /\ gzio_name_canon FS ->
  Forall (fun b => 0 <= b < 256) payload ->
  mspec_fo (fun s mo => lownA own_g X s mo /\ ghost_is md_fds0 FS s)
    (run_g (ggops strerror vsnprintf (d_init2 CE__) d_deflate d_reset d_params (d_end CE__) (i_init2 CE__) i_inflate
              i_reset (i_end CE__)) ghops gfuel cfg payload)
    (fun _ => lownA own_w X).
Hypothesis NAME_OK : forall inp, valid_input inp -> gzio_name_ok (in_fs inp) /\ gzio_name_canon (in_fs inp).
Hypothesis GZSB : gzio_gz_stack_u cs xs <= 4194304.

(** The zlib calls the instance takes as parameters make no exit node. *)
Hypothesis MOK_DI2 : forall (CE__ : Ceiling) l s, mok okr_code (fun _ => True) (d_init2 CE__ l s).
Hypothesis MOK_DEND : forall (CE__ : Ceiling) d, mok okr_code (fun _ => True) (d_end CE__ d).
Hypothesis MOK_II2 : forall (CE__ : Ceiling), mok okr_code (fun _ => True) (i_init2 CE__).
Hypothesis MOK_IINF : forall i inb ao, mok okr_code (fun _ => True) (i_inflate i inb ao).
Hypothesis MOK_IEND : forall (CE__ : Ceiling) i, mok okr_code (fun _ => True) (i_end CE__ i).

Lemma gz_stack_nonneg_okr : 0 <= gzio_gz_stack_u cs xs.
Proof. pose proof (gzio_STK_u cs xs FGzopen). lia. Qed.

(** [UHalts.gzio_halts_ubsan_core] with the exit set [okr_codes]. *)
Theorem gzio_halts_ubsan_core_okr :
  halts_core forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage usegs Tgt_gzio_fuzzer_ubsan.M.init_pc Tgt_gzio_fuzzer_ubsan.M.phdrs).
Proof.
  intros en inp Hve Hvi.
  set (lim := ShippedBudgets.lim_source).
  set (mo := mo0 usegs lim en inp).
  pose (CE0 := ceiling_of_sp (bv_unsigned (en_sp en))).
  pose proof (impl_gz_closed strerror vsnprintf (d_init2 CE0) d_deflate d_reset d_params (d_end CE0) (i_init2 CE0)
                i_inflate i_reset (i_end CE0) gfuel (gzio_gz_stack_u cs xs) gz_stack_nonneg_okr GZSB en inp mo
                (fun RN__ => fuzz_one_gz_ok_u strerror vsnprintf (d_init2 CE0) d_deflate d_reset d_params (d_end CE0)
                               (i_init2 CE0) i_inflate i_reset (i_end CE0) gfuel cs xs zrd zri d_tin d_tout i_tin
                               i_tout dblocks iblocks (OBL CE0 RN__))
                (gfd_ok_init usegs (segments_reserved usegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)
                Hve Hvi) as HIMPL.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvie.
  pose proof (valid_input_va_size _ Hvi) as HSv.
  pose proof (@prog_g_model_ok CE0 ustage DS IS
                (ggops strerror vsnprintf (d_init2 CE0) d_deflate d_reset d_params (d_end CE0) (i_init2 CE0) i_inflate
                   i_reset (i_end CE0))
                ghops gfuel (fun FS => gzio_name_ok FS /\ gzio_name_canon FS) (HRUN CE0) usegs _ _ lim en inp
                gz_segs_ok Hve Hvie (NAME_OK inp Hvi)
                (gz_run_ceiling_eq _ _ _ en inp HSv Hve)) as [HL HS].
  eapply must_exit_in_scfg_of_tree_okr;
    [ exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL
    | apply (tsafe_in nstep_fo okr_code); [ exact HS | ] ].
  eapply prog_g_exits_okr; intros;
    first [ apply MOK_DI2 | apply MOK_DEND | apply MOK_II2 | apply MOK_IINF | apply MOK_IEND ].
Qed.

(** The issued row's type, with the exit set [okr_codes] (the statement's [Exits.ok_or_refused]). *)
Theorem gzio_halts_ubsan_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Tgt_gzio_fuzzer_ubsan.M.loaded_segments Tgt_gzio_fuzzer_ubsan.M.init_pc
             Tgt_gzio_fuzzer_ubsan.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core. exact gzio_halts_ubsan_core_okr. Qed.

End HaltsOkr.
