(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P sm]                                    by p04                     , then edited by                             (client swap + choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   nu4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* DSL EDITION by                               (hook H6,                        ):     atexit/__cxa_finalize/__dso_handle and flush-harness items out; trun_cells0 over the DSL statics. *)
(* [comment removed for export]






 *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree Startup_kit STRW_tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Startup Exit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface Stdio_iface F_allocinj RDriver_iface RDriver_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim STree Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

(* ================================================================== *)
(** ** §1 The static chunks [main] keeps for [exit] (and for its own stderr loads) *)
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Section CTX.
  Variables (sp0 : word) (argv envp : list (list byte)) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrU.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).

  Definition LO : Z := usp0 - STK_SPAN.

  (** main's frame: 8 unwritten bytes, s7 s6 s5 s4 (the caller's), s3 = envp, s2 = &main, s1 = argc, s0 = argv, ra = into libc_start_main_stage2 *)
  Definition MFRAME (mm : mem) (j8 : list byte) (s7v s6v s5v s4v : word) : Prop :=
    rw_cells psegs mm (usp0 + -128)
      [CB 8 j8; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 (Z_to_bv 64 (envp_addr sp0 argv)); C8 (Z_to_bv 64 PMAIN);
       C8 (Z_to_bv 64 (argc argv)); C8 (Z_to_bv 64 (usp0 + 8)); C8 (Z_to_bv 64 PSTAGE2_RET)].

  Definition RSTAT (mm : mem) : Prop :=
    rw_cells psegs mm AddrU.d_builtin_tls [C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 TID)]
    /\ rw_cells psegs mm AddrU.d_exit__exit_lock [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm AddrU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)]
    /\ rw_cells psegs mm AddrU.d___fini [C8 (Z_to_bv 64 AddrU.f___do_fini)]
    /\ rw_cells psegs mm AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegs mm AddrU.a___do_fini_1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]      (* GOT __cxa_finalize (undefined weak), __deregister_frame_info *)
    /\ rw_cells psegs mm AddrU.d_ofl_head [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm AddrU.d_dummy_file [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm AddrU.d___stdout_used [C8 (Z_to_bv 64 AddrU.d___stdout_FILE)]
    /\ rw_cells psegs mm AddrU.d___stderr_used [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)]
    /\ rw_cells psegs mm AddrU.a_main_1 [C8 (Z_to_bv 64 AddrU.d_stderr)]
    /\ rw_cells psegs mm AddrU.d_stderr [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)].

  Definition rstat_addr (a : Z) : Prop :=
    (AddrU.d_builtin_tls <= a < (addr! (AddrU.d_builtin_tls + 0x24))) \/ (AddrU.d_exit__exit_lock <= a < AddrU.d___stack_chk_guard) \/ (AddrU.a___libc_exit_fini_1 <= a < AddrU.sec_got_hi) \/ (AddrU.d___fini <= a < (addr! (AddrU.d___fini + AddrU.dz___fini)))
    \/ (AddrU.d___do_fini____finalized <= a < (addr! (AddrU.d___do_fini____finalized + AddrU.dz___do_fini____finalized))) \/ (AddrU.a___do_fini_1 <= a < AddrU.a_main_1) \/ (AddrU.d_dummy_file <= a < AddrU.d_ofl_lock) \/ (AddrU.d_ofl_head <= a < (addr! (AddrU.d_ofl_head + AddrU.dz_ofl_head)))
    \/ (AddrU.d___stdout_used <= a < (addr! (AddrU.d___stdout_used + AddrU.dz___stdout_used))) \/ (AddrU.d___stderr_used <= a < (addr! (AddrU.d___stderr_used + AddrU.dz___stderr_used))) \/ (AddrU.a_main_1 <= a < AddrU.a_dsl_vnote_v_1) \/ (AddrU.d_stderr <= a < AddrU.sec_data__rel__ro_hi).

  Ltac tr AG HP A := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold rstat_addr; cbn in Ha; lia].

  Lemma RSTAT_agree : forall (P : Z -> Prop) m m', magree psegs P m m' -> (forall a, rstat_addr a -> P a) -> RSTAT m -> RSTAT m'.
  Proof.
    intros P m m' AG HP (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12). unfold RSTAT.
    split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|].
    split; [tr AG HP A5|]. split; [tr AG HP A6|]. split; [tr AG HP A7|]. split; [tr AG HP A8|].
    split; [tr AG HP A9|]. split; [tr AG HP A10|]. split; [tr AG HP A11| tr AG HP A12].
  Qed.

  (** the kinds of memory changes main sees *)
  Lemma RSTAT_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> RSTAT m -> RSTAT m'.
  Proof.
    intros LB SP m m' HP. apply (RSTAT_agree _ _ _ HP). intros a Ha. right; left.
    unfold rstat_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

  Lemma RSTAT_drv_pres : forall LB SP m m', pdrv_pres LB SP m m' -> RSTAT m -> RSTAT m'.
  Proof.
    intros LB SP m m' HP. apply (RSTAT_agree _ _ _ (pdrv_pres_agree _ _ _ _ HP)). intros a Ha. split.
    - right; left. unfold rstat_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - unfold rstat_addr, pstdout_ivs, PLIB_W_LO, PLIB_W_HI in *. cbn. lia.
  Qed.

  Lemma RSTAT_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, rstat_addr a -> outside W a) -> RSTAT m -> RSTAT m'.
  Proof.
    intros W m m' MU WM HW. apply (RSTAT_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
  Qed.
End CTX.

(* ================================================================== *)
(** ** §2 The stdio FILEs, target_run's statics and the canary cells across memory changes *)

Definition stdout_addr (a : Z) : Prop := (AddrU.d___stdout_FILE <= a < (addr! (AddrU.d___stdout_FILE + AddrU.dz___stdout_FILE))) \/ ((addr! (AddrU.d_stdout__buf + 0x8)) <= a < (addr! (AddrU.d_stdout__buf + AddrU.dz_stdout__buf))).
Definition stderr_addr (a : Z) : Prop := AddrU.d___stderr_FILE <= a < (addr! (AddrU.d___stderr_FILE + AddrU.dz___stderr_FILE)).
Definition trun0_addr (a : Z) : Prop :=          (* DSL edition: the     block + extension, dsl.c's statics, the relro page (incl. the stdout pointer chain) *)
  (PAEF_BLOCK <= a < PAEF_BLOCK + 24) \/ (PAEF_EXT <= a < PAEF_EXT + 4096) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) \/ (PRELRO_LO <= a < PRELRO_HI).

Lemma stdout_file_agree : forall (P : Z -> Prop) m m' so,
  magree psegs P m m' -> (forall a, stdout_addr a -> P a) -> stdout_file m so -> stdout_file m' so.
Proof.
  intros P m m' so AG HP (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
  exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split; [exact F5| exact F6]]]]].
  - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. apply HP. left. cbn in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. apply HP. right. cbn in Ha. lia.
Qed.

Lemma stderr_file0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, stderr_addr a -> P a) -> stderr_file0 m -> stderr_file0 m'.
Proof.
  intros P m m' AG HP H. unfold stderr_file0 in *.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold stderr_addr. cbn in Ha. lia.
Qed.

(** [lane P sm] the stderr FILE in the form the harness hands back (Stdio_iface.stderr_wfile0) *)
Lemma stderr_wfile0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, stderr_addr a -> P a) -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros P m m' AG HP (flags & mode & e & wend & tail & H & FL & WE & E0). exists flags, mode, e, wend, tail. split; [| split; [exact FL| split; [exact WE| exact E0]]].
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold stderr_addr. cbn in Ha. lia.
Qed.
Lemma stderr_wfile0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_wfile0 m -> stderr_wfile0 m'.
Proof.
  intros LB SP m m' HP. apply (stderr_wfile0_agree _ _ _ HP). intros a Ha. right; left.
  unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
(* unused in this slice, removed at assembly: stderr_wfile0_munch *)
(** [lane P sm] the relro range: preserved by any agreement covering it (it is client memory, outside every munch list) *)
Lemma harness_cells_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, PRELRO_LO <= a < PRELRO_HI -> P a) -> harness_cells m -> harness_cells m'.
Proof.
  intros P m m' AG HP HC a Ha. destruct (AG a ltac:(unfold PRELRO_LO, PRELRO_HI in Ha; lia) (HP a Ha)) as [E _].
  unfold wa in E. rewrite <- (HC a Ha). exact E.
Qed.
Lemma harness_cells_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> harness_cells m -> harness_cells m'.
Proof.
  intros LB SP m m' HP. apply (harness_cells_agree _ _ _ HP). intros a Ha. right; left.
  unfold PRELRO_LO, PRELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma harness_cells_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, PRELRO_LO <= a < PRELRO_HI -> outside W a) -> harness_cells m -> harness_cells m'.
Proof. intros W m m' MU WM HW. apply (harness_cells_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, trun0_addr a -> P a) -> trun_cells0 m -> trun_cells0 m'.
Proof.
  intros P m m' AG HP ((B1 & B2 & B3) & (p1 & p2 & L1 & L2 & DC) & (SP1 & SP2) & HC). unfold trun_cells0.
  Ltac tr2 AG HP A := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold trun0_addr, PGOT_STDOUT, PSTDOUT_CONST, PRELRO_LO, PRELRO_HI, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS in *; cbn in Ha; lia].
  (*     (             ,            ): [tr2] for the 4096-byte extension cell: its size by change, not cbn (3.0 s u) *)
  Ltac tr2x AG HP A := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; change (cells_size [CB 4096 _]) with 4096%nat in Ha; unfold trun0_addr, PGOT_STDOUT, PSTDOUT_CONST, PRELRO_LO, PRELRO_HI, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS in *; lia].
  (*     (             ,            ): one frame transport per sentence (three were 2.7 s u in one) *)
  split. { split. 1: tr2 AG HP B1. split. 1: tr2 AG HP B2. 1: tr2x AG HP B3. }
  split. { exists p1, p2. split; [exact L1|]. split; [exact L2| tr2 AG HP DC]. }
  split. { split; [tr2 AG HP SP1| tr2 AG HP SP2]. }
  eapply harness_cells_agree; [exact AG| | exact HC]. intros a Ha. apply HP. unfold trun0_addr. right; right; right. exact Ha.
Qed.
Lemma trun_cells1_agree : forall (P : Z -> Prop) m m' bitmap,
  magree psegs P m m' -> (forall a, trun0_addr a -> P a) -> trun_cells1 m bitmap -> trun_cells1 m' bitmap.
Proof.
  intros P m m' bitmap AG HP ((B1 & B2 & (el & B3) & (ext & LX & B4)) & (p1 & p2 & L1 & L2 & DC) & (SP1 & SP2) & HC). unfold trun_cells1.
  (*     (             ): one frame transport per sentence *)
  split. { split. 1: tr2 AG HP B1. split. 1: tr2 AG HP B2. split. 1: (exists el; tr2 AG HP B3).
           exists ext. split; [exact LX|]. tr2x AG HP B4. }
  split. { exists p1, p2. split; [exact L1|]. split; [exact L2| tr2 AG HP DC]. }
  split. { split; [tr2 AG HP SP1| tr2 AG HP SP2]. }
  eapply harness_cells_agree; [exact AG| | exact HC]. intros a Ha. apply HP. unfold trun0_addr. right; right; right. exact Ha.
Qed.

Lemma stdout_file_heap_pres : forall LB SP m m' so, rheap_pres LB SP m m' -> stdout_file m so -> stdout_file m' so.
Proof.
  intros LB SP m m' so HP. apply (stdout_file_agree _ _ _ _ HP). intros a Ha. right; left.
  unfold stdout_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stderr_file0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
Proof.
  intros LB SP m m' HP. apply (stderr_file0_agree _ _ _ HP). intros a Ha. right; left.
  unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma trun_cells0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> trun_cells0 m -> trun_cells0 m'.
Proof.
  intros LB SP m m' HP. apply (trun_cells0_agree _ _ _ HP). intros a Ha. right; left.
  unfold trun0_addr, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PRELRO_LO, PRELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma trun_cells1_heap_pres : forall LB SP m m' bitmap, rheap_pres LB SP m m' -> trun_cells1 m bitmap -> trun_cells1 m' bitmap.
Proof.
  intros LB SP m m' bitmap HP. apply (trun_cells1_agree _ _ _ _ HP). intros a Ha. right; left.
  unfold trun0_addr, PAEF_BLOCK, PAEF_EXT, PDSL_STATICS, PRELRO_LO, PRELRO_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stdout_file_munch : forall W m m' so, munch W m m' -> wmono psegs m m' -> (forall a, stdout_addr a -> outside W a) -> stdout_file m so -> stdout_file m' so.
Proof. intros W m m' so MU WM HW. apply (stdout_file_agree _ _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma stderr_file0_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, stderr_addr a -> outside W a) -> stderr_file0 m -> stderr_file0 m'.
Proof. intros W m m' MU WM HW. apply (stderr_file0_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells0_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, trun0_addr a -> outside W a) -> trun_cells0 m -> trun_cells0 m'.
Proof. intros W m m' MU WM HW. apply (trun_cells0_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells1_munch : forall W m m' bitmap, munch W m m' -> wmono psegs m m' -> (forall a, trun0_addr a -> outside W a) -> trun_cells1 m bitmap -> trun_cells1 m' bitmap.
Proof. intros W m m' bitmap MU WM HW. apply (trun_cells1_agree _ _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.

(** the     counter cells after target_run (                ) across main's tail (free + epilogue): DSL edition *)
Lemma aef_cellsN_heap_pres : forall LB SP m m' n, rheap_pres LB SP m m' -> aef_cellsN psegs PAEF_BLOCK m n -> aef_cellsN psegs PAEF_BLOCK m' n.
Proof.
  intros LB SP m m' n HP (bits & H). exists bits. eapply rw_cells_magree; [exact HP| exact H|].
  intros a Ha. right; left. unfold PAEF_BLOCK, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. cbn in Ha. lia.
Qed.

(* ================================================================== *)
(** ** §3 Into [exit] *)
Section EXITS.
  Variables (sp0 : word) (argv envp : list (list byte)) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 AddrU.l___global_pointer_).
  Notation tpv := (Z_to_bv 64 RATP).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis HT : 0 < TID < 4194304.

  Lemma sp_facts : 0x7fff80000000 <= usp0 <= 0x800000000000 /\ usp0 mod 16 = 0 /\ ATOP <= LO sp0 /\ LO sp0 + STK_SPAN = usp0 /\ AddrU.img_hi <= LO sp0.
  Proof. destruct VSP as ((A & B & C) & HATOP & _). unfold LO, sp_window_lo, sp_window_hi, stack_max_size in *. repeat split; lia. Qed.
(* unused in this slice, removed at assembly: sp_atop *)

  (** [pat_exit code s] from the state at exit's entry *)
  Lemma pat_exit_intro : forall (code : Z) (s : PState) (LB : list block) (SP : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo SP -> lo <= SP - 176 -> AddrU.img_hi <= lo -> 0 <= SP < 2^47 ->    (* [comment removed for export] *)
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    pat_exit code s (MS (mkR ra (Z_to_bv 64 SP) gpv tpv t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 PEXIT) fc None m (seg_rom psegs)).
  Proof.
    intros until lo. intros ST LOS LOLO SPR (TD & EXL & GF & FA & FIN & GCX & OFL & SIN & SOU & SEU & _ & _) HP SOF SEF MI.
    destruct (RHEAP_libc_head _ _ _ HP) as (cdt & thr & sec & tm1 & LC).
    pose proof (RHEAP_ssp _ _ _ HP) as [G1 G2].
    unfold pat_exit. do 33 eexists. exists m, lo, TID, (Z_to_bv 64 AddrU.d_builtin_tls), (Z_to_bv 64 AddrU.d_builtin_tls), (Z_to_bv 64 AddrU.d_builtin_tls), (Z_to_bv 64 0), CAN.
    exists cdt, thr, sec, tm1.
    split; [reflexivity|]. rewrite !unsigned_lit by lia. split; [exact ST|]. split; [exact TD|]. split; [exact EXL|]. split; [exact GF|]. split; [exact FA|].
    split; [exact FIN|]. split; [exact GCX|]. split; [exact LC|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|].
    split; [exact SOF|]. split; [exact SEF|]. split; [exact G1|]. split; [exact G2|]. split; [exact MI|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HT|]. split; [lia|]. split; [lia|]. rewrite ?unsigned_lit by lia. lia.
  Qed.

  (** main's epilogue (       : a0 = s0; restore; sp += 80; ret) then [jal exit] at         *)
  Lemma main_return : forall (code : Z) (s : PState) (LB : list block) (x1 t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (j8 : list byte) (s7v s6v s5v s4v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    MFRAME sp0 argv m j8 s7v s6v s5v s4v ->
    stk psegs m (LO sp0) (usp0 + -128) ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    evt psegs (pat_exit code s)
      (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_main + 0x1fc))) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros FR ST RS HP SOF SEF MI. pose proof sp_facts as SF. unfold LO in *. unfold MFRAME, PMAIN, PSTAGE2_RET in FR.
    do 11 zstep. release_frame FR ST (usp0 + -48). zstep.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_libc_start_main_stage2 + 0x44)))) with (Z_to_bv 64 (addr! (AddrU.f_libc_start_main_stage2 + 0x44))) by (symmetry; rpc).
    zstep.
    apply evt_done. eapply pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF| exact MI].
  Qed.

  (** [li a0,2; jal exit] at        : the common end of read_all's diagnostics *)
  Lemma exit2_tail : forall (s : PState) (LB : list block) (x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    stk psegs m (LO sp0) (usp0 + -128) ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    evt psegs (pat_exit 2 s)
      (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f_main + 0x288))) fc None m (seg_rom psegs)).
  Proof.
    intros until m. intros ST RS HP SOF SEF MI. pose proof sp_facts as SF. unfold LO in *.
    zstep. zstep.
    apply evt_done. eapply pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF| exact MI].
  Qed.
End EXITS.
End CANSEC1.
