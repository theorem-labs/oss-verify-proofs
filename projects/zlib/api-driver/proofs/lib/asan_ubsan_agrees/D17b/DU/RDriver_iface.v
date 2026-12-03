(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [lane P sm]                                      by p04                     , then edited by                             (client swap + choice program + leaks; see its header). *)
(* [    port, ctx20; fl:                              ] driver edits by                                   nu4 (atexit block,                , bad_return 78, __cxa_finalize defined): see its header. *)
(* [comment removed for export]










 *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls StdioFiles Startup.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMalloc_iface Stdio_iface F_allocinj.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Malloc Monad Stdio Driver Adapter Harness Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import STRW_tac Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).

(* ====================================================================== *)
(** ** §1 Constants (plain image) *)
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Definition PMAIN : Z := AddrU.f_main.
Definition PSTAGE2_RET : Z := (addr! (AddrU.f_libc_start_main_stage2 + 0x44)).      (* main's ra: [jal exit] in libc_start_main_stage2 *)
Definition PEXIT : Z := AddrU.f_exit.
Definition PTARGET_ALLOC_INIT : Z := AddrU.f_target_alloc_init.
Definition PTARGET_ALLOC_COUNT : Z := AddrU.f_target_alloc_count.
Definition PTARGET_RUN : Z := AddrU.f_target_run.

(** the relro page main hands over untouched (the VM and zlib read .data.rel.ro / GOT cells there: `stdout`, z_errmsg, configuration_table ..):
    from the segment base up to (excluding) the GOT slot of __stack_chk_guard = RMallocRep.RGOT_SSP (allocator-owned) *)
Definition PRELRO_LO : Z := AddrU.seg2_lo.
Definition PRELRO_HI : Z := AddrU.a___init_ssp_1.      (* = RMallocRep.RGOT_SSP *)
(** the two relro cells the VM's output path reads (su m0040): the GOT slot of `stdout` and the `FILE *const stdout` cell *)
Definition PGOT_STDOUT : Z := AddrU.a_dsl_vnote_v_1.
Definition PSTDOUT_CONST : Z := AddrU.d_stdout.
Definition stdout_ptr_cells (m : mem) : Prop :=
  rw_cells psegs m PGOT_STDOUT [C8 (wz PSTDOUT_CONST)] /\ rw_cells psegs m PSTDOUT_CONST [C8 (wz RSTDOUT)].
(** the statics the LIBRARY side may write during target_run (dsl.c's statics incl. fa_n / the serializer window / the sc_* block,            's
    extension array and block: one contiguous .bss window; = gs ArmStmtU.ulib_w's interval part) *)
Definition PLIB_W_LO : Z := AddrU.d_fa_n.
Definition PLIB_W_HI : Z := AddrU.d_environ.
(** stack below target_run's entry sp: its own frame (1200) + what it grants its callees (arms, zlib, vsnprintf): 64 KiB (gs TR_STACK_U) *)
Definition PTARGET_RUN_STACK : Z := 1312 + 65536.

(** the relro page the library side READS without writing, never overlaid (name kept from the flush cone's Harness_iface: RDriver_ctx's lemmas use it) *)
Definition harness_cells (m : mem) : Prop :=
  forall a, PRELRO_LO <= a < PRELRO_HI -> m (Z_to_bv 64 a) = None.

(** the stderr FILE exactly as in the image (nothing writes it before the first diagnostic): flags F_PERM|F_NORD = 5,
    wend = wpos = wbase = 0, write = __stdio_write, buf = RSTDERR_BUF, buf_size 0, fd 2, mode 0, lock -1, lbf -1, cookie.. = zeros.
    Implies [StdioFiles.stderr_file] and [Stdio_iface.stderr_wfile0] (from the flush cone's Harness_iface, verbatim) *)
Definition stderr_file0 (m : mem) : Prop :=
  rw_cells psegs m RSTDERR (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE RSTDERR_BUF 0 2 (wz 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)).
Lemma stderr_file0_wfile0 : forall m, stderr_file0 m -> stderr_wfile0 m.
Proof.
  intros m H. exists (Z_to_bv 64 5), (wz 0), 0, 0, (repeat (Z_to_bv 8 0) 80). split; [exact H|].
  split; [rewrite unsigned_lit by lia; reflexivity|]. split; [left; reflexivity| lia].
Qed.
Lemma stderr_file0_file : forall m, stderr_file0 m -> stderr_file m.
Proof. intros m H. apply stderr_wfile0_file, stderr_file0_wfile0, H. Qed.

(* ====================================================================== *)
(** ** §2 exit's entry predicate and THE driver obligation *)

(** [pat_exit code s ms]: the machine is at [exit]'s entry         with a0 = code and everything
                         asks (mirror of its premises; [s] is the program state handed to
    [exit_model]: its [ps_so] is the stdout FILE's state). *)
Definition pat_exit (code : Z) (s : PState) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo t : Z) (td0 td1 td2 td3 guard : word)
         (cdt thr sec : byte) (tm1 : word),      (* i22 shape: no atexit state (EVIDENCE_DSL: atexit.o not linked) *)
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 PEXIT) fc None m (seg_rom psegs)
    /\ stk psegs m lo (bv_unsigned sp)
    /\ rw_cells psegs m AddrU.d_builtin_tls [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
    /\ rw_cells psegs m AddrU.d_exit__exit_lock [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m AddrU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)]
    /\ rw_cells psegs m AddrU.d___fini [C8 (Z_to_bv 64 AddrU.f___do_fini)]
    /\ rw_cells psegs m AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegs m AddrU.a___do_fini_1 [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]      (* GOT: __cxa_finalize (undefined weak), __deregister_frame_info *)
    /\ rw_cells psegs m AddrU.d___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ rw_cells psegs m AddrU.d_ofl_head [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m AddrU.d_dummy_file [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m AddrU.d___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells psegs m AddrU.d___stderr_used [C8 (Z_to_bv 64 RSTDERR)]
    /\ stdout_file m (ps_so s) /\ stderr_file m
    /\ rw_cells psegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells psegs m ssp_guard [C8 guard]
    /\ mem_inv psegs m
    /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
    /\ 0 < t < 4194304 /\ lo <= bv_unsigned sp - 176 /\ AddrU.img_hi <= lo
    /\ bv_unsigned sp < 2^47.                                   (* [comment removed for export] *)

(* [comment removed for export] *)
Definition STG (m : mem) : Prop := exists sj, rw_cells psegs m PREAD_STAGE [CB PSTAGE_LEN sj].

(* [comment removed for export]
 *)
Definition dvalid_sp (sp0 : word) (argv envp : list (list byte)) : Prop :=
  valid_sp sp0 /\ ATOP = bv_unsigned sp0 - 8388608 /\ entry_stack_fits sp0 argv envp   (* + Run.valid_entry's 4th conjunct: the entry stack ends below 2^47 *)
  /\ InitMem.launch_ok RL_la sp0 RL_top argv envp RL_execfn.   (* port727 (       , the class text, as row 14's Plain/RDriver_iface): Run.valid_entry's 5th conjunct, at the launch class {rl} *)

(** THE driver obligation: [main] from [pat_main] to [pat_exit] (the canary the start-up left is the run constant [CAN]) *)
Section MainStmt.
Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState (Z * Z).     (* (bitmap, config bytes, payload bytes) -> (status, allocation count): gs's ProgD.runDP .. *)
Definition pmain_stmt : Prop :=
  forall (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (ms : machine_state),
    dvalid_sp sp0 argv envp -> valid_argv argv -> valid_envp envp -> SECRET = InitMem.draw_secret draw ->
    Startup.pat_main sp0 argv envp uid hw draw CAN ms ->
    implM psegs
      (main_modelD Prog.io raw_malloc raw_free PREAD_STAGE runD (argv_Z argv))
      (ps_init (reservedZ psegs) ATOP)
      (fun code s' ms' => pat_exit code s' ms') ms.
End MainStmt.

(* ====================================================================== *)
(** ** sec. 3 main's two small callees (src/dsl.h) and the vocabulary of the target_run hand-over *)

(** dsl.c's statics block as the VM finds it: [dsl_alloc_armed] = 1 (+0, byte; stored by target_alloc_init), [fa_ready] = 0 (+4, byte),
    sc_in/out/dict/win = NULL (+8..+40), ihdr = 48 zero bytes (+40) — the .bss as loaded but for the first byte (= gs SpineStmtU.dslc_cells0, same text) *)
Definition dslc_cells0 (m : mem) : Prop :=
  exists p1 p2 : list byte, length p1 = 3%nat /\ length p2 = 3%nat /\
    rw_cells psegs m PDSL_STATICS
      [C1 (Z_to_bv 8 1); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2;
       C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)].
(** .. and as the IMAGE has it (before target_alloc_init): all zero *)
Definition dslc_cellsI (m : mem) : Prop :=
  exists p1 p2 : list byte, length p1 = 3%nat /\ length p2 = 3%nat /\
    rw_cells psegs m PDSL_STATICS
      [C1 (Z_to_bv 8 0); CB 3 p1; C1 (Z_to_bv 8 0); CB 3 p2;
       C8 (wz 0); C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 48 (repeat (Z_to_bv 8 0) 48)].
(**            's statics as the IMAGE has them (all zero; ext[] = 4096 zero bytes) *)
Definition aef_cellsI (m : mem) : Prop :=
  rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 z64; C4 z64]
  /\ rw_cells psegs m (PAEF_BLOCK + 16) [C8 z64]
  /\ rw_cells psegs m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].

(** target_alloc_init(bitmap) [dsl.h]: addi sp,-16; sd ra; jal              ; PDSL_STATICS+0 := 1 (auipc; li; sb); ld ra; addi sp,16; ret *)
Definition ptarget_alloc_init_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (bitmap lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK, PAEF_BLOCK + 12); (PDSL_STATICS, PDSL_STATICS + 1)]%Z m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ aef_cells0 psegs PAEF_BLOCK PAEF_EXT m' bitmap
    /\ dslc_cells0 m'.
Lemma ptarget_alloc_init_spec : forall (bitmap : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
  stk psegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 16)%Z -> (GLOBALS_TOP <= lo)%Z ->
  aef_cellsI m -> dslc_cellsI m -> mem_inv psegs m ->
  (bv_unsigned a0 mod 2^32 = bitmap)%Z ->          (* the uint32 argument arrives sign-extended (slliw);              's `sw` keeps the low 32 bits *)
  evt psegs (ptarget_alloc_init_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc bitmap lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 PTARGET_ALLOC_INIT) fc None m (seg_rom psegs)).
Proof.
  intros until lo. intros ST LO GLO (AB & AL & AX) (p1 & p2 & L1 & L2 & DS) MI Hb.
  assert (Hb2 : (0 <= bitmap < 2^32)%Z) by (rewrite <- Hb; apply Z.mod_pos_bound; lia).
  unfold PTARGET_ALLOC_INIT, GLOBALS_TOP in *.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  assert (EB : PAEF_BLOCK = ltac:(let v := eval cbv in PAEF_BLOCK in exact v)) by reflexivity.
  assert (ED : PDSL_STATICS = ltac:(let v := eval cbv in PDSL_STATICS in exact v)) by reflexivity.
  assert (EX : PAEF_EXT = ltac:(let v := eval cbv in PAEF_EXT in exact v)) by reflexivity.
  rewrite EB in AB, AL. rewrite ED in DS. rewrite EX in AX.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK, PAEF_BLOCK + 12); (PDSL_STATICS, PDSL_STATICS + 1)]%Z m) as MU.
  rewrite EB, ED in MU. pose proof (wmono_refl psegs m) as WM.
  apply (proj1 (rw_cells_app psegs _ _ [_] [_;_;_;_;_;_;_;_])) in DS. destruct DS as [DS0 DS1]. cbn [cells_size csize Nat.add] in DS1.
  carve_frame 16%nat ST. lstep. lstep. lstep.
  (*     (             ,            ): the extension cell's size as the literal Z.to_nat 4096, where the call's size cbn
     stops (it computed Pos.of_succ_nat over the unary 4096 at each transport: the call was 2.5 s u) *)
  change (CB 4096 (repeat (Z_to_bv 8 0) 4096)) with (CB (Z.to_nat 4096) (repeat (Z_to_bv 8 0) 4096)) in AX.
  call (aef_alloc_arm_spec); [exact AB | exact MI |].
  lstep. lstep. lstep. lstep. lstep. release_frame FR ST (bv_unsigned sp). lstep.
  unfold ptarget_alloc_init_post. rewrite EB, ED, EX. finish2; try eassumption.
  -                  unfold aef_cells0. unfold PAEF_BLOCK, wz in *. split; [eassumption|].
    split. { match goal with H : rw_cells _ ?mm (_ + 4)%Z [C4 a0; C4 z64] |- _ =>
               exact (rw_cells_C4_eq psegs _ _ [] a0 (Z_to_bv 64 bitmap) [C4 z64] ltac:(rewrite unsigned_lit by lia; rewrite Hb; symmetry; apply Z.mod_small; lia) H) end. }
    split.
    + eexists; eassumption.
    + exists (repeat (Z_to_bv 8 0) 4096). split; [apply repeat_length| eassumption].
  - (* dslc_cells0 *) exists p1, p2. split; [exact L1|]. split; [exact L2|].
    match goal with H0 : rw_cells _ ?mm AddrU.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)], H1 : rw_cells _ _ (AddrU.d_dsl_alloc_armed + Z.of_nat 1)%Z _ |- _ =>
      exact (proj2 (rw_cells_app psegs _ _ [_] [_;_;_;_;_;_;_;_]) (conj H0 H1)) end.
Qed.

(** target_alloc_count() [dsl.h] = `j                `: a0 :=       (lw: sign-extended; main compares it unsigned against COUNT_MAX) *)
Lemma ptarget_alloc_count_spec : forall (n : Z) (bits : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells psegs m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 n)] -> (0 <= n < 2^31)%Z ->
  evt psegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 PTARGET_ALLOC_COUNT) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros NC Hn. unfold PTARGET_ALLOC_COUNT.
  lstep. eapply aef_alloc_count_spec; [exact NC | exact Hn].
Qed.

(** *** target_run: the hand-over vocabulary (the STATEMENT is DslSpec/SpineStmtU.dtarget_run_stmtU) *)

(* [comment removed for export]


 *)
Definition trun_cells0 (m : mem) : Prop :=
  aef_cellsI m /\ dslc_cellsI m /\ stdout_ptr_cells m /\ harness_cells m.
(** .. and after target_alloc_init(bitmap) = what main hands the VM at the [jal target_run] (gs SpineStmtU's            / dslc_cells0 binders) *)
Definition trun_cells1 (m : mem) (bitmap : Z) : Prop :=
  aef_cells0 psegs PAEF_BLOCK PAEF_EXT m bitmap /\ dslc_cells0 m /\ stdout_ptr_cells m /\ harness_cells m.

(** memory the VM side may write that main's [rclient_addr] calls "client": the stdout FILE (232 bytes) and its buffer (1,024), the
    library-writable statics window [PLIB_W_LO, PLIB_W_HI) — EXCLUDED from target_run's preservation of client memory *)
Definition pstdout_ivs : list (Z * Z) :=
  [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (PLIB_W_LO, PLIB_W_HI)].

Fixpoint rin_ivs (ivs : list (Z * Z)) (a : Z) : Prop :=
  match ivs with [] => False | (lo, hi) :: ivs' => (lo <= a < hi) \/ rin_ivs ivs' a end.

(** what target_run preserves for its caller: every client address ([rclient_addr]: the stack at/above SP, the caller's blocks LB,
    the image data outside the allocator statics) except [pstdout_ivs] *)
Definition pdrv_pres (LB : list block) (SP : Z) (m m' : mem) : Prop :=
  forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ rin_ivs pstdout_ivs a ->
    m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

Lemma pdrv_pres_refl : forall LB SP m, pdrv_pres LB SP m m.
Proof. intros LB SP m a _ _ _. auto. Qed.

Lemma pdrv_pres_trans : forall LB SP m1 m2 m3, pdrv_pres LB SP m1 m2 -> pdrv_pres LB SP m2 m3 -> pdrv_pres LB SP m1 m3.
Proof.
  intros LB SP m1 m2 m3 H1 H2 a Ha Hc Hx. destruct (H1 a Ha Hc Hx) as [E1 W1]. destruct (H2 a Ha Hc Hx) as [E2 W2].
  split; [congruence| auto].
Qed.

Lemma pdrv_pres_of_heap : forall LB SP m m', rheap_pres LB SP m m' -> pdrv_pres LB SP m m'.
Proof. intros LB SP m m' H a Ha Hc _. apply H; [exact Ha| exact Hc]. Qed.

Lemma pdrv_pres_agree : forall LB SP m m', pdrv_pres LB SP m m' ->
  magree psegs (fun a => rclient_addr LB SP a /\ ~ rin_ivs pstdout_ivs a) m m'.
Proof. intros LB SP m m' H a Ha [Hc Hx]. apply H; assumption. Qed.

(* [comment removed for export]





 *)
Definition ptarget_run_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (s : PState) (LB : list block) (AB lo : Z) (m : mem)
    (r : Z * Z) (s' : PState) : machine_state -> Prop :=
  fun ms' => let '(status, n) := r in
    exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ 0 <= status <= 3 /\ 0 <= n < 2^31
    /\ mem_inv psegs m' /\ frm0 fc' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' RERRNO [C4 errv']
    /\ rauxv_ok m' AB
    /\ pdrv_pres LB (bv_unsigned sp) m m'
    /\ RHEAP s' LB m'
    /\ stdout_file m' (ps_so s')
    /\ aef_cellsN psegs PAEF_BLOCK m' n.

Section TargetRunStmt.
Variable runD : Z -> list Z -> list Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState (Z * Z).
Definition ptarget_run_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem)
         (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z) (errv : word) (bitmap : Z),
  RHEAP s LB m -> In (p, A, cap) LB ->
  bytes_at psegs m A (zbytes content) -> Forall (fun c => 0 <= c < 256) content ->
  zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
  bitmap = hdr_bitmap L content -> trun_cells1 m bitmap ->
  rauxv_ok m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
  stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK ->
  rw_cells psegs m RERRNO [C4 errv] ->
  mem_inv psegs m -> frm0 fc ->
  stdout_file m (ps_so s) ->
  tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
  a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
  implM psegs (runD bitmap (hdr_config L content) (hdr_payload L content)) s
        (ptarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB AB lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz PTARGET_RUN) fc None m (seg_rom psegs)).
End TargetRunStmt.
End CANSEC1.
