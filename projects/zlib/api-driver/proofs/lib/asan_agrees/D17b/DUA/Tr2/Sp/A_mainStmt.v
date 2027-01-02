(*                           (             ,                  ,            1.c /    ;           ): the r2 ASan
   (               ) edition of tree T's                          (                       , replay 0), by                
   the     rename map (D17b.AsanW -> D17b.DUA.Tr2.AsanW; D17b.D6A -> D17b.DUA.Tr2.D6A; D17b.DslSpec.{PenvA, ArmStmtA,
   SpineStmtA} -> D17b.DUA.Tr2; the image layer's D17b.DUA modules at their r2 D17b.DUA.Tr2 homes) and main's three code
   constants from my NEW r2 Sp/A_mnPcA (tree T reads them off D17b/AS/MainEntry, which r2 does not have). Statements and
   definitions otherwise word for word. Image values by symbol plus offset, unchanged: main's malloc / free / target_run
   returns AMAIN + 0x54 / 0xa8 / 0xcc / 0x1fc / 0x174 (                     api-driver.asan main "equal" to 17b,
          ; the placed r2 ArmStmtA uses f_main + 0x174), A_DZ_MALLOC_RA = f_dsl_zalloc + 0x68 (= the placed r2
   A_zallocA.A_ZALLOC_RA). Statement only; the walk is elsewhere. "Word for word" is a SOURCE fact only, not a compiled statement-SAME claim: tree T's
   world does not load beside r2's (            /        rule). The tree T header follows. *)
(*        (J2: main() on ASan, statement r5,           ; r5 (                 ): amp_utop is
   `usp + 192 <= 2 ^ 47` (r3's 4096 does not follow from the run); r4 (                , exit4's route 2): no
   `rng RNG 0 0` in the pre or the post (ExitA r4 dropped that premise); r3 (what the walk J2-W consumed): stderr's FILE, the
   stderr GOT cells and the stack-protector cells in the pre,          's cells in U's shape, the shadow of the stack up
   to main's frame in the footprint, target_run's unwinder traces through SpineStmtA.atr_unw, dsl_zalloc's return and
   the image's shadow by name; r2: the post at exit's entry (main's own exit(2) calls
   reach it too), argv valid (Run.valid_argv: argv[1] has no slash), the footprint of main's frame, argv and its
   strings, read_stage's cells; r1 = r0 plus target_run's seven unwinder traces in the
   pre (          's        fit);           item 2,               scope): cli.c's main on
   the dsl ASan image (AS/A_mnPcA.AMAIN, 177 instructions; every address here is a name, so set 16 and set 17 both build) as one function contract in the footprint
   form, the twin of                             
   - The model: DslSpec/DriverD.main_modelD over PStateA, with ExitA's io (Driver.io_S psa_so set_so_psa), the ASan
     allocator (ModelA.amallocD RESV / afreeD), cli.c's read_stage and target_run's model (SpineStmtA's RUN).
   - The pre (amain_preA): main's entry registers as AS/MainEntry.amain_at fixes them; argv's pointers and strings; the
     facts main's walk consumes or hands to target_run (SpineStmtA.dtarget_run_stmtA) and to exit (ExitA.exit_specA).
   - The post (amain_postA, r2): at exit's entry with a0 = the exit code and exit_specA's premises at the end's
     memory and footprint.
   Statement only: the walk is J2-W, the pre from AS's start-up facts is J2-P, exit and the srealizes bridge J2-X. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface F_syscalls.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_mnPcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA SpineStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng.
Local Notation AMALLOC_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC.
Local Notation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC.

(** cli.c's static input stage (64 KiB) *)
Definition A_READ_STAGE : Z := AddrA.d_read_stage.
Definition A_READ_STAGE_LEN : Z := AddrA.dz_read_stage.
(** the return addresses of main's own heap calls: the first malloc, read_all's growth malloc, and the two frees *)
Definition A_MN_MALLOC_RAS : list Z := [A_mnPcA.AMAIN + 0x54; A_mnPcA.AMAIN + 0xa8].
Definition A_MN_FREE_RAS : list Z := [A_mnPcA.AMAIN + 0xcc; A_mnPcA.AMAIN + 0x1fc].
(** target_run's return address in main *)
Definition A_MN_TR_RA : Z := A_mnPcA.AMAIN + 0x174.
(** main's frame (80 bytes) and the stack its callees may use below it *)
Definition A_MN_FRAME : Z := 80.
Definition MN_STACK_A : Z := A_MN_FRAME + TR_STACK_A.
(** r3: dsl_zalloc's malloc return (inside dsl_step), by name *)
Definition A_DZ_MALLOC_RA : Z := AddrA.f_dsl_zalloc + 0x68.

(** r3:          's block and extension as the image loads them (all zero; U's                         ) *)
Definition aef_cellsIA (m : mem) : Prop :=
  rw_cells psegs m PAEF_BLOCK [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (wz 0); C4 (wz 0)]
  /\ rw_cells psegs m (PAEF_BLOCK + 16) [C8 (wz 0)]
  /\ rw_cells psegs m PAEF_EXT [CB 4096 (repeat (Z_to_bv 8 0) 4096)].

(** dsl.c's statics as the image loads them (all zero; target_alloc_init arms dsl_alloc_armed) *)
Definition dslc_cellsIA (m : mem) : Prop :=
  rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)].

(** main's argv as the kernel lays it out: the pointer array at usp + 8, NULL-terminated, each string NUL-terminated
    and addressable (the diagnostics' fprintf interceptor reads argv[0] / argv[1] through their shadow; open reads
    argv[1]); r2: each string's footprint, the string and its 64-aligned shadow window *)
Definition astr_okA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (m : mem) (usp p : Z)
    (a : list byte) : Prop :=
  ~ In (Z_to_bv 8 0) a /\ bytes_at psegs m p (a ++ [Z_to_bv 8 0])
  /\ shz psegs m p (Z.of_nat (length a) + 1) /\ usp + 8 <= p /\ p + Z.of_nat (length a) + 1 <= 2 ^ 47
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG p (Z.of_nat (length a) + 1)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.CalleeF6a.win_shad_rng RNG p (Z.of_nat (length a) + 1)
  (*         B7 gap 3 (b): the 64-aligned window's shadow writable, which printf_common's read check of %s needs *)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m p (Z.of_nat (length a) + 1)
  (*         B7 gap 4: the bytes strnlen reads past the NUL, up to the next multiple of 8 *)
  /\ str_slackA RNG m p (p + Z.of_nat (length a) + 1).

(** r3 (                 ): only what main reads, argv[0] always and argv[1] when argc = 2 (the start-up facts hold
    no more: nothing covers argv[2..] or the NULL after argv[1]) *)
Definition amain_argvA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint) (m : mem) (usp : Z)
    (argv : list (list byte)) : Prop :=
  (exists p0, rw_cells psegs m (usp + 8) [C8 (wz p0)] /\ astr_okA RNG m usp p0 (nth 0 argv []))
  /\ (length argv = 2%nat ->
      exists p1, rw_cells psegs m (usp + 16) [C8 (wz p1)] /\ astr_okA RNG m usp p1 (nth 1 argv [])).

(** exit's stack below its entry sp (ExitA's EXIT_DEPTH) *)
Definition A_MN_EXIT_DEPTH : Z := 1104.

Section AMainStmt.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation RUN := (runD_zlibA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** main's model: cli.c's main over the ASan program state *)
  Definition amain_modelA (argv : list (list Z)) : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Monad.M PStateA Z :=
    main_modelD (Driver.io_S psa_so set_so_psa) (amallocD RESV) afreeD A_READ_STAGE RUN argv.

  (** what main finds at its entry, beyond its registers *)
  Record amain_preA (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : mem)
      (usp AB lo : Z) (argv : list (list byte)) : Prop := AMPRE {
    (* argv *)
    amp_argv : amain_argvA RNG m usp argv;
    amp_argc : (length argv < 2 ^ 31)%nat;
    amp_vargv : valid_argv argv;                    (* r2: Run's; argv[1] has no '/' (open's node asks it) *)
    (* the heap: the start-up's live blocks (fake frames only), free slots of the classes target_run's frames take *)
    amp_heap : AHEAPa L RNG (psa_m s) LF m;
    amp_fake : forall b, In b LF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk
                                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                       + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b);
    amp_fakeall : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
                     + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ);
    amp_sm5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 5;
    amp_sm3 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 3;
    amp_sm0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 0;
    (* r24 (                ): class 2's free slot, for target_run's arms (ArmStmtA r24) *)
    amp_sm2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L LF 2;
    amp_sm23 : sm_free2A L LF 3;
    amp_traces : ArmStmtA.atraces_okA L;
    amp_resv : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV;
    (* the unwinder at main's own heap calls (main keeps no frame pointer: the walk stops at once) *)
    amp_mtr : forall r, In r A_MN_MALLOC_RAS -> In [AMALLOC_PC; r] (al_U L);
    amp_ftr : forall r, In r A_MN_FREE_RAS -> In [AFREE_PC; r] (al_U L);
    (* r1 (                 ): target_run's own heap calls, as dtarget_run_stmtA asks them at main's call (target_run
       returns to main + 0x174), and dsl_zalloc's inside dsl_step; r3: through SpineStmtA's atr_unw at main's sp, and
       the one-entry traces (the unwinder's top-of-stack stop) *)
    amp_trm : forall r, In r A_TR_MALLOC_RAS -> In (AMALLOC_PC :: r :: atr_unw L (wz (usp - 128)) (wz A_MN_TR_RA)) (al_U L);
    amp_trf : In (AFREE_PC :: A_TR_FREE_RA :: atr_unw L (wz (usp - 128)) (wz A_MN_TR_RA)) (al_U L);
    amp_zal : In [AMALLOC_PC; A_DZ_MALLOC_RA] (al_U L) /\ In [AMALLOC_PC] (al_U L) /\ In [AFREE_PC] (al_U L);
    (* the image cells: dsl.c's statics as loaded,          's block, errno, stdout, the runtime, the globals' shadow *)
    amp_dslc : dslc_cellsIA m;
    (* r2: cli.c's read_stage: writable, its shadow zero, its 64-aligned shadow window writable (the read
       interceptor's region check; the memcpy interceptor's source check) *)
    amp_stage : (exists sj, length sj = Z.to_nat A_READ_STAGE_LEN
                            /\ rw_cells psegs m A_READ_STAGE [CB (Z.to_nat A_READ_STAGE_LEN) sj])
                /\ shz psegs m A_READ_STAGE A_READ_STAGE_LEN
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.asan_win m A_READ_STAGE A_READ_STAGE_LEN;
    amp_aef : aef_cellsIA m;   (* r3: U's shape *)
    amp_errno : exists errv, rw_cells psegs m RERRNO_A [C4 errv];
    amp_stdout_ptr : astdout_ptr_cells m;
    amp_stdout : stdout_file m (psa_so s);
    (* r3: stderr's FILE, the stderr GOT slot and const (main's three fprintf / fwrite paths load them), the
       stack-protector cells open's interceptor reads *)
    amp_stderr : stderr_wfile0A m;   (*         B7 (          item 2): U's stderr_wfile0, for the diagnostics *)
    amp_cli : cli_strs_okA m;   (*         B7 gap 3 (a): the diagnostics' literals' shadow, which the interceptors read-check *)
    amp_egot : rw_cells psegs m AddrA.a_main_1 [C8 (wz AddrA.d_stderr)] /\ rw_cells psegs m AddrA.d_stderr [C8 (wz RSTDERR)];
    amp_ssp : exists canary, rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.got_ssp
                               [C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard)]
                             /\ rw_cells psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.F_syscalls.ssp_guard [C8 canary];
    amp_rt : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m;
    amp_artc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.artcells m;
    amp_relro : DeflPremA.relro_noneA m;
    amp_gsh : glob_shzA m;
    amp_gshS : glob_shzS m;
    amp_dslw : shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO);
    amp_penv : PenvA.penvA_m m;
    amp_exit : exit_kitA m;
    amp_inv : mem_inv psegs m;
    (* the stack: the auxv above it, the start-up depth, the shadow below main's entry sp *)
    amp_auxv : rauxv_okA m AB;
    amp_ab : usp <= AB <= 2 ^ 47;
    (* r5 (                 ): what every entry stack's span covers (argc, argv's NULL, envp's NULL, the auxv,
       the random block); main's walk bounds its stack accesses above usp by this *)
    amp_utop : usp + 192 <= 2 ^ 47;
    amp_stk : stk psegs m lo (usp - 48);
    amp_lo : ATOP + 4096 <= lo /\ lo <= usp - 48 - MN_STACK_A;
    amp_sp0 : usp - 48 - A_MN_FRAME + 128 = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_sp0 L;
    amp_shz : stk_shz0 psegs m (usp - 48) MN_STACK_A;
    amp_shw : stk_shw psegs m (usp - 48) MN_STACK_A;
    amp_usp : usp mod 16 = 0 /\ HIGHMEM_LO <= lo;
    (* the footprint *)
    amp_rstk : rng RNG lo (al_top L - lo);
    (* r2: main's frame and argv's pointer array (al_top L may lie below usp - 48:                  ) *)
    amp_rsp : rng RNG lo (usp + 8 * Z.of_nat (length argv) + 16 - lo);
    amp_rstks : rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo);
    amp_rsps : rng RNG (shadow_of lo) (shadow_of (usp - 48) - shadow_of lo);   (* r3: the shadow up to main's frame *)
    amp_rimg : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo);
    amp_rimgs : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo);
    amp_rfake : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG }.

  (** main's caller-visible result (r2): at exit's entry (AddrA.f_exit) with a0 = the code, reached either from
      __libc_start_main's `jal exit` at A_mnPcA.ARA after main returns, or from main's own exit(2) calls (open,
      the first malloc, the read loop); what ExitA.exit_specA takes, at the end's memory and footprint. No register
      but a0 and tp is fixed: exit does not return. *)
  Definition amain_postA (lo code : Z) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (ra sp gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz code) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz AddrA.f_exit) fc' None m' (seg_rom psegs)
      /\ 0 <= code < 256
      /\ exit_kitA m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.artcells m' /\ stdout_file m' (psa_so s')
      /\ DeflPremA.relro_noneA m' /\ mem_inv psegs m'
      /\ stk psegs m' lo (bv_unsigned sp) /\ lo <= bv_unsigned sp - A_MN_EXIT_DEPTH /\ bv_unsigned sp <= 2 ^ 47
      /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
      /\ rng RNG' (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo).   (* r3: by name *)

  (** THE STATEMENT: main(argc, argv, envp) from AS's entry registers, against the model *)
  Definition amain_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (s : PStateA) (LF : list ablock) (m : mem) (usp AB lo : Z)
           (argv : list (list byte)) (t0 t1 t2 a3 a4 a5 a6 a7 s1 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      amain_preA L RNG s LF m usp AB lo argv -> frm0 fc ->
      let argc := Z.of_nat (length argv) in
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (amain_modelA (map (map bv_unsigned) argv)) s
        (amain_postA lo)
        (MS (mkR (wz A_mnPcA.ARA) (wz (usp - 48)) (wz A_mnPcA.AGP) (wz RATP_A) t0 t1 t2
                 (wz (usp + 8)) s1 (wz argc) (wz (usp + 8)) (wz (usp + 8 * argc + 16)) a3 a4 a5 a6 a7
                 (wz A_mnPcA.AMAIN) (wz (usp + 8 * argc + 16)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_mnPcA.AMAIN) fc None m (seg_rom psegs)).
End AMainStmt.
