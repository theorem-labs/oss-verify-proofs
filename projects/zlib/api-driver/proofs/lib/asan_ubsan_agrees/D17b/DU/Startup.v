(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
























 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_memset F_memcpy Startup_A Startup_B StdioFiles.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.

(*               (                 /       ): the 727 stack figures BY NAME, once, for every D17b driver text that
   imports this one. STK_SPAN = how far below [sp] the stack window may start (Lib/InitMem.stack_window_lo_valid:
   the floor is <= sp +         - stack_max_size, i.e. at least sp - STK_SPAN). The names are only-parsing numerals,
   so every carried term is unchanged; the two lemmas below make the derivation a build-checked fact. *)
Notation STK_SPAN := (6144513)%Z (only parsing).
Notation STK_SPAN_NEG := (-6144513)%Z (only parsing).
Notation STK_SLACK := (2244095)%Z (only parsing).
Lemma stk_slack_derived : STK_SLACK = (stack_max_size - STK_SPAN)%Z.
Proof. unfold stack_max_size. reflexivity. Qed.
Lemma stk_span_neg : STK_SPAN_NEG = (- STK_SPAN)%Z.
Proof. reflexivity. Qed.
(* build-time tuning (perf10, asboot10): cheaper store / call bookkeeping (Lib/StoreFast), local to this file *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Notation rsegs := DUImg.psegs.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Notation pentry := (Z_to_bv 64 (Z.of_N p_init_pc)).

(* ================================================================= *)
(** ** The state at [main]'s entry *)
(* ================================================================= *)

Section AtMain.
  Context {rl : runLaunchT}.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (c : word).
  (* [comment removed for export]
 *)
  Notation usp0 := (bv_unsigned sp0).

  (** The intervals of the data segments [       ,       ) the C runtime WROTE
      (everything else still reads as the image: overlay [None]). *)
  Definition pcrt_written : list (Z * Z) :=
    [(AddrU.d___do_init____initialized, (addr! (AddrU.d___do_init____initialized + AddrU.dz___do_init____initialized))); (AddrU.d_environ, AddrU.d___thread_list_lock); (AddrU.d_main_tls, AddrU.d_exit__exit_lock); (AddrU.d___stack_chk_guard, (addr! (AddrU.d___stack_chk_guard + AddrU.dz___stack_chk_guard))); (AddrU.d_program_invocation_short_name, AddrU.d___malloc_lock)]%Z.

  (* The entry block the launch laid at [sp0]: [Run.entry_stack_image] of the
     run ([rl] is [run_launch_of inp mbase draw], the rest the input's). *)
  Definition pimg : list byte :=
    build_stack_bytes RL_la p_phdrs pentry sp0 RL_top argv envp RL_execfn uid RL_gid hw draw.

  Definition pat_main : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                      (t P0 : Z) (pg : word) (m' : word -> option byte),
    ms' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_libc_start_main_stage2 + 0x44))) (Z_to_bv 64 (usp0 + -48)) (Z_to_bv 64 AddrU.l___global_pointer_) (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xc8)))
                 t0 t1 t2 (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (argc argv))
                 (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                 (Z_to_bv 64 AddrU.f_main) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             bvmap_empty (Z_to_bv 64 AddrU.f_main) (Z_to_bv 32 0) None m' (seg_rom rsegs)
    /\ mem_inv rsegs m'
    /\ stk rsegs m' (usp0 - STK_SPAN) (usp0 + -48)
    (* struct pthread of the main thread (builtin_tls         = tp - 200): self/prev/next, sysinfo, tid *)
    /\ rw_cells rsegs m' AddrU.d_builtin_tls [C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 (Z_to_bv 64 AddrU.d_builtin_tls); C8 z64; C4 (Z_to_bv 64 t)]
    (* errno (tp - 164) *)
    /\ rw_cells rsegs m' (addr! (AddrU.d_builtin_tls + 0x24)) [C4 z64]
    (* rest of struct pthread: detach_state, .., robust_list.head, .., locale, .., canary (tp-16) = 0, dtv, .., dtv[0], tls *)
    /\ rw_cells rsegs m' (addr! (AddrU.d_builtin_tls + 0x28)) [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0x78)));
                                 CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 (addr! (AddrU.d___libc + 0x38))); CB 24 (repeat (Z_to_bv 8 0) 24); C8 c;
                                 C8 (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xd8))); CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]
    (* struct __libc, head: can_do_threads=1 threaded=0 secure=0 need_locks=0 threads_minus_1=0 *)
    /\ rw_cells rsegs m' AddrU.d___libc [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64]
    (* struct __libc, tail: auxv, tls_head=0, tls_size=224, tls_align=8, tls_cnt=0, page_size=4096, global_locale=zeros *)
    /\ rw_cells rsegs m' (addr! (AddrU.d___libc + 0x8)) [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 z64; C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 z64;
                                 C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)]
    (* __thread_list_lock; main_tls = {next,image,len,size = 0; align = 8; offset = 0} *)
    /\ rw_cells rsegs m' AddrU.d___thread_list_lock [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    (* __sysinfo = 0; __progname, __progname_full = argv[0]; __hwcap = hw; __environ; __default_stacksize; __stack_chk_guard = c *)
    /\ rw_cells rsegs m' AddrU.d___sysinfo [C8 z64]
    /\ rw_cells rsegs m' AddrU.d_program_invocation_short_name [C8 pg; C8 (Z_to_bv 64 P0)]
    /\ rw_cells rsegs m' AddrU.d___hwcap [C8 hw]
    /\ rw_cells rsegs m' AddrU.d_environ [C8 (Z_to_bv 64 (envp_addr sp0 argv))]
    /\ rw_cells rsegs m' AddrU.d___default_stacksize [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells rsegs m' AddrU.d___stack_chk_guard [C8 c]
    (* GOT entries: _DYNAMIC=0 | main,_init,_fini,__register_frame_info=0 | __cxa_finalize=        [     defined],__deregister_frame_info=0 |
       &stderr | &__environ,&__progname_full,&__progname | __init_array_end/start | &__stack_chk_guard | __fini_array_end/start *)
    /\ rw_cells rsegs m' AddrU.a___init_tls_1 [C8 z64]
    /\ rw_cells rsegs m' AddrU.a__start_c_1 [C8 (Z_to_bv 64 AddrU.f_main); C8 (Z_to_bv 64 AddrU.f__init); C8 (Z_to_bv 64 AddrU.f_exit__dummy); C8 z64]
    /\ rw_cells rsegs m' AddrU.a___do_fini_1 [C8 z64; C8 z64]      (* [DSL = i22 shape] __cxa_finalize undefined weak = 0, __deregister_frame_info = 0 *)
    /\ rw_cells rsegs m' AddrU.a_main_1 [C8 (Z_to_bv 64 AddrU.d_stderr)]
    /\ rw_cells rsegs m' AddrU.a___init_libc_1 [C8 (Z_to_bv 64 AddrU.d_environ); C8 (Z_to_bv 64 AddrU.d_program_invocation_name); C8 (Z_to_bv 64 AddrU.d_program_invocation_short_name)]
    /\ rw_cells rsegs m' AddrU.a___libc_start_init_1 [C8 (Z_to_bv 64 AddrU.d___fini); C8 (Z_to_bv 64 AddrU.d___init)]
    /\ rw_cells rsegs m' AddrU.a___init_ssp_1 [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)]
    /\ rw_cells rsegs m' AddrU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)]
    (* .init_array = {__do_init}; .fini_array = {__do_fini}; stderr (FILE *const) *)
    /\ rw_cells rsegs m' AddrU.d___init [C8 (Z_to_bv 64 AddrU.f___do_init)]
    /\ rw_cells rsegs m' AddrU.d___fini [C8 (Z_to_bv 64 AddrU.f___do_fini)]
    /\ rw_cells rsegs m' AddrU.d_stderr [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)]
    (* __initialized = 1 (crtbegin __do_init ran); __finalized = 0; exit_lock = 0 *)
    /\ rw_cells rsegs m' AddrU.d___do_init____initialized [C1 (Z_to_bv 8 1)]
    /\ rw_cells rsegs m' AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells rsegs m' AddrU.d_exit__exit_lock [C4 z64]
    (* stdio: __stdout_used, __stderr_used, dummy __stdin_used = 0, ofl_head = 0, the two FILEs in their initial state *)
    /\ rw_cells rsegs m' AddrU.d___stdout_used [C8 (Z_to_bv 64 AddrU.d___stdout_FILE)]
    /\ rw_cells rsegs m' AddrU.d___stderr_used [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)]
    /\ rw_cells rsegs m' AddrU.d_dummy_file [C8 z64]
    /\ rw_cells rsegs m' AddrU.d_ofl_head [C8 z64]
    /\ stdout_file m' stdout_init
    /\ stderr_file m'
    (* the kernel-built initial stack: intact, writable; decompose with Agent/InitMem *)
    /\ bytes_at rsegs m' usp0 pimg
    /\ wr_at rsegs m' usp0 (Z.of_nat (length pimg))
    /\ nth_error (argv_ptrs RL_top argv envp RL_execfn) 0 = Some (Z_to_bv 64 P0)
    (* every other byte of the data segments [       ,       ) is still the image (overlay None) *)
    /\ (forall a : word, (AddrU.seg2_lo <= bv_unsigned a < AddrU.img_hi)%Z -> outside pcrt_written (bv_unsigned a) -> m' a = None)
    /\ (0 < t < 4194304)%Z.
End AtMain.

(* ================================================================= *)
(** ** From the initial state to [main] *)
(* ================================================================= *)

Ltac pimg_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells rsegs m A cs);
  [ apply (rw_cells_recast rsegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 rsegs m A bs);
      [ intros a Ha; apply NONE; cbn [length] in Ha; lia | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

(** same, for a later memory [mf] known to be [None] outside a footprint:
    [NONE' : forall a, ua < TOP -> outside W ua -> mf a = None] *)
Ltac pimg_chunk' NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells rsegs m A cs);
  [ apply (rw_cells_recast rsegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 rsegs m A bs);
      [ intros a Ha; apply NONE; cbn [length outside] in Ha |- *; lia | vm_compute; reflexivity | lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section Proof.
  Variables (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation uid := (in_uid inp).
  Notation gid := (in_gid inp).
  Notation hw := (in_hwcap inp).
  Notation la := (launch_auxv inp sp0 mbase).   (*         the #2049 launch_auxv takes the stack pointer (           su1) *)
  Hypothesis VSP : valid_sp sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp0 brk0 mbase draw) inp.
  Notation ph := p_phdrs.
  Notation usp0 := (bv_unsigned sp0).
  Notation rlr := (run_launch_of inp sp0 mbase draw).
  Notation img := (@pimg rlr sp0 argv envp uid hw draw).

  Lemma run_geom : geom_ok (la_rseq la) sp0 (ed_top draw) argv envp execfn.
  Proof. exact (geom_of_launch Sv48 inp sp0 brk0 mbase draw LOK). Qed.

  Lemma run_launch_ok : launch_ok la sp0 (ed_top draw) argv envp execfn.
  Proof. split; [exact run_geom | exact (top_of_launch inp sp0 brk0 mbase draw LOK)]. Qed.

  Lemma img_len : Z.of_nat (length img) = (bv_unsigned (ed_top draw) - usp0)%Z.
  Proof. exact (img_length la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw run_geom). Qed.

  Lemma psp_facts : (stack_max_size <= usp0)%Z /\ (usp0 + Z.of_nat (length img) <= 2^64)%Z /\
                    (usp0 mod 16 = 0)%Z /\ (0x7fff80000000 <= usp0 <= 0x800000000000)%Z.
  Proof.
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    destruct VSP as (L & H & M). unfold sp_window_lo, sp_window_hi, stack_max_size in *. lia.
  Qed.

  Lemma wlo_facts : (usp0 - stack_max_size <= stack_window_lo (in_kernel inp) mbase draw
                     <= usp0 + STK_SLACK - stack_max_size)%Z.
  Proof.
    split; [exact (stack_window_lo_ge_sp inp sp0 brk0 mbase draw LOK)|].
    exact (stack_window_lo_valid inp sp0 brk0 mbase draw VLAUNCH LOK).
  Qed.

  (** the canary word __init_ssp derives from this entry's draw *)
  Definition pcanary : word := canary_of (Z_to_bv 64 (draw_canary draw)).

  Theorem pstartup_spec :
    impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid)
         (epost (fun _ => @pat_main rlr sp0 argv envp uid hw draw pcanary))
         (init_ms rsegs p_init_pc p_phdrs sp0 mbase draw inp).
  Proof.
    destruct psp_facts as (SPLO & IMGHI & SP16 & SPW). destruct wlo_facts as (WLO1 & WLO2).
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    pose proof run_geom as GEO.
    unfold init_ms, mkR_init.
    set (m := wrap_mem inp mbase ph pentry sp0 draw).
    change (Z.of_N p_init_pc) with AddrU.f__start%Z.
    unfold stack_max_size in *.
    assert (NONE : forall a : word, (bv_unsigned a < AddrU.img_hi)%Z -> m a = None).
    { intros a Ha. apply init_none; lia. }
    pose proof (init_stk rsegs inp mbase ph pentry sp0 draw (usp0 - STK_SPAN) ltac:(lia) ltac:(lia)) as ST. fold m in ST.
    pose proof (init_mem_inv' rsegs inp mbase ph pentry sp0 draw AddrU.img_hi ltac:(lia) ltac:(lia)
                  ltac:(change (segs_top rsegs) with AddrU.img_hi%Z; lia)) as MI.
    fold m in MI.
    pose proof (init_stack_bytes rsegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as IMG.
    fold m in IMG. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in IMG.
    pose proof (init_stack_wr rsegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as WR.
    fold m in WR. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in WR.
    destruct (img_pieces rsegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO)
      as (ARGC & ARGV & ENV & AUXW & RNDB & _ & _ & _).
    rewrite (pauxv_auxv_words la pentry sp0 (ed_top draw) argv envp execfn uid gid hw) in ENV. clear AUXW.
    (* port727 (       's       fix c6): the store transport proves ENV disjoint from the start-up's stores only
       on the unfolded address *)
    unfold envp_addr in ENV.
    (* argv[0] *)
    destruct VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
    assert (Harg0 : exists arg0, nth_error argv 0 = Some arg0).
    { destruct (in_argv inp) as [|a ?] eqn:EA0; [try rewrite EA0 in VA1; cbn in VA1; lia | exists a; reflexivity]. }
    destruct Harg0 as [arg0 Harg0].
    destruct (img_argv_string rsegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO 0 arg0 Harg0)
      as (P0 & HP0 & P0LO & P0HI & STR).
    pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Harg0)) as NONUL0. cbn beta in NONUL0.
    assert (NONUL : Forall (fun b : byte => bv_unsigned b <> 0%Z) arg0).
    { apply Forall_forall. intros b Hb E0. apply NONUL0. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite E0. reflexivity. }
    pose proof (envp_ptrs_nz (la_rseq la) sp0 (ed_top draw) argv envp execfn GEO) as EPS.
    (* the first 8 AT_RANDOM bytes (the canary source) *)
    assert (RND : bytes_at rsegs m (rnd_addr (la_rseq la) sp0 argv envp) (le8 (Z_to_bv 64 (draw_canary draw)))).
    { change (at_random_bytes (ed_random draw)) with (rnd_bytes draw) in RNDB.
      rewrite rnd_bytes_split in RNDB. apply bytes_at_app in RNDB. exact (proj1 RNDB). }
    pose proof (head_len_ge (la_rseq la) argv envp) as HLG.
    pose proof (str_base_ge _ _ _ _ _ _ GEO) as SBG.
    assert (ASZ : (160 <= auxv_size (la_rseq la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq la); lia).
    assert (RLO : (usp0 <= rnd_addr (la_rseq la) sp0 argv envp)%Z).
    { unfold rnd_addr, argc, envc in *. lia. }
    (* image chunks *)
    pimg_chunk NONE m AddrU.d_program_invocation_short_name%Z [C8 z64; C8 z64] G2.
    pimg_chunk NONE m AddrU.d___hwcap%Z [C8 z64] HW.
    pimg_chunk NONE m AddrU.d_environ%Z [C8 z64] ENVC.
    pimg_chunk NONE m AddrU.d___sysinfo%Z [C8 z64] SI.
    pimg_chunk NONE m AddrU.d___libc%Z (libc_cells (Z_to_bv 8 0) z64 z64 z64 z64) LC.
    pimg_chunk NONE m AddrU.d_builtin_tls%Z (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) TDC.
    pimg_chunk NONE m AddrU.d___thread_list_lock%Z [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] MT.
    pimg_chunk NONE m AddrU.d___default_stacksize%Z [C4 (Z_to_bv 64 0x20000)] DS.
    pimg_chunk NONE m AddrU.d___stack_chk_guard%Z [CB 8 (repeat (Z_to_bv 8 0) 8)] GU.
    pimg_chunk NONE m AddrU.a___init_libc_1%Z [C8 (Z_to_bv 64 AddrU.d_environ); C8 (Z_to_bv 64 AddrU.d_program_invocation_name); C8 (Z_to_bv 64 AddrU.d_program_invocation_short_name)] GOT3.
    pimg_chunk NONE m AddrU.a___init_ssp_1%Z [C8 (Z_to_bv 64 AddrU.d___stack_chk_guard)] GG.
    pimg_chunk NONE m AddrU.a___init_tls_1%Z [C8 z64] GD.
    pimg_chunk NONE m AddrU.a__start_c_1%Z [C8 (Z_to_bv 64 AddrU.f_main); C8 (Z_to_bv 64 AddrU.f__init); C8 (Z_to_bv 64 AddrU.f_exit__dummy); C8 z64] GOT0.
    pimg_chunk NONE m AddrU.a___libc_start_init_1%Z [C8 (Z_to_bv 64 AddrU.d___fini); C8 (Z_to_bv 64 AddrU.d___init)] GIN.
    pimg_chunk NONE m AddrU.d___init%Z [C8 (Z_to_bv 64 AddrU.f___do_init)] INA.
    pimg_chunk NONE m AddrU.d___do_init____initialized%Z [C1 (Z_to_bv 8 0)] INI.
    unfold libc_cells in LC. unfold td_cells in TDC.
    assert (HC : argc argv = Z.of_nat (length argv)) by reflexivity.
    assert (HE : envc envp = Z.of_nat (length envp)) by reflexivity.
    assert (P0GE : (usp0 + 184 <= P0)%Z).
    { unfold argc, envc in *. lia. }
    pose proof (munch_refl [(usp0 - STK_SPAN, usp0); (AddrU.d___do_init____initialized, (addr! (AddrU.d___do_init____initialized + AddrU.dz___do_init____initialized))); (AddrU.d_environ, AddrU.d___thread_list_lock); (AddrU.d_main_tls, AddrU.d_exit__exit_lock);
                            (AddrU.d___stack_chk_guard, (addr! (AddrU.d___stack_chk_guard + AddrU.dz___stack_chk_guard))); (AddrU.d_program_invocation_short_name, AddrU.d___malloc_lock)]%Z m) as MU.
    pose proof (wmono_refl rsegs m) as WM.
    clearbody m.
    (* park the whole-stack facts (transported once, at the end) *)
    change (id (bytes_at rsegs m usp0 img)) in IMG. change (id (wr_at rsegs m usp0 (Z.of_nat (length img)))) in WR.
    iprefix.
    (* _start *)
    do 7 lstep.
    (* _start_c: argc = lw 0(sp0) *)
    pose proof (bytes_at_read rsegs m usp0 _ 0 4 ARGC ltac:(lia) ltac:(rewrite length_le8; lia)) as RD.
    change (firstn 4 (skipn (Z.to_nat 0) (le8 (Z_to_bv 64 (argc argv))))) with (le4 (Z_to_bv 64 (argc argv))) in RD.
    let a := cur_mem_addr in replace (wa (usp0 + 0)) with a in RD by (unfold wa; rewrite Z.add_0_r; try reflexivity; symmetry; apply Z_to_bv_bv_unsigned).
    lstep. clear RD.
    replace (Z_to_bv 64 (Z.land usp0 18446744073709551600)) with sp0.
    2:{ change 18446744073709551600%Z with (2^64 - 2^4)%Z. rewrite land_align_down by lia.
        change (2^4)%Z with 16%Z. rewrite SP16, Z.sub_0_r. symmetry. apply Z_to_bv_bv_unsigned. }
    replace (sx32 (Z_to_bv 64 (argc argv))) with (Z_to_bv 64 (argc argv)).
    2:{ unfold sx32. f_equal. unfold argc. rewrite unsigned_lit by lia. symmetry. apply swrap32_small. lia. }
    steps_to AddrU.f___libc_start_main%Z.
    (* __libc_start_main *)
    carve_frame 32%nat ST.
    do 8 lstep.
    (* argv[0] *)
    pose proof (rd_u64s_g rsegs _ (usp0 + 8) _ 0 _ (Z_to_bv 64 (usp0 + 8)) ARGV ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length; unfold argc in *; lia); exact HP0) ltac:(unfold wa; f_equal; lia)) as RD.
    lstep. clear RD ARGV.
    do 3 lstep.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (envp_addr sp0 argv))
      by (unfold envp_addr; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    clear ARGC RNDB.
    lstep. name_sp sp0 (-32)%Z.
    icallk (rinit_libc_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (usp0 - STK_SPAN)%Z
              (envp_addr sp0 argv) (envp_ptrs (ed_top draw) argv envp execfn) (rnd_addr (la_rseq la) sp0 argv envp) P0 arg0 _ _ _ _ uid hw (Z_to_bv 64 (draw_canary draw))
              _ la pentry gid (Z_to_bv 64 (xfn_base (ed_top draw) argv envp execfn))).
    all: lazymatch goal with
         | |- forall _, _ => ipost rsegs; unname_sp
         | |- Forall _ _ => first [exact EPS | exact NONUL]
         | |- _ => unname_sp; first [ hyp_by_addr | exact ENV | reflexivity | unfold envp_addr; lia ]
         end.
    rename PC into ST.
    unfold td_cells, rtd_cells, libc_cells, envp_addr in *.
    (* drop what the rest of the walk does not need (every hypothesis costs in the transports) *)
    repeat match goal with
           | H : bytes_at _ _ _ (u64s _ ++ _) |- _ => clear H
           | H : bytes_at _ _ P0 _ |- _ => clear H
           | H : bytes_at _ _ (rnd_addr _ _ _ _) _ |- _ => clear H
           end.
    clear EPS NONUL NONUL0 VA2 VA3 VA4 P0HI RLO HLG SBG ASZ.
    (* back in __libc_start_main: release its frame, tail-jump to libc_start_main_stage2 *)
    steps_to (addr! (AddrU.f___libc_start_main + 0x5c))%Z. release_frame FR ST (bv_unsigned sp0). astep.
    (* stage2 *)
    carve_frame 48%nat ST. steps_to AddrU.f_libc_start_init%Z.
    (* libc_start_init: _init = ret; .init_array = { __do_init } *)
    carve_frame 32%nat ST. steps_to AddrU.f___do_init%Z.
    (* __do_init: __initialized := 1; weak __register_frame_info = 0 *)
    carve_frame 16%nat ST. steps_to (addr! (AddrU.f___do_init + 0x70))%Z. release_frame FR1 ST (usp0 + -80)%Z. astep.
    steps_to (addr! (AddrU.f_libc_start_init + 0x48))%Z. release_frame FR0 ST (usp0 + -48)%Z. astep.
    (* stage2: main(argc, argv, envp) *)
    steps_to AddrU.f_main%Z.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (usp0 + 8 * (argc argv + 2)))
      by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
    (* the whole initial stack, transported once *)
    unfold id in IMG, WR.
    lazymatch type of MU with munch ?W m ?mf =>
      apply (bytes_at_transport rsegs W m mf usp0 img) in IMG; [| exact MU | cbn [disjoint_from]; lia];
      apply (wr_at_transport rsegs m mf) in WR; [| exact WM] end.
    (* the untouched image chunks later walkers rely on *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (NONE' : forall a : word, (bv_unsigned a < AddrU.img_hi)%Z ->
                outside [(usp0 - STK_SPAN, usp0); (AddrU.d___do_init____initialized, (addr! (AddrU.d___do_init____initialized + AddrU.dz___do_init____initialized))); (AddrU.d_environ, AddrU.d___thread_list_lock); (AddrU.d_main_tls, AddrU.d_exit__exit_lock);
                         (AddrU.d___stack_chk_guard, (addr! (AddrU.d___stack_chk_guard + AddrU.dz___stack_chk_guard))); (AddrU.d_program_invocation_short_name, AddrU.d___malloc_lock)]%Z (bv_unsigned a) -> mf a = None)
        by (intros a Ha Ho; rewrite (MU a Ho); apply NONE; exact Ha);
      pimg_chunk' NONE' mf AddrU.a___do_fini_1%Z [C8 z64; C8 z64] GCX;              
      pimg_chunk' NONE' mf AddrU.a_main_1%Z [C8 (Z_to_bv 64 AddrU.d_stderr)] GSE;
      pimg_chunk' NONE' mf AddrU.a___libc_exit_fini_1%Z [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)] GFI;
      pimg_chunk' NONE' mf AddrU.d___fini%Z [C8 (Z_to_bv 64 AddrU.f___do_fini)] FIA;
      pimg_chunk' NONE' mf AddrU.d_stderr%Z [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)] SEP;
      pimg_chunk' NONE' mf AddrU.d___do_fini____finalized%Z [C1 (Z_to_bv 8 0)] FIN;
      pimg_chunk' NONE' mf AddrU.d_exit__exit_lock%Z [C4 z64] EXL;
      pimg_chunk' NONE' mf AddrU.d___stdout_used%Z [C8 (Z_to_bv 64 AddrU.d___stdout_FILE)] SOU;
      pimg_chunk' NONE' mf AddrU.d___stderr_used%Z [C8 (Z_to_bv 64 AddrU.d___stderr_FILE)] SEU;
      pimg_chunk' NONE' mf AddrU.d_dummy_file%Z [C8 z64] SIN;
      pimg_chunk' NONE' mf AddrU.d_ofl_head%Z [C8 z64] OFL;
      pimg_chunk' NONE' mf AddrU.d___stdout_FILE%Z (file_cells (Z_to_bv 64 5) 0 0 0 AddrU.f___stdout_write (addr! (AddrU.d_stdout__buf + 0x8)) 1024 1 z64 10 (repeat (Z_to_bv 8 0) 80)) SOF;
      pimg_chunk' NONE' mf (addr! (AddrU.d_stdout__buf + 0x8))%Z [CB 1024 (repeat (Z_to_bv 8 0) 1024)] SBUF;
      pimg_chunk' NONE' mf AddrU.d___stderr_FILE%Z (file_cells (Z_to_bv 64 5) 0 0 0 AddrU.f___stdio_write AddrU.d_stdout__buf 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) SEF
    end.
    (* repackage: struct pthread in three chunks (errno separately), struct __libc in two, libc.auxv address *)
    lazymatch goal with TD : rw_cells _ _ AddrU.d_builtin_tls _ |- _ =>
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in TD; destruct TD as [TDa TD];
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in TD; destruct TD as [ERR TDb] end.
    match type of ERR with rw_cells _ _ ?A _ => replace A with (addr! (AddrU.d_builtin_tls + 0x24))%Z in ERR by reflexivity end.
    match type of TDb with rw_cells _ _ ?A _ => replace A with (addr! (AddrU.d_builtin_tls + 0x28))%Z in TDb by reflexivity end.
    lazymatch goal with L : rw_cells _ _ AddrU.d___libc _ |- _ =>
      rewrite envp_ptrs_length in L;
      replace (usp0 + 8 * (argc argv + 2) + 8 * (Z.of_nat (length envp) + 1))%Z with (auxv_addr sp0 argv envp) in L
        by (unfold auxv_addr; lia);
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in L; destruct L as [LCa LCb] end.
    match type of LCb with rw_cells _ _ ?A _ => replace A with (addr! (AddrU.d___libc + 0x8))%Z in LCb by reflexivity end.
    apply evt_done. unfold pat_main, envp_addr. cbn [RL_la RL_top RL_execfn RL_gid run_launch_of].
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    repeat match goal with |- _ /\ _ => split end.
    all: lazymatch goal with
         | |- stdout_file _ _ =>
             exists (Z_to_bv 64 5), z64, (repeat (Z_to_bv 8 0) 80), (repeat (Z_to_bv 8 0) 1024);
             cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length to_bytes map firstn];
             split; [exact SOF|]; split; [reflexivity|]; split; [exact SBUF|]; split; [reflexivity|];
             split; [apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity|]; intros _; reflexivity
         | |- stderr_file _ => exists (Z_to_bv 64 5), z64, 0%Z, 0%Z, (repeat (Z_to_bv 8 0) 80); exact SEF
         | |- nth_error _ _ = _ => exact HP0
         | |- wr_at _ _ _ _ => exact WR
         | |- forall _, _ => intros a Ha Hout; rewrite (MU a); [apply NONE; lia|];
                              unfold pcrt_written in Hout; cbn [outside] in Hout |- *; lia
         | |- _ => first [hyp_by_addr | lia]
         end.
  Qed.
End Proof.
