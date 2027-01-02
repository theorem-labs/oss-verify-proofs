(*                        (api r2         , ASAN+UBSAN pin                     , lps         ),              (           's
   offer       , plan approved       ):                         , the AU twin of the exit path (exit_kitA, exit_specA).
   STRUCTURAL BASE:          's replay-free r2 ASan twin                         (md5         , re-proved on the r2 ASan pin
   from the 11-15         text, every replay part re-proved), ported by                     module paths D17b/DUA/Tr2 ->
   D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg (names only: the base text has no raw image address). The 11-15 source
         D17b/Both/DUA/Sp/ExitA.v holds 22 replay lines (counted by grep -c, never read): nothing of it is copied here.
   dsl_step-class check: the exit path never walks the out-of-line dsl_step (no f_dsl_step / entry_savesA / A_ARM_EXIT).
   AU checks: every AddrA name the base uses exists in AddrAU; the three .got slots (a___do_fini_1, a___libc_exit_fini_1,
   a_dsl__asan__module_dtor_1) hold the same symbols on both pins (__cxa_finalize, __fini_array end / preinit, the asan
   globals section); exit, __funcs_on_exit, __libc_exit_fini, call, __asan_unregister_globals, __stdio_exit have equal
   normalised bytes on the ASan and AU pins (                       r2_sha256_norm), and __do_fini, __cxa_finalize,
   __sanitizer_cov_dump, __asan_unregister_elf_globals and the 11 asan module dtors have equal sizes; every walked
   instruction is decoded from the AU image at build time.
   RETARGET (           's approval       ,    ): art_addrA's third range is AU's [shadow_of AddrAU.seg2_lo, +1024), the RELRO
   page's shadow block exactly as the placed AU ABase.artcells names it (ASHOFF + seg2_lo / 8); the ASan twin's is
   [shadow_of (d_configuration_table - 92 * 8), +1024). art_addrA is local to this file. Nothing else differs beyond paths. *)
(*                      (api r2         , ASan pin         , lps         ;                   ,           's word       ;
   rows A_A04, A_A13, A_A16, A_A20, A_A22):                         = the r2 twin (            same base name, same
   names) of         D17b/DUA/Sp/ExitA.v, musl's exit() on the r2 ASan image. EVERY PROOF IS NEW: the         text
   proved 20 of its 22 lemmas by stored replay records;                  removed those lines unread BEFORE the port
   (                a1strip,           's relabel_a1 + repath_a1), and the proofs here were written on the r2 code with
   LibA/StepF's footprint walk (zstep via xstep / steps_to, carve_frame / release_frame, call_sp, finish).
   r2 statements (                          ): every 11-15 number by name: EX_TID = builtin_tls + 0x20 (tp - 168,
   RTlsA.RATP_A = builtin_tls + 0xc8), EX_NEEDLOCKS / EX_RET by addr!, EX_GLOBALS = AddrAU.sec_asan_globals_lo and
   EX_NGLOBALS = 171 (r2's asan_globals: 0x2ac0 bytes), EX_DTORS = the 11 asan.module_dtor in .fini_array order (dsl,
   compress, crc32, deflate, inflate, infback, inftrees, inffast, trees, uncompr, zutil; checked in the pin), the
   .fini_array and .got pairs by name (AddrAU.sec_fini_array_lo, a_dsl__asan__module_dtor_1 = __start / __stop_asan_globals),
   the image's shadow as IMGSH_LO / IMGSH_HI := addr! (shadow_of AddrAU.img_lo / img_hi), art_addrA from r2's
   ABase.artcells, dtor_firstA at AddrAU.f_zutil__asan__module_dtor. r2's exit, __funcs_on_exit, __libc_exit_fini,
   __do_fini, __cxa_finalize (ret), __lock / __unlock, call, _fini (ret), _Exit and __asan_unregister_elf_globals have
   11-15's shape. Added (   ): dtor_early_stmtA and one lemma per dtor (dtor_early_dslA .. dtor_early_zutilA), so that
   no Qed checks all eleven walks (    ). Section hypotheses as          UPRE UADDR UADDR_ok UPRE_frame UNREG SEXIT. *)
(* reloc14 aa0c02352ba27c34e267943ea65624d1 *)
(* r4 (         ,           , route 2 of the   's        pricing, note rngprice): stdio_exit_stmtA and exit_specA
   drop r3's [rng RNG 0 0] again, and rng_fp_ok_00 goes with it: LibA's at_nodeA asks no footprint of an empty
   iovec, and AsanW F_stdout_write's stdout_writefn_spec_e none of an empty source, so __stdio_exit's
   f->write(f, 0, 0) needs nothing at address 0. r3's thread-id bound stays. *)
(* r3 (         ,           ,           option A for           's SEXIT): stdio_exit_stmtA and exit_specA take
   [rng RNG 0 0] as their last premise; [rng_fp_ok_00] discharges it where RNG is the canonical fp_ok. Also
   (                 ): exit_cellsA's thread id is bounded by 2^31, what the walk needs, not 2^22, which the ASan
   start-up does not give (its fact is 1 <= tid <=        ) *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan exit kit, stage (1), r0           , note exitplan2): musl's exit() on the dsl ASan image (s16)
   in the footprint form, the twin of                    [exit_specA], exit(code) against Driver.exit_model over
   PStateA (implMDA), from [exit_kitA m] (the cells; ArmStmtA's exit_kitA Variable), stdout_file, RELRO, the stack and
   the footprint. What exit(code) runs on s16:
     exit ([a1115]): a_cas(&exit_lock, 0, tid) with tid at tp - 168;
     __funcs_on_exit ([a1115]): the builtin atexit list holds ONE entry, call(__sanitizer_cov_dump), registered by
       sancov at start-up; __sanitizer_cov_dump returns at once while sancov's pc_guard_controller byte is 0 (the
       image has no pc-guard instrumentation, so nothing sets it); __lock / __unlock return at once (need_locks = 0);
     __libc_exit_fini ([a1115]): .fini_array (RELRO, 12 entries) backwards: __do_fini (__finalized := 1;
       __cxa_finalize(__dso_handle) is a `ret`; no __deregister_frame_info), then 11 asan.module_dtors, each
       __asan_unregister_elf_globals(&___asan_globals_registered, start, stop) over the one asan_globals section
       (174 descriptors of 64 bytes): the first unregisters all of them and clears the flag, the other ten return;
     __stdio_exit ([a1115]); _Exit(code) (exit_group).
   r2 (          , fix3 of note defect1220): ABase.artcells is a direct premise of unreg_stmtA, of exit_specA and of
   the walk lemmas between them (artcells_keepA carries it over exit's own writes): the heap interface keeps the
   runtime cells through AHEAP (AI_rtcells), not through the arms' frame, so the exit site supplies them.
   r1 (          , stage (2)): UADDR_ok allows the image's shadow beside the image, because stage (2)'s UPRE_A
   (DUA/Sp/UnregA) carries the shadow's writability; upre_stackA's stack bound moves above the shadow to match.
   Section hypotheses (Section FiniA): UNREG = [unreg_stmtA UPRE], __asan_unregister_globals([a1115], 174) over the
   runtime cells UPRE it reads (stage (2) walks it and names UPRE; UPRE_frame / UADDR_ok are its frame law), and
   SEXIT = [stdio_exit_stmtA], __stdio_exit, as U's DU/Exit.v leaves stdio_exit_spec OPEN. Everything else is
   walked: exit, __funcs_on_exit with __lock / __unlock / call / __sanitizer_cov_dump, __libc_exit_fini, __do_fini
   with __cxa_finalize, the 11 dtors with __asan_unregister_elf_globals, _fini, _Exit. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.
(* r2 (         ):        's replay decoder and its Require are gone: every proof below is new, on the r2 ASan pin *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation mem := (word -> option byte).

(** a step, with the branch it may produce decided (concretely, or by lia over the zified condition) *)
Ltac xbr := first [ if_true | if_false
                  | let B := fresh "Br" in brF_t B; clear B
                  | let B := fresh "Br" in brF_f B; clear B ].
(** a 32-bit wrap of a closed value (addw / sext.w of literals) computed to its literal *)
Ltac znorm1 :=
  match goal with
  | |- context [bv_swrap 32 ?e] =>
      let v := eval vm_compute in (bv_swrap 32 e) in is_Zlit v; change (bv_swrap 32 e) with v in *
  | H : context [bv_swrap 32 ?e] |- _ =>
      let v := eval vm_compute in (bv_swrap 32 e) in is_Zlit v; change (bv_swrap 32 e) with v in *
  end.
Ltac xstep := zstep; repeat znorm1; try xbr.
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := let p' := eval vm_compute in p in repeat (tryif at_pc p' then fail else xstep).

(* ------------------------------------------------------------------- *)
(** ** addresses and cells                                              *)
(* ------------------------------------------------------------------- *)
(* notations, so that every write set and cell address is a literal for lia *)
Notation EX_TID := (addr! (AddrAU.d_builtin_tls + 0x20)) (only parsing).   (** tp - 168 (RTlsA.RATP_A = builtin_tls + 0xc8): td->tid *)
Notation EX_LOCK := AddrAU.d_exit__exit_lock (only parsing).       (** [a1115] *)
Notation EX_NEEDLOCKS := (addr! (AddrAU.d___libc + 0x3)) (only parsing).     (** __libc.need_locks, read by __lock *)
Notation EX_ATX := AddrAU.d_finished_atexit (only parsing).   (** [a1115]: finished_atexit, lock +4, slot +8, head +16, builtin +24 *)
Notation EX_COV := AddrAU.d__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE%Z (only parsing).           (** sancov's pc_guard_controller (its first byte) *)
Notation EX_FIN := AddrAU.d___do_fini____finalized (only parsing).   (** [a1115] *)
Notation EX_GREG := AddrAU.d____asan_globals_registered (only parsing). (** [a1115] *)
Notation EX_DSO := AddrAU.d___dso_handle (only parsing).            (** [a1115] *)
Notation EX_OFL := AddrAU.d_ofl_head (only parsing).                (** [a1115] *)
Notation EX_STDIN_USED := AddrAU.d___stdin_used (only parsing).     (** [a1115] *)
Notation EX_STDOUT_USED := AddrAU.d___stdout_used (only parsing).   (** [a1115] *)
Notation EX_STDERR_USED := AddrAU.d___stderr_used (only parsing).   (** [a1115] *)
Notation RSTDIN_A := AddrAU.d___stdin_FILE (only parsing).          (** [a1115] *)
Notation EX_RET := (addr! (AddrAU.f_exit + 0x6c)) (only parsing).            (** exit + 0x6c: after [jal __stdio_exit] *)
Notation EX_GLOBALS := AddrAU.sec_asan_globals_lo (only parsing).   (** __start_asan_globals: 171 descriptors in r2 *)
(* r2: 171 (asan_globals is 0x2ac0 bytes = 171 * 64; the .got pair every module dtor loads holds __start_asan_globals /
   __stop_asan_globals). 11-15 zlib 1.4 (      ): 172, was 174: the .got pair at [a1115] holds [a1115] / [a1115] in the 1.4 ASan image
   (asan_globals is 0x2b00 bytes = 172 * 64) *)
Notation EX_NGLOBALS := 171%Z (only parsing).

(** the module dtors, in .fini_array order ([a1115] ..); __libc_exit_fini calls them last to first *)
Definition EX_DTORS : list Z :=
  [AddrAU.f_dsl__asan__module_dtor; AddrAU.f_compress__asan__module_dtor; AddrAU.f_crc32__asan__module_dtor;
   AddrAU.f_deflate__asan__module_dtor; AddrAU.f_inflate__asan__module_dtor; AddrAU.f_infback__asan__module_dtor;
   AddrAU.f_inftrees__asan__module_dtor; AddrAU.f_inffast__asan__module_dtor; AddrAU.f_trees__asan__module_dtor;
   AddrAU.f_uncompr__asan__module_dtor; AddrAU.f_zutil__asan__module_dtor].

(** stdin, never used by the program: its image values (lock -1; rpos = rend; wpos = wbase) *)
Definition stdin_cellsA : list cell :=
  [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 AddrAU.f___stdio_close); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 AddrAU.f___stdio_read); C8 z64; C8 (Z_to_bv 64 AddrAU.f___stdio_seek);
   C8 (Z_to_bv 64 (addr! (AddrAU.d_stdin__buf + 8))); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)].

(** an image range inside RELRO is the ROM's: the GOT and .fini_array reads *)
Lemma image_bytes_nthA : forall segs n A bs, image_bytes segs A n = Some bs ->
  forall i, (i < n)%nat -> seg_rom segs (wa (A + Z.of_nat i)) = nth_error bs i.
Proof.
  intros segs. induction n as [|n IH]; intros A bs H i Hi; [lia|].
  cbn in H. destruct (seg_rom segs (wa A)) as [b|] eqn:E; [|discriminate].
  destruct (image_bytes segs (A + 1) n) as [bs'|] eqn:E2; [|discriminate].
  injection H as <-. destruct i as [|i].
  - cbn. rewrite Z.add_0_r. exact E.
  - cbn [nth_error]. replace (A + Z.of_nat (S i)) with (A + 1 + Z.of_nat i) by lia. apply IH; [exact E2| lia].
Qed.

Lemma ro_cells_relroA : forall (m : mem) A cs, DeflPremA.relro_noneA m ->
  ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
  option_map (map bv_unsigned) (image_bytes psegs A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
  ro_cells psegs m A cs.
Proof.
  intros m A cs HR HLO HHI WF HIMG.
  destruct (image_bytes psegs A (cells_size cs)) as [ibs|] eqn:EI; [|discriminate].
  cbn in HIMG. injection HIMG as HM.
  assert (INJ : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2).
  { induction l1 as [|x l1 IH]; intros [|y l2]; cbn; intros E; try discriminate; [reflexivity|].
    injection E as E1 E2. f_equal; [apply bv_eq; exact E1| apply IH; exact E2]. }
  apply INJ in HM. subst ibs.
  pose proof (cells_bytes_length cs WF) as LEN.
  unfold DeflPremA.relro_noneA in HR. unfold ABase.ARELRO_LO, ABase.ARELRO_HI in *.
  unfold ro_cells, cells_at, bytes_at. split; [exact WF|]. split; [lia|]. split; [rewrite LEN; lia|].
  intros i Hi. rewrite LEN in Hi. unfold mrd.
  rewrite (HR (A + Z.of_nat i)) by lia.
  exact (image_bytes_nthA psegs _ _ _ EI i Hi).
Qed.

(** the RELRO cells exit reads *)
Definition fini_arrA : list cell :=
  map (fun a => C8 (Z_to_bv 64 a)) (EX_DTORS ++ [AddrAU.f___do_fini]).

Section Relro. Context {rc : runConstT}.
  Lemma exit_relroA : forall m, DeflPremA.relro_noneA m ->
    ro_cells psegs m AddrAU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrAU.d__ZL7preinit); C8 (Z_to_bv 64 AddrAU.sec_fini_array_lo)]
    /\ ro_cells psegs m AddrAU.sec_fini_array_lo fini_arrA
    /\ ro_cells psegs m AddrAU.a___do_fini_1 [C8 (Z_to_bv 64 AddrAU.f___cxa_finalize); C8 z64]
    /\ ro_cells psegs m AddrAU.a_dsl__asan__module_dtor_1 [C8 (Z_to_bv 64 EX_GLOBALS); C8 (Z_to_bv 64 (EX_GLOBALS + 64 * EX_NGLOBALS))].
Proof.
  intros m HR.
  assert (K : forall A cs, ABase.ARELRO_LO <= A -> A + Z.of_nat (cells_size cs) <= ABase.ARELRO_HI -> cells_wf cs ->
      option_map (map bv_unsigned) (image_bytes psegs A (cells_size cs)) = Some (map bv_unsigned (cells_bytes cs)) ->
      ro_cells psegs m A cs) by (intros A cs H1 H2 H3 H4; exact (ro_cells_relroA m A cs HR H1 H2 H3 H4)).
  split; [|split; [|split]]; apply K;
    first [vm_compute; reflexivity | vm_compute; exact I | vm_compute; congruence | cbn; repeat constructor].
Qed.
End Relro.

(** the builtin atexit list: one entry, call(__sanitizer_cov_dump) *)
Definition atx_cellsA (m : mem) : Prop :=
  rw_cells psegs m AddrAU.d_finished_atexit [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m (addr! (AddrAU.d_finished_atexit + 4)) [C4 z64]
  /\ rw_cells psegs m (addr! (AddrAU.d_finished_atexit + 8)) [C4 (Z_to_bv 64 1)]
  /\ rw_cells psegs m (addr! (AddrAU.d_finished_atexit + 16))
       [C8 (Z_to_bv 64 (addr! (AddrAU.d_finished_atexit + 24))); C8 z64; C8 (Z_to_bv 64 AddrAU.f_call)]
  /\ rw_cells psegs m (addr! (AddrAU.d_finished_atexit + 288)) [C8 (Z_to_bv 64 AddrAU.f___sanitizer_cov_dump)].

(* ------------------------------------------------------------------- *)
(** ** __funcs_on_exit                                                  *)
(* ------------------------------------------------------------------- *)
Definition foe_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (EX_ATX, EX_ATX + 24)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp).

Section Foe. Context {rc : runConstT}.
  Lemma funcs_on_exitA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 48 -> AddrAU.img_hi <= lo ->
    atx_cellsA m -> rw_cells psegs m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] -> rw_cells psegs m EX_COV [C1 (Z_to_bv 8 0)] ->
    mem_inv psegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    evtF psegs RNG (foe_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f___funcs_on_exit) fc None m (seg_rom psegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    ST LO LOLO ATX NL COV MI FSTK FIMG.
  destruct ATX as (A1 & A2 & A3 & A4 & A5).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (EX_ATX, EX_ATX + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  xstep. carve_frame 48%nat ST.
  steps_to (AddrAU.f___funcs_on_exit + 0x2c).
  steps_to (AddrAU.f___funcs_on_exit + 0x74).
  steps_to (AddrAU.f___funcs_on_exit + 0x80).
  steps_to (AddrAU.f___funcs_on_exit + 0x88).
  steps_to (AddrAU.f___funcs_on_exit + 0xc4).
  release_frame FR ST (bv_unsigned sp).
  xstep. xstep. xstep. xstep.
  finish.
Qed.
End Foe.

(** a callee's return: the callee-saved registers kept, the writes inside [W], the stack from [lo] kept *)
Definition ret_postA (W : list (Z * Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
    (fc : bv 32) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).

(* ------------------------------------------------------------------- *)
(** ** __do_fini: __finalized := 1; __cxa_finalize(__dso_handle) = ret; no __deregister_frame_info *)
(* ------------------------------------------------------------------- *)
Section DoFini. Context {rc : runConstT}.
  Lemma do_finiA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (dso : word),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> AddrAU.img_hi <= lo ->
    rw_cells psegs m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegs m EX_DSO [C8 dso] ->
    DeflPremA.relro_noneA m -> mem_inv psegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    evtF psegs RNG
      (ret_postA [(bv_unsigned sp - 16, bv_unsigned sp); (EX_FIN, EX_FIN + 1)]
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f___do_fini) fc None m (seg_rom psegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo dso
    ST LO LOLO FIN DSO HR MI FSTK FIMG.
  destruct (exit_relroA m HR) as (_ & _ & GD & _).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (EX_FIN, EX_FIN + 1)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___do_fini + 0x8c).
  release_frame FR ST (bv_unsigned sp). xstep.
  finish.
Qed.
End DoFini.

(* ------------------------------------------------------------------- *)
(** ** a module dtor once the globals are unregistered: the flag is 0, so __asan_unregister_elf_globals returns *)
(* ------------------------------------------------------------------- *)
Section DtorEarly. Context {rc : runConstT}.
  (** r2 (         ): the statement for one dtor (dtor_earlyA's body after [In D EX_DTORS]) and one lemma per dtor,
      so that no single Qed checks all eleven walks *)
  Definition dtor_early_stmtA (D : Z) : Prop :=
      forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> AddrAU.img_hi <= lo ->
      rw_cells psegs m EX_GREG [C8 z64] -> DeflPremA.relro_noneA m -> mem_inv psegs m ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      evtF psegs RNG
        (ret_postA [(bv_unsigned sp - 32, bv_unsigned sp)] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 D) fc None m (seg_rom psegs)).
  Lemma dtor_early_dslA : dtor_early_stmtA AddrAU.f_dsl__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_compressA : dtor_early_stmtA AddrAU.f_compress__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_crc32A : dtor_early_stmtA AddrAU.f_crc32__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_deflateA : dtor_early_stmtA AddrAU.f_deflate__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inflateA : dtor_early_stmtA AddrAU.f_inflate__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_infbackA : dtor_early_stmtA AddrAU.f_infback__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inftreesA : dtor_early_stmtA AddrAU.f_inftrees__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_inffastA : dtor_early_stmtA AddrAU.f_inffast__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_treesA : dtor_early_stmtA AddrAU.f_trees__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_uncomprA : dtor_early_stmtA AddrAU.f_uncompr__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.
  Lemma dtor_early_zutilA : dtor_early_stmtA AddrAU.f_zutil__asan__module_dtor.
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
      ST LO LOLO GREG HR MI FSTK FIMG.
    destruct (exit_relroA m HR) as (_ & _ & _ & GG).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegs m) as WM.
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
    xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
    release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
    release_frame FR ST (bv_unsigned sp). xstep.
    finish.
  Qed.

  Lemma dtor_earlyA : forall D, In D EX_DTORS ->
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 -> AddrAU.img_hi <= lo ->
    rw_cells psegs m EX_GREG [C8 z64] -> DeflPremA.relro_noneA m -> mem_inv psegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    evtF psegs RNG
      (ret_postA [(bv_unsigned sp - 32, bv_unsigned sp)] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 D) fc None m (seg_rom psegs)).
Proof.
  intros D HD. unfold EX_DTORS in HD. cbn [In] in HD.
  destruct HD as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]].
  - exact dtor_early_dslA.
  - exact dtor_early_compressA.
  - exact dtor_early_crc32A.
  - exact dtor_early_deflateA.
  - exact dtor_early_inflateA.
  - exact dtor_early_infbackA.
  - exact dtor_early_inftreesA.
  - exact dtor_early_inffastA.
  - exact dtor_early_treesA.
  - exact dtor_early_uncomprA.
  - exact dtor_early_zutilA.
Qed.
End DtorEarly.

(* ------------------------------------------------------------------- *)
(** ** __asan_unregister_globals(asan_globals, 171): the statement, a Section hypothesis below (stage (2) walks it) *)
(* ------------------------------------------------------------------- *)
(** its stack, and what it writes besides: the image's shadow (every global's, and the descriptors'), the four ODR
    indicator bytes (_dist_code, _length_code, z_errmsg, fa_n: [a1115] .. [a1115]) and mu_for_globals with the
    semaphore after it ([a1115]) *)
Notation UNREG_DEPTH := 1024%Z (only parsing).
(** r2: the image's shadow, computed from the layout names (literals for lia, none in the text) *)
Notation IMGSH_LO := (addr! (shadow_of AddrAU.img_lo)) (only parsing).
Notation IMGSH_HI := (addr! (shadow_of AddrAU.img_hi)) (only parsing).
Notation UW_A := [(IMGSH_LO, IMGSH_HI); (AddrAU.d___odr_asan_gen_fa_n, AddrAU.d_tramp_ext); (AddrAU.d__ZN6__asanL14mu_for_globalsE, AddrAU.d__ZZN6__asanL14DynInitGlobalsEvE11placeholder)]%Z (only parsing).

Lemma UW_A_shadow : shadow_of AddrAU.img_lo = IMGSH_LO /\ shadow_of AddrAU.img_hi = IMGSH_HI.
Proof.
  split; vm_compute; reflexivity.
Qed.

(** the return of a callee that may use the float registers (the ASan runtime): F and fcsr are not kept *)
Definition ret_postFA (W : list (Z * Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).
(** the same, with one cell the callee leaves behind *)
Definition ret_postFCA (W : list (Z * Z)) (A : Z) (cs : list cell)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (ret_pc ra) fc' None m' (seg_rom psegs)
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ rw_cells psegs m' A cs.

Section UnregStmt. Context {rc : runConstT}.
  (** UPRE: the runtime cells it reads (its flags, the globals list, mu_for_globals, the shadow mapping): stage (2)
      names them *)
  Definition unreg_stmtA (UPRE : mem -> Prop) : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
      UPRE m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
      stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
      bv_unsigned sp <= 2 ^ 47 -> mem_inv psegs m -> DeflPremA.relro_noneA m ->
      tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 EX_GLOBALS -> a1 = Z_to_bv 64 EX_NGLOBALS ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
      evtF psegs RNG
        (ret_postFA ((bv_unsigned sp - UNREG_DEPTH, bv_unsigned sp) :: UW_A)
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f___asan_unregister_globals) fc None m (seg_rom psegs)).
End UnregStmt.

(* ------------------------------------------------------------------- *)
(** ** __stdio_exit: the statement, a Section hypothesis below (U's DU/Exit.v leaves stdio_exit_spec OPEN too).
       s16's differs from U's in one place: __stdin_used is the real stdin FILE (not a dummy 0), which it reads
       and leaves alone (lock -1, wpos = wbase, rpos = rend) *)
(* ------------------------------------------------------------------- *)
Definition stdio_exit_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) (s : PStateA) : unit -> PStateA -> footprint -> machine_state -> Prop :=
  fun _ s' _ ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (so' : stdout_st) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
    /\ s' = set_so_psa so' s /\ stdout_file m' so' /\ so_buf so' = [] /\ stderr_file m'.

Section StdioStmt. Context {rc : runConstT}.
  Definition stdio_exit_stmtA : Prop :=
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (s : PStateA) (guard : word),
      stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 160 -> HIGHMEM_LO <= lo -> bv_unsigned sp < 2 ^ 47 ->
      rw_cells psegs m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] -> rw_cells psegs m EX_OFL [C8 z64] ->
      rw_cells psegs m EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)] -> rw_cells psegs m RSTDIN_A stdin_cellsA ->
      rw_cells psegs m EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)] ->
      rw_cells psegs m EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)] ->
      stdout_file m (psa_so s) -> stderr_file m ->
      DeflPremA.relro_noneA m -> rw_cells psegs m ssp_guard [C8 guard] ->
      mem_inv psegs m -> tp = Z_to_bv 64 RATP_A ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      implMDA RNG (stdout_exit_flush psa_so set_so_psa) s
        (stdio_exit_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m s)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAU.f___stdio_exit) fc None m (seg_rom psegs)).
End StdioStmt.

(* ------------------------------------------------------------------- *)
(** ** the exit path's cells: what an arm must carry so that a refusal can exit (ArmStmtA's [exit_kitA] Variable,
       with the runtime cells UPRE below) *)
(* ------------------------------------------------------------------- *)
Definition exit_cellsA (m : mem) : Prop :=
  (exists t, 0 < t < 2 ^ 31 /\ rw_cells psegs m EX_TID [C4 (Z_to_bv 64 t)])   (* r3: what exit's walk needs (tid <> 0, sign-extends to itself); the start-up gives t <=         *)
  /\ rw_cells psegs m EX_LOCK [C4 z64] /\ rw_cells psegs m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)]
  /\ atx_cellsA m /\ rw_cells psegs m EX_COV [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m EX_FIN [C1 (Z_to_bv 8 0)] /\ (exists dso, rw_cells psegs m EX_DSO [C8 dso])
  /\ rw_cells psegs m EX_GREG [C8 (Z_to_bv 64 1)]
  /\ rw_cells psegs m EX_OFL [C8 z64]
  /\ rw_cells psegs m EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)] /\ rw_cells psegs m RSTDIN_A stdin_cellsA
  /\ rw_cells psegs m EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells psegs m EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)]
  /\ stderr_file m
  /\ (exists guard, rw_cells psegs m ssp_guard [C8 guard]).

(** the bytes they cover *)
Definition exit_cell_addrA (a : Z) : Prop :=
  (EX_TID <= a < EX_TID + 4) \/ (EX_LOCK <= a < EX_LOCK + 4) \/ (EX_NEEDLOCKS <= a < EX_NEEDLOCKS + 1)
  \/ (EX_ATX <= a < EX_ATX + 40) \/ (EX_ATX + 288 <= a < EX_ATX + 296) \/ (EX_COV <= a < EX_COV + 1)
  \/ (EX_FIN <= a < EX_FIN + 1) \/ (EX_DSO <= a < EX_DSO + 8) \/ (EX_GREG <= a < EX_GREG + 8)
  \/ (EX_OFL <= a < EX_OFL + 8) \/ (EX_STDIN_USED <= a < EX_STDIN_USED + 8) \/ (RSTDIN_A <= a < RSTDIN_A + 144)
  \/ (EX_STDOUT_USED <= a < EX_STDOUT_USED + 8) \/ (EX_STDERR_USED <= a < EX_STDERR_USED + 8)
  \/ (RSTDERR <= a < RSTDERR + 232) \/ (ssp_guard <= a < ssp_guard + 8).

(** the frame law, in DrvAgree's magree form (what presFA / munch + wmono give through magree_of_munch) *)
Lemma exit_cellsA_frame : forall (m m' : mem), exit_cellsA m -> DrvAgree.magree psegs exit_cell_addrA m m' ->
  exit_cellsA m'.
Proof.
Local Ltac tr AG H :=
    eapply (DrvAgree.rw_cells_magree psegs _ _ _ _ _ AG H); intros a Ha;
    cbn [cells_size csize Nat.add file_cells stdin_cellsA] in Ha;
    unfold exit_cell_addrA, ssp_guard in *; lia.
  intros m m' (T & L & NL & ATX & COV & FIN & DSO & GREG & OFL & SIU & SIN & SOU & SEU & SEF & GU) AG.
  destruct T as (t & Ht & HT). destruct DSO as (dso & HD). destruct GU as (g & HG).
  destruct ATX as (A1 & A2 & A3 & A4 & A5). destruct SEF as (fl & md & e & we & tl & SE).
  unfold exit_cellsA, atx_cellsA, stderr_file.
  split; [exists t; split; [exact Ht| tr AG HT]|].
  split; [tr AG L|]. split; [tr AG NL|].
  split; [split; [tr AG A1|]; split; [tr AG A2|]; split; [tr AG A3|]; split; [tr AG A4| tr AG A5]|].
  split; [tr AG COV|]. split; [tr AG FIN|]. split; [exists dso; tr AG HD|]. split; [tr AG GREG|].
  split; [tr AG OFL|]. split; [tr AG SIU|]. split; [tr AG SIN|]. split; [tr AG SOU|]. split; [tr AG SEU|].
  split; [exists fl, md, e, we, tl; tr AG SE| exists g; tr AG HG].
Qed.

Lemma magree_weakenA : forall (P Q : Z -> Prop) (m m' : mem),
  DrvAgree.magree psegs P m m' -> (forall a, Q a -> P a) -> DrvAgree.magree psegs Q m m'.
Proof.
  intros P Q m m' H HQP a Ha HQ. exact (H a Ha (HQP a HQ)).
Qed.

Lemma relro_keepA : forall W (m m' : mem), DeflPremA.relro_noneA m -> munch W m m' ->
  (forall i, ABase.ARELRO_LO <= i < ABase.ARELRO_HI -> outside W i) -> DeflPremA.relro_noneA m'.
Proof.
  intros W m m' HR MU HO. unfold DeflPremA.relro_noneA in *. intros i Hi.
  assert (R : 0 <= i < 2 ^ 64) by (unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; lia).
  rewrite (MU (wa i)); [exact (HR i Hi)|].
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa_unsigned by exact R. exact (HO i Hi).
Qed.

(** exit's stack: its 16, __libc_exit_fini's 32, a dtor's 16 + __asan_unregister_elf_globals' 16, then the runtime's *)
Notation EXIT_DEPTH := 1104%Z (only parsing).

(** at __stdio_exit's entry, from exit: ra = exit + 0x6c, s0 = code, exit's frame of 16 open *)
Definition exit_prefix_postA (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo code : Z) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 EX_RET) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 code) s1
                  a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F' (Z_to_bv 64 AddrAU.f___stdio_exit) fc' None m' (seg_rom psegs)
    /\ munch ((bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp) :: (EX_LOCK, EX_LOCK + 4) :: (EX_ATX, EX_ATX + 24)
              :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8) :: UW_A) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp + -16).

(** a silent prefix before a side-2 action (implF_evtF at the implMDA level: no unfolding of the action) *)
Section Prefix. Context {rc : runConstT}.
  Lemma implMDA_prefixA : forall {A} RNG (c : Monad.M PStateA A) (s : PStateA)
      (Q : A -> PStateA -> footprint -> machine_state -> Prop) (P : machine_state -> Prop) ms,
    evtF psegs RNG P ms -> (forall ms', P ms' -> implMDA RNG c s Q ms') -> implMDA RNG c s Q ms.
Proof.
  intros A RNG c s Q P ms H K. unfold implMDA in *. eapply ITreeAU2.implF_evtF; [exact H|].
  intros ms' HP. exact (K ms' HP).
Qed.
End Prefix.

(** RELRO still unwritten at the current memory, from the start's [HR] and the cumulative write set [MU] *)
Ltac relro_at HR MU :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    let H := fresh "HRc" in
    assert (H : DeflPremA.relro_noneA mc)
      by (eapply relro_keepA; [exact HR| exact MU| intros i Hi; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi;
                                cbn [outside]; repeat split; try exact I; lia])
  end.

(** r2: the addresses of ABase.artcells' cells, apart from what exit writes before the unregistering (__finalized
    [a1115] and the dtor flag [a1115] lie between the two image ranges) *)
Definition art_addrA (a : Z) : Prop :=
  (addr! (AddrAU.sec_got_lo + 0x40) <= a < AddrAU.d____asan_globals_registered)
  \/ (addr! (AddrAU.d__ZN6__asanL8instanceE + 0xe28) <= a < addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0x100))
  (* AU (           ): the RELRO page's shadow block of AU ABase.artcells sits at the RELRO segment's shadow
     (ASHOFF + seg2_lo / 8); the ASan twin's block is at shadow (configuration_table - 92 * 8) *)
  \/ (addr! (shadow_of AddrAU.seg2_lo) <= a < addr! (shadow_of AddrAU.seg2_lo + 1024)).

Lemma artcells_magreeA : forall (m m' : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  DrvAgree.magree psegs art_addrA m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m'.
Proof.
  intros m m' HA AG. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  Local Ltac artT AG := (eapply (DrvAgree.rw_cells_magree _ _ _ _ _ _ AG); [eassumption|]);
    intros a Ha; cbn [cells_size csize Nat.add] in Ha; unfold art_addrA; lia.
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|].
  split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. split; [artT AG|]. artT AG.
Qed.

Lemma artcells_keepA : forall W (m m' : mem), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m -> munch W m m' -> wmono psegs m m' ->
  (forall x, art_addrA x -> outside W x) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m'.
Proof.
  intros W m m' HA MU WM HO. apply (artcells_magreeA m m' HA).
  intros a Ha HP. exact (DrvAgree.magree_of_munch psegs W m m' MU WM a Ha (HO a HP)).
Qed.

Section FiniA.
  Context {rc : runConstT}.
  Variable UPRE : mem -> Prop.
  Variable UADDR : Z -> Prop.
  (** UPRE's cells lie in the image or the image's shadow (r1: UPRE_A carries the shadow's writability), apart from
      what exit writes before the unregistering (exit_lock, the atexit head, __finalized) *)
  Hypothesis UADDR_ok : forall a, UADDR a ->
    (AddrAU.img_lo <= a < AddrAU.img_hi \/ IMGSH_LO <= a < IMGSH_HI)
    /\ ~ (EX_LOCK <= a < EX_LOCK + 4) /\ ~ (EX_ATX <= a < EX_ATX + 24) /\ ~ (EX_FIN <= a < EX_FIN + 1).
  Hypothesis UPRE_frame : forall m m', UPRE m -> DrvAgree.magree psegs UADDR m m' -> UPRE m'.
  Hypothesis UNREG : unreg_stmtA UPRE.

  (** UPRE across writes that miss its cells *)
  Lemma upre_keepA : forall W (m m' : mem), UPRE m -> munch W m m' -> wmono psegs m m' ->
    (forall x, (AddrAU.img_lo <= x < AddrAU.img_hi \/ IMGSH_LO <= x < IMGSH_HI) ->
               ~ (EX_LOCK <= x < EX_LOCK + 4) -> ~ (EX_ATX <= x < EX_ATX + 24) ->
               ~ (EX_FIN <= x < EX_FIN + 1) -> outside W x) ->
    UPRE m'.
Proof.
  intros W m m' HU MU WM HO. apply (UPRE_frame m m' HU).
  intros a Ha HA. destruct (UADDR_ok a HA) as (R & N1 & N2 & N3).
  exact (DrvAgree.magree_of_munch psegs W m m' MU WM a Ha (HO a R N1 N2 N3)).
Qed.
  Lemma upre_stackA : forall (m m' : mem) a b, UPRE m -> munch [(a, b)] m m' -> wmono psegs m m' ->
    IMGSH_HI <= a -> UPRE m'.
Proof.
  intros m m' a b HU MU WM Ha. eapply upre_keepA; [exact HU| exact MU| exact WM|].
  intros x R _ _ _. cbn [outside]. split; [lia| exact I].
Qed.

  (** the first module dtor run ([a1115], the last .fini_array entry before __do_fini): the flag is 1, so all 171
      globals are unregistered, then the flag is cleared *)
  Lemma dtor_firstA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    UPRE m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 32 - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegs m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegs m ->
    tp = Z_to_bv 64 RATP_A ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG
      (ret_postFCA ((bv_unsigned sp - 32 - UNREG_DEPTH, bv_unsigned sp) :: (EX_GREG, EX_GREG + 8) :: UW_A)
                   EX_GREG [C8 z64] ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f_zutil__asan__module_dtor) fc None m (seg_rom psegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    HU HA ST LO HLO SPH GREG HR MI HTP FSTK FIMG FSH.
  destruct (exit_relroA m HR) as (_ & _ & _ & GG).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  unfold HIGHMEM_LO in HLO.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_elf_globals + 0).
  xstep. carve_frame 16%nat ST. steps_to (AddrAU.f___asan_unregister_globals + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_stackA; [exact HU| exact MU| exact WM| lia]);
    assert (HAc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells mc)
      by (eapply artcells_keepA; [exact HA| exact MU| exact WM| intros x Hx; unfold art_addrA in Hx; cbn [outside]; split; [lia| exact I]]);
    assert (HRc : DeflPremA.relro_noneA mc)
      by (eapply relro_keepA; [exact HR| exact MU| intros i Hi; unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; split; [lia| exact I]])
  end.
  clear HU HA HR.
  apply (munch_weaken _ ((bv_unsigned sp - 32 - UNREG_DEPTH, bv_unsigned sp) :: (EX_GREG, EX_GREG + 8) :: UW_A)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros x (H1 & _). split; [lia| exact I]. }
  call_sp (UNREG _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: try solve [exact HUc | exact HAc | exact HRc | exact HTP | assumption | reflexivity | lia
                 | unfold HIGHMEM_LO; lia | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end].
  1: match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
  try clear ST. lazymatch goal with H : stk psegs _ lo _ |- _ => rename H into ST end.
  steps_to (AddrAU.f___asan_unregister_elf_globals + 0x48).
  release_frame FR0 ST (bv_unsigned sp - 16). xstep. xstep. xstep.
  release_frame FR ST (bv_unsigned sp). xstep.
  finish.
Qed.

  (** __libc_exit_fini: .fini_array from the last entry to the first: __do_fini, the first dtor (unregisters), ten
      dtors that return at the flag; then _fini (ret) *)
  Lemma libc_exit_finiA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (dso : word),
    UPRE m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 - UNREG_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegs m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegs m EX_DSO [C8 dso] ->
    rw_cells psegs m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegs m ->
    tp = Z_to_bv 64 RATP_A ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG
      (ret_postFA ((bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp) :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8)
                    :: UW_A)
                  ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f___libc_exit_fini) fc None m (seg_rom psegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo dso
    HU HA ST LO HLO SPH FIN DSO GREG HR MI HTP FSTK FIMG FSH.
  destruct (exit_relroA m HR) as (GE & GF & _ & _).
  unfold fini_arrA, EX_DTORS in GF. cbn [map app] in GF.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  pose proof (munch_refl [(bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp); (EX_FIN, EX_FIN + 1)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  Local Ltac relro_now HR MU := eapply relro_keepA; [exact HR| exact MU| intros i Hi;
    unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia].
  Local Ltac closers HR MU := try solve [assumption | reflexivity | lia | unfold HIGHMEM_LO; lia
    | lazymatch goal with |- @eq _ _ _ => vm_compute; reflexivity end
    | lazymatch goal with |- DeflPremA.relro_noneA _ => relro_now HR MU end].
  Local Ltac at_call := match goal with |- evtF _ _ _ _ => idtac | |- ?G => fail 100 "UNSOLVED-PREMISE" G end.
  Local Ltac st_again ST := try clear ST; lazymatch goal with H : stk psegs _ _ _ |- _ => rename H into ST end.
  xstep. carve_frame 32%nat ST. steps_to (AddrAU.f___do_fini + 0).
  (* .fini_array[11] = __do_fini *)
  call_sp (do_finiA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo dso). all: closers HR MU. 1: at_call. st_again ST.
  (* .fini_array[10] = zutil's dtor: the flag is 1, so it unregisters; first the runtime cells at this memory *)
  steps_to (AddrAU.f_zutil__asan__module_dtor + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_keepA; [exact HU| exact MU| exact WM|
      intros xq Rx N1 N2 N3; cbn [outside]; repeat split; try exact I; lia]);
    assert (HAc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells mc)
      by (eapply artcells_keepA; [exact HA| exact MU| exact WM| intros xq Hx; unfold art_addrA in Hx; cbn [outside];
          repeat split; try exact I; lia])
  end.
  apply (munch_weaken _ ((bv_unsigned sp - 64 - UNREG_DEPTH, bv_unsigned sp) :: (EX_FIN, EX_FIN + 1)
                          :: (EX_GREG, EX_GREG + 8) :: UW_A)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros xq (H1 & H2 & _). repeat split; try exact I; lia. }
  call_sp (dtor_firstA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo). all: try solve [exact HUc | exact HAc]. all: closers HR MU. 1: at_call. st_again ST.
  clear HUc HAc.
  (* .fini_array[9] .. [0]: the flag is 0 now, each dtor returns *)
  steps_to (AddrAU.f_uncompr__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_uncompr__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_trees__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_trees__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_inffast__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_inffast__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_inftrees__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_inftrees__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_infback__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_infback__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_inflate__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_inflate__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_deflate__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_deflate__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_crc32__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_crc32__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_compress__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_compress__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  steps_to (AddrAU.f_dsl__asan__module_dtor + 0).
  call_sp (dtor_earlyA AddrAU.f_dsl__asan__module_dtor ltac:(cbn [In EX_DTORS]; tauto) _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo).
  all: closers HR MU. 1: at_call. st_again ST.
  (* the loop ends; epilogue; tail call _fini (ret) *)
  steps_to (AddrAU.f___libc_exit_fini + 0x48).
  release_frame FR ST (bv_unsigned sp). xstep. xstep.
  finish.
Qed.

  (** exit(code) up to __stdio_exit's entry: exit_lock taken, the atexit list run, .fini_array run *)
  Lemma exit_prefixA : forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo code t : Z) (dso : word),
    UPRE m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - EXIT_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    rw_cells psegs m EX_TID [C4 (Z_to_bv 64 t)] -> 0 < t < 2 ^ 31 ->
    rw_cells psegs m EX_LOCK [C4 z64] -> rw_cells psegs m EX_NEEDLOCKS [C1 (Z_to_bv 8 0)] ->
    atx_cellsA m -> rw_cells psegs m EX_COV [C1 (Z_to_bv 8 0)] ->
    rw_cells psegs m EX_FIN [C1 (Z_to_bv 8 0)] -> rw_cells psegs m EX_DSO [C8 dso] ->
    rw_cells psegs m EX_GREG [C8 (Z_to_bv 64 1)] -> DeflPremA.relro_noneA m -> mem_inv psegs m ->
    tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 code ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    evtF psegs RNG (exit_prefix_postA sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo code m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f_exit) fc None m (seg_rom psegs)).
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo code t dso
    HU HA ST LO HLO SPH TID Ht LCK NL ATX COV FIN DSO GREG HR MI HTP HA0 FSTK FIMG FSH.
  subst a0. destruct ATX as (A1 & A2 & A3 & A4 & A5).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  pose proof (munch_refl [(bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp); (EX_LOCK, EX_LOCK + 4); (EX_ATX, EX_ATX + 24)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  rewrite HTP. unfold RATP_A.
  xstep. carve_frame 16%nat ST.
  steps_to (AddrAU.f_exit + 0x20).
  amo_step. xstep. amo_step. xstep.
  assert (SX : sx32 (Z_to_bv 64 t) = Z_to_bv 64 t)
    by (unfold sx32; f_equal; rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia;
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.swrap32_small; lia).
  assert (BT : bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 t) = false)
    by (unfold bv_eqb; rewrite !unsigned_lit by lia; apply Z.eqb_neq; lia).
  rewrite SX.
  steps_to (AddrAU.f_exit + 0x38).
  try (rewrite BT; cbv iota).
  steps_to (AddrAU.f___funcs_on_exit + 0).
  call_sp (funcs_on_exitA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo). all: try solve [unfold atx_cellsA; repeat (split; [assumption|]); assumption]. all: closers HR MU.
  1: at_call. st_again ST.
  steps_to (AddrAU.f___libc_exit_fini + 0).
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HUc : UPRE mc) by (eapply upre_keepA; [exact HU| exact MU| exact WM|
      intros xq Rx N1 N2 N3; cbn [outside]; repeat split; try exact I; lia]);
    assert (HAc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells mc)
      by (eapply artcells_keepA; [exact HA| exact MU| exact WM| intros xq Hx; unfold art_addrA in Hx; cbn [outside];
          repeat split; try exact I; lia])
  end.
  apply (munch_weaken _ ((bv_unsigned sp - EXIT_DEPTH, bv_unsigned sp) :: (EX_LOCK, EX_LOCK + 4) :: (EX_ATX, EX_ATX + 24)
                :: (EX_FIN, EX_FIN + 1) :: (EX_GREG, EX_GREG + 8) :: UW_A)) in MU.
  2:{ unfold sub_fp. cbn [outside]. intros xq (H1 & H2 & H3 & _). repeat split; try exact I; lia. }
  call_sp (libc_exit_finiA _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _  _ _ _ _ _ lo dso). all: try solve [exact HUc | exact HAc]. all: closers HR MU. 1: at_call. st_again ST.
  clear HUc HAc.
  xstep.
  finish.
Qed.

  (** the cells an arm carries for the exit: exit's own and the runtime's UPRE *)
  Definition exit_kitA (m : mem) : Prop := exit_cellsA m /\ UPRE m.

  Lemma exit_kitA_frame : forall (m m' : mem), exit_kitA m ->
    DrvAgree.magree psegs (fun a => exit_cell_addrA a \/ UADDR a) m m' -> exit_kitA m'.
Proof.
  intros m m' [HC HU] AG. split.
  - apply (exit_cellsA_frame m m' HC). eapply magree_weakenA; [exact AG|]. intros a H; left; exact H.
  - apply (UPRE_frame m m' HU). eapply magree_weakenA; [exact AG|]. intros a H; right; exact H.
Qed.

  Hypothesis SEXIT : stdio_exit_stmtA.

  (** exit(code) against the driver's exit model: the stdout flush, then exit_group(code) *)
  Lemma exit_specA : forall RNG (s : PStateA) (Q : Empty_set -> PStateA -> footprint -> machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo code : Z),
    exit_kitA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m -> stdout_file m (psa_so s) -> DeflPremA.relro_noneA m -> mem_inv psegs m ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - EXIT_DEPTH -> HIGHMEM_LO <= lo ->
    bv_unsigned sp <= 2 ^ 47 ->
    tp = Z_to_bv 64 RATP_A -> a0 = Z_to_bv 64 code ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    rng RNG IMGSH_LO (IMGSH_HI - IMGSH_LO) ->
    implMDA RNG (Driver.exit_model (Driver.io_S psa_so set_so_psa) code) s Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAU.f_exit) fc None m (seg_rom psegs)).
Proof.
  intros RNG s Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo code
    KIT HA SOF HR MI ST LO HLO SPH HTP HA0 FSTK FIMG FSH.
  destruct KIT as (EC & HU).
  destruct EC as (TIDx & LCK & NL & ATX & COV & FIN & DSOx & GREG & OFL & SIU & SIN & SOU & SEU & SEF & GU).
  destruct TIDx as (t & Ht & TID). destruct DSOx as (dso & DSO). destruct GU as (g & GG).
  destruct SOF as (flg & md & tl & bb & SO1 & SO2 & SO3 & SO4 & SO5 & SO6).
  destruct SEF as (flg' & md' & ee & we & tl' & SE).
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HLO as HLO'. unfold HIGHMEM_LO in HLO'.
  unfold Driver.exit_model.
  eapply (ImplAKit.implMDA_bind RNG _ _ s
    (fun _ _ _ ms' => exists (sp' gp' tp' x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                             x26 x27 x28 x29 x30 x31 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
       ms' = MS (mkR (Z_to_bv 64 EX_RET) sp' gp' tp' x5 x6 x7 (Z_to_bv 64 code) x9 x10 x11 x12 x13 x14 x15 x16 x17
                     x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                F' (Z_to_bv 64 EX_RET) fc' None m' (seg_rom psegs))).
  - change (Driver.io_exit (Driver.io_S psa_so set_so_psa)) with (stdout_exit_flush psa_so set_so_psa).
    eapply implMDA_prefixA.
    { eapply (exit_prefixA RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m lo code t dso);
        try first [ exact HU | exact HA | exact ST | exact TID | exact Ht | exact LCK | exact NL | exact ATX | exact COV
              | exact FIN | exact DSO | exact GREG | exact HR | exact MI | exact HTP | exact HA0 | exact FSTK | exact FIMG
              | exact FSH | exact HLO | exact SPH | lia ].
      all: match goal with |- ?G => fail 100 "LEFT-PREMISE" G end. }
    intros ms' P. unfold exit_prefix_postA in P.
    destruct P as (y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & F' & fc' & m'
                   & E & MU & WM & MI' & ST').
    subst ms'.
    Local Ltac trc MU WM := eapply rw_cells_transport; [eassumption | exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells stdin_cellsA]; unfold ssp_guard; repeat split; lia].
    assert (NL' : rw_cells psegs m' EX_NEEDLOCKS [C1 (Z_to_bv 8 0)]) by trc MU WM.
    assert (OFL' : rw_cells psegs m' EX_OFL [C8 z64]) by trc MU WM.
    assert (SIU' : rw_cells psegs m' EX_STDIN_USED [C8 (Z_to_bv 64 RSTDIN_A)]) by trc MU WM.
    assert (SIN' : rw_cells psegs m' RSTDIN_A stdin_cellsA) by trc MU WM.
    assert (SOU' : rw_cells psegs m' EX_STDOUT_USED [C8 (Z_to_bv 64 RSTDOUT)]) by trc MU WM.
    assert (SEU' : rw_cells psegs m' EX_STDERR_USED [C8 (Z_to_bv 64 RSTDERR)]) by trc MU WM.
    assert (GG' : rw_cells psegs m' ssp_guard [C8 g]) by trc MU WM.
    assert (SO1' := SO1). assert (SO3' := SO3). assert (SE' := SE).
    eapply rw_cells_transport in SO1'; [| exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells]; repeat split; lia].
    eapply rw_cells_transport in SO3'; [| exact MU | exact WM | cbn [disjoint_from cells_size csize Nat.add]; repeat split; lia].
    eapply rw_cells_transport in SE'; [| exact MU | exact WM |
      cbn [disjoint_from cells_size csize Nat.add file_cells]; repeat split; lia].
    assert (HR' : DeflPremA.relro_noneA m') by (eapply relro_keepA; [exact HR| exact MU| intros i Hi;
      unfold ABase.ARELRO_LO, ABase.ARELRO_HI in Hi; cbn [outside]; repeat split; try exact I; lia]).
    eapply ImplAKit.implMDA_mono.
    + eapply (SEXIT RNG (Z_to_bv 64 EX_RET) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp y5 y6 y7 (Z_to_bv 64 code) s1
                y10 y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 F' fc' m' lo s g).
      all: try rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.unsigned_lit by lia.
      all: try first [ exact ST' | exact NL' | exact OFL' | exact SIU' | exact SIN' | exact SOU' | exact SEU' | exact GG'
                 | exact HR' | exact MI' | exact HTP | exact HLO | exact FIMG | lia
                 | exists flg, md, tl, bb; repeat (split; [assumption|]); assumption
                 | exists flg', md', ee, we, tl'; exact SE'
                 | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| |]; lia ].
      all: match goal with |- ?G => fail 100 "LEFT-SEXIT-PREMISE" G end.
    + intros [] s' RNG' ms' PO. unfold stdio_exit_postA in PO.
      destruct PO as (z5 & z6 & z7 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & so' & m''
                      & E & _).
      subst ms'.
      replace (ret_pc (Z_to_bv 64 EX_RET)) with (Z_to_bv 64 EX_RET) by (symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc_even; [lia| reflexivity]).
      repeat eexists.
  - intros [] s' RNG' ms' PQ.
    destruct PQ as (sp' & gp' & tp' & x5 & x6 & x7 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20
                    & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & F' & fc' & m' & E).
    subst ms'.
    unfold implMDA, msys, enode. cbn [ITreeAU2.implF].
    xstep. xstep. xstep. xstep.
    step_ecall.
    split.
    + cbn. split; [split; [right; reflexivity| reflexivity]| exact I].
    + intros rsp RNG'' _. cbv beta. destruct (dec_exit rsp) as [[]|].
      apply ITreeAU2.implF_ret_unr.
Qed.
End FiniA.
