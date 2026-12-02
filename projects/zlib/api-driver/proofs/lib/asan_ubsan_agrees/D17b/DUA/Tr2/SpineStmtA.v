(* s5 (      ,                 ),            (G2, ORIG_T asan, the ASan ORIGINAL image): Orig/ OWNER EDITION r0, A
   DRAFT, of DslSpec/SpineStmtA (the     's         ): target_run of the ORIGINAL ASan image ([a1115], 6,850
   instructions, dsl_step inlined) as ONE function contract. NOT COMPILED. The statement keeps its SHAPE: every
   premise and every post conjunct of the patched text is here, in the same order (so the caller's moved text,
   main's walk, meets the same list). What differs:
   - the Requires and the qualified names point at the Orig/ twins;
   - A_TR_MALLOC_RAS: the four returns of target_run's own                      calls in the original (dsl_begin's
     scratch blocks: + 0x5d0, + 0x664, + 0x6f8, + 0x790; patched + 0x47c .. + 0x640); A_TR_FREE_RA + 0x63cc
     (`jal __interceptor_trampoline_free` at [a1115]; patched + 0x15c4). The arms' eleven inlined mallocs are NOT
     added here: they are rows of ArmStmtA.ATRACES_A (with and without main's return), which the premise
     atraces_okA L already carries, as arm 22's free is;
   - dsl_zalloc's own row: the literal [a1115] -> [a1115] (dsl_zalloc [a1115] + 0x68; still a function);
   - r1 (          's        of                  , way 2; r0          had A_TR_FRAME 512 over ARM_STACK_A       ):
     A_TR_FRAME STAYS 1024 and ARM_STACK_A STAYS 131072 (the Orig ArmStmtA r3), so TR_STACK_A keeps       , the
     value main's moved texts were proved with. A_TR_KEEP := ARM_STACK_A, 131072: 512 bytes LESS than the patched
     post's       . Reason: under way (A) the arms' allowance is counted from ac_sp F = s1 + 704, which is the
     entry sp or 16 below it, so the arms keep the stack shadow only for ARM_STACK_A below ac_sp F; what
     target_run really needs below its entry sp is 16 + ARM_STACK_A. Main's walk after the call uses no
     stack-shadow fact of the post.
   The header below is the patched text's history; "[a1115], 1,609 instructions" there is the patched image. *)
(* reloc14 e292bfef3eec1913798f3b51190439fb *)
(*         r12 (the release path,                     ;           FIT       ): dtarget_run_stmtA's post gives
   AsanW/AFpZone.fpk L RNG RNG' in place of fp_le (a free's recycle hands secondary chunks' shadows back; ArmStmtA
   r26's posts). r11 FROZEN at its md5 before this edit. *)
(*            ((e) the ASan spine, r11,             r11 = r10 plus one premise of dtarget_run_stmtA, a free fake
   slot of class 2 (ArmStmtA r24,                  (B): every arm takes it; the spine passes it to FL). The caller has
   it as it has class 0's. r10 FROZEN 2458c7ff.
   r10 = r9 with target_run's ra pinned to main + 0x174
   (ArmStmtA r21's arm-2 trace rows are static) and [exit_kitA m'] in dtarget_run_postA (main's tail calls exit;
                ). r9 FROZEN          
   r9 = r8 with glob_shzS one conjunct shorter: the shadow of
   the stdout const (A_STDOUT_CONST, in the RELRO page [[a1115], [a1115]), whose shadow ABase.artcells pins) is no
   longer a glob_shzS fact; the one reader (A_fr_S0) takes it from the heap (GS_SHO, GlobRelroHeapA.stdout_sho_heapA),
   as the arms do (         's        DEFECT item 4 (b),          , window H35). r8 FROZEN          
   r8 = r7 plus one premise of dtarget_run_stmtA, [exit_kitA m]
   (the exit path's cells a refusing arm or the VOP's refusing serializer walks into exit() with; a Section Variable, as
   ArmStmtA's; at the top DUA/Sp/ExitA.exit_kitA, which the driver has from its own context, as on U's SpineStmtU;
            's              ). r7 FROZEN          
   r7 = r6 plus one premise of dtarget_run_stmtA,
   ArmStmtA.atraces_okA L (ArmStmtA r13's last actx_okA conjunct: the unwinder traces the sites record; the top picks L
   to list them;          's H31 item 4). r6 FROZEN d9ec36c5.
   r6 = r5 plus three premises of dtarget_run_stmtA, all the
   caller's at entry: PenvA.penvA_m m (the runtime facts the summary's snprintf / fwrite read, which BaseA carries since
   ArmStmtA r11;       's PenvA), and ArmStmtA r12's free fake-frame slots, one of class 0 and two of class 3, which
   actx_okA asks of every arm call. r5 FROZEN 003c637a.
   r5 AMENDMENT DRAFT,             r5 = r4 with the writable-shadow premise narrowed
   from the whole image to dsl.c's statics [A_DSLC_LO, A_DSLC_HI), the only image range target_run hands to ASan's
   asan_win (dsl_end's ihdr memset,                 's         copy): the heap interface keeps shadow writability only
   on its client image ranges (         's G3,       ), so a caller that has called malloc can show no more.
   r4 FROZEN d830f4e4 = r3 with the post's writable stack shadow over
   A_TR_KEEP as well (r3 FROZEN 7b9bf78c moved only the zero shadow). r3 = r2 with the post's zero stack shadow over
   A_TR_KEEP (512 + ARM_STACK_A) instead of TR_STACK_A: ArmStmtA r7 keeps the shadow zero and writable only for
   ARM_STACK_A below the arm's sp, so the at most 512 bytes of TR_STACK_A below that come back as the callees left
   them. r2 FROZEN
   12762d3b = r1 plus dsl_zalloc's two al_U memberships, which ArmStmtA r7's actx_okA asks at every dsl_step call.
   r1 FROZEN         ; fitted by                   r1 = r0 plus
   the image's shadow writable (asan_win of target_run's memset / memcpy on image globals) and cap mod 8 = 0 (the input
   block holds whole granules, as cli.c's 65536 * 2^k buffer does, so every input byte's shadow is 0)): the ASan twin of
   DslSpec/SpineStmtU: target_run on the set-16 dsl ASan image ([a1115], 1,609 instructions) as one function contract,
   in the footprint form of                       item 1 (a heap-calling action: ImplA.implMDA over a footprint RNG,
   the post at the end's footprint RNG' with fp_le RNG RNG'). The model is DslZlibDA.runD_zlibA RESV (the same driver
   text over the ASan allocator model ModelA.amallocD / afreeD), the state ModelA.PStateA.
   What differs from SpineStmtU:
   - the heap is the allocator interface's AHEAP AI L RNG over the caller's blocks (ablk3 triples, the input buffer
     among them) and the callers' live fake frames LF, instead of RHEAP;
   - fake frames: target_run's own frame comes from __asan_stack_malloc_5 (class 5) and dsl_step's from class 3, so a
     free slot of each (FrameOccA.sm_free, option (A) of the   's        word) is a premise;
   - footprint: the thread stack from the floor to the stack top and its shadow, the stack below the entry sp, the
     image and its shadow, the fake stack (afake_rng); heap blocks bring their own (AMalloc_iface.AI_block). stdout's
     FILE and buffer lie in the image, so the image fact covers them;
   - ASan cells: the runtime cells (RtCellsA.rt_cellsA), the stack shadow below sp zero and writable over the run's
     window, the arms' glob_shzA (a Section Variable, as in ArmStmtA), and the shadow of the image globals target_run
     itself reaches (glob_shzS: dsl.c's statics,    's block, errno, stdout);
   - dsl.c's statics are separate globals with redzones on ASan (dsl_alloc_armed, fa_ready, ihdr, sc_in .. sc_win),
     not U's packed 88-byte block, so dslc_cells0A names each;
   - ASan's unwinder: target_run's s0 is its entry sp, so at its four                      calls (a tail jump to malloc)
     and its free call the unwinder reads target_run's frame record (the caller's s0 and ra) and then stops at the
     caller's s0 (atr_cstop: in cli.c's main, s0 = the input pointer A + 2, misaligned). The recorded trace is
     PC :: ret :: atr_unw (ra, unless the record lies within 16 bytes of the stack top), each in the layout's list;
   - the stack depth: sp + 128 = al_sp0 L (cli.c's main is called with the start-up sp, as in the u2 driver's
     atarget_run_stmtA), which puts target_run's frame under al_top;
   - U's urelro_cells0 is dropped (       's 10-30        rule: ASan read-only bounds stop at sec_rodata_hi).
   The post: U's shape at RNG', the heap back to the entry's blocks, the stack shadow below sp zero again, and
   tr_presA (U's tr_presU with the callers' fake frames and their shadow; the image clause is the allocator
   interface's client ranges aci AI outside alib_w, which is what target_run's own malloc / free calls keep). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
(* Orig/: the image-bound texts through their Orig/ twins; DUA/ModelA is image-free and stays shared *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST: exports DslZlibDA *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

(** dsl.c's statics at target_run's entry, one ASan global each: dsl_alloc_armed = 1 (cli.c's target_alloc_init),
    fa_ready = 0, ihdr = 48 zero bytes, sc_in / sc_out / sc_dict / sc_win = NULL *)
Definition dslc_cells0A (m : mem) : Prop :=
  rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]
  /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)].

(** the shadow of the image globals target_run reaches itself: dsl.c's statics (the two one-byte flags have a partial
    granule),            's block and extension (not instrumented), errno, the [stdout] pointer (target_run checks its
    shadow before the load) and the stdout FILE and buffer *)
Definition glob_shzS (m : mem) : Prop :=
  shz psegs m AddrA.d_dsl_alloc_armed 1 /\ shz psegs m AddrA.d_fa_ready 1 /\ shz0 psegs m AddrA.d_ihdr 48
  /\ shz0 psegs m AddrA.d_sc_in 8 /\ shz0 psegs m AddrA.d_sc_out 8 /\ shz0 psegs m AddrA.d_sc_dict 8
  /\ shz0 psegs m AddrA.d_sc_win 8
  /\ shz0 psegs m PAEF_BLOCK 24 /\ shz0 psegs m PAEF_EXT PAEF_EXT_MAX
  /\ shz0 psegs m RERRNO_A 4
  /\ shz0 psegs m RSTDOUT 232 /\ shz0 psegs m RSTDOUT_BUF 1024.

(** target_run's real frame (512 bytes, 32-aligned: at most 528 below the entry sp) and the 48 bytes of snprintf's
    variadic area, with room; the callees get ARM_STACK_A below that *)
(** Orig/ r1: the original's real frame is 704 bytes above s1 (at most 720 below the entry sp), and under way (A)
    it lies INSIDE the arms' allowance: ARM_STACK_A (131072, the Orig ArmStmtA r3) is counted from ac_sp F =
    s1 + 704, the entry sp or 16 below it. So what target_run needs below its entry sp is 16 + ARM_STACK_A at
    most; A_TR_FRAME stays the patched 1024 and TR_STACK_A the patched       : the caller owes the same bytes *)
Definition A_TR_FRAME : Z := 1024.
Definition TR_STACK_A : Z := A_TR_FRAME + ARM_STACK_A.
(** r3/r4: the part of it whose shadow target_run hands back zero and writable: the real frame (at least 512 bytes
    below the entry sp) and ARM_STACK_A below that, where ArmStmtA's MemInvA keeps the stack shadow so *)
(** Orig/ r1: MemInvA keeps the stack shadow for ARM_STACK_A below ac_sp F, and the at most 16 bytes between
    ac_sp F and the entry sp are never poisoned (presFA keeps their shadow): ARM_STACK_A below the entry sp comes
    back. The VALUE is 131072, 512 less than the patched text's       ; no caller uses it *)
Definition A_TR_KEEP : Z := ARM_STACK_A.

(** the return addresses of target_run's own heap calls: the four                      calls (a tail jump to malloc,
    so malloc returns into target_run) and the free of the     block chain *)
(** Orig/: `jal                     ` at [a1115], [a1115], [a1115], [a1115]; `jal __interceptor_trampoline_free` at
    [a1115] (the arms' eleven inlined mallocs: ArmStmtA.ATRACES_A) *)
Definition A_TR_MALLOC_RAS : list Z :=
  [(addr! (AddrA.f_target_run + 0x5e4)); (addr! (AddrA.f_target_run + 0x67c)); (addr! (AddrA.f_target_run + 0x710));
   (addr! (AddrA.f_target_run + 0x7a8))].
Definition A_TR_FREE_RA : Z := (addr! (AddrA.f_target_run + 0x6148)).

(** what the unwinder records past [PC :: ret] at those calls: the frame record at target_run's s0 (= its entry sp)
    holds the caller's ra, unless the record lies within 16 bytes of the stack top (then the walk stops at once) *)
Definition atr_unw (L : alayout) (sp ra : word) : list Z :=
  if bv_unsigned sp + 16 <? al_top L then [bv_unsigned ra] else [].
(** the walk stops at the caller's s0: not a frame address above target_run's entry sp *)
Definition atr_cstop (L : alayout) (sp s0 : word) : Prop :=
  ~ (bv_unsigned sp < bv_unsigned s0 /\ bv_unsigned s0 < al_top L - 16 /\ bv_unsigned s0 mod 8 = 0).

Section SpineStmtA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the arms' shadow facts of the image globals (ArmStmtA's Section Variable), passed to every arm call *)
  Variable glob_shzA : mem -> Prop.
  (** r8: the exit path's cells (ArmStmtA's Section Variable), which the arms in arm_stmtAx form take *)
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation RUN := (runD_zlibA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** what target_run preserves for its caller: the stack at/above its entry sp, the caller's blocks, the callers'
      fake frames, the shadow of both, and the allocator's client image ranges outside [alib_w] *)
  Definition tr_presA (LB : list ablk3) (LF : list ablock) (SP : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 ->
      ((SP <= a < 2^47) \/ in_ablk3 LB a \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LF a
       \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a /\ ~ alib_w a)
       \/ (exists a', ((SP <= a' < 2^47) \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block LF a')
                      /\ a = shadow_of a')) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

  Definition dtarget_run_postA (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : PStateA) (LB : list ablk3) (LF : list ablock) (AB lo : Z) (m : mem)
      (r : Z * Z) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(status, n) := r in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ 0 <= status <= 3 /\ 0 <= n < 2^31
      /\ mem_inv psegs m' /\ frm0 fc' /\ stk psegs m' lo (bv_unsigned sp)
      /\ rw_cells psegs m' RERRNO_A [C4 errv']
      /\ rauxv_okA m' AB
      /\ tr_presA LB LF (bv_unsigned sp) m m'
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock LB ++ LF) m'
      /\ stdout_file m' (psa_so s')
      /\ aef_cellsN psegs PAEF_BLOCK m' n
      /\ stk_shz0 psegs m' (bv_unsigned sp) A_TR_KEEP /\ stk_shw psegs m' (bv_unsigned sp) A_TR_KEEP
      /\ exit_kitA m'.   (* r10 *)

  Definition dtarget_run_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : PStateA) (LB : list ablk3) (LF : list ablock) (p : aptrA) (A cap Lc : Z) (content : list Z)
           (AB lo : Z) (errv : word) (bitmap : Z),
      (* the heap, the input block, the callers' fake frames and a free slot of classes 5 and 3 *)
      AHEAPa L RNG (psa_m s) (map to_ablock LB ++ LF) m -> In (p, A, cap) LB ->
      (forall b, In b LF -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                               + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 5 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 3 ->
      (* r6: ArmStmtA r12's free slots, one of class 0 and two of class 3 *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 0 ->
      (* r11: ArmStmtA r24's free slot of class 2 *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 2 ->
      sm_free2A L (map to_ablock LB ++ LF) 3 -> ArmStmtA.atraces_okA L -> exit_kitA m ->   (* r8 *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      (* the input, as on U (map (Z_to_bv 8) = Common.DrvAgree.zbytes) *)
      bytes_at psegs m A (map (Z_to_bv 8) content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content ->
      cap mod 8 = 0 ->   (* r1: whole granules (cli.c's buffer is 65536 * 2^k), so every input byte's shadow is 0 *)
      bitmap = hdr_bitmap Lc content ->
      aef_cells0 psegs PAEF_BLOCK PAEF_EXT m bitmap -> dslc_cells0A m ->
      (* the stack, the auxv bound, the start-up depth *)
      rauxv_okA m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - TR_STACK_A ->
      bv_unsigned sp + 128 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_sp0 L ->
      (* cells *)
      rw_cells psegs m RERRNO_A [C4 errv] -> astdout_ptr_cells m ->
      mem_inv psegs m -> frm0 fc ->
      stdout_file m (psa_so s) ->
      (* ASan's cells: the runtime's, the stack shadow below sp, the globals' shadow *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
      stk_shz0 psegs m (bv_unsigned sp) TR_STACK_A -> stk_shw psegs m (bv_unsigned sp) TR_STACK_A ->
      glob_shzA m -> glob_shzS m ->
      shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO) ->   (* r1 / r5: dsl.c's statics' shadow writable (asan_win) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m ->   (* r6: the runtime facts snprintf / fwrite read *)
      (* the footprint: the thread stack and its shadow, the stack below the entry sp, the image and its shadow, the
         fake stack *)
      rng RNG lo (al_top L - lo) -> rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo) ->
      rng RNG lo (bv_unsigned sp - lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      (* ASan's unwinder at target_run's own heap calls (the ruling item) *)
      4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC ->
      bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC ->
      bv_unsigned ra = AddrA.f_main + 0x174 ->   (* r10: main's call; ArmStmtA r21's arm-2 rows end there *)
      atr_cstop L sp s0 ->
      (forall r, In r A_TR_MALLOC_RAS ->
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: r :: atr_unw L sp ra)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      (* r2: dsl_zalloc's malloc traces inside dsl_step (ArmStmtA r7's actx_okA) *)
      (* Orig/: dsl_zalloc ([a1115], still a function: keep, want_def, dsl_cstr and want_inf call it) + 0x68 *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      (* the registers, as on U *)
      tp = wz RATP_A -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz Lc -> a2 = wz (A + 6 + Lc) -> a3 = wz (zlength content - 6 - Lc) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (RUN bitmap (hdr_config Lc content) (hdr_payload Lc content)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG'
               /\ dtarget_run_postA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB LF AB lo m r s' RNG' ms')
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz ptarget_run_entry) fc None m (seg_rom psegs)).
End SpineStmtA.
