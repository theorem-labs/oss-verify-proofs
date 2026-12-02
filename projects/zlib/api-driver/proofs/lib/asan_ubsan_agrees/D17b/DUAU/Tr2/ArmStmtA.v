(* ArmStmtA r5 (                             ;          's /          's want_def gap): the 4th conjunct of actx_okA AND actx_siteA is now ac_sp F + 536 <= ac_ab F (was ac_sp F <= ac_ab F): the arm's slot area [s1, s1 + 536) (s1 = sp by arm_stmtA's premise) lies below the auxv bound, so a slot store (hn at s1 + 504, the arms' own sd zero,504(s1)) keeps MemInvA's rauxv_okA. Same arity (every destruct pattern and actx_okA_site keep working); the spine discharges it from spctx_okA's SPE <= ac_ab F with s1 + 536 <= SPE - 104. Nothing else changed. r4          in attic. *)
(* RE-DESIGN r4 (                             , on             's                 ): pscratchA also carries shz0 + shw over the four real-frame scratch runs (A_SCR1..A_SCR4), so arm_postA hands the join the zero writable shadow that sprivA needs there; the AU code never writes the real frame's shadow (                   ). See the note at pscratchA. No other statement changes. *)
(*                        (api r2         , ASAN+UBSAN pin                     , lps         ):                         ,                
   11-15 ASan+UBSan text D17b/Both/DslSpec/ArmStmtA.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpFrame, USpInv -> DU/Tr2/PSpFrame, PSpInv). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* b6 DRAFT, UNBUILT: both twin of                    (template md5         ); made by                         *)
(* reloc14 100dc32135e6f4d6a832c333d4bf5314 *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*         r26 (the release path,                     ;           FIT       ): the arm / arm_x / arm_xT / kill posts
   give AsanW/AFpZone.fpk (ac_L F) RNG RNG' in place of fp_le: a free's recycle hands secondary chunks' shadows back,
   so the footprint keeps what lies apart from that zone. fpA's ranges are apart from it (the stack above ATOP, the
   image, the fake region and its frames by AMalloc_iface.AI_zone), and heap blocks bring theirs (AI_block). *)
(*           (ASan statement layer, arms, r25             alib_w gains errno's 4 bytes, LAST (unit-d /        
         ,            a denied zcalloc grant stores ENOMEM; U's ulib_w has errno); trrec_okA gains
   `sp + 16 < al_top L /\ sp + 16 <= s0` in front (unit-d         arm 2's uchain steps through dsl_step's record,
   and target_run's record lies above it). r24             arm_stmtAx and arm_stmtAxT take ONE more premise, a free
   class-2 fake slot FrameOccA.sm_free (ac_L F) (ac_fk F) 2, LAST before trrec_okA (                 (B);        
           arms 1 / 2's ZcStmtA.zc_preA); actx_okA unchanged; the lifts unchanged. r23             ATRACES_A gains
   inflateInit_'s state ZALLOC grant through
   uncompress2, four deep traces, APPENDED (unit-d's ZcStmtA r5's UDEPTH - 1 uchain premise; arm 2 hands it from
   ATRACES_A). r22             ATRACES_A gains inflateBackEnd's zfree -> free trace
   [AFREE_PC; f_inflateBackEnd + 0x7c], APPENDED (             , arm 24). r21             ATRACES_A gains the zcalloc grants' six traces and
   uncompress2's eight deep window-grant traces (with and without main's return), APPENDED; NEW trrec_okA /
   arm_stmtAxT (arm_stmtAx with target_run's frame record LAST, for arm 2;                   option (i),       
   tail); and        's        FINAL serializer list: the three serializer statements also take
   `S_A F + 20 <= ac_ab F` and `S_A F + 20 <= al_top (ac_L F)` right after `ac_s1 F = ac_sp F` (S's stores below the
   auxv data that MemInvA's rauxv_okA keeps, and inside the footprint's stack, which fpA covers up to al_top).
   r20             the three serializer statements take `ac_s1 F = ac_sp F`
   (S above the serializer's frame,               ) and S's shadow (shz0 + shw over its 20 bytes) as premises, right
   after S_cells0A (                r19's posts state it and
   dsl_serialize checks it before every S access, so no prover could meet r19 without it). r19             ser_postA keeps S's shadow (shz0 + shw over its 20
   bytes), and the NEW ser_none_stmtA, dsl_serialize's default case for a live slot without a payload (      's
   ASK 2        and ASK 1       , his DUA/Sp/A_fr_V2A text word for word). r18             kill_postA's stack clause bounded at 2^47 (            
         ; AI_free keeps client addresses only below 2^47). r17             actx_siteA gains atraces_okA (ac_L F), LAST
   (                   ; the destructors' frees under kill_stmtA). r16             ATRACES_A gains inflateCopy's failure free, APPENDED
   (              ; arm 23's TRSI). r15             ATRACES_A gains three rows, APPENDED: inflateEnd's two
   zfree frees and inflateReset2's (pc-inflate       ; arms that end or reset an inflate stream). r14             arm_stmtA and arm_stmtAx take ONE more premise, right
   after arm_roomA d: `AMalloc_iface.aresv_ok (ac_L F) RESV`, which zalloc_siteA, the want sites and the copy call
   take and no earlier premise gives (              ); the spine passes it from dtarget_run_stmtA. r13             actx_okA gains ONE conjunct, LAST: atraces_okA (ac_L F),
   the unwinder traces the sites record (ATRACES_A: the zalloc hook's malloc, inflateInit2_'s and deflateEnd's frees);
   an arm hands a site its `In t (al_U ..)` premise with atraces_inA; actx_siteA is unchanged. r12             actx_okA ends in a free class-0 slot and two free class-3 slots
   (sm_free2A;               item 4), so push_sm_freeA gives the note site its two sm_free premises inside an arm;
   arm_stmtA / arm_stmtAx take [arm_roomA d] = arm_room d plus a
   non-empty program, in place of arm_room d (               gap 6); r11 DRAFT,           ; r11, three asks in one round: (1) MemInvAc and MemInvKcA
   end in [PenvA.penvA RNG m] (      's DslSpec/PenvA.v,          the runtime facts the spine's and the arms'
   snprintf / vsnprintf / fwrite read); (2) fpA ends in target_run's class-5 frame and its shadow (               the
   note line at ac_fr + 816); (3) [actx_siteA] (actx_okA without the class-3 sm_free clause, which only dsl_step's
   entry reads) and [push_fkA]: an arm calls its sites at F with dsl_step's own fake frame consed onto ac_fk
   (              ), so kill_stmtA and ser_stmtA take actx_siteA; r10 (          's fit ask       ): MemInvAc and
   MemInvKcA carry [vhull_okA RNG m (V_A F)] as their LAST conjunct (V's 64-byte hull: its shadow writable and in the
   footprint, DUA/Sp/A_hclearA.vhull_ok restated, convertible), which the spine's teardown needs at dsl_hclear and
   which no arm post kept (presFA over winVA keeps nothing of V's shadow); r9 (note sitegaps-0403 G6): actx_okA asks
   ATOP + 4096 <= ac_lo, so the stack the arm invariant names is the stack AI_malloc keeps; r8, the exit form for the spine's machine record
   (          's ASpMach): ADDS arm_stmtAx (arm_stmtA with the ASan exit path's cells exit_kitA, a new Section
   Variable, as its last premise), arm_stmtAx_of, and ser_refuse_stmtA (U's ser_refuse_stmtU over MemInvAc); only these
   mention exit_kitA, so every earlier definition keeps its arity; and aclientA's stack clause is bounded at 2^47, as the
   heap interface's client view is (an arm that calls the allocator cannot keep more); r7, the spine's fit (                 ): scratch_okA's
   four pointers at their own ASan globals sc_in .. sc_win, actx_okA puts V in target_run's fake frame only (option (A))
   and carries sm_free of class 3 over the callers' fake frames and dsl_zalloc's two unwinder traces, and presFA keeps
   the image data in the heap interface's aci (what AI_malloc keeps); r6, the footprint form (          option (A),                      ): arm_stmtA and kill_stmtA in                   over a footprint RNG (as the heap calls and the syscall-making callees are), ser_stmtA in evtF over RNG; the action starts from fpA F RNG (the stack, the image, the fake stack, V, and their shadow); MemInvAc / MemInvKcA take the footprint, and the posts the end's footprint RNG' with fp_le RNG RNG'; ac_RNG leaves actxA; r5: actx_okA also puts V below the auxv bound ac_ab; r4: actx_okA also places V in a client window above the image, and MemInvAc / MemInvKcA carry                       , the runtime cells every callee contract takes (Callee6a r3, CalleeI6a), in place of r2's shbase_ok, uar_on and the flag's .got cell, which it contains; r3: actx_okA takes what dsl_step's entry (A_entryA) needs: sp 32-aligned and below al_top, the fake region and the callers' fake frames in client windows, V in target_run's fake frame or above sp; r2: the heap as the interface AI : AMallocIface, the flag's .got cell, and the stack shadow below sp (stk_shz0 + stk_shw over ARM_STACK_A), found walking dsl_step's entry): the ASan twin of                 's arm statement:
   dsl_step k as a function contract on the dsl ASan image, side 2 of the ASan row (the driver model over the ASan
   allocator model, DslZlibDA.zlib_targetDA).
   What differs from ArmStmtU:
   - the image is DAUImg.psegs, addresses come from DUA/AddrA;
   - target_run reads the use-after-return flag (it is 1, StackA.uar_on), so V lives in target_run's FAKE frame (class
     5, __asan_stack_malloc_5(1120)) or, when that returned 0, in its real-stack fallback: the context carries the frame
     base [ac_fr] and V = ac_fr + 32; dsl_step's call returns to target_run + 0x768;
   - the heap is the ASan heap representation [AHEAPa] (a Section Variable, instantiated with the heap instance) over
     the caller's blocks, the arena's, the library's and the callers' live fake frames, instead of mallocng's RHEAP;
   - the program state is ModelA.PStateA (the ASan allocator's state and the stdout model);
   - ASan premises: the runtime cells (rt_cellsA: shbase_ok, uar_on, ...), V's shadow zero, and [glob_shzA] (the shadow of the image globals the arms touch;
     a Section Variable until the start-up's globals transform is exported as a fact);
   - U's urelro_cells0 is not carried (on ASan the RELRO page holds the .got, which ShadowA.shbase_ok reads).
   Statements only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require PenvA.   (* r11:       's        , qualified only *)
(* RE-DESIGN r1 (           ): the inlined arm's frame record and budget, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad DslRunD BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibDA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
(** a heap block as the arm statements see it: (model pointer, address, size) *)
Local Notation ablk3 := (aptrA * Z * Z)%type.
Definition ab3_addr (b : ablk3) : Z := snd (fst b).
Definition ab3_size (b : ablk3) : Z := snd b.
Definition to_ablock (b : ablk3) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b).

(* ===================================================================== *)
(** ** Image constants (A)                                                *)
(* ===================================================================== *)
(* RE-DESIGN r1 (           ): r2 INLINES dsl_step in target_run, so A_DSL_STEP / A_DSL_STEP_RET (the 11-15 function
   contract's entry and return) have no AU meaning and are removed (              T26.4). An arm is entered at its
   op-table target and leaves at the join: the op table is AddrAU.a_target_run_6 (35 words, index raw mod 28, the
   dispatch's jr at target_run+0x6d0); words 0 .. 27 are the arm entries (                                     ). There is
   no arm-exit instruction in AU: every arm, through the accounting tail target_run+0x35e4 .. +0x3644, reaches the
   join target_run+0x3648 (          ). *)
Definition A_ARM_ENTRIES : list Z :=
  [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x6d4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1378));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1144)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x125c));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xb7c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x18cc));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1acc)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x12d8));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1f6c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xe6c));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1c38)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xab8));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xe00)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a44));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xa4c)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1210));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x9c8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x13e0));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1b70)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x20e8));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1488)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1a04));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1fc4)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x2184));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x1010)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0xfb0));
   (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x21e8)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x8d0))].
Definition A_ARM_ENTRY (k : N) : Z := nth (N.to_nat k) A_ARM_ENTRIES 0.
Definition A_ARM_EXIT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3648)).   (** = the join *)
Definition A_V_OFF         : Z := 480.       (** V = target_run's fake frame + 480 (s10 = s5 + 480 at target_run+0x39c), 648 bytes *)
Definition A_V_SIZE        : Z := 648.
Definition A_DSLC_LO : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_fa_n.
Definition A_DSLC_HI : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_environ.
(** library-writable image statics: dsl.c's statics (with their ASan redzones), the stdout FILE and its buffer;
    r25: and errno (           stores ENOMEM on a denied grant; U's ulib_w has it through ralloc_static) *)
Definition alib_w (a : Z) : Prop :=
  (A_DSLC_LO <= a < A_DSLC_HI) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT + 232) \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT_BUF + 1024)
  \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A + 4).
(** the two cells through which dsl.o reaches the stdout FILE: GOT slot -> [stdout] const -> __stdout_FILE *)
Definition A_GOT_STDOUT : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.a_dsl_vnote_v_4.     (* .got datum         = &stdout *)
Definition A_STDOUT_CONST : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_stdout.
Definition astdout_ptr_cells (m : mem) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A_GOT_STDOUT [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz A_STDOUT_CONST)] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A_STDOUT_CONST [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.RSTDOUT)].
Definition ARM_STACK_A  : Z := 131072.
(** r10: V's 64-byte-aligned hull, its shadow writable and in the footprint (DUA/Sp/A_hclearA's vhull_lo / vhull_hi /
    vhull_ok restated, so that no DUA/Sp file enters the statement layer; the two are convertible): dsl_hclear's
    __asan_memset loads aligned shadow words around V's slot *)
Definition vhullA_lo (vA : Z) : Z := 64 * (vA / 64).
Definition vhullA_hi (vA : Z) : Z := 64 * ((vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE + 63) / 64).
Definition vhull_okA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (vA : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (vhullA_lo vA) (vhullA_hi vA - vhullA_lo vA)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhullA_lo vA))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhullA_hi vA)
        - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhullA_lo vA)).

Section ArmStmtA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj Z.
  Variable zkill_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zkill_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj unit.
  Variable zser_def : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> list Z.
  Variable zser_inf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt -> Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state -> list Z.
  (** the opaque library representation, as ArmStmtU's, over the ASan blocks *)
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> Prop.
  (** the ASan heap representation (the heap instance's predicate) *)
  (** r2: the heap as the allocator INTERFACE (its frame rule AI_frame, block facts AI_block, ...), which every store a
      walk makes needs; the composition instantiates it with the heap instance (AsanW/AInstanceF.AI_of) *)
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the shadow of the image globals the arms touch (dsl.c's statics,    's cells): zero over each variable *)
  Variable glob_shzA : mem -> Prop.

  (** the frame context of target_run, constant across an action *)
  Record actxA : Type := ACTXA {
    ac_sp : Z;          (** sp at target_run's [jal dsl_step] *)
    ac_s1 : Z;          (** target_run's aligned real-frame base (s1); S = ac_s1 + 384; = ac_sp on the fake-frame path *)
    ac_fr : Z;          (** target_run's frame base (its fake frame, or the real-stack fallback); V = ac_fr + 32 *)
    ac_gp : Z;
    ac_buf : ablk3;     (** cli.c's input buffer, read-only for everyone *)
    ac_lb : list ablk3; (** all of the caller's heap blocks ([ac_buf] among them) *)
    ac_fk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock;   (** the callers' live fake frames *)
    ac_pay : Z;
    ac_cfg : Z;
    ac_lo : Z;          (** the stack floor of the run *)
    ac_ab : Z;          (** the auxv bound *)
    ac_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout
  }.
  Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

  Definition scratch_okA (m : mem) (d : DS) (LA : list ablk3) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_in_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = true /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_out_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = true /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_dict_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = true /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_win_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) = true
    /\ exists (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         (* r7: on ASan sc_in .. sc_win are separate globals (U packs them at PDSL_STATICS + 8) *)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_in [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A1 + 16))] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_out [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A2 + 16))]
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A3 + 16))] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_sc_win [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A4 + 16))]
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A1 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8192 j1] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A2 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 16384 j2] /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (A3 + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32768 j3].
  Definition pws (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h c).
  Definition V_A (F : actxA) : Z := ac_fr F + A_V_OFF.

  (** the memory relation at an action boundary, V's cell record [c] exposed *)
  Definition MemInvAc (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m : mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) : Prop :=
    exists (LA LBL : list ablk3) (errv : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (V_A F) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) d c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (pws c) LA LBL
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_cfg F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) <= ac_pay F
      /\ ac_pay F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv] /\ astdout_ptr_cells m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_lo F) (ac_sp F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m (ac_ab F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_sp F) ARM_STACK_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_sp F) ARM_STACK_A
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (V_A F) A_V_SIZE /\ glob_shzA m
      (* r10: V's hull, its shadow writable and in the footprint (the teardown's dsl_hclear) *)
      /\ vhull_okA RNG m (V_A F)
      (* r11: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG m.
  Definition MemInvA (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m : mem) : Prop :=
    exists c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc, MemInvAc F RNG d s m c.

  (** what an action leaves unchanged: the stack at/above sp outside the window [W], the input block, image data outside
      [alib_w]; and the callers' fake frames *)
  Definition aclientA (F : actxA) (W : Z -> Prop) (a : Z) : Prop :=
    (* r8: bounded at 2^47, as the heap interface's client view is (AMalloc_iface.aclient_addr): an arm that calls the
       allocator keeps nothing above the user address space *)
    (ac_sp F <= a < 2^47 /\ ~ W a)
    \/ (exists b, In b (ac_lb F) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a
                  < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b /\ ~ W a)
    (* r7: the image data the heap interface keeps (an arm that calls malloc keeps only aci, AI_malloc's post) *)
    \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI) a
        /\ ~ alib_w a)
    (* r7 (                 ): the shadow of the stack at/above sp and of the callers' fake frames, outside [W]: the
       spine's epilogue and summary read target_run's frame shadow; AI_malloc / AI_free keep exactly this shadow *)
    \/ (exists a', ((ac_sp F <= a' < 2^47)
                    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b <= a'
                                  < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                                    + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b))
                   /\ ~ W a' /\ a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of a').
  Definition presFA (F : actxA) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> aclientA F W a -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Definition winVA (F : actxA) (a : Z) : Prop := V_A F <= a < V_A F + A_V_SIZE.

  (** r12: two distinct free slots of a fake-stack class (FrameOccA.sm_free gives one) *)
  Definition sm_free2A (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (c : Z) : Prop :=
    exists pos1 pos2, 0 <= pos1 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c
      /\ 0 <= pos2 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c /\ pos1 <> pos2
      /\ ~ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_frame L c pos1)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)) LB
      /\ ~ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_frame L c pos2)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)) LB.

  (** r13: the unwinder traces the arms' sites record beyond dsl_zalloc's two (the run's layout L lists every trace the
      run records, and the top picks L): the zalloc hook's malloc (pc-inflate       ); inflateInit2_'s free on a failed
      grant (A_I2_RA_ZF); deflateEnd's five zfree frees, the hook tail-calling free with deflateEnd's s0 = strm + 56,
      outside the stack (                   ,                 ); r15: inflateEnd's two and inflateReset2's zfree
      frees, the same tail-call rule with s0 in the z_stream / the state (pc-inflate       ); r16: inflateCopy's
      failure free, s0 the state copy (              ; deflateCopy's failure path is deflateEnd's frees) *)
  (* b6 DRAFT, both image: every return address below is the both image's.
     - The 26 zlib API rows are seat b5's                   (03b3e2f1): each CONFIRMED on the new guard's both
       binary against the ASan binary (same call, same ordinal, the hook named two ways).
     - The driver rows (dsl_step + 0x1b48, target_run + 0x524, main + 0x174) are b6's                     
       (          my copy of b5's tool on the new guard's binary, CONFIRMED). The ASan text's four window-grant
       rows (through uncompress2_z and the wrappers) are ONE row here (row T2, below at its place); seat b3
       confirmed their four addresses on the binary all the same (                           c3eb25e4).
     - TO BE CONFIRMED AT THE FIRST BUILD (b5 pairs these by callee only, not by argument signature):
       fa_zalloc_hook + 0x5c, deflateCopy + 0x6fc, inflateReset2 + 0x1a0, inflateEnd + 0x138; and deflateCopy's five
       failure frees (+ 0x6c8, 0x6fc, 0x728, 0x754, 0x774) pair only as a group.
     - Each row's SHAPE (where the unwinder's walk stops, which follows s0 at the call) is the ASan row's. It is
       confirmed on the both listing for dsl_zalloc's row (actx_okA: s0 = V + 184,              row    ) and for
       the two inflateInit_ rows at the end (s0 = strm + 80); the other rows' shapes are read by the owner of each
       zlib walk at its first build.
     - TWO ROWS ARE NEW, APPENDED LAST (an OLD / NEW row of             , row T1): the both image's inflateInit_ is a
       function of its own (700 bytes; on ASan it is a tail jump to inflateInit2_) and makes its own hook calls. *)
  Definition ATRACES_A : list (list Z) :=
    [[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_fa_zalloc_hook + 0x5c];
     (* r25 (zlib 1.4;                  , board         s3's restated ASan inflate statements): + 0x2a8 is the zfree on a
        refused windowBits in the 1.4 image (1.3.1: + 0x278) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateInit2_ + 0x1d8];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateEnd + 0x160];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateEnd + 0x1b8];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateEnd + 0x210];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateEnd + 0x268];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateEnd + 0x298];
     (* r15: inflateEnd's two zfree frees (the window, the state) and inflateReset2's (a window of other bits) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateEnd + 0x138];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateEnd + 0x168];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateReset2 + 0x1a0];
     (* r16: inflateCopy's ZFREE(source, copy) when the window allocation fails *)
     (* "IC14 row" (      ,           ; zlib 1.4 ASan image): inflateCopy's ZFREE(source, copy) is `jalr a2` at
        inflateCopy + 0x1e0 (       ), so its return is + 0x1e4; + 0x210 was the 1.3.1 numeral *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateCopy + 0x1f8];
     (* r21: compress2 / compress / uncompress2's zcalloc grants (zcalloc and            tail-call malloc, so the
        trace holds the ZALLOC call's return; the z_stream sits in the call's class-2 fake frame, off the stack, so
        the walk stops at once; unit-d's ZcStmtA MALLOCS) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x1d4];
     (* r24 (zlib 1.4;                  ): the four later ZALLOC returns of deflateInit2_ in the 1.4 ASan image (`jalr
        a3` at + 0x358, 0x3a0, 0x3e8, 0x474; 1.3.1: + 0x360, 0x3a8, 0x3f0, 0x47c), as s3's DUA/Zd/A_diStmt names them *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x368];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x3b0];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x3f8];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateInit2_ + 0x484];
     (* r25 (zlib 1.4): inflateInit2_'s state ZALLOC returns to + 0x13c in the 1.4 image (1.3.1: + 0x138) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateInit2_ + 0x13c];
     (* b6 (both image; row T2 of                ; seat b3's finding, s4's line "may build on it"): the window grant
        of uncompress2 / uncompress. In the both image updatewindow sets s0 = 1 (`li s0,1` at updatewindow + 0xe4,
        both listing l.119883) before its ZALLOC (`jalr a3` at + 0xf0, l.119886, return + 0xf4); zcalloc tail-jumps to
        malloc, and the unwinder's walk stops at once on s0 = 1 (ABase.uchain's stop rule). So the trace HAS TWO
        ENTRIES here, and ONE row stands in place of the ASan text's four (which run on through inflate's record
        and uncompress2_z's to the wrapper's return: uncompress2 + 0x68 or uncompress + 0x48 there). *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_updatewindow + 0xf4];
     (* r22: inflateBackEnd's zfree(opaque, state) (jalr at + 0x78), the hook tail-calling free; s0 = strm + 56 is in
        dsl_step's fake frame, so the walk stops at once (             , arm 24; A_ibeStmt.A_IBE_RA) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBackEnd + 0x84];
     (* r26 (zlib 1.4): 1.3.1's four r23 rows (inflateInit_ + 0x13c through uncompress2) are GONE: at 1.4 inflateInit_
        is a tail jump to inflateInit2_, whose state ZALLOC is the row [AMALLOC_PC; f_inflateInit2_ + 0x13c] above (the
        z_stream is in uncompress2_z's fake frame, so that walk stops at once) *)
     (* r24 (zlib 1.4;                  , board       , s3's A_dcKit2C.dc_frasC): deflateCopy's five failure frees at
        1.4 (it frees what it allocated itself instead of calling deflateEnd), APPENDED. Read off the 1.4 ASan image:
        deflateCopy =        ; `jalr` at + 0x630, + 0x660, + 0x68c, + 0x6bc, + 0x6dc *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy + 0x6c8];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy + 0x6fc];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy + 0x728];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy + 0x754];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateCopy + 0x774];
     (* r25 (zlib 1.4;                  , board       , s3's A_irStmt.airA_fr): the hooked inflateReset frees a window of
        other bits itself, returning to inflateReset + 0x178 (NEW at 1.4), APPENDED *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateReset + 0x198];
     (* ARM22 set (      ,           ; zlib 1.4): inflateSync's own free of the window when wbits = 0 (`jalr a2` at
        inflateSync + 0x5d8, s0 = inflateSync's frame pointer): its record (arm 22's return, dsl_step + 0x1354), then
        dsl_step's (target_run + 0x768), then target_run's, with and without main's return (trrec_okA), APPENDED *)
     (* RETARGET r1 (           ,               T26 / T27): the two deep inflateSync traces through the out-of-line
        dsl_step (dsl_step + 0x1a2c, target_run + 0x524) are DROPPED: r2 inlines dsl_step, and AU inflateSync's s0 at its
        free is strm + 72, not a frame pointer, so its one free trace is the row below (T30) *)
     (* b6 (both image only;              row T1; b5's report through                    ): inflateInit_'s own state
        ZALLOC (`jalr a3` at inflateInit_ + 0x134, both listing l.112919) and its ZFREE of the state when inflateReset2
        refuses (`jalr a2` at + 0x1d0, l.112958). At both calls s0 = strm + 80 (l.112882 `add s0,a0,80`, not written
        again before either call). The z_stream is OFF the thread stack at both of inflateInit_'s callers (row T1a):
        arm 14's is the 112-byte heap block new_stream gets from dsl_zalloc (both listing l.87117-     ), uncompress2_z's
        is in its class-2 fake frame (l.136993-      ); so the walk stops at once, as for inflateInit2_'s rows.
        APPENDED LAST so that no earlier row moves (two texts take the FIRST two rows by place: s4's line). *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateInit_ + 0x138];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateInit_ + 0x1d4];
     (*       's row (          ,                                         ): the both inflateSync's own free of the window is
        entered with no frame pointer in s0, so the walk stops at once: the laid Both.DUA.Zi.A_isyncStmt asks the
        two-entry trace (A_ISYNC_RA_ZF = inflateSync + 0x5c8). APPENDED LAST: no earlier row moves *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateSync + 0x5c8]].
  Definition atraces_okA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) : Prop :=
    Forall (fun t => In t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) ATRACES_A.
  (** one listed trace, for a site's `In t (al_U ..)` premise *)
  Lemma atraces_inA : forall L t, atraces_okA L -> In t ATRACES_A ->
    In t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L).
  Proof. intros L t H I. unfold atraces_okA in H. rewrite Forall_forall in H. exact (H t I). Qed.

  (** r21: target_run's return into main, the one entry of a deep trace above dsl_step's own record *)
  Definition A_MAIN_TR_RA : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_main + 0x174.
  (** r21: target_run's frame record as the unwinder walks it from dsl_step's frame (prev = dsl_step's entry sp,
      frame = target_run's s0, dsl_step's entry s0): main's return, then the stop (main's saved s0 is read_all's
      buffer + 2); no entry at all when that frame sits within 16 bytes of al_top (                 , as
      SpineStmtA.atr_unw). The spine has it from sprivA's saved registers; an arm whose site records a deep trace
      takes it *)
  Definition trrec_okA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (m : mem) (sp s0 : Z) : Prop :=
    (* r25 (unit-d       ): dsl_step's record at sp is a step of the walk, and target_run's at or above sp + 16 *)
    sp + 16 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L /\ sp + 16 <= s0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC sp s0 25%nat
      (if s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L then [A_MAIN_TR_RA] else [])
    (* ARM22 set (      ,           ;     's       ): the same record as a FREE's unwinder walks it (uchain filters
       frames equal to its pc argument, so the malloc chain does not give this one); arm 22's inflateSync frees the
       window from its own frame at zlib 1.4 *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC sp s0 25%nat
      (if s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L then [A_MAIN_TR_RA] else []).

  Definition actx_okA (F : actxA) : Prop :=
    (* r9: the run's floor is a page above ATOP, as AI_malloc asks of the stack it keeps (note sitegaps-0403, G6) *)
    ac_sp F mod 32 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F + 536 <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    (* r3, what dsl_step's entry (DUA/Sp/A_entryA.arm_entryA) takes: sp inside the thread stack (stack_malloc's pre),
       the fake region and the callers' fake frames in the client windows (the heap blocks are, by AI_block), and V in
       target_run's fake frame or on the stack above sp (so EntryKitA.entry_presA keeps it and its shadow) *)
    /\ ac_sp F <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b))
    (* r7: V in target_run's fake frame only (option (A): stack_malloc_5 returns a frame, FrameOccA), so the
       unwinder stops at dsl_zalloc's malloc call (s0 = V + 184 below sp) *)
    /\ (exists c, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ A_V_OFF + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
    (* r7: dsl_step's own class-3 frame has a free slot (A_entryA.arm_entryA), and the traces of dsl_zalloc's malloc *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))
    (* r4: V in a client window above the image (the read helpers DUA/Sp/A_flag .. A_take take it; the spine knows
       where target_run put V) *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (V_A F) A_V_SIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F
    (* r5: V below the auxv bound (on the fallback path V is on the stack above sp; DUA/Sp/A_minvA keeps rauxv_okA) *)
    /\ V_A F + A_V_SIZE <= ac_ab F
    (* r12 (              item 4): the note site's fake frames: a free class-0 slot, and two free class-3 slots
       (dsl_step's entry takes one, an arm's note the other; push_sm_freeA) *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0
    /\ sm_free2A (ac_L F) (ac_fk F) 3
    (* r13: the sites' further unwinder traces (ATRACES_A), LAST so that every `.. & _` pattern keeps working *)
    /\ atraces_okA (ac_L F).

  (** r11: what a site called inside an arm can be given: actx_okA without the class-3 free slot, which only dsl_step's
      entry (A_entryA's stack_malloc_3) reads. An arm calls its sites at [push_fkA F F'blk], so the sites' presFA keeps
      dsl_step's own fake frame among the callers' frames (              ) *)
  Definition actx_siteA (F : actxA) : Prop :=
    ac_sp F mod 32 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F + 536 <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    /\ ac_sp F <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b))
    /\ (exists c, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ A_V_OFF + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize c)
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; (addr! (AddrAU.f_dsl_zalloc + 0x98))] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (V_A F) A_V_SIZE /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= V_A F
    /\ V_A F + A_V_SIZE <= ac_ab F
    (* r17 (                   ): the sites' unwinder traces too, LAST: a destructor's frees (kill_stmtA takes
       actx_siteA) meet aunw's [In [AFREE_PC; ra] (al_U L)] through atraces_inA *)
    /\ atraces_okA (ac_L F).

  Lemma actx_okA_site : forall F, actx_okA F -> actx_siteA F.
  Proof.
    intros F (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & _ & A13 & A14 & A15 & A16 & A17 & _ & _ & AT).
    repeat (split; [assumption|]). exact AT.
  Qed.

  (** the context with one more live fake frame in front of the callers' *)
  Definition push_fkA (F : actxA) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) : actxA :=
    ACTXA (ac_sp F) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (b :: ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
          (ac_ab F) (ac_L F).

  (** dsl_step's entry made the class-3 frame F' (stack_malloc_3's post gives its ablk): the sites' context *)
  Lemma actx_site_pushA : forall F F',
    actx_okA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F' (F' + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3) ->
    actx_siteA (push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 3) F'
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3))).
  Proof.
    intros F F' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & (c & A11 & A11') & _ & A13 & A14 & A15 & A16 & A17
                 & _ & _ & AT) BK.
    unfold actx_siteA, push_fkA, V_A. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
    repeat (split; [assumption|]).
    split; [intros b [<- | Hb]; [exact BK| exact (A10 b Hb)]|].
    split; [exists c; split; [right; exact A11| exact A11']|].
    repeat (split; [assumption|]). exact AT.
  Qed.

  (** r12 (              item 4): inside an arm, at push_fkA F F'blk with dsl_step's class-3 frame F'blk, a class-0
      slot and a class-3 slot are still free (the note site's two FrameOccA.sm_free premises) *)
  Lemma push_sm_freeA : forall F F', actx_okA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F)
      (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 3) F'
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3)))) 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F)
         (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 3) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 3)))) 3.
  Proof.
    intros F F' AOK.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S0 & S3 & _).
    unfold push_fkA. cbn [ac_fk]. split.
    - destruct S0 as (pos & Hp & NI). exists pos. split; [exact Hp|].
      intros [E|H]; [injection E; intros; lia| exact (NI H)].
    - destruct S3 as (p1 & p2 & H1 & H2 & NE & N1 & N2).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize_pos 3 ltac:(lia)) as FS.
      destruct (Z.eq_dec F' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_frame (ac_L F) 3 p1)) as [E1|E1].
      + exists p2. split; [exact H2|]. intros [E|H]; [| exact (N2 H)].
        injection E; intros EF. apply NE. rewrite E1 in EF.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_frame in EF. nia.
      + exists p1. split; [exact H1|]. intros [E|H]; [| exact (N1 H)].
        injection E; intros EF. apply E1. exact EF.
  Qed.

  (** r6: the footprint an action starts from (                     's object list): the thread stack from the run's
      floor to its top and its shadow, the image and its shadow, the fake stack (its region, shadow and dtls page), and V
      with its shadow. Heap blocks bring their own footprint (AMalloc_iface.AI_block). Every fact is monotone in the
      footprint, so it carries to the end's RNG' by fp_le. *)
  Definition fpA (F : actxA) (RNG : footprint) : Prop :=
    rng RNG (ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) - ac_lo F)
    /\ rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_lo F))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_lo F))
    /\ rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
    /\ rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng (ac_L F) RNG
    /\ rng RNG (V_A F) A_V_SIZE /\ rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (V_A F)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (V_A F) A_V_SIZE))
    (* r11 (             ): target_run's class-5 frame and its shadow (the note line at ac_fr + 816) *)
    /\ rng RNG (ac_fr F) 2048 /\ rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F)) 256.

  (* ------------------------------------------------------------------- *)
  (** *** arm k: the INLINED dsl_step arm of target_run (AU, r2)          *)
  (* ------------------------------------------------------------------- *)
  (* RE-DESIGN r1 (           ,    ): the 11-15 arm was dsl_step's function contract (entry A_DSL_STEP, a0 = V,
     a1 = k, return to A_DSL_STEP_RET). r2 inlines dsl_step, so the AU arm is ArmStmtP's internal-label form over this
     file's ASan layer: entry = the op-table target A_ARM_ENTRY k, exit = the join A_ARM_EXIT, the accounting tail inside
     the arm (bindD dtD_step accountD, as plain), the loop's register file arm_regsA, and what an inlined arm reads and
     writes in target_run's own two frames:
     - pslotsA: the spine's word slots of the real frame (ASpFrame.trslotsA); an arm reads only the ones that F fixes
       (frame pointers, V's field pointers, the scratch statics' bases, the shadow offset, the FNV constants, the two
       band constants:                      ... loads), never a run-input slot, so slots_ctxA fixes those and leaves the
       others free;
     - pscratchA: the arms' scratch words of the real frame (s1 + 112 .. + 168, + 232, + 360, + 504 .. + 528) and the
       locals band of F with its use-after-scope shadow (ASpFrame.fkband_sh at entry and at exit);
     - winArmA: what an arm may write in the frames: V, those scratch words and the locals band. *)

  (** the spine's slots an arm reads: the values F fixes (run inputs free) *)
  Definition slots_ctxA (F : actxA) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) : Prop :=
    let A := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vp96 s in A = V_A F + 96
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_nvh s = 2 ^ 64 - 1 - (V_A F + 192)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_c8 s = ac_fr F + 408
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_c s = ac_fr F + 400
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fr s = ac_fr F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shv s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (V_A F)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fkr s = ac_fr F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_slen38 s = ac_fr F + 96
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_far s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FAR_BASE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_st s = ac_fr F + 256
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen s = ac_fr F + 32
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_kff80 s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_KFF80
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_bits496 s = ac_fr F + 224
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_pend495 s = ac_fr F + 208
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen37 s = ac_fr F + 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_pend360 s = ac_fr F + 176
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_pbits s = ac_fr F + 192
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_bits s = ac_fr F + 144
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_pend s = ac_fr F + 128
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen699 s = ac_fr F + 240
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_kfffff s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_KFFFFF
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fmt4 s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__4
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vpc s = V_A F + 16
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_cfg s = ac_cfg F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_pay s = ac_pay F
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_ihdr s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ihdr
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vp104 s = V_A F + 104
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vp88 s = V_A F + 88
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_dlen223 s = ac_fr F + 160
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_line s = ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LINE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fmt3 s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_dsl____str__3
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_shoff s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_varena s = V_A F + 176
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_scw s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCW_BASE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_scd s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCD_BASE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sco s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCO_BASE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_sci s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCI_BASE
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vp80 s = V_A F + 80
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_vh s = V_A F + 192
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fnvp s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_PRIME
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.ta_fnvb s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_FNV_BASIS.

  (** the slot cells, at the four runs' offsets from s1 *)
  Definition slots_cellsA (F : actxA) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.trslotsA) (m : mem) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run1 s))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run2 s))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN3) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run3 s))
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SLOT_RUN4) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.wcells (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.slotsA_run4 s)).
  Definition pslotsA (F : actxA) (m : mem) : Prop :=
    exists s, slots_ctxA F s /\ slots_cellsA F s m.

  (** the arms' scratch in target_run's frames, handed over and handed back as SOME writable cells; the locals band's
      shadow at the out-of-scope pattern on both sides *)
  Definition pscratchA (F : actxA) (m : mem) : Prop :=
    (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 64 j])
    /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j])
    /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j])
    /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 32 j])
    /\ (exists j, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 448 j])
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F) + 4) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.fkband_cells
    (* RE-DESIGN r4 (                             ,             's                 ): the scratch runs' shadow, zero and
       writable. The runs lie inside winArmA, so presFA does not keep their shadow, and sprivA needs zero writable shadow
       over the whole real frame at the join. The AU code never writes the real frame's shadow (                    over
       dis/target_run.rel.dis: 60 shadow-index computations, none on an s1 / sp / s0 address; way (A): no stack
       fallback), so every arm keeps these facts: they are an honest pre AND post. *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1) 64
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3) 8
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4) 32.

  (** what an inlined arm may write in target_run's frames: V, the scratch words, the locals band *)
  Definition winArmA (F : actxA) (a : Z) : Prop :=
    winVA F a
    \/ (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1 <= a < ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR1 + 64)
    \/ (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2 <= a < ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR2 + 8)
    \/ (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 <= a < ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR3 + 8)
    \/ (ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 <= a < ac_s1 F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_SCR4 + 32)
    \/ (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS <= a < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS + 448).

  (** the loop's register file at an arm's entry and exit (AU,              ): sp, s1 = the slot base, s5 = F + 160,
      s7 = F's shadow, s8 = 1, s10 = V, s11 = V + 576 fixed; s0 (= SPE, the frame pointer) passed through unchanged;
      s2 s3 s4 s6 s9 free (at the entry s6 = k and s4 = V + 192, as the dispatch leaves them) *)
  Definition arm_regsA (F : actxA) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 : word) : bvmap 5 word :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
        (wz (ac_fr F + 160)) s6 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (ac_fr F))) (wz 1) s9 (wz (V_A F)) (wz (V_A F + 576))
        t3 t4 t5 t6.

  (** r6 footprint form, the inlined post: the join, the loop's file (s0 kept), the end's footprint RNG' *)
  Definition arm_postA (F : actxA) (k : N) (d : DS) (m : mem) (gp tp s0 : word)
      (r : unit * DS) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6)
               FR' (wz A_ARM_EXIT) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MemInvA F RNG' d' s' m' /\ pslotsA F m' /\ pscratchA F m' /\ presFA F (winArmA F) m m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.fl_relA (Z.of_N k) d d'.

  (** r12 (               gap 6): the arm's room, and a non-empty program *)
  Definition arm_roomA (d : DS) : Prop := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.arm_room d /\ 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d).

  #[local] Abbreviation TGTA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibDA.zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  (** the inlined arm k from its op-table target to the join (accounting included), at the context F *)
  Definition arm_stmtA (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_s1 F = ac_sp F ->   (* RE-DESIGN r2 (      ,             ): the slot base is the stack frame (fake path); with actx_okA it puts V (in a fake frame below ATOP) apart from the slots *)
      ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->   (* RE-DESIGN r3 (      ,             ): the slot area [s1, s1 + 536) below the stack top, so fpA (rng [ac_lo, al_top)) covers every slot load; FL has it from spctx_okA: s1 + 536 <= SPE - 104 and al_top >= al_sp0 - 160 = SPE - 32 *)
      fpA F RNG -> MemInvA F RNG d s m -> pslotsA F m -> pscratchA F m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> arm_roomA d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      s6 = wz (Z.of_N k) -> s4 = wz (V_A F + 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step TGTA k)
                   (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) r) d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k d m gp tp s0 r s' RNG' ms')
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Definition mutate_stmtA : Prop := arm_stmtA 27%N.

  (** r8: the cells a refusing arm's walk into exit() needs (U: DU/ExitKitU.exit_kitU); a Section Variable as 11-15 *)
  Variable exit_kitA : mem -> Prop.

  (** r8 / r24 / r21 / C (       ): [arm_stmtA] with, LAST and in this order, [exit_kitA m], a free class-2 fake slot
      (the one-shot calls' class-2 frame), target_run's frame record at s0 ([trrec_okA], for arm 2's deep traces) and the
      arm budget's headroom [BudDef.bud_pre], with [BudDef.bud_post] of the result in the post: the form P_C_COMPOSE's
      record asks of every arm (plain's arm_stmtPxB). [arm_stmtAxB_of] lifts every non-refusing arm's [arm_stmtA] proof
      that keeps the budget fields (   's BudLift / BlkLift) *)
  Definition arm_stmtAxB (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_s1 F = ac_sp F ->   (* RE-DESIGN r2 (      ,             ): the slot base is the stack frame (fake path); with actx_okA it puts V (in a fake frame below ATOP) apart from the slots *)
      ac_s1 F + 536 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F) ->   (* RE-DESIGN r3 (      ,             ): the slot area [s1, s1 + 536) below the stack top, so fpA (rng [ac_lo, al_top)) covers every slot load; FL has it from spctx_okA: s1 + 536 <= SPE - 104 and al_top >= al_sp0 - 160 = SPE - 32 *)
      fpA F RNG -> MemInvA F RNG d s m -> pslotsA F m -> pscratchA F m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> arm_roomA d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_ok d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_liberr d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_n_skip d < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_budget d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      s6 = wz (Z.of_N k) -> s4 = wz (V_A F + 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_sp F) (bv_unsigned s0) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.bud_pre d ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.dtD_step TGTA k)
                   (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) r) d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k d m gp tp s0 r s' RNG' ms'
                                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.BudDef.bud_post (snd r))
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** kill: deflateEnd / inflateEnd from dsl_hclear's tail jump       *)
  (* ------------------------------------------------------------------- *)
  Definition MemInvKcA (F : actxA) (RNG : footprint) (i : N) (pv : Z) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m : mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc)
      (LA LBL : list ablk3) : Prop :=
    exists (errv : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (V_A F) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_rel hp (ac_pay F) (ac_cfg F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d) c /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vm_wf d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.arena_chain OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_arena c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN i (pws c) pv) LA LBL
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_pay F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_cfg F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) <= ac_pay F
      /\ ac_pay F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv] /\ astdout_ptr_cells m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_lo F) (ac_sp F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.rauxv_okA m (ac_ab F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_sp F) ARM_STACK_A /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (ac_sp F) ARM_STACK_A
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (V_A F) A_V_SIZE /\ glob_shzA m
      (* r10: V's hull, its shadow writable and in the footprint (the teardown's dsl_hclear) *)
      /\ vhull_okA RNG m (V_A F)
      (* r11: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.PenvA.penvA RNG m.
  Definition in_ablk3 (LB : list ablk3) (a : Z) : Prop := exists b, In b LB /\ ab3_addr b <= a < ab3_addr b + ab3_size b.
  (** the arena blocks are untouched by a destructor except the victim's 112-byte z_stream at [pv] *)
  Definition presArA (LA : list ablk3) (pv : Z) (m m' : mem) : Prop :=
    forall a, in_ablk3 LA a -> ~ (pv <= a < pv + 112) -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a).
  Definition KILL_STACK_A : Z := 32768.
  Definition kill_postA (F : actxA) (LA : list ablk3) (pv : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (dc : DS) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MemInvAc F RNG' (snd r) s' m' c /\ presFA F (fun _ => False) m m' /\ presArA LA pv m m'
      (* r18 (                   ): bounded at 2^47, as aclientA's stack clause (r8): a destructor frees through
         AI_free, whose aheap_pres keeps client addresses only below 2^47 *)
      /\ (forall a, bv_unsigned sp <= a < 2^47 -> m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a))
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv (snd r) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.kill_frame dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None).
  Definition kill_stmtA (entry : Z) (act : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    forall (RNG : footprint) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (LA LBL : list ablk3),
      actx_siteA F -> fpA F RNG -> MemInvKcA F RNG i pv d s m c LA LBL -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A <= bv_unsigned sp <= ac_sp F -> bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (act (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ kill_postA F LA pv c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' RNG' ms')
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** serialize: dsl_serialize(kind, p, n, &S) for the library kinds   *)
  (* ------------------------------------------------------------------- *)
  (** S lives in target_run's REAL frame on ASan: a3 = s1 + 384 *)
  Definition A_S_OFF : Z := 504.   (* RE-DESIGN r1: S at s1 + 504 in AU (11-15: s1 + 352) *)
  Definition S_A (F : actxA) : Z := ac_s1 F + A_S_OFF.
  Definition winVSA (F : actxA) (a : Z) : Prop := winVA F a \/ S_A F <= a < S_A F + 20.
  Definition S_cells0A (m : mem) (F : actxA) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv_basis); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz 0)].
  Definition S_cellsNA (m : mem) (F : actxA) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F)
      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.fnv64 acc)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength acc)); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength stream <=? 4194304 then 0 else 1))].
  Definition ser_postA (F : actxA) (RNG : footprint) (m : mem) (stream : list Z) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MemInvA F RNG d s m' /\ S_cellsNA m' F stream /\ presFA F (winVSA F) m m'
      (* r19 (      's ASK 2): S's shadow, which the      loop's next call takes back *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S_A F) 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S_A F) 20.
  (** the two dsl_serialize call sites of target_run on ASan: @        and @        *)
  Definition ser_stmtA (kind : Z) (streamf : DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (i : N) (o : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F ->
      (* both image, R2 (             row 2): dsl_serialize takes a class-2 fake frame and ser_gzhead a class-1 one *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 ->
      fpA F RNG -> MemInvAc F RNG d s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> S_cells0A m F ->
      (* r20 (              ,       ): S in target_run's real frame at ac_sp F + 384, above the serializer's own
         frame, and its shadow at entry, which every S access's check reads and the post keeps *)
      ac_s1 F = ac_sp F -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
      -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) 20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) 20 ->
      (i < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := kind; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some o; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      (ra = wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x7d8)) \/ ra = wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3060))) ->
      a0 = wz kind -> a1 = wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
          (ser_postA F RNG m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  (** r19 (      's ASK 1): dsl_serialize with a kind it has no case for (a live slot without a payload): a0 = 1,
      S and the state kept (dsl.c's [default: return 1]). True through ASpMach's lr_kindsA: a slot of the four
      library kinds always holds a payload, so the switch reaches its default case *)
  Definition ser_none_postA (F : actxA) (RNG : footprint) (m : mem) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ MemInvA F RNG d s m' /\ S_cells0A m' F /\ presFA F (winVSA F) m m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S_A F) 20 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S_A F) 20.
  Definition ser_none_stmtA : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (i : N) (kind n : Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F ->
      (* both image, R2 (             row 2): dsl_serialize takes a class-2 fake frame and ser_gzhead a class-1 one *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 ->
      fpA F RNG -> MemInvAc F RNG d s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> S_cells0A m F ->
      (* r20 (              ,       ): S in target_run's real frame at ac_sp F + 384, above the serializer's own
         frame, and its shadow at entry, which every S access's check reads and the post keeps *)
      ac_s1 F = ac_sp F -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
      -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) 20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) 20 ->
      (i < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := kind; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := None; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := n |} -> kind <> 0 ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      (ra = wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x7d8)) \/ ra = wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3060))) ->
      a0 = wz kind -> a1 = wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
          (ser_none_postA F RNG m d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).

  (** r8: dsl_serialize's K_DEF entry with patch 13's window check firing ([dslp_win13], before deflateGetDictionary
      into ser_win): the machine flushes stdout and exits DSL_REFUSE, as the model's [refuseD] (DslZlibD's z_serD
      branch); it never returns, so the post is False (U: ser_refuse_stmtU) *)
  Definition ser_refuse_stmtA : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (i : N) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
           (n : Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F ->
      (* both image, R2 (             row 2): dsl_serialize takes a class-2 fake frame and ser_gzhead a class-1 one *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 1 ->
      fpA F RNG -> MemInvAc F RNG d s m c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.dinv d -> S_cells0A m F ->
      (* r20 (              ,       ): S in target_run's real frame at ac_sp F + 384, above the serializer's own
         frame, and its shadow at entry, which every S access's check reads and the post keeps *)
      ac_s1 F = ac_sp F -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top (ac_L F)
      -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) 20 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S_A F) 20 ->
      (i < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := n |} ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.dslp_win13 ds = true ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
      (ra = wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x7d8)) \/ ra = wz (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_target_run + 0x3060))) ->
      a0 = wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.K_DEF -> a1 = wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      exit_kitA m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG
          (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.refuseD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.set_so_psa (option (list Z)) d)
          s (fun _ _ _ _ => False)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_dsl_serialize) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
End ArmStmtA.
