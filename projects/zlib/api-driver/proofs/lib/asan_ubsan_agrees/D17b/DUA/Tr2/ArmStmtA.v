(*                       (api r2         , ASan pin          =                            , lps         ):
   D17b/DUA/Tr2/ArmStmtA.v = THE ARM CONTRACT of the r2 ASan target_run (dsl_step inlined), retargeted from the 11-15
   D17b/DslSpec/ArmStmtA.v (        copy md5                                 ; its history below, 11-15 addresses in
   the comments blanked to [a1115]). The 11-15 names are kept (           (c)). By symbol plus offset only.
   r2 changes, each read off the pin (           tools:             ,             ,                 ,            ,
               ,              ):
   - the arm entries = the r2 op-table words 0 .. 27 (AddrA.a_target_run_6); the exit = the join target_run+0x56cc;
   - [atrsA] / [ascrA] / [aflo_cells]: the r2 slot assignment (the prologue's stores moved: e.g. the shadow base at
     456, the repeat counter at 480, ONE flag word any_failed at 256 and no status word, the arms' scratch 112 .. 176,
     248, 424); the fake frame (header, locals, V, line buffer, shadow pattern) is the same as 11-15;
   - [arm_regsA]: s6 = the shadow base, s7 = the fake frame's shadow, s8 = FB + 160, s9 = V + 576, s10 = V,
     s11 = V + 192 fixed; s6 and s10 are no longer binders of arm_regsA / arm_postA / arm_stmtA / arm_stmtAx /
     arm_stmtAxT; the op index is in s4 at the entry (11-15: s5), the only register an arm reads before it writes it;
   - ATRACES_A: the r2 return offsets (the eleven inlined malloc returns, arm 22's inflateSync return); every other
     row is in a function that is EXACT or RELOC between 11-15 and r2 (                                   ), so its
     offset stands; dsl_zalloc + 0x68 and fa_zalloc_hook + 0x5c read in both listings;
   - the dsl_serialize call returns A_SER_RA_SNAP / A_SER_RA_OBJ = target_run+0xa00 / +0x4680; S at s1 + 568 (same);
   - imports: the image-dependent modules at their r2 paths (D17b/DUA/Tr2, D17b/DUA/Tr2/AsanW, D17b/DUA/Tr2/D6A).
   Statements only. *)
(* r5 (          ,        on             's word, the team board's entry "after          "; printed clock          ):
   ONE PREMISE OF ONE CALLEE STATEMENT STRENGTHENED, in [kill_stmtA]: `.. <= bv_unsigned sp <= ac_sp F - 32` where
   r4 had `.. <= bv_unsigned sp <= ac_sp F`. r4's round (the conjunct `ac_sp F - 32 <= al_top (ac_L F)`) gave every
   site statement the premise `sp <= ac_sp F - 32` and missed this one: the destructors' proofs (Orig/DUA/Zd/
   ZdKillA5.v l.136, Orig/DUA/Zi/ZiKillA2.v l.133) need `bv_unsigned sp <= al_top (ac_L F)`, which `sp <= ac_sp F`
   no longer gives. Every call in the original runs at or below ac_s1 F = ac_sp F - 704, so a caller closes the
   premise by `lia` from where its sp stands. No other premise of the 47 texts of the set bounds a callee's sp by
   `ac_sp F` alone (read:                           over                          6f2aaceb).
   NOTHING ELSE DIFFERS FROM r4 8a1e23ed. *)
(* r4 (          ,             's        (A), written after its clock          , on my note -2336): ONE CONJUNCT WEAKENED, in [actx_okA] and
   [actx_siteA]: `ac_sp F - 32 <= al_top (ac_L F)` where r0 .. r3 had `ac_sp F <= al_top (ac_L F)`. Under way (A)
   ac_sp F is the top of target_run's real frame, which is the entry sp SPE when SPE mod 32 = 0; al_top is
   page_round_up (SPE - 32), which is SPE - 32 when SPE - 32 is a multiple of 4096: there the old conjunct was
   false and the prologue could not give it. The new one always holds (ac_sp F <= SPE, SPE - 32 <= al_top). No
   conjunct is added or moved. What a reader gets: every call's sp (at most ac_s1 F = ac_sp F - 704) is below
   al_top, as before; of the frame's footprint, fpA's first clause now covers [ac_s1 F, ac_sp F - 32) only.
   NOTHING ELSE DIFFERS FROM r3 47ff05c6. *)
(* s5 (      ,                 ),            (G2, ORIG_T asan, the ASan ORIGINAL image): Orig/ OWNER EDITION r0, A
   DRAFT, of DslSpec/ArmStmtA (the     's         ): THE ARM CONTRACT OF THE ORIGINAL ASan IMAGE. NOT COMPILED.
   In the original dsl_step is INLINED in target_run ([a1115], 6,850 instructions; listing
                                              6644835a), so the arm boundary is the internal-label form of
             's plain contract Orig/DslSpec/ArmStmtP (cf2d7284), at the ASan frame and registers:
   - ENTRY = the jump-table target [A_ARM_ENTRY k] (table a_target_run_6 = [a1115]), EXIT = the join
     [A_ARM_EXIT] = target_run + 0x5954 with s6 = the FNV basis (          's              ): the accounting tail is
     INSIDE the arm, so the action is dtD_step k followed by accountD k and the post states ASpPure.fl_relA;
   - way (A) (          's                 ): [ac_sp F] = [ac_s1 F] + 704, the top of target_run's real frame, so
     target_run's own frame plays the part dsl_step's frame plays in the patched image and every site statement
     (a callee contract at any context with actx_siteA) keeps its text. sp = s1 = ac_s1 F at the entry and the exit;
   - the frame [s1, s1 + 704) is a SEPARATE premise and post ([aframeA]), not a conjunct of MemInvAc: 71 word
     slots below the out slot 568(s1) (45 hold run constants, [atrsA] holds the 16 the spine owns, [ascrA] the ten
     the arms use as scratch), the out slot, S's two other words, dsl_take's out slot 592(s1), 104 kept bytes.
     MemInvAc / MemInvKcA / actx_okA / actx_siteA / presFA keep their conjuncts and order, so a moved site text
     that destructures them still compiles;
   - the arms' 13 locals live in target_run's class-5 FAKE frame at [ac_fr F + 32, ac_fr F + 480) (frame
     description [a1115]: dlen.i .. c.i; V at + 480, line at + 1264): [afkA] hands them over as free bytes with
     their shadow in the between-arms state (every local f8, f2 between), and takes them back so; the post's
     presFA window is [winArmA] (the locals and V);
   - registers: s7 = the fake frame's shadow address, s8 = the shadow base, s9 = 1 (li s9,1 at + 0x404; the loop
     head stores it at + 0x86c), s11 = V are loop-carried: premise and post; s5 = k at the entry; s0 and s10 pass
     through; s2 .. s5 are not given back;
   - V = ac_fr F + 480 (A_V_OFF 32 -> 480); S = ac_s1 F + 568 (A_S_OFF 384 -> 568; the same word is the arms'
     out slot); [ARM_STACK_A] STAYS 131072 (r3,           's        of                  , way 2; r0 .. r2 had
           ): the allowance is counted from ac_sp F, which now lies 704 above the callees' sp, so the callees
     get 480 bytes less than in the patched image (       against       ); the literal 131072 of 39 moved site
     and kit texts stands. SpineStmtA: A_TR_FRAME 1024 (TR_STACK_A keeps       ), A_TR_KEEP := ARM_STACK_A;
   - ATRACES_A: inflateCopy's free row is + 0x1e0 (the original's `jalr a2` at + 0x1dc; patched + 0x1e4); the two
     inflateSync rows lose dsl_step's record (arm 22's return is target_run + 0x1798); 22 rows APPENDED: the
     arms' eleven inlined dsl_zalloc mallocs (arms 3, 8, 12, 14, 18, 23, 27), each with and without main's return
     (they unwind through target_run's record: trrec_okA, now at s1); dsl_zalloc itself is still a function
     ([a1115]; s0 = V + 184 at its malloc, so its row keeps the short shape): the literal is [a1115];
   - GONE: A_DSL_STEP, A_DSL_STEP_RET (no such function); the premises ra = .., a0 = V, a1 = k; ser_refuse_stmtA
     (no patch 13 in the original, as ArmStmtP). KEPT though no arm needs them: push_fkA, actx_site_pushA,
     push_sm_freeA, sm_free2A (moved twins cite them).
   Every offset inside target_run was read in the listing; the band twice (prologue + 0x44 .. + 0x53c).
   r1 (          ): COMMENTS ONLY against r0         , which COMPILED in my trial tree tos5 (build s5c1, 1.63 s; a
   compile of a statement text shows its form, not its truth): "46 hold run constants" (r0 said 56: 71 = 46 + 15 +
   10), and two Orig/ comments in ATRACES_A naming the fake-frame locals where the uncompress and inflateBackEnd
   walks stop (      's first read).
   r2 (          ): ONE STATEMENT CHANGE against r1         , found reading the repeat loop for the spine: SLOT
   456(s1) IS NOT A CONSTANT. r0 / r1 wrote 0 there (the prologue's `li a0,0`); it is the REPEAT COUNTER, stored at
   the repeat head + 0x53c on every repeat (the back edge [a1115] jumps there with a0 = rep + 1), so from the
   second repeat on the spine could not meet r1's premise [aframeA]. It is now the spine's word [at_rep] (16 spine words, 45 constants).
   No arm reads it. No binder, premise or order of the three arm statements differs. *)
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
   - the image is DAImg.psegs, addresses come from DUA/AddrA;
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
(* Modified by Theorem Labs, 2026-12. Use the shared client memory frame. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
(* Orig/: the image-bound texts through their Orig/ twins; DUA/ModelA is image-free and stays shared *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require PenvA.   (* r11:       's        , qualified only *)
(* Orig/: the inlined arm's action and post: DslMonad.bindD, DslRunD.accountD, and the image-free ASpPure.fl_relA
   (definitions only; it Requires DState, DslRunD and ArmSpecA, nothing of DUA/Sp), all qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require DslMonad DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibDA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.Contracts.Framework Require Client.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
(** a heap block as the arm statements see it: (model pointer, address, size) *)
Local Notation ablk3 := (aptrA * Z * Z)%type.
Definition ab3_addr (b : ablk3) : Z := snd (fst b).
Definition ab3_size (b : ablk3) : Z := snd b.
Definition to_ablock (b : ablk3) : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b).

(* ===================================================================== *)
(** ** Image constants (A)                                                *)
(* ===================================================================== *)
(** Orig/: the arm boundary of the inlined dsl_step: entry = the jump-table target of op k (table a_target_run_6 =
    [a1115], index = the frame header's op byte mod 28, `jr a0` at target_run+0x8e8), exit = the join (the
    accounting tails all end there: `ld a0,8(s10)` at target_run+0x56cc) *)
Definition A_ARM_ENTRIES : list Z :=
  [(addr! (AddrA.f_target_run + 0x8ec)); (addr! (AddrA.f_target_run + 0x117c)); (addr! (AddrA.f_target_run + 0xf50));
   (addr! (AddrA.f_target_run + 0x1070)); (addr! (AddrA.f_target_run + 0xc70)); (addr! (AddrA.f_target_run + 0x1344));
   (addr! (AddrA.f_target_run + 0x1464)); (addr! (AddrA.f_target_run + 0x10d0)); (addr! (AddrA.f_target_run + 0x1678));
   (addr! (AddrA.f_target_run + 0xdd8)); (addr! (AddrA.f_target_run + 0x15e8)); (addr! (AddrA.f_target_run + 0xbe0));
   (addr! (AddrA.f_target_run + 0xcf4)); (addr! (AddrA.f_target_run + 0x1404)); (addr! (AddrA.f_target_run + 0xba4));
   (addr! (AddrA.f_target_run + 0xfd0)); (addr! (AddrA.f_target_run + 0xb24)); (addr! (AddrA.f_target_run + 0x1204));
   (addr! (AddrA.f_target_run + 0x14f8)); (addr! (AddrA.f_target_run + 0x1814)); (addr! (AddrA.f_target_run + 0x12b4));
   (addr! (AddrA.f_target_run + 0x13c4)); (addr! (AddrA.f_target_run + 0x1704)); (addr! (AddrA.f_target_run + 0x1878));
   (addr! (AddrA.f_target_run + 0xebc)); (addr! (AddrA.f_target_run + 0xe80)); (addr! (AddrA.f_target_run + 0x195c));
   (addr! (AddrA.f_target_run + 0xaec))].
Definition A_ARM_ENTRY (k : N) : Z := nth (N.to_nat k) A_ARM_ENTRIES 0.
Definition A_ARM_EXIT      : Z := (addr! (AddrA.f_target_run + 0x56cc)).
Definition A_TRF_SIZE      : Z := 704.       (** target_run's real frame above its base s1 (`add sp,sp,-704`, then sp &= -32) *)
Definition A_V_OFF         : Z := 480.       (** V = target_run's fake frame + 480 (`add s10,s9,480` at target_run+0x390), 648 bytes *)
Definition A_V_SIZE        : Z := 648.
Definition A_FK_LOC        : Z := 32.        (** the arms' 13 locals in the fake frame: [+ 32, + 480) *)
Definition A_FK_LOCSZ      : nat := 448%nat.

(** r2 (          ): the word slots of target_run's real frame an arm does not write, which the spine sets and owns:
    0, 8, 16 (never written: r2's prologue starts its words at 24), the ONE flag word any_failed at 256 (r2 has no
    status word: `sd zero,256(s1)` at target_run+0x3b4, `sd a0,256(s1)` in RE at +0x62f8, read by X at +0x6310), the
    run's inputs (the arms read none of them), the repeat counter at 480, 544 and 552. The 11-15 field names are kept;
    at_f248 is gone (r2's 248 is an arm scratch word), at_j16 is new *)
Record atrsA : Type := ATRSA {
  at_j0 : Z; at_j8 : Z; at_j16 : Z;                           (** 0, 8, 16 *)
  at_f256 : Z;                                                (** 256: any_failed *)
  at_repeats : Z;                                             (** 280 (`sd a1,280(s1)` at target_run+0x4e4) *)
  at_step_max : Z; at_terse : Z;                              (** 312, 320 *)
  at_cfg : Z; at_cfg_len : Z; at_pay : Z; at_pay_len : Z;     (** 328, 336, 344, 352 *)
  at_seed : Z; at_c03 : Z;                                    (** 360 (the rng seed), 368 (config[0] & 3) *)
  at_rep : Z;                                                 (** 480: THE REPEAT COUNTER: `sd a0,480(s1)` at the repeat
                                                                  head target_run+0x544, a0 = 0 the first time and rep + 1
                                                                  on RE's back edge (target_run+0x630c) *)
  at_j544 : Z; at_j552 : Z }.                                 (** 544, 552 *)
(** r2: the eleven word slots the arms use as scratch (every s1 store on the 28 arm paths,           
                       112 .. 176, 248, 424); the out slot 568 is [hv] below *)
Record ascrA : Type := ASCRA {
  ax_112 : Z; ax_120 : Z; ax_128 : Z; ax_136 : Z; ax_144 : Z; ax_152 : Z; ax_160 : Z;
  ax_168 : Z; ax_176 : Z; ax_248 : Z; ax_424 : Z }.

(** r2: target_run's frame below the out slot: the 71 words [s1, s1 + 568), as the prologue leaves them
    (target_run+0xb0 .. +0x544;                              ). [FB] = the fake frame's base (s9 until +0x510; 560(s1));
    V = FB + 480. Constants: 24 .. 104, 192 .. 240, 272, 384, 416, 496, 504, 520: addresses in the fake frame and V;
    184, 448, 464, 472, 488: the auipc bases (AddrA p_target_run__394 / __52c / __524 / __51c / __514; ASpFrame's
    A_FAR_BASE and A_SCI/SCO/SCD/SCW_BASE); 264, 288, 296, 440, 512: the live-cap constants of the inlined dsl_zalloc
    (the ASpFrame A_ZCAP_ names); 304, 392, 408: the scratch sizes + 16; 376 = &ihdr; 432 = .str.3; 456 = the shadow base
    (target_run+0x6c); 528 = the FNV prime; 536 = the FNV basis *)
Definition aflo_cells (FB : Z) (T : atrsA) (X : ascrA) : list cell :=
  map (fun z => C8 (Z_to_bv 64 z))
    [at_j0 T; at_j8 T; at_j16 T;                                                     (*   0,   8,  16 *)
     FB + 576; FB + 408;                                                             (*  24,  32 *)
     shadow_of FB + 60; FB; FB;                                                      (*  40,  48,  56 *)
     FB + 400; FB + 96; FB + 256; FB + 224; FB + 208; FB + 64;                       (*  64 .. 104 *)
     ax_112 X; ax_120 X; ax_128 X; ax_136 X; ax_144 X; ax_152 X; ax_160 X;           (* 112 .. 160 *)
     ax_168 X; ax_176 X;                                                             (* 168, 176 *)
     AddrA.p_target_run__394;                                                        (* 184 *)
     FB + A_V_OFF + 208; FB + 192; FB + 32; FB + 240; FB + 144; FB + 128; FB + 176;  (* 192 .. 240 *)
     ax_248 X; at_f256 T;                                                            (* 248, 256 *)
     18446744073709551616 - 4194177; FB + A_V_OFF + 16; at_repeats T;                (* 264 .. 280; ASpFrame.A_ZCAP_80 *)
     18446744073709551616 - 4177905; 18446744073709551616 - 4186097;                 (* 288, 296: A_ZCAP_4010, A_ZCAP_2010 *)
     16400; at_step_max T; at_terse T;                                               (* 304 .. 320 *)
     at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T;            (* 328 .. 368 *)
     AddrA.d_ihdr; FB + 568; 8208; FB + 1264; 32784; FB + 584;                       (* 376 .. 416 *)
     ax_424 X;                                                                       (* 424 *)
     AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c; (* 432, 440 (A_ZCAP_8010), 448 *)
     SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c;                          (* 456, 464, 472 *)
     at_rep T; AddrA.p_target_run__514;                                              (* 480, 488 *)
     FB + A_V_OFF + 176; FB + 560; 18446744073709551616 - 4194305; FB + 160;         (* 496 .. 520; 512: A_ZCAP_CMP *)
     fnv_prime; fnv_basis;                                                           (* 528, 536 *)
     at_j544 T; at_j552 T; FB].                                                      (* 544, 552, 560 *)
Lemma aflo_cells_size : forall FB T X, cells_size (aflo_cells FB T X) = 568%nat.
Proof. reflexivity. Qed.
(** above them: the out slot 568(s1) (hget's / want's h, and S.h: the same word), S's two other words 576 and 584,
    dsl_take's out slot 592(s1) (arm 8), and [fsv], the 104 bytes [s1 + 600, s1 + 704) (the saves, or 16 bytes of
    padding and 11 of the 13 saves when the entry sp is 16 mod 32) *)
Definition afhi_cells (sn st h2 : word) (fsv : list cell) : list cell := C8 sn :: C8 st :: C8 h2 :: fsv.
Definition aframe_cells (FB : Z) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) : list cell :=
  aflo_cells FB T X ++ C8 hv :: afhi_cells sn st h2 fsv.
(** THE FRAME SPLIT AT THE OUT SLOT, the form the site statements with an out slot take (A_wdsiteS, A_wisiteS, A_hgetS:
    `rw_cells psegs m sp (flo ++ C8 hv0 :: fhi)` with `sp + size = ac_sp F`): [flo] = [lo ++ aflo_cells ..], where
    [lo] is empty at sp = s1 and the two words below s1 where an arm calls 16 lower (arms 8, 11, 20, 21) *)
Lemma aframe_cells_at_hv : forall lo FB T X hv sn st h2 fsv,
  lo ++ aframe_cells FB T X hv sn st h2 fsv = (lo ++ aflo_cells FB T X) ++ C8 hv :: afhi_cells sn st h2 fsv.
Proof. intros. unfold aframe_cells. apply app_assoc. Qed.
Lemma aframe_cells_size : forall FB T X hv sn st h2 fsv, cells_size fsv = 104%nat ->
  cells_size (aframe_cells FB T X hv sn st h2 fsv) = 704%nat.
Proof.
  intros FB T X hv sn st h2 fsv H. unfold aframe_cells. rewrite cells_size_app, aflo_cells_size.
  cbn [afhi_cells cells_size csize]. rewrite H. reflexivity.
Qed.

(** Orig/: the shadow of the arms' locals between two arms, bytes 4 .. 59 of the fake frame's shadow, as the prologue
    stores them (+ 0xe8 .. + 0x1d4; s2 = -8 = f8, a local out of scope; s3 = -14 = f2, the redzone between two
    locals): dlen.i, dlen54.i, slen55.i (8 bytes each, 32 apart), eight ints (16 apart), st.i (112 bytes), c.i (48
    bytes). An arm unpoisons a local where its scope starts and stores f8 again where it ends *)
Definition A_FKLOC_SHPAT : list Z :=
  [-8; -14; -14; -14; -8; -14; -14; -14; -8; -14; -14; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14].
Definition fkloc_shcells : list cell := map (fun v => C1 (Z_to_bv 8 v)) A_FKLOC_SHPAT.
Lemma fkloc_shcells_size : cells_size fkloc_shcells = 56%nat. Proof. reflexivity. Qed.
Definition A_DSLC_LO : Z := AddrA.d_fa_n.
Definition A_DSLC_HI : Z := AddrA.d_environ.
(** library-writable image statics: dsl.c's statics (with their ASan redzones), the stdout FILE and its buffer;
    r25: and errno (           stores ENOMEM on a denied grant; U's ulib_w has it through ralloc_static) *)
Definition alib_w (a : Z) : Prop :=
  (A_DSLC_LO <= a < A_DSLC_HI) \/ (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024)
  \/ (RERRNO_A <= a < RERRNO_A + 4).
(** the two cells through which dsl.o reaches the stdout FILE: GOT slot -> [stdout] const -> __stdout_FILE *)
Definition A_GOT_STDOUT : Z := AddrA.a_dsl_vnote_v_4.     (* .got datum [a1115] = &stdout *)
Definition A_STDOUT_CONST : Z := AddrA.d_stdout.
Definition astdout_ptr_cells (m : mem) : Prop :=
  rw_cells psegs m A_GOT_STDOUT [C8 (wz A_STDOUT_CONST)] /\ rw_cells psegs m A_STDOUT_CONST [C8 (wz RSTDOUT)].
(** Orig/ r3 (          's        of                  , way 2): 131072, THE PATCHED VALUE (r0 .. r2:       ). The
    allowance is counted from [ac_sp F], which under way (A) is the TOP of target_run's real frame, 704 above the
    sp its callees are called at (the patched dsl_step's frame took 224 of the 131072): the callees get       
    bytes, 480 less than in the patched image. target_run's post hands back the zero stack shadow over
    A_TR_KEEP = ARM_STACK_A below its entry sp, 512 bytes less than the patched post; main's walk after the call
    uses no stack-shadow fact of that post (my note of       ). SpineStmtA: TR_STACK_A = 1024 + ARM_STACK_A *)
Definition ARM_STACK_A  : Z := 131072.
(** r10: V's 64-byte-aligned hull, its shadow writable and in the footprint (DUA/Sp/A_hclearA's vhull_lo / vhull_hi /
    vhull_ok restated, so that no DUA/Sp file enters the statement layer; the two are convertible): dsl_hclear's
    __asan_memset loads aligned shadow words around V's slot *)
Definition vhullA_lo (vA : Z) : Z := 64 * (vA / 64).
Definition vhullA_hi (vA : Z) : Z := 64 * ((vA + VSIZE + 63) / 64).
Definition vhull_okA (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (m : mem) (vA : Z) : Prop :=
  shw psegs m (vhullA_lo vA) (vhullA_hi vA - vhullA_lo vA)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhullA_lo vA))
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhullA_hi vA)
        - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad (vhullA_lo vA)).

Section ArmStmtA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  (** the opaque library representation, as ArmStmtU's, over the ASan blocks *)
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  (** the ASan heap representation (the heap instance's predicate) *)
  (** r2: the heap as the allocator INTERFACE (its frame rule AI_frame, block facts AI_block, ...), which every store a
      walk makes needs; the composition instantiates it with the heap instance (AsanW/AInstanceF.AI_of) *)
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  (** the shadow of the image globals the arms touch (dsl.c's statics,    's cells): zero over each variable *)
  Variable glob_shzA : mem -> Prop.

  (** the frame context of target_run, constant across an action *)
  Record actxA : Type := ACTXA {
    ac_sp : Z;          (** Orig/, way (A): the TOP of target_run's real frame, ac_s1 + 704 (the arm statements premise
                            it); the stack an arm's callees may use lies below it, target_run's own frame included *)
    ac_s1 : Z;          (** target_run's aligned real-frame base (s1 = sp inside an arm); S = ac_s1 + 568 *)
    ac_fr : Z;          (** target_run's fake frame (class 5, 1568 bytes asked); the arms' locals at + 32, V = ac_fr + 480 *)
    ac_gp : Z;
    ac_buf : ablk3;     (** cli.c's input buffer, read-only for everyone *)
    ac_lb : list ablk3; (** all of the caller's heap blocks ([ac_buf] among them) *)
    ac_fk : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock;   (** the callers' live fake frames *)
    ac_pay : Z;
    ac_cfg : Z;
    ac_lo : Z;          (** the stack floor of the run *)
    ac_ab : Z;          (** the auxv bound *)
    ac_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout
  }.
  Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Local Notation rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng.

  Definition scratch_okA (m : mem) (d : DS) (LA : list ablk3) : Prop :=
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\ zt_dict_ok (d_t d) = true /\ zt_win_ok (d_t d) = true
    /\ exists (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         (* r7: on ASan sc_in .. sc_win are separate globals (U packs them at PDSL_STATICS + 8) *)
         /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))]
         /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))]
         /\ rw_cells psegs m (A1 + 16) [CB 8192 j1] /\ rw_cells psegs m (A2 + 16) [CB 16384 j2] /\ rw_cells psegs m (A3 + 16) [CB 32768 j3].
  Definition pws (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).
  Definition V_A (F : actxA) : Z := ac_fr F + A_V_OFF.

  (** the memory relation at an action boundary, V's cell record [c] exposed *)
  Definition MemInvAc (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) : Prop :=
    exists (LA LBL : list ablk3) (errv : word),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ glob_shzA m
      (* r10: V's hull, its shadow writable and in the footprint (the teardown's dsl_hclear) *)
      /\ vhull_okA RNG m (V_A F)
      (* r11: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA RNG m.
  Definition MemInvA (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) : Prop :=
    exists c : vmc, MemInvAc F RNG d s m c.

  (** what an action leaves unchanged: the stack at/above sp outside the window [W], the input block, image data outside
      [alib_w]; and the callers' fake frames *)
  Definition aclientA (F : actxA) (W : Z -> Prop) (a : Z) : Prop :=
    (* r8: bounded at 2^47, as the heap interface's client view is (AMalloc_iface.aclient_addr): an arm that calls the
       allocator keeps nothing above the user address space *)
    (ac_sp F <= a < 2^47 /\ ~ W a)
    \/ (exists b, In b (ac_lb F) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= a
                  < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b /\ ~ W a)
    (* r7: the image data the heap interface keeps (an arm that calls malloc keeps only aci, AI_malloc's post) *)
    \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a
        /\ ~ alib_w a)
    (* r7 (                 ): the shadow of the stack at/above sp and of the callers' fake frames, outside [W]: the
       spine's epilogue and summary read target_run's frame shadow; AI_malloc / AI_free keep exactly this shadow *)
    \/ (exists a', ((ac_sp F <= a' < 2^47)
                    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= a'
                                  < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                    + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b))
                   /\ ~ W a' /\ a = shadow_of a').
  Definition presFA (F : actxA) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> aclientA F W a ->
      Client.kept_cell wa psegs m m' a.
  Definition winVA (F : actxA) (a : Z) : Prop := V_A F <= a < V_A F + A_V_SIZE.

  (** r12: two distinct free slots of a fake-stack class (FrameOccA.sm_free gives one) *)
  Definition sm_free2A (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout)
      (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) (c : Z) : Prop :=
    exists pos1 pos2, 0 <= pos1 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_nframes c
      /\ 0 <= pos2 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_nframes c /\ pos1 <> pos2
      /\ ~ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame L c pos1)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) LB
      /\ ~ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame L c pos2)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) LB.

  (** r13: the unwinder traces the arms' sites record beyond dsl_zalloc's two (the run's layout L lists every trace the
      run records, and the top picks L): the zalloc hook's malloc (pc-inflate       ); inflateInit2_'s free on a failed
      grant (A_I2_RA_ZF); deflateEnd's five zfree frees, the hook tail-calling free with deflateEnd's s0 = strm + 56,
      outside the stack (                   ,                 ); r15: inflateEnd's two and inflateReset2's zfree
      frees, the same tail-call rule with s0 in the z_stream / the state (pc-inflate       ); r16: inflateCopy's
      failure free, s0 the state copy (              ; deflateCopy's failure path is deflateEnd's frees) *)
  Definition ATRACES_A : list (list Z) :=
    [[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 0x5c];
     (* r25 (zlib 1.4;                  , board         s3's restated ASan inflate statements): + 0x2a8 is the zfree on a
        refused windowBits in the 1.4 image (1.3.1: + 0x278) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateInit2_ + 0x2a8];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x14c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x19c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x1ec];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x23c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x270];
     (* r15: inflateEnd's two zfree frees (the window, the state) and inflateReset2's (a window of other bits) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateEnd + 0x128];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateEnd + 0x15c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateReset2 + 0x184];
     (* r16: inflateCopy's ZFREE(source, copy) when the window allocation fails *)
     (* "IC14 row" (      ,           ; zlib 1.4 ASan image): inflateCopy's ZFREE(source, copy) is `jalr a2` at
        inflateCopy + 0x1e0 ([a1115]), so its return is + 0x1e4; + 0x210 was the 1.3.1 numeral *)
     (* Orig/: in the ORIGINAL image inflateCopy ([a1115], 1,176 bytes; patched 1,216) has that `jalr a2` at + 0x1dc
        ([a1115]), so the return is + 0x1e0. Every other callee offset of this list was checked in both listings
        (tool                   the same call 4 bytes before the return in the patched and the original image) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateCopy + 0x1e0];
     (* r21: compress2 / compress / uncompress2's zcalloc grants (zcalloc and            tail-call malloc, so the
        trace holds the ZALLOC call's return; the z_stream sits in the call's class-2 fake frame, off the stack, so
        the walk stops at once; unit-d's ZcStmtA MALLOCS) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x1c0];
     (* r24 (zlib 1.4;                  ): the four later ZALLOC returns of deflateInit2_ in the 1.4 ASan image (`jalr
        a3` at + 0x358, 0x3a0, 0x3e8, 0x474; 1.3.1: + 0x360, 0x3a8, 0x3f0, 0x47c), as s3's DUA/Zd/A_diStmt names them *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x35c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x3a4];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x3ec];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x478];
     (* r25 (zlib 1.4): inflateInit2_'s state ZALLOC returns to + 0x13c in the 1.4 image (1.3.1: + 0x138) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_inflateInit2_ + 0x13c];
     (* r26 (zlib 1.4;                  , from               's draft r1, read off the 1.4 ASan image): the window grant
        of uncompress2 / uncompress: updatewindow's ZALLOC (return + 0xd8), inflate's record (uncompress2_z's two calls
        return to + 0x3a8 and + 0x3ec), uncompress2_z's record (the wrapper's return: uncompress2 + 0x68 or uncompress
        + 0x48), and there the walk STOPS: the wrappers call uncompress2_z with s0 = destLen, a cell in dsl_step's fake
        frame, off the stack. These four rows stand IN PLACE of 1.3.1's eight (r21: through uncompress2 + 0x334 /
        0x378, dsl_step + 0x970 or uncompress + 0x14, target_run, main) *)
     (* Orig/: the four rows stand; the cell where the walk stops is now a local of target_run's FAKE frame: the
        arm passes a1 = 104(s1) = fake frame + 64 (dlen54.i) to uncompress ([a1115]) and uncompress2 ([a1115]) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3a8; AddrA.f_uncompress2 + 0x68];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3ec; AddrA.f_uncompress2 + 0x68];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3a8; AddrA.f_uncompress + 0x48];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3ec; AddrA.f_uncompress + 0x48];
     (* r22: inflateBackEnd's zfree(opaque, state) (jalr at + 0x78), the hook tail-calling free; s0 = strm + 56 is in
        dsl_step's fake frame, so the walk stops at once (             , arm 24; A_ibeStmt.A_IBE_RA) *)
     (* Orig/: the row stands; strm is now st.i of target_run's FAKE frame: the arm passes a0 = 72(s1) = fake frame
        + 256 to inflateBackEnd ([a1115]), so s0 = fake frame + 312, off the stack *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateBackEnd + 0x7c];
     (* r26 (zlib 1.4): 1.3.1's four r23 rows (inflateInit_ + 0x13c through uncompress2) are GONE: at 1.4 inflateInit_
        is a tail jump to inflateInit2_, whose state ZALLOC is the row [AMALLOC_PC; f_inflateInit2_ + 0x13c] above (the
        z_stream is in uncompress2_z's fake frame, so that walk stops at once) *)
     (* r24 (zlib 1.4;                  , board       , s3's A_dcKit2C.dc_frasC): deflateCopy's five failure frees at
        1.4 (it frees what it allocated itself instead of calling deflateEnd), APPENDED. Read off the 1.4 ASan image:
        deflateCopy = [a1115]; `jalr` at + 0x630, + 0x660, + 0x68c, + 0x6bc, + 0x6dc *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x634];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x664];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x690];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x6c0];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x6e0];
     (* r25 (zlib 1.4;                  , board       , s3's A_irStmt.airA_fr): the hooked inflateReset frees a window of
        other bits itself, returning to inflateReset + 0x178 (NEW at 1.4), APPENDED *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateReset + 0x178];
     (* ARM22 set (      ,           ; zlib 1.4): inflateSync's own free of the window when wbits = 0 (`jalr a2` at
        inflateSync + 0x5d8, s0 = inflateSync's frame pointer): its record (arm 22's return, dsl_step + 0x1354), then
        dsl_step's (target_run + 0x768), then target_run's, with and without main's return (trrec_okA), APPENDED *)
     (* Orig/: no dsl_step record in the original: inflateSync's record holds arm 22's return in target_run
        (`jal inflateSync` at [a1115], so + 0x1798) and target_run's s0; then target_run's record, with and without
        main's return *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateSync + 0x5dc; AddrA.f_target_run + 0x178c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateSync + 0x5dc; AddrA.f_target_run + 0x178c;
      AddrA.f_main + 0x174];
     (* Orig/ (APPENDED, 22 rows): the arms' eleven inlined dsl_zalloc mallocs.                      tail-jumps to
        malloc, so malloc returns into target_run with s0 = target_run's frame pointer: the trace is the return, then
        target_run's record, with and without main's return (trrec_okA). Returns: arm 3 + 0x2290; arm 8 + 0x4bc4,
        + 0x534c; arm 12 + 0xd38; arm 14 + 0x1b74; arm 18 + 0x1548, + 0x4ae4, + 0x564c, + 0x5718; arm 23 + 0x18d4;
        arm 27 + 0x3d1c. (The spine's own four, + 0x5d0 .. + 0x790, and its free are SpineStmtA's premises, as in the
        patched image) *)
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x2288];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x2288; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4944];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4944; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x508c];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x508c; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0xd38];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0xd38; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1b44];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1b44; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1544];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1544; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4840];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4840; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5394];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5394; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5488];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5488; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x18bc];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x18bc; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x3994];
     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x3994; AddrA.f_main + 0x174]].
  Definition atraces_okA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) : Prop :=
    Forall (fun t => In t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ATRACES_A.
  (** one listed trace, for a site's `In t (al_U ..)` premise *)
  Lemma atraces_inA : forall L t, atraces_okA L -> In t ATRACES_A ->
    In t (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L).
  Proof. intros L t H I. unfold atraces_okA in H. rewrite Forall_forall in H. exact (H t I). Qed.

  (** r21: target_run's return into main, the one entry of a deep trace above dsl_step's own record *)
  Definition A_MAIN_TR_RA : Z := AddrA.f_main + 0x174.
  (** r21: target_run's frame record as the unwinder walks it from dsl_step's frame (prev = dsl_step's entry sp,
      frame = target_run's s0, dsl_step's entry s0): main's return, then the stop (main's saved s0 is read_all's
      buffer + 2); no entry at all when that frame sits within 16 bytes of al_top (                 , as
      SpineStmtA.atr_unw). The spine has it from sprivA's saved registers; an arm whose site records a deep trace
      takes it *)
  (** Orig/: RESTATED for the inlined arms. [sp] is the arm's own sp (= s1), [s0] target_run's frame pointer: no
      dsl_step record lies between. Two things differ from the patched text (fuel 25, one start point):
      - the walk reaches target_run's record with a different fuel at each site (an inlined dsl_zalloc malloc: the
        whole UDEPTH; arm 22's free: one less, after inflateSync's record), so the chain is given for EVERY positive
        fuel: it has at most one step (main's return, then the stop at main's s0), so the fuel never binds, and the
        spine shows it from its saved registers for any fuel;
      - the start point [p] is any address at or below [sp] (the callee's frame pointer, or the sp of an arm that
        calls 16 lower): the first step asks only p < s0 *)
  Definition trrec_okA (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (m : mem) (sp s0 : Z) : Prop :=
    sp + 16 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L /\ sp + 16 <= s0
    /\ (forall (p : Z) (k : nat), p <= sp -> (0 < k)%nat ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L)
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC p s0 k
            (if s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L then [A_MAIN_TR_RA] else []))
    (* ARM22 set (      ,           ;     's       ): the same record as a FREE's unwinder walks it (uchain filters
       frames equal to its pc argument, so the malloc chain does not give this one); arm 22's inflateSync frees the
       window from its own frame at zlib 1.4 *)
    /\ (forall (p : Z) (k : nat), p <= sp -> (0 < k)%nat ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L)
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC p s0 k
            (if s0 + 16 <? OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L then [A_MAIN_TR_RA] else [])).

  Definition actx_okA (F : actxA) : Prop :=
    (* r9: the run's floor is a page above ATOP, as AI_malloc asks of the stack it keeps (note sitegaps-0403, G6) *)
    ac_sp F mod 32 = 0 /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    (* r3, what dsl_step's entry (DUA/Sp/A_entryA.arm_entryA) takes: sp inside the thread stack (stack_malloc's pre),
       the fake region and the callers' fake frames in the client windows (the heap blocks are, by AI_block), and V in
       target_run's fake frame or on the stack above sp (so EntryKitA.entry_presA keeps it and its shadow) *)
    /\ ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)   (* r4: `- 32` *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b))
    (* r7: V in target_run's fake frame only (option (A): stack_malloc_5 returns a frame, FrameOccA), so the
       unwinder stops at dsl_zalloc's malloc call (s0 = V + 184 below sp) *)
    /\ (exists c, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ A_V_OFF + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)
    (* r7: dsl_step's own class-3 frame has a free slot (A_entryA.arm_entryA), and the traces of dsl_zalloc's malloc *)
    (* Orig/: there is no dsl_step frame; the free class-3 slot is the one a note site's own frame takes (dsl_note,
       dsl_report, note_msg), called at F itself. dsl_zalloc is still a function in the original ([a1115]; keep,
       want_def, dsl_cstr and want_inf call it); its malloc returns to dsl_zalloc + 0x68 = [a1115] with s0 = V + 184
       (`add s0,a0,184` at + 0x30), off the stack, so the row keeps its short shape *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    (* r4: V in a client window above the image (the read helpers DUA/Sp/A_flag .. A_take take it; the spine knows
       where target_run put V) *)
    /\ amem_rng (V_A F) A_V_SIZE /\ AddrA.img_hi <= V_A F
    (* r5: V below the auxv bound (on the fallback path V is on the stack above sp; DUA/Sp/A_minvA keeps rauxv_okA) *)
    /\ V_A F + A_V_SIZE <= ac_ab F
    (* r12 (              item 4): the note site's fake frames: a free class-0 slot, and two free class-3 slots
       (dsl_step's entry takes one, an arm's note the other; push_sm_freeA) *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0
    /\ sm_free2A (ac_L F) (ac_fk F) 3
    (* r13: the sites' further unwinder traces (ATRACES_A), LAST so that every `.. & _` pattern keeps working *)
    /\ atraces_okA (ac_L F).

  (** r11: what a site called inside an arm can be given: actx_okA without the class-3 free slot, which only dsl_step's
      entry (A_entryA's stack_malloc_3) reads. An arm calls its sites at [push_fkA F F'blk], so the sites' presFA keeps
      dsl_step's own fake frame among the callers' frames (              ) *)
  Definition actx_siteA (F : actxA) : Prop :=
    ac_sp F mod 32 = 0 /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    /\ ac_sp F - 32 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)   (* r4: `- 32` *)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b))
    /\ (exists c, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ A_V_OFF + A_V_SIZE <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ amem_rng (V_A F) A_V_SIZE /\ AddrA.img_hi <= V_A F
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
  Definition push_fkA (F : actxA) (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock) : actxA :=
    ACTXA (ac_sp F) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (b :: ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
          (ac_ab F) (ac_L F).

  (** dsl_step's entry made the class-3 frame F' (stack_malloc_3's post gives its ablk): the sites' context *)
  Lemma actx_site_pushA : forall F F',
    actx_okA F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk F' (F' + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) ->
    actx_siteA (push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3))).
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
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F)
      (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3)))) 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F)
         (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3)))) 3.
  Proof.
    intros F F' AOK.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S0 & S3 & _).
    unfold push_fkA. cbn [ac_fk]. split.
    - destruct S0 as (pos & Hp & NI). exists pos. split; [exact Hp|].
      intros [E|H]; [injection E; intros; lia| exact (NI H)].
    - destruct S3 as (p1 & p2 & H1 & H2 & NE & N1 & N2).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize_pos 3 ltac:(lia)) as FS.
      destruct (Z.eq_dec F' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame (ac_L F) 3 p1)) as [E1|E1].
      + exists p2. split; [exact H2|]. intros [E|H]; [| exact (N2 H)].
        injection E; intros EF. apply NE. rewrite E1 in EF.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame in EF. nia.
      + exists p1. split; [exact H1|]. intros [E|H]; [| exact (N1 H)].
        injection E; intros EF. apply E1. exact EF.
  Qed.

  (** r6: the footprint an action starts from (                     's object list): the thread stack from the run's
      floor to its top and its shadow, the image and its shadow, the fake stack (its region, shadow and dtls page), and V
      with its shadow. Heap blocks bring their own footprint (AMalloc_iface.AI_block). Every fact is monotone in the
      footprint, so it carries to the end's RNG' by fp_le. *)
  Definition fpA (F : actxA) (RNG : footprint) : Prop :=
    rng RNG (ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) - ac_lo F)
    /\ rng RNG (shadow_of (ac_lo F))
         (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) - shadow_of (ac_lo F))
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng (ac_L F) RNG
    /\ rng RNG (V_A F) A_V_SIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))
    (* r11 (             ): target_run's class-5 frame and its shadow (the note line at ac_fr + 816) *)
    /\ rng RNG (ac_fr F) 2048 /\ rng RNG (shadow_of (ac_fr F)) 256.

  (* ------------------------------------------------------------------- *)
  (** *** arm k: the INLINED dsl_step arm of target_run, internal-label form (Orig/, the original image) *)
  (* ------------------------------------------------------------------- *)
  (** target_run's real frame as an arm has it and hands it back: the fixed words, the spine's words [T], the
      scratch words [X], the out slot [hv], S's two other words [sn] [st], dsl_take's out slot [h2], the rest [fsv] *)
  Definition aframeA (F : actxA) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m : mem) : Prop :=
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv).
  (** the arms' locals in the fake frame: free bytes, and their shadow in the between-arms state *)
  Definition afkA (F : actxA) (m : mem) : Prop :=
    (exists bs : list byte, rw_cells psegs m (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ bs])
    /\ rw_cells psegs m (shadow_of (ac_fr F) + 4) fkloc_shcells.
  (** what an inlined arm may write in the fake frame: its locals and V (the header, the line buffer and the
      redzones around them stay; the shadow of the window is stated by afkA and MemInvAc's shz0 over V) *)
  Definition winArmA (F : actxA) (a : Z) : Prop := ac_fr F + A_FK_LOC <= a < V_A F + A_V_SIZE.

  (** r2 (          ): the register file target_run's loop hands to an arm and wants back (mkR's order): sp = s1 = the
      frame base, s6 = the shadow base (`ld s6,456(s1)` at target_run+0x39c), s7 = the fake frame's shadow address
      (target_run+0xec), s8 = FB + 160 (target_run+0x3e4; an arm that writes it reloads it from 520(s1) at the
      accounting tail's end, target_run+0x56c8), s9 = V + 576 (+0x510), s10 = V (+0x390), s11 = V + 192 (+0x4f0); s0
      (the frame pointer) passes through; s2 .. s5 free (the join sets s5 := 1 after the cut, target_run+0x56d8).
      Checked over the 28 arm paths by                                    11-15: s7, s8 = SHB, s9 = 1, s11 = V fixed,
      s6 and s10 binders *)
  Definition arm_regsA (F : actxA) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
      : bvmap 5 word :=
    mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
        (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
        t3 t4 t5 t6.

  (** r6: at the end's footprint RNG' (fpk in arm_stmtA). The exit is the join (target_run+0x56cc); the accounting
      tail ran, so the result is the accounted state (ASpPure.fl_relA: some rc in 0 .. 2 and some arm-shaped d4 with
      dinv, then account_funA); r2: s0 as at the entry, s6 .. s11 as arm_regsA fixes them, s2 .. s5 free *)
  Definition arm_postA (F : actxA) (k : N) (T : atrsA) (sn st : word) (fsv : list cell) (d : DS) (m : mem)
      (gp tp s0 : word) (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) (X' : ascrA) (hv' h2' : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
               FR' (wz A_ARM_EXIT) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvA F RNG' d' s' m' /\ aframeA F T X' hv' sn st h2' fsv m' /\ afkA F m'
      /\ presFA F (winArmA F) m m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp.ASpPure.fl_relA (Z.of_N k) d d'.

  (** r12 (               gap 6): the arm's room, and a non-empty program (the dispatcher read the op byte at
      d_op_off < d_fe <= the program's length). The sites that read the program ask for it: A_flag.dsl_flag_specA,
      ArmReadA.rd_pre_ofA, A_hsiteS and A_ksiteS. As one premise, a proof that only passes arm_stmtA's premises through
      keeps its intros *)
  Definition arm_roomA (d : DS) : Prop := arm_room d /\ 0 < zlength (d_prog d).

  (** Orig/: the inlined arm's action: the step, then the loop's accounting (DslRunD.frame_iterD's
      `r <- dtD_step tgt opn ;; accountD (Z.of_N opn) r`), which the machine does before the join *)
  Definition arm_actA (k : N) : MD PStateA aptrA zt zobj unit :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD
      (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) k)
      (fun r => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslRunD.accountD (Z.of_N k) r).

  (** Orig/: premises ADDED to the patched statement, each with its reason:
      - [ac_sp F = ac_s1 F + A_TRF_SIZE]: way (A);
      - [aframeA] (with [cells_size fsv = 104]) and [afkA]: the arm reads its constants from target_run's frame and
        uses ten of its words, the two out slots and the fake frame's locals as its own;
      - the accounting headroom (the budget's increment is done: the loop head stores it before the jump) and
        [d_nbits d = 0] (the loop head zeroes nbits; the inlined dsl_flag is compiled knowing it): ArmStmtP's four;
      - [s5 = wz k]: the dispatcher leaves the op index there; the loop-carried registers through [arm_regsA].
      REMOVED: sp = wz (ac_sp F) (sp = s1 now), ra = the call's return, a0 = V, a1 = k (there is no call) *)
  Definition arm_stmtA (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      (* r14: the reservations every allocating site takes (the spine's dtarget_run_stmtA has them) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc ->
      ImplA.implMDA RNG (arm_actA k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Definition mutate_stmtA : Prop := arm_stmtA 27%N.

  (** r8: the cells a refusing arm's walk into exit() needs (U: DU/ExitKitU.exit_kitU). On ASan exit() runs through the
      runtime's at-exit path, which ExitKitU does not describe, so it is a Section Variable until the ASan exit kit
      states it; only arm_stmtAx and ser_refuse_stmtA mention it *)
  Variable exit_kitA : mem -> Prop.

  (** r8: [arm_stmtA] with ONE more premise, LAST: [exit_kitA m] (U's arm_stmtUx, set-15 route A). The machine record
      asks this form; [arm_stmtAx_of] lifts every non-refusing arm's [arm_stmtA] proof *)
  Definition arm_stmtAx (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      (* r14: the reservations every allocating site takes (the spine's dtarget_run_stmtA has them) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc -> exit_kitA m ->
      (* r24 (              ,           (B)): a free class-2 fake slot, for the one-shot calls' class-2 frame
         (ZcStmtA.zc_preA: compress2 / compress / uncompress2, arms 1 / 2); every other arm ignores it *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      ImplA.implMDA RNG (arm_actA k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Lemma arm_stmtAx_of : forall k, arm_stmtA k -> arm_stmtAx k.
  Proof. intros k H. unfold arm_stmtAx. intros. eapply H; eassumption. Qed.   (* Orig/: X, hv, h2 are not in the goal *)

  (** r21: [arm_stmtAx] with ONE more premise, LAST: target_run's frame record at the entry s0 ([trrec_okA]), for an
      arm whose site records a trace through target_run's frame (arm 2's uncompress2 window grant). The machine
      record asks it at k = 2 only; [arm_stmtAxT_of] lifts every other arm's proof *)
  (** Orig/: in the original the arms that need it are 3, 8, 12, 14, 18, 23, 27 (an inlined dsl_zalloc malloc
      unwinds through target_run's record; rows of ATRACES_A) and 22 (inflateSync's free); arm 2's window grant stops
      at uncompress2's s0 as before. The record is taken at the arm's own sp, [ac_s1 F] *)
  Definition arm_stmtAxT (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc -> exit_kitA m ->
      (* r24 (              ,           (B)): a free class-2 fake slot, for the one-shot calls' class-2 frame
         (ZcStmtA.zc_preA: compress2 / compress / uncompress2, arms 1 / 2); every other arm ignores it *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) ->
      ImplA.implMDA RNG (arm_actA k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Lemma arm_stmtAxT_of : forall k, arm_stmtAx k -> arm_stmtAxT k.
  Proof. intros k H. unfold arm_stmtAxT. intros. eapply H; eassumption. Qed.

  (* ------------------------------------------------------------------- *)
  (** *** kill: deflateEnd / inflateEnd from dsl_hclear's tail jump       *)
  (* ------------------------------------------------------------------- *)
  Definition MemInvKcA (F : actxA) (RNG : footprint) (i : N) (pv : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL : list ablk3) : Prop :=
    exists (errv : word),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (set_nthN i (pws c) pv) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ glob_shzA m
      (* r10: V's hull, its shadow writable and in the footprint (the teardown's dsl_hclear) *)
      /\ vhull_okA RNG m (V_A F)
      (* r11: the runtime facts snprintf / vsnprintf / fwrite read (      's PenvA) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA RNG m.
  Definition in_ablk3 (LB : list ablk3) (a : Z) : Prop := exists b, In b LB /\ ab3_addr b <= a < ab3_addr b + ab3_size b.
  (** the arena blocks are untouched by a destructor except the victim's 112-byte z_stream at [pv] *)
  Definition presArA (LA : list ablk3) (pv : Z) (m m' : mem) : Prop :=
    forall a, in_ablk3 LA a -> ~ (pv <= a < pv + 112) -> m' (wa a) = m (wa a).
  Definition KILL_STACK_A : Z := 32768.
  Definition kill_postA (F : actxA) (LA : list ablk3) (pv : Z) (c : vmc) (dc : DS) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvAc F RNG' (snd r) s' m' c /\ presFA F (fun _ => False) m m' /\ presArA LA pv m m'
      (* r18 (                   ): bounded at 2^47, as aclientA's stack clause (r8): a destructor frees through
         AI_free, whose aheap_pres keeps client addresses only below 2^47 *)
      /\ (forall a, bv_unsigned sp <= a < 2^47 -> m' (wa a) = m (wa a))
      /\ dinv (snd r) /\ kill_frame dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition kill_stmtA (entry : Z) (act : DS -> Monad.M PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    forall (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list ablk3),
      actx_siteA F -> fpA F RNG -> MemInvKcA F RNG i pv d s m c LA LBL -> dinv d ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A <= bv_unsigned sp <= ac_sp F - 32 ->   (* r5: `- 32` *)
      bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      ImplA.implMDA RNG (act (hclr i d)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ kill_postA F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' RNG' ms')
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegs)).

  (* ------------------------------------------------------------------- *)
  (** *** serialize: dsl_serialize(kind, p, n, &S) for the library kinds   *)
  (* ------------------------------------------------------------------- *)
  (** S lives in target_run's REAL frame on ASan: a3 = s1 + 384 *)
  (** Orig/: a3 = s1 + 568 (`add a3,s1,568` at + 0x9f8 and + 0x4920; h at 568, n at 576, truncated at 584). The
      word at 568 is also the arms' out slot, so S is NOT kept across an arm: the spine stores all three words
      before each call. Both calls are the spine's (the      loop's at + 0x9fc and expect-obj's at + 0x4928) *)
  Definition A_S_OFF : Z := 568.
  Definition A_SER_RA_SNAP : Z := (addr! (AddrA.f_target_run + 0xa00)).
  Definition A_SER_RA_OBJ  : Z := (addr! (AddrA.f_target_run + 0x4680)).
  (** Orig/: under way (A) S and the rest of target_run's frame lie BELOW ac_sp F, where presFA keeps nothing: the
      serializer statements say so themselves (the frame outside S's 20 bytes comes back as it was) *)
  Definition ser_frameA (F : actxA) (m m' : mem) : Prop :=
    forall a, ac_s1 F <= a < ac_sp F -> ~ (ac_s1 F + A_S_OFF <= a < ac_s1 F + A_S_OFF + 20) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition S_A (F : actxA) : Z := ac_s1 F + A_S_OFF.
  Definition winVSA (F : actxA) (a : Z) : Prop := winVA F a \/ S_A F <= a < S_A F + 20.
  Definition S_cells0A (m : mem) (F : actxA) : Prop :=
    rw_cells psegs m (S_A F) [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)].
  Definition S_cellsNA (m : mem) (F : actxA) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    rw_cells psegs m (S_A F)
      [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz (if zlength stream <=? 4194304 then 0 else 1))].
  Definition ser_postA (F : actxA) (RNG : footprint) (m : mem) (stream : list Z) (d : DS) (s : PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvA F RNG d s m' /\ S_cellsNA m' F stream /\ presFA F (winVSA F) m m'
      (* r19 (      's ASK 2): S's shadow, which the      loop's next call takes back *)
      /\ shz0 psegs m' (S_A F) 20 /\ shw psegs m' (S_A F) 20
      (* Orig/: target_run's frame outside S, LAST *)
      /\ ser_frameA F m m'.
  (** the two dsl_serialize call sites of target_run on ASan: @[a1115] and @[a1115] *)
  (** Orig/: @[a1115] and @[a1115]. The premise `ac_s1 F = ac_sp F` is false under way (A): it becomes
      `ac_sp F = ac_s1 F + A_TRF_SIZE`, and sp = wz (ac_s1 F) *)
  Definition ser_stmtA (kind : Z) (streamf : DS -> zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (c : vmc) (i : N) (o : zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> fpA F RNG -> MemInvAc F RNG d s m c -> dinv d -> S_cells0A m F ->
      (* r20 (              ,       ): S in target_run's real frame at ac_sp F + 384, above the serializer's own
         frame, and its shadow at entry, which every S access's check reads and the post keeps *)
      ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)
      -> shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_s1 F) -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
      (ra = wz A_SER_RA_SNAP \/ ra = wz A_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
          (ser_postA F RNG m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).
  (** r19 (      's ASK 1): dsl_serialize with a kind it has no case for (a live slot without a payload): a0 = 1,
      S and the state kept (dsl.c's [default: return 1]). True through ASpMach's lr_kindsA: a slot of the four
      library kinds always holds a payload, so the switch reaches its default case *)
  Definition ser_none_postA (F : actxA) (RNG : footprint) (m : mem) (d : DS) (s : PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvA F RNG d s m' /\ S_cells0A m' F /\ presFA F (winVSA F) m m'
      /\ shz0 psegs m' (S_A F) 20 /\ shw psegs m' (S_A F) 20
      (* Orig/: target_run's frame outside S, LAST *)
      /\ ser_frameA F m m'.
  Definition ser_none_stmtA : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (c : vmc) (i : N) (kind n : Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> fpA F RNG -> MemInvAc F RNG d s m c -> dinv d -> S_cells0A m F ->
      (* r20 (              ,       ): S in target_run's real frame at ac_sp F + 384, above the serializer's own
         frame, and its shadow at entry, which every S access's check reads and the post keeps *)
      ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)
      -> shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := None; h_n := n |} -> kind <> 0 ->
      sp = wz (ac_s1 F) -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
      (ra = wz A_SER_RA_SNAP \/ ra = wz A_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
          (ser_none_postA F RNG m d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).

  (** Orig/: [ser_refuse_stmtA] (r8: dsl_serialize's K_DEF entry with patch 13's window check firing, the machine
      exits DSL_REFUSE) is NOT in this edition: the original image has no patch 13, so its dsl_serialize has no such
      path (as           's ArmStmtP for the plain original). What stands in its place in the machine record is
      that record's matter, not this text's (the owner's list of        names the twin of P's lr_ser_nowin13, a
      fact of the library representation; not read by me) *)
End ArmStmtA.
