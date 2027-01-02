(* s5 (      ,                 ),            (G2, ORIG_T asan, the ASan ORIGINAL image): Orig/ OWNER EDITION r0 over
   the mover's twin           the spine's cut-point predicates and its private frame cells FOR THE ORIGINAL
   target_run (dsl_step inlined). Definitions only. What differs from the twin (the patched text's shape is kept
   wherever the original allows):
   - way (A): ac_sp F = ac_s1 F + 704 (ArmStmtA.A_TRF_SIZE), the TOP of the real frame; sp = s1 = ac_s1 F in every
     register file. BaseA's stk / stack-shadow clauses below ac_sp F therefore cover the real frame too; sprivA's
     three clauses over [ac_sp F, SPE) now speak of the 0 or 16 bytes above it;
   - sprivA: the real frame is the CONTRACT's cell list (ArmStmtA.aflo_cells: the 71 words from s1; then the out
     slot 568, S's two words, the second out slot 592) with the spine's words [T : atrsA] and the arms' scratch
     [X : ascrA], then the pad [s1 + 600, SPE - 104) (0 or 16 bytes), then the 13 saves at [SPE - 104, SPE). The
     patched record trslotsA is gone (ASpFrame r0);
   - fkprivA: the fake frame outside V AND outside the arms' locals: header, [F + 1128, F + 1264), the line buffer
     at F + 1264, [F + 1504, F + 2040), the slot's flag word; the shadow's two parts the arms never write (ASpFrame's
     fksh_hd_cells at + 0, fksh_tl_cells at + 141). The locals and their shadow are ArmStmtA.afkA, which the spine
     holds between arms and hands to each arm;
   - slots_invA: over atrsA (the run's inputs, the repeat counter); the constants need no clause any more: they are
     literal in aflo_cells;
   - the register files: s0 = SPE, s1 = the frame base, s5 = 0x4010 (the second scratch block's request; the join
     reloads it from 520(s1)), s6 = the FNV basis, s7 = the fake frame's shadow, s8 = the shadow base, s9 = 1,
     s10 = V + 576, s11 = V; s2, s3, s4 free. At the repeat head (target_run + 0x53c) a0 = rep;
   - winFA: the real frame from ac_s1 F (not ac_sp F).
   r0          built in my trial tree (1.52 s;        's YES and the owner       's YES were on r0).
   r1 (          ): [sprivA] is restated: the same cells of [s1, SPE), cut at the contract's frame end s1 + 704:
   the arm contract's [aframeA .. fsv], and a NEW [sprestA] (the bytes above the frame, tied to [fsv], the pad and
   the saves by one equation; the fake frame's private parts; the three clauses over [ac_sp F, SPE)). r0's
   helper [sframe_cells] is gone. See the comments at the two definitions. Nothing else differs from r0. *)
(* reloc14 3580f2ba2382c3a2f7114218d65cecef *)
(*            ((e) the ASan spine, r0 DRAFT,           , against ArmStmtA r6; rebased on r7 when it lands): the ASan
   twin of               the spine's cut-point predicates and its private frame cells. Definitions only.
   - The context is ArmStmtA's actxA (ac_sp = ac_s1 = target_run's aligned real frame, ac_fr = its fake frame F,
     V = F + 32, ac_fk = the callers' fake frames and F's block) plus the entry sp SPE.
   - BaseA is U's BaseU on the ASan image plus the ASan cells (rt_cellsA, glob_shzA, glob_shzS, the stack shadow
     below ac_sp); the heap is AHEAP over (ac_lb ++ arena ++ library) and the fake frames, as in MemInvAc.
   - sprivA is U's spriv over the ASan frame: the 43 slots, the fake-frame base slot, S, the saves, and the parts of
     the fake frame outside V (header, redzones, line buffer, slot flag word) with their shadow. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpecA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
Local Notation al_fake := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake.
Local Notation fflag := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag.

(** ** The fake frame outside V: header, middle redzone, line buffer, right redzone and the rest of the class-5 slot,
    the slot's flag word; and the shadow of the non-V parts (f1 x4; f2 x17, the line buffer's f8 x30 (the summary
    unpoisons it around snprintf / fwrite and poisons it back), f3 x8) *)
(** Orig/: the frame is F .. F + 2048 (class 5): header [F, F + 24) and its unused word; the arms' locals
    [F + 32, F + 480) and V [F + 480, F + 1128) are NOT here (ArmStmtA.afkA; MemInvAc's VAT); [F + 1128, F + 1264);
    the line buffer [F + 1264, F + 1504); the rest [F + 1504, F + 2040); the flag word at F + 2040. Shadow: f1 x4
    at + 0; from + 141 f2 x17, f8 x30 (the line buffer), f3 x8 *)
Definition fkprivA (F : actxA) (m : mem) : Prop :=
  rw_cells psegs m (ac_fr F) fkhdr_cells
  /\ (exists j, rw_cells psegs m (ac_fr F + 24) [CB 8 j])
  /\ (exists j, rw_cells psegs m (ac_fr F + 1128) [CB 136 j])
  /\ (exists line, rw_cells psegs m (ac_fr F + A_TR_LINE) [CB 240 line])
  /\ (exists j, rw_cells psegs m (ac_fr F + 1504) [CB 536 j])
  /\ rw_cells psegs m (ac_fr F + 2040) [C8 (wz (fflag (ac_L F) A_TR_FKC (ac_fr F)))]
  /\ rw_cells psegs m (shadow_of (ac_fr F)) fksh_hd_cells
  /\ rw_cells psegs m (shadow_of (ac_fr F) + A_FKSH_TL) fksh_tl_cells.

(** ** Spine-private cells: the 43 slots, the 24 unused bytes, the fake-frame base slot, S (20 bytes) as junk between
    serializations, the 13 saves at [SPE - 104, SPE); the fake frame outside V; the real frame [ac_sp, SPE) as stack
    (every byte known, for the post's stk) and its shadow, zero and writable (the arms restate none of these) *)
(** Orig/: the real frame from s1 as the contract's cells, the pad up to the saves, the saves; the fake frame's
    private parts; the bytes [ac_sp F, SPE) above the contract's frame as stack with zero, writable shadow. The
    frame slot 560 (the fake frame's base) is a constant of aflo_cells. [pad] is 0 or 16 bytes: its size says where
    s1 lies under SPE (ASpFrame.tr_s1_cases) *)
(** Orig/ r1 (          ): THE SAME CELLS, CUT WHERE THE CONTRACT CUTS THEM. r0          cut [s1, SPE) at s1 + 600
    (the frame's words, a pad, the 13 saves at SPE - 104). The arm contract (ArmStmtA.aframeA) takes and gives back
    the frame [s1, s1 + 704) as ONE cell list ending in 104 bytes [fsv]; so here: [fsv] (the frame's last 104
    bytes), [top] (the bytes [ac_sp F, SPE): none, or 16), and what they are: [fsv ++ top = pad ++ sv_cells sv]
    (the pad, none or 16 bytes, then the 13 saves). The spine hands [aframeA .. fsv] to an arm as it is and gets it
    back from the arm's post; the epilogue reads the saves through the equation. r0's [sframe_cells] is gone *)
(** [sprestA]: what is private to the spine BESIDE the contract's frame, for a frame whose last 104 bytes are
    [fsv]: the bytes above the frame and what [fsv] and they are (the pad, then the saves); the fake frame's
    private parts; the three clauses over [ac_sp F, SPE). An arm keeps all of it (ASpKitS.sprestA_presFA) *)
Definition sprestA (F : actxA) (SPE : Z) (sv : svregs) (fsv : list cell) (m : mem) : Prop :=
  (exists top pad : list cell,
     Z.of_nat (cells_size top) = SPE - ac_sp F
     /\ fsv ++ top = pad ++ sv_cells sv
     /\ rw_cells psegs m (ac_sp F) top)
  /\ fkprivA F m
  /\ shz0 psegs m (ac_sp F) (SPE - ac_sp F)
  /\ stk psegs m (ac_sp F) SPE
  /\ shw psegs m (ac_sp F) (SPE - ac_sp F).
(** the spine-private cells: the contract's frame (ArmStmtA.aframeA) and the rest *)
Definition sprivA (F : actxA) (SPE : Z) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (sv : svregs) (m : mem) : Prop :=
  exists fsv : list cell,
    cells_size fsv = 104%nat /\ aframeA F T X hv sn st h2 fsv m /\ sprestA F SPE sv fsv m.

(** the run-constant slots (set by the prologue, read inside the repeats) against the context and [K] *)
(** Orig/: the constants are literal in ArmStmtA.aflo_cells; what is left to relate is the run's inputs: the
    config and payload pointers and lengths (328 .. 352), repeats (288), step_max (312), terse (320), the seed
    (360), config[0] & 3 = repeats - 1 (368; the repeat loop's bound). The repeat counter (456) and the two flag
    words (248, 256) have their own clauses (rep_slotA, flags_slotsA) *)
Definition slots_invA (F : actxA) (K : spconst) (T : atrsA) : Prop :=
  at_cfg T = ac_cfg F /\ at_pay T = ac_pay F
  /\ at_pay_len T = zlength (k_prog K) /\ at_cfg_len T = zlength (k_cfg K)
  /\ at_repeats T = k_repeats K /\ at_c03 T = k_repeats K - 1 /\ at_terse T = zb (k_terse K)
  /\ at_step_max T = k_step_max K
  /\ at_seed T = seed_of (nth 1 (k_cfg K) 0).
(** the repeat counter's slot (456): the number of the repeat that runs *)
Definition rep_slotA (T : atrsA) (rep : Z) : Prop := at_rep T = rep.

(** the run constants every repeat re-installs in the D-state (USpInv.dconst over the ASan D-state) *)
Definition dconstA (K : spconst) (d : DS) : Prop :=
  d_prog d = k_prog K /\ d_cfg d = k_cfg K /\ d_repeats d = k_repeats K /\ d_terse d = k_terse K /\ d_step_max d = k_step_max K.

(** r2 (          ): the ONE flag slot (256: any_failed) as the glue's Gallina value. r2 has no status word: RE
    stores 1 at 256(s1) when V.failed is set (`lw a0,136(s10)` / `sd a0,256(s1)` at target_run+0x62ec / +0x62f8), X
    returns any_failed ? 3 : 0 (`ld a0,256(s1)` at +0x6310). The 11-15 text had two words (248 any_failed, 256
    status) and a [status] argument; the argument is gone (the plain r2 vocabulary dropped its status word the same
    way) *)
Definition flags_slotsA (T : atrsA) (any_failed : bool) : Prop :=
  at_f256 T = zb any_failed.

(** ** Register files. r2 (          ,                        +              over the r2 spine): gp / tp pinned to the
    context; mkR's order (ra sp gp tp t0 t1 t2 s0 s1 a0 .. a7 s2 .. s11 t3 .. t6): sp = s1 = the frame base, s0 = SPE
    (the frame pointer; X's `add sp,s0,-704` at target_run+0x6360), s5 = 1 (`li s5,1` at +0x41c and at the join +0x56d8;
    the teardown's outer tail tests `bltu s5,s3` at +0x60c8), s6 = the shadow base (+0x39c), s7 = the fake frame's
    shadow (+0xec), s8 = FB + 160 (+0x3e4; reloaded from 520(s1) at +0x56c8), s9 = V + 576 (&V.h[16], +0x510),
    s10 = V (+0x390), s11 = V + 192 (&V.h[0], +0x4f0); s2, s3, s4 free. The inlined arm's own file
    (ArmStmtA.arm_regsA) is this one with s5 a binder (the op index is in s4 at its entry). 11-15: s5 = 0x4010,
    s6 = the FNV basis, s8 = the shadow base, s9 = 1, s10 = V + 576, s11 = V *)
Definition lregsA (F : actxA) (SPE : Z) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) (wz (ac_s1 F)) x10 x11 x12 x13 x14 x15 x16 x17
      x18 x19 x20 (wz 1) (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576))
      (wz (V_A F)) (wz (V_A F + 192)) x28 x29 x30 x31.
(** at the repeat head target_run+0x544: a0 = rep, which the first instruction stores to 480(s1). r2: the repeat head
    also reads s3 = 8208 (the first scratch block's request + 16, `mv a0,s3` at +0x5dc) and s4 = config_len (stored
    into V at +0x570): the fragments that reach it pass them in x19 / x20 (T from the prologue, RE from E0's reloads
    `ld s4,336(s1)` / `ld s3,392(s1)` at +0x6124 / +0x6128) *)
Definition hregsA (F : actxA) (SPE rep : Z) (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  lregsA F SPE x1 x5 x6 x7 (wz rep) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31.
(** the loop file is the arm's file: ArmStmtA.arm_regsA with the loop's values in s0 and s5 *)
Lemma lregsA_arm : forall F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31,
  lregsA F SPE x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31
  = arm_regsA F x1 (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 (wz SPE) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
      (wz 1) x28 x29 x30 x31.
Proof. reflexivity. Qed.

(** ASan's unwinder at target_run's own heap calls (SpineStmtA's ruling item), over the saved s0 / ra *)
Definition unw_okA (F : actxA) (SPE : Z) (sv : svregs) : Prop :=
  4096 <= bv_unsigned (sv1 sv) /\ bv_unsigned (sv1 sv) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC
  /\ bv_unsigned (sv1 sv) <> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC
  /\ atr_cstop (ac_L F) (wz SPE) (sv8 sv)
  /\ (forall r, In r A_TR_MALLOC_RAS ->
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: r :: atr_unw (ac_L F) (wz SPE) (sv1 sv))
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)))
  /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw (ac_L F) (wz SPE) (sv1 sv))
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F)).

(** what every spine fragment may write: target_run's frames and their shadow (the window handed to presFA) *)
Definition winFA (F : actxA) (SPE : Z) (a : Z) : Prop :=
  (ac_s1 F <= a < SPE)   (* Orig/: the real frame starts at s1, 704 below ac_sp F *)
  \/ (ac_fr F <= a < ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize A_TR_FKC).

Section Inv.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable glob_shzA : mem -> Prop.

  (** the conjuncts of MemInvAc that do not mention V, the arena or the library *)
  Definition BaseA (F : actxA) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists errv : word,
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so st)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ glob_shzA m /\ glob_shzS m /\ shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)
      (* ArmStmtA r11's mirror: the runtime facts snprintf / vsnprintf / fwrite read (the footprint half follows from
         fpA,       's penvA_rng_of_fpA) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.PenvA.penvA_m m.

  (** dsl.c's statics between dsl_end and the next dsl_begin: sc_* NULL, ihdr zero, fa_ready 1, the armed flag any *)
  Definition statics0A (m : mem) : Prop :=
    (exists armed : Z, 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)])
    /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]
    /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]
    /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)].

  (** [a1115], the repeat head: V is 648 bytes of anything with zero shadow (memset next), no arena, no library *)
  Definition RepHeadA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    (exists vjunk : list cell, rw_cells psegs m (V_A F) vjunk /\ cells_size vjunk = 648%nat)
    /\ shz0 psegs m (V_A F) A_V_SIZE /\ statics0A m
    /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m /\ BaseA F d st m
    (* V's hull with writable shadow, as MemInvAc's last conjunct (R's memset of V asks it) *)
    /\ vhull_okA RNG m (V_A F).

  (** the exit of the dsl_begin fragment R: V live and related to [d], the four scratch blocks = the arena, zeroed,
      their payload addresses in sc_in .. sc_win, ihdr zero, no library block *)
  Definition BegunA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc) (LA : list ablk3) (armed : Z) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA
      /\ d_arena d = [(p4, 32784); (p3, 32784); (p2, 16400); (p1, 8208)]
      /\ LA = [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ rw_cells psegs m (A1 + 16) [CB (Z.to_nat 8192) (repeat (Z_to_bv 8 0) (Z.to_nat 8192))]
      /\ rw_cells psegs m (A2 + 16) [CB (Z.to_nat 16384) (repeat (Z_to_bv 8 0) (Z.to_nat 16384))]
      /\ rw_cells psegs m (A3 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))]
      /\ 0 <= armed < 256 /\ rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 armed)]
      /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 1)]
      /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
      /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))]
      /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))]
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA F d st m /\ vhull_okA RNG m (V_A F).

  (** after dsl_end (E0a): the library holds nothing, the statics are back to statics0A, V and the arena still live *)
  Definition EndedA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc) (LA : list ablk3),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F ++ LA) ++ ac_fk F) m
      /\ statics0A m /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA F d st m /\ vhull_okA RNG m (V_A F).

  (** after the arena release (E0): no heap block but the caller's; V unchanged (its arena field stale) *)
  Definition FreedA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    exists (c : vmc),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d /\ 0 <= mv_arena c < 2^64
      /\ AHEAPa (ac_L F) RNG (psa_m st) (map to_ablock (ac_lb F) ++ ac_fk F) m
      /\ statics0A m /\ shz0 psegs m (V_A F) A_V_SIZE /\ BaseA F d st m /\ vhull_okA RNG m (V_A F).

  (** after the summary (S0): as FreedA with d_arena = [] *)
  Definition SummedA (F : actxA) (RNG : footprint) (d : DS) (st : PStateA) (m : mem) : Prop :=
    FreedA F RNG d st m /\ d_arena d = [] /\ d_live d = 0.
End Inv.
