(*                                SITE STATEMENT dsl_zalloc_spec_r2 (RULING R3) = the 11-15 UBSan lemma dsl_zalloc_spec,
                                                                        (its vocabulary: the same file, U_DSL_ZALLOC :36,
   ZALLOC_STACK :38, the section hypotheses MALLOC / LBUF / LLIVE / LHDR :42-46, zgrant :49, vwin_al / zalloc_pres :93-94,
   dsl_zalloc_post :113), carried to r2          UBSAN (pin                     , lps         ). Text taken from the
   plain-tactic source w2 D17b/DU/Sp/U_zalloc.v (lines 34-48, 112-113, 151-181; statement lines md5-equal to the package's).
   r2 changes: none but the address table (U_DSL_ZALLOC = AddrU.f_dsl_zalloc of the r2 UBSan AddrU). The section hypotheses
   become premises of the statement (rmalloc_stmt first, then L and its three limits), T H become explicit binders.
   Checked against the r2 UBSan pin (objdump, function-relative): dsl_zalloc+0x0..dsl_zalloc+0xa8 is the 11-15 shape
   instruction for instruction (frame 32: ra +24, s0 +16, s1 +8, s2 +0; cap test n > 65536 -> NULL; the UBSan alignment
   guard on V (andi 7 -> trap at dsl_zalloc+0xa8); live cap 4194304 -> NULL; jal tramp_alloc_raw_malloc (= j malloc) with ra
   dsl_zalloc+0x60; NULL -> NULL; memset(h, 0, total); the 16-alignment guard; h->size, h->next, V.arena, V.live; the
   overflow guard; return h + 16). Callers on r2 UBSan: target_run+0x22c, +0x23c, +0x24c, +0x25c (U_S02_R) and the arms.
   Module (       ): OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sites.dsl_zalloc_spec_r2 (file                  ).
   Use: [Hypothesis dsl_zalloc_spec_r2 : dsl_zalloc_spec_stmt_r2.] (R3.2: the hypothesis carries the site name).
           comment-only revision (    address audit: the two cap constants in decimal; module line); statement unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocTree. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Definition U_DSL_ZALLOC : Z := AddrU.f_dsl_zalloc.
Definition ZALLOC_STACK : Z := 32 + RMALLOC_STACK.

Section Zalloc.
  Context {rc : runConstT} {T H : Type}.

  (** the D-state after a granted allocation of [t] bytes at model pointer [p] (DslPrimD.dsl_zalloc's update) *)
  Definition zgrant (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
    sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

  (** what the CALL preserves for the caller: every client address of the allocator interface (stack at/above sp,
      image data outside the allocator statics, the blocks of [LB]) except V's arena/live fields [vA+176, vA+192) *)
  Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.
  Definition zalloc_pres (LB : list block) (sp vA : Z) (m m' : word -> option byte) : Prop := rpres LB sp (vwin_al vA) m m'.

  (** what the caller gets back; [r] = (granted?, d') of the model *)
  Definition dsl_zalloc_post (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32) (ra : word)
      (sp vA n : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block) (lo B : Z) (m : word -> option byte)
      (r : bool * dstate bptr T H) (s' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte) (errv' : word),
      ms' = MS (mkR ra (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' B /\ ps_so s' = ps_so s
      /\ zalloc_pres LB sp vA m m'
      /\ match r with
         | (true, d') => exists (p : bptr) (A : Z) (m2 : word -> option byte),
             d' = zgrant d p (16 + n) /\ a0 = Z_to_bv 64 (A + 16) /\ rblock_range A (16 + n) /\ mv_live v + (16 + n) <= 4194304
             /\ rheap_pres LB sp m m2 /\ munch [(A, A + (16 + n)); (vA + 176, vA + 192); (sp - 32, sp)] m2 m' /\ wmono psegs m2 m'
             /\ RHEAP s' ((p, A, 16 + n) :: LB) m'
             /\ rw_cells psegs m' A [C8 (Z_to_bv 64 (mv_arena v)); C8 (Z_to_bv 64 (16 + n)); CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))]
             /\ VAT psegs m' vA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_arena v A (mv_live v + (16 + n)))
         | (false, d') => (65536 < n \/ 4194304 < mv_live v + (16 + n)) /\ d' = d /\ a0 = Z_to_bv 64 0
                          /\ munch [(sp - 32, sp)] m m' /\ wmono psegs m m' /\ RHEAP s' LB m' /\ VAT psegs m' vA v
         end.
End Zalloc.

(** the 11-15 lemma [dsl_zalloc_spec] as it reads outside its section: the section hypotheses MALLOC, L, LBUF, LLIVE, LHDR
    and the section types T H as premises / binders *)
Definition dsl_zalloc_spec_stmt_r2 {rc : runConstT} : Prop :=
  forall (T H : Type), rmalloc_stmt ->
  forall (L : dsl_limits), DSL_BUF_MAX L = 65536%N -> DSL_LIVE_MAX L = 4194304%N -> DSL_ARENA_HDR L = 16%N ->
  forall (sp vA n lo B : Z) (v : vmc) (d : dstate bptr T H) (s : PState) (LB : list block)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32) (errv : word)
      (x1 x3 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA v -> vmc_wf v -> vA mod 8 = 0 -> sp <= vA -> vA + VSIZE <= B -> mv_live v = d_live d -> 0 <= mv_live v <= 4194304 ->
    0 <= n < 2^64 ->
    RHEAP s LB m -> rauxv_ok m B -> sp <= B -> B <= 2^47 -> stk psegs m lo sp -> ATOP <= lo -> AddrU.img_hi <= lo -> lo <= sp - ZALLOC_STACK -> sp mod 16 = 0 ->
    rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m -> frm0 fc ->
    implM psegs (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc PState bptr T H raw_malloc L (Z.to_N n) d) s
          (@dsl_zalloc_post rc T H x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp vA n v d s LB lo B m)
          (MS (mkR x1 (Z_to_bv 64 sp) x3 (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 n) x12 x13 x14 x15 x16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
              F (Z_to_bv 64 U_DSL_ZALLOC) fc None m (seg_rom psegs)).
