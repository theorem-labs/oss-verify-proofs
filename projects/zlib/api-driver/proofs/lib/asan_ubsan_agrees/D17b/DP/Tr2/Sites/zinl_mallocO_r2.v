(*                              SITE zinl_mallocO_r2 (        R3,    ,     for       ,    ), from 11-15 D17b/DP/Sp/P_zinlO.v
   l.95 (zinl_mallocO, Section ZinlRawO l.73-192 with its Section hypothesis MALLOC : rmalloc_stmt l.75), carried to r2 fa6ddf48
   PLAIN (pin                     , lps         ). Text taken from the plain-tactic source w2 D17b/DP/Sp/P_zinlO.v.
   Its vocabulary, carried here word for word (no built r2 module holds it yet): P_zinlO.v l.68 ZINL_STACK_P, l.79 zinl_malP,
   l.86 zinl_mal_postO; D17b/DP/Sp/P_zalloc.v l.27 P_RAW_MALLOC, l.39 zgrant (Section Zalloc's {T H} made explicit binders),
   l.79 vwin_al (used by zinl_grantO_r2).
   r2 changes: P_RAW_MALLOC = AddrP.f_tramp_alloc_raw_malloc (11-15                             ; on r2 the AddrP name
                          is an alias of it). Checked against the r2 plain pin: tramp_alloc_raw_malloc+0x0 is one instruction,
   j malloc (11-15                       the same). The Section hypothesis MALLOC becomes the statement's first premise.
   Who calls it on r2 plain: the inlined dsl_zalloc copies in target_run (arms 3, 8, 12, 14, 18, 23, 27; e.g. arm 12's jal at
   target_run+0x808, return target_run+0x80c). Proof owner:        (11-15 proof P_zinlO.v l.104-155: the jump, then MALLOC).
   Use as a Section Hypothesis named zinl_mallocO_r2 : zinl_mallocO_r2_stmt (with MALLOC : rmalloc_stmt alongside). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** P_zalloc.v l.27: the allocator wrapper the inlined copies call (one jump to malloc) *)
Definition P_RAW_MALLOC : Z := AddrP.f_tramp_alloc_raw_malloc.

(** P_zalloc.v l.39: the D-state after a granted allocation of [t] bytes at model pointer [p] (DslPrimD.dsl_zalloc's update) *)
Definition zgrant {T H : Type} (d : dstate bptr T H) (p : bptr) (t : Z) : dstate bptr T H :=
  sd_arena_calls (sd_live (sd_arena d ((p, t) :: d_arena d)) (d_live d + t)) (N.succ (d_arena_calls d)).

(** P_zalloc.v l.79: V's arena / live words *)
Definition vwin_al (vA : Z) (a : Z) : Prop := vA + 176 <= a < vA + 192.

(** P_zinlO.v l.68: the stack room a copy needs below its sp: malloc's alone *)
Definition ZINL_STACK_P : Z := RMALLOC_STACK.

Section ZinlRawO_r2.
  Context {rc : runConstT}.

  (** P_zinlO.v l.79: the memory at malloc's return *)
  Definition zinl_malP (lo B sp n : Z) (st st' : PState) (LB : list block) (m m2 : mem) (p : bptr) (A : Z) (errv2 : word) : Prop :=
    mem_inv psegs m2 /\ stk psegs m2 lo sp /\ rw_cells psegs m2 RERRNO [C4 errv2] /\ rauxv_ok m2 B
    /\ rheap_pres LB sp m m2 /\ ps_fa st' = ps_fa st /\ ps_so st' = ps_so st
    /\ rblock_range A (16 + n) /\ RHEAP st' ((p, A, 16 + n) :: LB) m2
    /\ (exists junk : list byte, rw_cells psegs m2 A [CB (Z.to_nat (16 + n)) junk]).

  (** P_zinlO.v l.86: the machine at malloc's return: ra, sp, gp, tp, s0 .. s11 kept; a0 = the block; the model's step is done *)
  Definition zinl_mal_postO (x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo B sp n : Z) (d : DS) (st : PState) (LB : list block) (m : mem) : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m2 : mem) (errv2 : word) (p : bptr) (A : Z),
      ms' = MS (mkR x1 (wz sp) x3 (wz RATP) t0 t1 t2 x8 x9 (wz A) a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               FR (ret_pc x1) fc None m2 (seg_rom psegs)
      /\ r = (true, zgrant d p (16 + n))
      /\ zinl_malP lo B sp n st st' LB m m2 p A errv2.

  (** P_zinlO.v l.95: THE ALLOC, at the callee level of tramp_alloc_raw_malloc: a0 = 16 + n, any ra, the site's own sp *)
  Definition zinl_mallocO_r2_stmt : Prop :=
    rmalloc_stmt ->
    forall (lo B sp n : Z) (d : DS) (st : PState) (LB : list block) (m : mem) (FR : bvmap 5 word) (fc : bv 32) (errv : word)
           (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      RHEAP st LB m -> rauxv_ok m B -> sp <= B -> B <= 2 ^ 47 -> stk psegs m lo sp -> ATOP <= lo -> lo + ZINL_STACK_P <= sp ->
      rw_cells psegs m RERRNO [C4 errv] -> mem_inv psegs m ->
      0 <= n <= 65536 -> 0 <= d_live d -> d_live d + (16 + n) <= 4194304 ->
      implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st
        (zinl_mal_postO x1 x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc lo B sp n d st LB m)
        (MS (mkR x1 (wz sp) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (16 + n)) x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_RAW_MALLOC) fc None m (seg_rom psegs)).
End ZinlRawO_r2.
