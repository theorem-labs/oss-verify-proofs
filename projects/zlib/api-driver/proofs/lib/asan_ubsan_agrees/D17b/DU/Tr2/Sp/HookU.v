(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged. Edits: 1 x DslSpec Require Import LibRepU; 0 x LibRepU. qualified. *)
(* THE HOOK CONTRACTS on U (Part D M2; ruling A of             's        note: owner pc-inflate, statement first, fit-checked
   by              and             , then frozen by md5, then proved). r5 = REPLACE of the frozen r4 (        ): the model's
   allocation oracle is the Section Variable [garb] instead of ZHooksD.G0 (            's oracle design       , team     
         ), with no tie: the hook walks never read it. Consumers instantiate it: G0 at the arm level, a walk's choice inside
   an allocating contract. Nothing else changes. r4 = ADDITIVE amendment of the frozen r3 (bc7257e8):
   a grant's post also gives the cells of the returned memory, [rw_cells m' (blk_addr blk + HOOK_HDR) [CB (items * size) body]]
   (malloc's rmalloc_post gives the block's bytes; r3 kept only the header, so no caller could write the memory it was
   granted: inflateInit2_ / deflateInit2_ / inflateCopy all store into it). Nothing else changes; every r3 consumer still fits.
   r3 = AMENDMENT of the frozen r2 (c939e99e):
   zalloc_hookU's frame set is [hook_X] =          's tick cell AND dsl.c's fa_n cell. r2 named the tick cell only, but
   fa_n (an image static in [       ,        ), not ralloc_static) is a client address of USpPres.rpres and the hook
   increments it, so r2 was unprovable. Consumers whose X must cover a hook call cite [hook_X].
   r2 over r1 (        ): HOOK_STACK_U 16384 -> 12288 (            's fit check (d)); zalloc_hookU gains
   [items * size + HOOK_HDR < 2^32], the request bound rmalloc_stmt admits.

   dsl.c's fault-injection hooks, which every z_stream of the driver carries (new_stream), as ONE call each of the model's
   [ZHooksD.hooksD req_fa garb] under [zliftD raw_malloc raw_free req_fa garb]:
   - fa_zalloc_hook(opaque, items, size) (graded UBSan: 32 instructions): fa_n++;               () (the schedule bit of the
     current tick, which it advances); denied -> NULL; else p = malloc(items * size + 32) (                     = j malloc),
     NULL -> NULL, else *(size_t* )p = items * size and it returns p + 32.
   - fa_zfree_hook(opaque, address): address = NULL -> returns; else free(address - 32) (a tail call).
   Model side: a grant is [ZA b (req_fa items size)] with b = the tick, replayed as one raw_malloc whose block joins the
   D-state's table at the front; a denial is [ZD tick]; both advance the tick. zfree b is [ZF b], replayed as raw_free of
   b's block and its removal from the table.
   Build it from:                     /                           (                ), the malloc / free contracts
   (DU/RMalloc_iface.v, RF_free_spec). Every address is the table's (AddrU), qualified, never Import. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the 32-byte header fa_zalloc_hook puts before the pointer it returns ([req_fa]'s 32) *)
Definition HOOK_HDR : Z := 32.
(** stack a hook may use below its entry sp: its own frame (32;                returns before malloc,                     
    is a `j malloc`) + RMALLOC_STACK / RFREE_STACK (8192) = 8224 at least; 12288 leaves 4032 for the caller's frame under
    ZD_STACK_U / ZI_STACK_U = 16384 (            's fit check (d),       ) *)
Definition HOOK_STACK_U : Z := 12288.
(** the client addresses a zalloc through the hook writes:          's tick (     ) and dsl.c's fa_n, both image statics
    of [       ,        ) outside ralloc_static, hence client addresses of USpPres.rpres *)
Definition hook_X (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrU.d_fa_n <= a < AddrU.d_fa_n + AddrU.dz_fa_n).

Section HookU.
  Context {rc : runConstT}.
  (** the model's allocation oracle: a grant's initial contents (ZHooksD.hooksD's [garb]); G0 at the arm level *)
  Variable garb : Z -> Z -> Z.

  (** the hooks' common PRE, in the order and form of ZiStmtDU.inflateInit2_stmtU's: the heap (LB = every block but the
      library's; LBL = the library's, in the D-state table's order),          's statics, errno, the auxv, the stack, the
      D-state fields the schedule reads, the block ids so far (freshness of a grant) *)
  Definition hook_pre (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv ra sp tp : word) (fc : bv 32)
      (lo ab : Z) : Prop :=
    RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
    /\ rw_cells psegs m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegs m
    /\ stk psegs m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + HOOK_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab
    /\ ab <= 2^47 /\ bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc
    /\ 0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + 1 < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d)
    /\ ids_ok (d_blocks d) (d_alloc_n d).

  (** [zalloc_hookU]: fa_zalloc_hook(opaque, items, size) = ONE [zalloc hk items size] of the model under zliftD.
      POST: back at ra with a0 = the grant's address + 32 (NULL when denied), every callee-saved register kept; the tick
      advanced once (granted or denied); a grant's block [b] = the tick, at the FRONT of the table, its heap block [NL]
      at the front of the library's list, its 8-byte header = items * size; nothing else of the D-state changes; the heap,
               's statics, the stack, errno, the auxv are kept as invariants; every client address but [hook_X] (the tick
      cell and fa_n) is untouched ([rpres]). *)
  Definition zalloc_hookU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 ->        (* zlib's uInt arguments, zero-extended in a1 / a2 *)
      items * size + HOOK_HDR < 2^32 ->               (* the malloc request rmalloc_stmt admits (zlib's are < 2^24) *)
      implM psegs (zliftD raw_malloc raw_free req_fa garb (fun hk => zalloc hk items size) d) st
        (fun r st' ms' => let '(o, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1
                         (Z_to_bv 64 (match NL with [blk] => blk_addr blk + HOOK_HDR | _ => 0 end))
                         a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             (* the D-state: the replay's grant prepended, one tick, nothing else *)
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
             /\ match o with
                | None => nb = [] /\ NL = []
                | Some (b, _) => b = Z.to_N (d_alloc_n d) /\ exists p, nb = [(b, (p, req_fa items size))]
                end
             (* the heap: the grant's block joins, in table order; its header *)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ (forall blk, In blk NL -> rw_cells psegs m' (blk_addr blk) [C8 (Z_to_bv 64 (items * size))]
                                          /\ exists body, rw_cells psegs m' (blk_addr blk + HOOK_HDR) [CB (Z.to_nat (items * size)) body])
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) hook_X m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrU.f_fa_zalloc_hook) fc None m (seg_rom psegs)).

  (** [zfree_hookU]: fa_zfree_hook(opaque, address of block b + 32) = ONE [zfree hk b] under zliftD, for a block [b] of
      the D-state's table (its heap block [blk] in the library's list). POST: back at ra, callee-saved kept; b and its
      heap block leave the table and the list (the remaining library list [LBL'] keeps the table's order); the tick and
      everything else of the D-state are unchanged; every other client address is untouched. *)
  Definition zfree_hookU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (b : N) (blk : block),
      hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      bmap (d_blocks d) LBL b = Some blk ->
      implM psegs (zliftD raw_malloc raw_free req_fa garb (fun hk => zfree hk b) d) st
        (fun r st' ms' => let '(_, d') := r in
           exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                  (m' : mem) (errv' : word) (LBL' : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_blocks d (blk_remove b (d_blocks d))
             /\ lbl_rel (blk_remove b (d_blocks d)) LBL' /\ RHEAP st' (LB ++ LBL') m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL') (bv_unsigned sp) (fun _ => False) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (blk_addr blk + HOOK_HDR)) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrU.f_fa_zfree_hook) fc None m (seg_rom psegs)).

End HookU.
