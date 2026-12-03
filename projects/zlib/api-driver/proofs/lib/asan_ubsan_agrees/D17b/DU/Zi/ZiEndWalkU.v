(** * DU/Zi/ZiEndWalkU: inflateEnd on U, LAYER 1 (pc-inflate, Part D; the machine half of KILL_INF_U): the walk's contract
    in BYTES, representation-free, as ZiCopyWalkU is for inflateCopy.
    inflateEnd(strm = pv) on the graded UBSan build: 43 instructions, frame 16, one zfree through the stream's hook per
    block (dsl.c's fa_zfree_hook): the window's when the state has one, then the state's; then strm->state = Z_NULL,
    Z_OK. The model is ONE [zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateEnd_m hk s (mkZCall [] 0 z)) d].
    PRE: a VALID stream (inflateStateCheck passes: the kill's srep_inf gives it): the z_stream (state = S, dsl.c's
    hooks; a client range of the heap but the library's blocks: the kill's z_stream lies in an arena block),
    the state's strm / mode / window cells, the state's and the window's blocks as the D-state's table names
    them, and the zfree hook's PRE (HookRawU.zfree_hook_raw).
    POST: the freed ids [ie_frees s] (window first, then the state: the replay's order) leave the table ([brems]) and
    the library's block list ([lrems]), the tick is unchanged, the z_stream's state field is 0, and every other client
    address of the remaining heap is untouched. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyU ZiCopyWalkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** stack inflateEnd may use below its entry sp: its frame (16) + a hook call (HOOK_STACK_U) = 12304, within
    ArmStmtP.KILL_STACK_U *)
Definition IE_STACK_U : Z := 16384.

(** the z_stream's 32 bytes inflateEnd reads and writes: state (56), zalloc (64), zfree (72), opaque (80) *)
Definition zs4_cells (state za zf opq : Z) : list cell :=
  [C8 (Z_to_bv 64 state); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq)].

(** the cells above ARE the table's layout *)
Lemma ie_layout_ok : IST_SIZE = 7176 /\ IS_STRM = 0 /\ AddrU.o_inflate_state__mode = 8 /\ IS_WINDOW = 88
  /\ AddrU.o_z_stream__state = 56 /\ AddrU.o_z_stream__zalloc = 64 /\ AddrU.o_z_stream__zfree = 72
  /\ AddrU.o_z_stream__opaque = 80.
Proof. vm_compute. repeat split. Qed.

(** the ids inflateEnd frees, in the replay's order (the log is newest first: the window's ZF, then the state's) *)
Definition ie_frees (s : inflate_state) : list N :=
  match is_window_blk s with Some b => [b; is_self_blk s] | None => [is_self_blk s] end.

Section ZiEndWalkU.
  Context {rc : runConstT}.

  Definition end_walkU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (z : zstrm) (pv S W : Z) (opq mode : Z),
      (* the zfree hook's PRE for the whole call (HookRawU.zfree_hook_raw, with inflateEnd's stack) *)
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + IE_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the z_stream: its state, dsl.c's hooks *)
      rw_cells psegs m (pv + 56) (zs4_cells S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq) ->
      0 < pv -> pv + ZS_SIZE <= 2^47 -> pv mod 8 = 0 -> rclient_range LB (bv_unsigned sp) pv ZS_SIZE -> pv + ZS_SIZE <= ab ->
      (* the state: strm = pv, a valid mode, the window pointer *)
      rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE ->
      is_mode s = mode -> Inflate.inflateStateCheck s = false ->
      (* the state's block and the window's, as the table names them (two ids) *)
      (exists bS, bmap (d_blocks d) LBL (is_self_blk s) = Some bS /\ S = blk_addr bS + HOOK_HDR) ->
      match is_window_blk s with
      | Some bw => exists bW, bmap (d_blocks d) LBL bw = Some bW /\ W = blk_addr bW + HOOK_HDR /\ bw <> is_self_blk s
      | None => W = 0
      end ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateEnd_m hk s (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ zr = zret0 z Z_OK
             (* the D-state: the freed ids leave the table; nothing else changes *)
             /\ d' = sd_alloc_n (sd_blocks d (brems (ie_frees s) (d_blocks d))) (d_alloc_n d)
             (* the heap: their blocks leave the library's list *)
             /\ RHEAP st' (LB ++ lrems (ie_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             (* strm->state = Z_NULL; every other client address of the remaining heap is untouched *)
             /\ rw_cells psegs m' (pv + 56) (zs4_cells 0 AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq)
             /\ rpres (LB ++ lrems (ie_frees s) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrU.o_z_stream__state <= a < pv + AddrU.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrU.f_inflateEnd) fc None m (seg_rom psegs)).
End ZiEndWalkU.
