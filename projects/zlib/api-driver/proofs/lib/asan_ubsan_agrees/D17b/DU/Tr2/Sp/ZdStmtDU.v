(*                        port of the 11-15 DU module to the r2 DU vocabulary (D17b/DU/Tr2/ArmStmtP for ArmStmtU, D17b.DU.Tr2.LibRepP for LibRepU,
   Tr2.Sp for the sibling zlib statement modules); urelro_cells0 -> prelro_cells0 (same body); statements and names otherwise
   unchanged. Edits: 1 x DslSpec Require ArmStmtU; 1 x DslSpec Require Import LibRepU; 1 x Zi Require HookU; 1 x DU Require ZRepU; 2 x ArmStmtU.urelro_cells0; 0 x LibRepU. qualified. *)
(* ADDRESS-TABLE FORM (Part D M2,                        ): every address comes from the per-build table AddrU (M0), so a
   rebuild means regenerating AddrU, not editing this file. Converted from the kit's text (md5         ); the statements
   are unchanged but for their addresses. The kit had U_DEFLATEBOUND at deflateBound+0x24 on the issued image; the table
   gives the entry. The "1.3.1" argument has no symbol: AddrU.d_lit_zlib_version (proposed M0 rule for literals).
   r2: deflateInit2_'s write set through HookU.hook_X. r3: two premises the raw walks showed missing (deflatePending's
   outputs apart from the stream; deflateBound's slen < 2^32). r4: deflateBound's header premise, the obligation of
   ZtRepU.TREP_GZ_r2 at the call (                   ): a nonzero gzhead names a header whose name / comment carry a
   NUL. r5: deflatePending's POST bounds the two values it writes (       's PEND_OUT). r6: deflateInit2_'s failure
   branch gives strm->msg's cell (       's ZD_INIT2_MSG), and deflateInit2_ takes ArmStmtP.prelro_cells0 m (its
   deflateReset -> lm_init reads configuration_table, which is in .data.rel.ro, through the overlay).
   r7 (            's               on unit-d's create-path fit point): deflateInit2_'s success branch also gives
   `ds_gzhead ds = 0` (s_setup sets gzhead 0), appended last, so the create tails can file the new stream (rev3).
   r8 (            's deflateInit2_ proof,                         / -0037, fit-checked by                    ):
   deflateInit2_ also takes the z_stream inside a client heap block of LB (the hooks' write set and the auxv are apart
   from it, and the failure tail's deflateEnd keeps it).
   r9 (            's        ZC placement       ): or inside the caller's frame, [sp, ab). *)
(* [comment removed for export]











 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU.   (* the zalloc hook's write set, one definition (HookU.hook_X) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zmsgU: strm->msg by the table's names (r6) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.   (* urelro_cells0 (r6): qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** entry pcs on U, from the table *)
Definition U_DEFLATEINIT2_ : Z := AddrU.f_deflateInit2_.
Definition U_DEFLATEPENDING : Z := AddrU.f_deflatePending.
Definition U_DEFLATEBOUND : Z := AddrU.f_deflateBound.
(** rodata the callers pass *)
Definition U_ZLIB_VERSION_STR : Z := AddrU.d_lit_zlib_version.   (** "1.3.1" *)
(** dsl.c's fault-injection hooks (what new_stream stores into every z_stream) *)
Definition U_FA_ZALLOC_HOOK' : Z := AddrU.f_fa_zalloc_hook.
Definition U_FA_ZFREE_HOOK' : Z := AddrU.f_fa_zfree_hook.
(** stack the deflate entry points may use below their entry sp (deflateInit2_ -> deflateReset -> lm_init: < 1 KiB; generous) *)
Definition ZD_STACK_U : Z := 16384.
(** schedule ticks deflateInit2_ consumes at most (state, window, prev, head, pending_buf) *)
Definition ZD_TICKS : Z := 5.
(** sizeof(z_stream) *)
Definition ZSTRM_SIZE : Z := 112.

(** a fresh z_stream as dsl.c's new_stream leaves it: zeroed but for zalloc / zfree = the hooks, opaque = 0 (pf H_wantdef.ns_fill) *)
Definition fresh_zstream_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 U_FA_ZALLOC_HOOK'); C8 (Z_to_bv 64 U_FA_ZFREE_HOOK'); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZdStmtDU.
  Context {rc : runConstT}.
  (** M2's representation predicates (LibRepU's Variables) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.

  (** what deflateInit2_ may write among the caller-visible addresses: the z_stream struct and what the zalloc hook writes
      (HookU.hook_X:          's tick counter and dsl.c's fa_n, both client addresses of rpres; its grants are FRESH
      blocks: no client address). r2 (          ): fa_n added through hook_X, after pc-inflate's HookU r3 finding *)
  Definition zdiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE) \/ HookU.hook_X a.

  (** deflateInit2_(strm = pv, level, Z_DEFLATED, windowBits = wb, memLevel = ml, strategy = st, "1.3.1", 112): THE MODEL is
      [zliftD raw_malloc raw_free req_fa G0 (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) d]
      (gs ZArmsGen.want_def).  UNBALANCED: the grants stay ([nb], prepended to the block table, newest first; their heap blocks [NL]
      join the library's list), the stream's representation holds at the new memory for the resulting state UNDER ANY HEADER MAP (the
      fresh state's gzhead is Z_NULL; the caller files it under the header map current AFTER a possible eviction — pf/gs           ). *)
  Definition deflateInit2_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word),
      (* the heap (LB = every block but the library's; LBL = the library's, in table order),          's statics, the stack *)
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m -> ArmStmtP.prelro_cells0 m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the D-state fields the hooks read / bump; the block ids so far are past ticks (freshness of the grants) *)
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: fresh from new_stream, inside a client block *)
      rw_cells psegs m pv fresh_zstream_cells -> pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE ->
      (* r8 (                       , narrowed by -0037): the z_stream inside a CLIENT heap block (apart from
         HookU.hook_X and below the auxv; kept by the failure tail's deflateEnd, which frees only library blocks).
         r9 (                   , ZC placement): OR inside the caller's frame, at or above the callee's entry sp and
         below the auxv base [ab] (compress2's z_stream at its own sp) *)
      ((exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE <= ab)) ->
      (* the scalar arguments as want_def / op_def_new pass them (sign-extended ints) *)
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             (* the D-state: the replay's grants prepended, the counter advanced, nothing else *)
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             (* the heap: the grants' blocks join, in table order *)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)   (* a fresh stream has no gz header: ANY header map *)
                             (* r7 (                   , unit-d's create-path fit point): the fresh state has no header id *)
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                          (* r6 (       's ZD_INIT2_MSG): strm->msg as the model records it (arm 3's note_msg) *)
                          /\ exists ma, ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some ma
                                        /\ rw_cells psegs m' (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                 (Z_to_bv 64 U_ZLIB_VERSION_STR) (Z_to_bv 64 ZSTRM_SIZE) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_DEFLATEINIT2_) fc None m (seg_rom psegs)).

  (** deflatePending(strm = pv, pending = pendc, bits = bitsc): pure; the two u32 outputs are written iff Z_OK
      (zmodel DeflateApi2.deflatePending_m ds = (rc, pending, bits)). r3 (          ): the outputs lie outside the
      stream's footprint (the code stores *pending before it reads s->bi_valid; dsl.c passes two locals of its frame).
      r5 (       's PEND_OUT,                    ): the two values fit their C types (unsigned / int), as srep_def
      bounds them (pending <= pending_buf_size <= 2^17, bi_valid in [0, 16]) *)
  Definition deflatePending_stmtU : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv pendc bitsc : Z) (z : zstrm) (ds : deflate_state) (jp jb : word),
      srep_def m L HA pv z ds ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rw_cells psegs m pendc [C4 jp] -> rw_cells psegs m bitsc [C4 jb] -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
      bv_unsigned sp <= pendc -> bv_unsigned sp <= bitsc -> (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
      (forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      evt psegs
        (fun ms' => let '(rcv, pending, bits) := deflatePending14_m ds in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
             /\ munch [(pendc, pendc + 4); (bitsc, bitsc + 4); (lo, bv_unsigned sp)] m m' /\ wmono psegs m m'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
             (* zlib 1.4 (                 ; the     's        on TEAM-BOARD       , STATEMENT CHANGE): the code
                writes *bits, then *pending (and (unsigned)-1 on the Z_BUF_ERROR row) whenever the state check
                passes, so both cells hold the model's returned values unless rcv = Z_STREAM_ERROR. The post said
                "written iff rcv = Z_OK", which is false for the code on the BUF_ERROR row *)
             /\ rw_cells psegs m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
             /\ rw_cells psegs m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)])
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPENDING) fc None m (seg_rom psegs)).

  (** deflateBound(strm = pv, sourceLen = slen): pure, touches only its own stack; the value consults the gz header the state points to
      (zmodel DeflateApi2.deflateBound_gm with gs's header table: hd_lookup (zt_heads t) (ds_gzhead ds)). r3 (          ):
      slen < 2^32 (was < 2^64). On a stream deflateStateCheck rejects, the model compares the two conservative bounds
      unbounded and the code compares them mod 2^64, and for slen near 2^64 they pick differently. dsl.c's slen is
      dsl_u32(V) &        . r4: a nonzero gzhead names a header with NUL-terminated name / comment (strlen of the C
      strings; every OP_DEF_HEADER header is dsl_cstr's bytes ++ [0]: the deflate arms' model invariant) *)
  Definition deflateBound_stmtU : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv slen : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
      bv_unsigned ra mod 2 = 0 -> frm0 fc -> 0 <= slen < 2^32 ->
      evt psegs
        (fun ms' => exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds slen))
                              a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ 0 <= deflateBound_gm (hd_lookup (zt_heads t) (ds_gzhead ds)) ds slen < 2^64
             /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono psegs m m'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 slen) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEBOUND) fc None m (seg_rom psegs)).

  (** the record the deflate arms take as ONE hypothesis *)
  Record zd_libDU : Prop := mkZdLibDU {
    zd_init2 : deflateInit2_stmtU;
    zd_pending : deflatePending_stmtU;
    zd_bound : deflateBound_stmtU
  }.
End ZdStmtDU.
