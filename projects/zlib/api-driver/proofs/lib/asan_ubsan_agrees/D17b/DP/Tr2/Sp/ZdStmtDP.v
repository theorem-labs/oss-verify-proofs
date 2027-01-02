(*                              r2 port (          ) of 11-15 D17b/DP/Zd/ZdStmtDP.v (w2 md5         ): ONLY the
   From lines of the 11-15 vocabulary retargeted to Tr2 (D17b/DP/Tr2/{ArmStmtP, PSpFrame, LibRepP}, D17b/DP/Tr2/Sp/<Z module>);
   statements and names unchanged. Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp.ZdStmtDP. *)
(*              (Part D,           ): THE P TWIN of                r6 (team     's                  , registry row
   "P twins of the library call statements", deflate side): the same three statements (deflateInit2_, deflatePending,
   deflateBound) on the graded {02, 13, 14} PLAIN build, made by                   from ZdStmtDU r6 (24b03f4d):
   AddrU -> AddrP, DUImg / RMallocRep / RMallocTree / RMalloc_iface -> DP's, USpPres -> PSpPres, LibRepU -> LibRepP,
   U_* -> P_*, *_stmtU -> *_stmtP, zd_libDU -> zd_libDP. HookU.hook_X (the zalloc hook's write set) and ZRepU.zmsgU
   (strm->msg by the table's names) have no P twin yet: hook_XP / zmsgP below are their text over AddrP / DPImg, to be
   re-pointed when the owners' P twins exist.
   r2: the twin of ZdStmtDU r6' (        ): deflateInit2_ takes ArmStmtP.prelro_cells0 m (urelro_cells0's twin).
   r3: the twin of ZdStmtDU r7: deflateInit2_'s success branch also gives `ds_gzhead ds = 0`, appended last
   (            's               on unit-d's create-path fit point).
   r4: the twin of ZdStmtDU r8: deflateInit2_ takes the z_stream inside a client heap block of LB.
   STATEMENTS ONLY (no proof). The P walkers cite them as Section hypotheses, as the U arms cite ZdStmtDU. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the P build's address table: qualified names only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.   (* FP1 (       10-30): zlit_addrP, the one table *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateApi2 GzHeader.
Import -(notations) DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (* prelro_cells0 (r2): qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** HookU.hook_X's text over AddrP / DPImg: the client addresses a zalloc through the hook writes (         's tick and
    dsl.c's fa_n). Re-point to the hook owner's P twin when it exists. *)
Definition hook_XP (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrP.d_fa_n <= a < AddrP.d_fa_n + AddrP.dz_fa_n).

(** ZRepU.zmsgU's text over AddrP: strm->msg by the P table's content-keyed names *)
Definition zmsgP (msg : Z) : option Z :=
  if msg =? MSG_NULL then Some 0
  else if msg =? MSG_ERR Z_NEED_DICT then Some AddrP.d_lit_zerr_need_dictionary
  else if msg =? MSG_ERR Z_STREAM_END then Some AddrP.d_lit_zerr_stream_end
  else if msg =? MSG_ERR Z_ERRNO then Some AddrP.d_lit_zerr_file_error
  else if msg =? MSG_ERR Z_STREAM_ERROR then Some AddrP.d_lit_zerr_stream_error
  else if msg =? MSG_ERR Z_DATA_ERROR then Some AddrP.d_lit_zerr_data_error
  else if msg =? MSG_ERR Z_MEM_ERROR then Some AddrP.d_lit_zerr_insufficient_memory
  else if msg =? MSG_ERR Z_BUF_ERROR then Some AddrP.d_lit_zerr_buffer_error
  else if msg =? MSG_ERR (-6) then Some AddrP.d_lit_zerr_incompatible_version
  else if (10 <=? msg) && (msg <=? 27) then Some (ZRepP.zlit_addrP msg)   (* FP1 (       10-30): inflate's literals *)
  else None.

(** entry pcs on P, from the table *)
Definition P_DEFLATEINIT2_ : Z := AddrP.f_deflateInit2_.
Definition P_DEFLATEPENDING : Z := AddrP.f_deflatePending.
Definition P_DEFLATEBOUND : Z := AddrP.f_deflateBound.
(** rodata the callers pass *)
Definition P_ZLIB_VERSION_STR : Z := AddrP.d_lit_zlib_version.   (** "1.3.1" *)
(** dsl.c's fault-injection hooks (what new_stream stores into every z_stream) *)
Definition P_FA_ZALLOC_HOOK' : Z := AddrP.f_fa_zalloc_hook.
Definition P_FA_ZFREE_HOOK' : Z := AddrP.f_fa_zfree_hook.
(** stack the deflate entry points may use below their entry sp (deflateInit2_ -> deflateReset -> lm_init: < 1 KiB; generous) *)
Definition ZD_STACK_P : Z := 16384.
(** schedule ticks deflateInit2_ consumes at most (state, window, prev, head, pending_buf) *)
Definition ZD_TICKS : Z := 5.
(** sizeof(z_stream) *)
Definition ZSTRM_SIZE : Z := 112.

(** a fresh z_stream as dsl.c's new_stream leaves it: zeroed but for zalloc / zfree = the hooks, opaque = 0 (pf H_wantdef.ns_fill) *)
Definition fresh_zstream_cells : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 P_FA_ZALLOC_HOOK'); C8 (Z_to_bv 64 P_FA_ZFREE_HOOK'); C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].

Section ZdStmtDP.
  Context {rc : runConstT}.
  (** M2's representation predicates (LibRepP's Variables) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.

  (** what deflateInit2_ may write among the caller-visible addresses: the z_stream struct and what the zalloc hook writes
      (hook_XP:          's tick counter and dsl.c's fa_n, both client addresses of rpres; its grants are FRESH
      blocks: no client address). r2 (          ): fa_n added through hook_X, after pc-inflate's HookU r3 finding *)
  Definition zdiX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZSTRM_SIZE) \/ hook_XP a.

  (** deflateInit2_(strm = pv, level, Z_DEFLATED, windowBits = wb, memLevel = ml, strategy = st, "1.3.1", 112): THE MODEL is
      [zliftD raw_malloc raw_free req_fa G0 (fun hk => deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st) d]
      (gs ZArmsGen.want_def).  UNBALANCED: the grants stay ([nb], prepended to the block table, newest first; their heap blocks [NL]
      join the library's list), the stream's representation holds at the new memory for the resulting state UNDER ANY HEADER MAP (the
      fresh state's gzhead is Z_NULL; the caller files it under the header map current AFTER a possible eviction — pf/gs           ). *)
  Definition deflateInit2_stmtP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word),
      (* the heap (LB = every block but the library's; LBL = the library's, in table order),          's statics, the stack *)
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m -> ArmStmtP.prelro_cells0 m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the D-state fields the hooks read / bump; the block ids so far are past ticks (freshness of the grants) *)
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream: fresh from new_stream, inside a client block *)
      rw_cells psegs m pv fresh_zstream_cells -> pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE ->
      (* r4: the twin of ZdStmtDU r8: the z_stream inside a CLIENT heap block; r5 (ZdStmtDU r9's twin): OR inside the
         caller's frame, at or above the entry sp and below the auxv base [ab] *)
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
                             (* r3 (twin of ZdStmtDU r7): the fresh state has no header id *)
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                          (* r6 (       's ZD_INIT2_MSG): strm->msg as the model records it (arm 3's note_msg) *)
                          /\ exists ma, zmsgP (zs_msg (zr_strm zr)) = Some ma
                                        /\ rw_cells psegs m' (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                 (Z_to_bv 64 P_ZLIB_VERSION_STR) (Z_to_bv 64 ZSTRM_SIZE) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_DEFLATEINIT2_) fc None m (seg_rom psegs)).

  (** deflatePending(strm = pv, pending = pendc, bits = bitsc): pure; the two u32 outputs are written iff Z_OK
      (zmodel DeflateApi2.deflatePending_m ds = (rc, pending, bits)). r3 (          ): the outputs lie outside the
      stream's footprint (the code stores *pending before it reads s->bi_valid; dsl.c passes two locals of its frame).
      r5 (       's PEND_OUT,                    ): the two values fit their C types (unsigned / int), as srep_def
      bounds them (pending <= pending_buf_size <= 2^17, bi_valid in [0, 16]) *)
  Definition deflatePending_stmtP : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv pendc bitsc : Z) (z : zstrm) (ds : deflate_state) (jp jb : word),
      srep_def m L HA pv z ds ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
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
             (* zlib 1.4 (                 ; the     's        on TEAM-BOARD       , STATEMENT CHANGE, as on U): both
                cells hold the model's returned values unless rcv = Z_STREAM_ERROR *)
             /\ rw_cells psegs m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
             /\ rw_cells psegs m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)])
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_DEFLATEPENDING) fc None m (seg_rom psegs)).

  (** deflateBound(strm = pv, sourceLen = slen): pure, touches only its own stack; the value consults the gz header the state points to
      (zmodel DeflateApi2.deflateBound_gm with gs's header table: hd_lookup (zt_heads t) (ds_gzhead ds)). r3 (          ):
      slen < 2^32 (was < 2^64). On a stream deflateStateCheck rejects, the model compares the two conservative bounds
      unbounded and the code compares them mod 2^64, and for slen near 2^64 they pick differently. dsl.c's slen is
      dsl_u32(V) &        . r4: a nonzero gzhead names a header with NUL-terminated name / comment (strlen of the C
      strings; every OP_DEF_HEADER header is dsl_cstr's bytes ++ [0]: the deflate arms' model invariant) *)
  Definition deflateBound_stmtP : Prop :=
    forall (d : DS) (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlib.zt) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv slen : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> trep m t LA HA ->
      (ds_gzhead ds <> 0 -> (forall l, gzh_name (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)
                            /\ (forall l, gzh_comment (hd_lookup (zt_heads t) (ds_gzhead ds)) = Some l -> In 0 l)) ->
      mem_inv psegs m -> stk psegs m lo (bv_unsigned sp) -> lo + ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp mod 16 = 0 ->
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
            F (Z_to_bv 64 P_DEFLATEBOUND) fc None m (seg_rom psegs)).

  (** the record the deflate arms take as ONE hypothesis *)
  Record zd_libDP : Prop := mkZdLibDP {
    zd_init2 : deflateInit2_stmtP;
    zd_pending : deflatePending_stmtP;
    zd_bound : deflateBound_stmtP
  }.
End ZdStmtDP.
