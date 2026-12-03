(** * DU/Zi/ZiCopyWalkU: inflateCopy on U, LAYER 1 (pc-inflate, Part D): the walk's contract in BYTES, representation-free.
    inflateCopy(dest = dst, source = src) on the graded UBSan build: 151 instructions, two zallocs and one zfree through the
    source's hooks (dsl.c's fa_zalloc_hook / fa_zfree_hook), three memcpy calls. The model is ONE
    [zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateApi2.inflateCopy_m hk s) d].
    PRE: the source z_stream (its state field = S, its hooks = dsl.c's), the source state's 7176 bytes at S (as the cells
    the code reads: strm = src, mode, wbits, window, lencode, distcode, next), the window's 1 << wbits bytes when the state
    has one, dest's 112 writable bytes, and the hooks' PRE (HookU / HookRawU) for the whole call.
    POST: on Z_OK the new state block NS (the grant of tick d_alloc_n d) holds S's bytes with strm := dst, window := the new
    window W', lencode / distcode := [ZiCopyU.rebase S NS] of the source's (the patch-02 test, layer 2) and next moved by
    NS - S; W' holds the source window's bytes; dst holds the source z_stream's bytes with state := NS. Otherwise nothing is
    granted net (a window refusal frees the state block) and only hook_X is written.
    Layer 3 (ruling B: against the example_flush representation, J6U/IRep6 once rebound to the dsl image) is a corollary.
    Struct layout: from the table's DWARF names; [layout_ok] refuses a table whose layout differs from the cells below.
    zlib 1.4 (                 ; read off the 1.4 UBSan image,                U inflateCopy, 159 instructions):
    - THE MODEL is [Api14.inflateCopy14_m] (the window copy is the source's first whave bytes);
    - the layout: wbits 68, whave 76, window 88, lencode 120, distcode 128, next 160, codes 1384 (1.3.1: 56 / 64 /
      72 / 104 / 112 / 144 / 1368); [is_cells] gains the whave cell, which the window memcpy reads (`lwu a2,76(s1)`);
    - the new state block is memset to 0 before the whole-state memcpy (`jal memset` at + 0x9c): no change to the post;
    - the window memcpy copies whave bytes (1.3.1: 1 << wbits): the new window holds the source's first whave bytes;
    - EVERY failure but dest = NULL stores dest->state = NULL (`sd s0,56(a0)` at + 0x10c): the None post keeps
      everything but dest's 112 bytes and hook_X (1.3.1: hook_X only), and dest stays 112 writable bytes. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** sizeof(z_stream), sizeof(inflate_state) *)
Definition ZS_SIZE : Z := AddrU.osz_z_stream.
Definition IST_SIZE : Z := AddrU.osz_inflate_state.
(** stack inflateCopy may use below its entry sp: its frame (48) + a hook call (HOOK_STACK_U); memcpy is a leaf *)
Definition ZC_STACK_U : Z := 16384.

(** the z_stream's 112 bytes as inflateCopy reads them: state (56), zalloc (64), zfree (72), opaque (80) *)
Definition zs_cells (z0 : list byte) (state za zf opq : Z) (z1 : list byte) : list cell :=
  [CB 56 z0; C8 (Z_to_bv 64 state); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq); CB 24 z1].

(** the inflate_state's 7176 bytes as inflateCopy reads and writes them (zlib 1.4): strm (0), mode (8), wbits (68),
    whave (76), window (88), lencode (120), distcode (128), next (160); codes[] (1384 ..) lies in the last byte run *)
Definition is_cells (strm mode : Z) (b1 : list byte) (wbits : Z) (b2 : list byte) (whave : Z) (b2' : list byte)
    (win : Z) (b3 : list byte) (lc dc : Z) (b4 : list byte) (nx : Z) (b5 : list byte) : list cell :=
  [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode); CB 56 b1; C4 (Z_to_bv 64 wbits); CB 4 b2; C4 (Z_to_bv 64 whave);
   CB 8 b2'; C8 (Z_to_bv 64 win); CB 24 b3;
   C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc); CB 24 b4; C8 (Z_to_bv 64 nx); CB 7008 b5].

(** the cells above ARE the table's layout (a table with another layout fails here) *)
Lemma layout_ok :
  ZS_SIZE = 112 /\ AddrU.o_z_stream__state = 56 /\ AddrU.o_z_stream__zalloc = 64 /\ AddrU.o_z_stream__zfree = 72
  /\ AddrU.o_z_stream__opaque = 80
  /\ IST_SIZE = 7176 /\ IS_STRM = 0 /\ AddrU.o_inflate_state__mode = 8 /\ IS_WBITS = 68
  /\ AddrU.o_inflate_state__whave = 76 /\ IS_WINDOW = 88
  /\ IS_LENCODE = 120 /\ IS_DISTCODE = 128 /\ IS_NEXT = 160 /\ IS_CODES = 1384 /\ ENOUGH = 1444.
Proof. vm_compute. repeat split. Qed.

Section ZiCopyWalkU.
  Context {rc : runConstT}.

  (** what inflateCopy may write among the caller-visible addresses on Z_OK: dest's 112 bytes, and its zallocs' hook_X *)
  Definition ccX (dst : Z) (a : Z) : Prop := (dst <= a < dst + ZS_SIZE) \/ hook_X a.

  (** a byte range [A, A + n) misses every client address a hook call writes *)
  Definition no_hookX (A n : Z) : Prop := forall a, A <= a < A + n -> ~ hook_X a.
  (** ... and, for the range the walk WRITES (dest), every library static the post keeps: hook_X and the rest of
               's block and schedule extension (         ) *)
  Definition lib_X (a : Z) : Prop :=
    hook_X a \/ (PAEF_BLOCK <= a < PAEF_BLOCK + 24) \/ (PAEF_EXT <= a < PAEF_EXT + 4096).
  Definition no_libX (A n : Z) : Prop := forall a, A <= a < A + n -> ~ lib_X a.

  Definition copy_walkU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (src dst S win : Z) (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte)
           (opq mode wbits whave lc dc nx : Z),
      (* the hooks' PRE for the whole call (HookU.hook_pre, with inflateCopy's stack and two ticks) *)
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the source z_stream: its state, dsl.c's hooks *)
      rw_cells psegs m src (zs_cells z0 S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1) ->
      0 < src -> src + ZS_SIZE <= 2^47 -> src mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) src ZS_SIZE -> no_hookX src ZS_SIZE ->
      (* the source state *)
      rw_cells psegs m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE -> no_hookX S IST_SIZE ->
      0 <= mode < 2^31 -> 0 <= wbits < 2^32 -> codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH ->
      0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
      (* the source window, when the state has one (zlib 1.4: its first whave bytes are copied) *)
      0 <= win ->
      (win <> 0 -> 0 <= wbits <= 15 /\ win + 2^wbits <= 2^47 /\ rw_cells psegs m win [CB (Z.to_nat (2^wbits)) wb]
                   /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2^wbits) /\ no_hookX win (2^wbits)
                   /\ 0 <= whave <= 2^wbits) ->
      (* dest: 112 writable bytes, apart from the source's *)
      rw_cells psegs m dst [CB 112 dj] -> 0 < dst -> dst + ZS_SIZE <= 2^47 -> dst mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) dst ZS_SIZE -> no_libX dst ZS_SIZE -> dst + ZS_SIZE <= ab ->
      (dst + ZS_SIZE <= src \/ src + ZS_SIZE <= dst) -> (dst + ZS_SIZE <= S \/ S + IST_SIZE <= dst) ->
      (win <> 0 -> dst + ZS_SIZE <= win \/ win + 2^wbits <= dst) ->
      (* the model state the bytes stand for (the fields inflateCopy reads) *)
      is_mode s = mode -> is_wbits s = wbits -> is_whave s = whave -> (win = 0 <-> is_window_blk s = None) ->
      implM psegs (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk s) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, rcv) := res in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             (* the D-state: the replay's grants prepended, the counter advanced, nothing else *)
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             (* the heap: the grants' blocks join, in table order *)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | None => rcv <> Z_OK /\ nb = [] /\ NL = []
                          (* zlib 1.4: a failure stores dest->state = NULL *)
                          /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                          /\ exists dj', rw_cells psegs m' dst [CB 112 dj']
                | Some s' =>
                    rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                    /\ exists (blkS : block) (NS W' : Z),
                         bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR
                         /\ match is_window_blk s' with
                            | Some bw => exists blkW, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW
                                                      /\ W' = blk_addr blkW + HOOK_HDR
                            | None => W' = 0
                            end
                         /\ (W' = 0 <-> win = 0)
                         /\ rw_cells psegs m' NS
                              (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4
                                 (NS + (nx - S)) b5)
                         /\ rw_cells psegs m' dst (zs_cells z0 NS AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook opq z1)
                         (* zlib 1.4: the new window holds the source's first whave bytes; the rest is the grant's *)
                         /\ (W' <> 0 -> exists wb', rw_cells psegs m' W' [CB (Z.to_nat (2^wbits)) wb']
                                                    /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb)
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrU.f_inflateCopy) fc None m (seg_rom psegs)).
End ZiCopyWalkU.
