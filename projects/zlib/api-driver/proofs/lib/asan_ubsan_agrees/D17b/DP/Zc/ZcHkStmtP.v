(* mmap-port            (ZC_P,                      ): the PLAIN twin of unit-d's ZcHkStmtU.v (md5         ), made by
                    the DU modules -> their DP twins, AddrU -> AddrP, compress2's offsets - 0xc from + 0x40 on
   (the plain body has no destLen traps). U header follows. *)
(** *                  the two library calls compress2 makes besides deflate, as compress2 states them (unit-d's ZC_U text, P twin by mmap-port).

    - [deflateInit2_zcP] (DINIT_ZC,                     item 3): ZdStmtDP.deflateInit2_stmtU at compress2's call: the
      model at [req_zc], the stream represented by [srep_def_h HK_ZC], the entry cells compress2 leaves (zalloc = zfree
      = opaque = 0 around junk), r9's frame placement, the zc write set (the stream and          's tick; no fa_n), and
      no msg cell on failure. The z_stream's 112 bytes stay writable on both branches (srep_def_h does not cover its
      three padding words, and compress2 hands the frame back to its caller).
    - [deflateEnd_hkP] (       item 4): deflateEnd at a hook kind [hk], ONE srep-level statement: from the stream's
      representation over the D-state's table, to the frees [de_frees ds], RHEAP over the rest, strm->state = 0 and
      rpres outside that cell. compress2 takes it at HK_ZC / req_zc; KILL_DEF_U's proof can take it at HK_FA / req_fa.
      Its proof: step 2's dend_walk over hk plus the srep-to-bytes bridge. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.   (* hook_kind, HK_ZC: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdEndWalk1P. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (*      ZdStmtDP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalk1U.   (* image free: de_frees *)   (* srep_def_h, the deflateInit2_ constants, de_frees *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)   (* prelro_cells0: qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** what deflateInit2_ may write at compress2's call among the caller-visible addresses: the z_stream and          's
    tick counter (zcalloc reaches the allocator through          ; dsl.c's fa_n is not touched) *)
Definition zdcX (pv : Z) (a : Z) : Prop := (pv <= a < pv + ZdStmtDP.ZSTRM_SIZE) \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

Section ZcHkStmtP.
  Context {rc : runConstT}.

  (** DINIT_ZC: deflateInit2_(strm = pv, level, Z_DEFLATED, wb, ml, st0, "1.3.1", 112) with the stream as compress2
      leaves it. THE MODEL is [zliftD raw_malloc raw_free req_zc G0 (fun hk => deflateInit2_m hk ..) d] *)
  Definition deflateInit2_zcP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv level wb ml st0 : Z) (errv : word) (junk0 junk1 : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZdStmtDP.ZD_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZdStmtDP.ZD_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream as compress2 leaves it: zalloc = zfree = opaque = 0, the rest junk *)
      rw_cells psegs m pv [CB 64 junk0; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); CB 24 junk1] ->
      pv mod 8 = 0 -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZdStmtDP.ZSTRM_SIZE ->
      ((exists b, In b LB /\ blk_addr b <= pv /\ pv + ZdStmtDP.ZSTRM_SIZE <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZdStmtDP.ZSTRM_SIZE <= ab)) ->
      -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0
                     (fun hk => Deflate.deflateInit2_m hk (mkZCall [] 0 zstrm0) level Z_DEFLATED wb ml st0) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZdStmtDP.ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdcX pv) m m'
             /\ wr_at psegs m' pv ZdStmtDP.ZSTRM_SIZE
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ds => zr_rc zr = Z_OK /\ Permutation (map fst nb) (def_blks ds)
                             /\ (forall HA, ZdRepP.srep_def_h ZRepP.HK_ZC m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ds)
                             /\ ds_gzhead ds = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb) (Z_to_bv 64 ml)
                 (Z_to_bv 64 st0) (Z_to_bv 64 ZdStmtDP.P_ZLIB_VERSION_STR) (Z_to_bv 64 ZdStmtDP.ZSTRM_SIZE)
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZdStmtDP.P_DEFLATEINIT2_) fc None m (seg_rom psegs)).

  (** deflateEnd(strm = pv) at hook kind [hk]: THE MODEL is [zliftD raw_malloc raw_free req G0 (fun hk' => deflateEnd_m hk' ds
      (mkZCall [] 0 z)) d] over a stream represented on the D-state's table *)
  Definition deflateEnd_hkP (hk : ZRepP.hook_kind) (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (HA : Z -> option Z)
           (ds : deflate_state) (z : zstrm) (pv : Z),
      ZdRepP.srep_def_h hk m (bmap (d_blocks d) LBL) HA pv z ds ->
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZdEndWalk1P.DE_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rclient_range LB (bv_unsigned sp) pv ZdStmtDP.ZSTRM_SIZE -> pv + ZdStmtDP.ZSTRM_SIZE <= ab ->
      (pv + ZdStmtDP.ZSTRM_SIZE <= lo \/ bv_unsigned sp <= pv) ->
      implM psegs (zliftD raw_malloc raw_free req G0 (fun hk' => Deflate.deflateEnd_m hk' ds (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ zr = zret0 z (if ds_status ds =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
             /\ d' = sd_alloc_n (sd_blocks d (brems (ZdEndWalk1U.de_frees ds) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ lrems (ZdEndWalk1U.de_frees ds) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegs m' (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 0)]
             /\ rpres (LB ++ lrems (ZdEndWalk1U.de_frees ds) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrP.o_z_stream__state <= a < pv + AddrP.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrP.f_deflateEnd) fc None m (seg_rom psegs)).
End ZcHkStmtP.
