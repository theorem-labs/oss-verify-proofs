(* reloc14 14012a9fc872aa87616ef763d2d60ad8 *)
(* mmap-port            (ZC_P): the PLAIN twin of unit-d's                    (md5         , ruled                    ),
   by hand: DU -> DP modules, AddrU -> AddrP, ZiStmtDU / ZiStmt2DU / ZiEndWalkU / ZiRepU / ZRepU -> their P twins
   (ZI_STACK_U -> ZI_STACK_P, U_ZLIB_VERSION_STR' -> P_ZLIB_VERSION_STR', U_INFLATEINIT_ -> P_INFLATEINIT_, IE_STACK_U ->
   IE_STACK_P), and ZcHookU.zc_X written out (         's tick, as ZcHkStmtP's zdcX does). STATEMENTS ONLY. U header
   follows. C5 fix (B) (         ,                     item 4): INFINIT_ZC takes prelro_cells0 (P's inflateInit_ reads
   zcalloc / zcfree from .got         /        ) and its post states the stream with the entry's junk data_type
   (ZcU2DtU.dt_of junk2), as ZcHkStmtIU r2. *)
(** * DU/Zc/ZcHkStmtIU: uncompress2's two library calls besides inflate, as uncompress2 states them (unit-d DRAFT, ZC_U;
                        item 4: "the same pattern answers inflateInit_ / inflateEnd for uncompress2").

    - [inflateInit__zcU] (INFINIT_ZC): ZiStmt2DU.inflateInit__stmtU at uncompress2's call, in DINIT_ZC's form: the model
      at [req_zc], the stream represented by [srep_inf_h HK_ZC], the entry cells uncompress2 leaves (next_in = the
      source, avail_in = 0, zalloc = zfree = opaque = 0 around junk), r9's frame placement, the zc write set, and on both
      branches the z_stream's 112 bytes writable (no msg cell on failure). One difference from DINIT_ZC: uncompress2
      sets next_in / avail_in BEFORE the init and inflate reads them after it, so the write set leaves out the stream's
      first 12 bytes ([ziicX]; inflateInit2_ / inflateReset2 / inflateResetKeep never store them).
    - [inflateEnd_hkU hk req]: inflateEnd at a hook kind, ONE srep-level statement as deflateEnd_hkU: from the stream's
      representation over the D-state's table, to the frees [ie_frees s], RHEAP over the rest, strm->state = 0 and
      rpres outside that cell. Its proof: inflateEnd's walk over hk (ZiEndWalkU.end_walkU at fa today) plus the
      srep-to-bytes bridge. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP ZiEndWalkP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)   (* srep_inf_h, the constants, ie_frees *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zc Require ZcU2DtU.   (* dt_of, machine free: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqApi.   (* zs_with_dt: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)   (* prelro_cells0: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** what inflateInit_ may write at uncompress2's call among the caller-visible addresses: the z_stream but its cursor
    fields next_in / avail_in, and          's tick counter (ZcHookU.zc_X) *)
Definition ziicX (pv : Z) (a : Z) : Prop := (pv + 12 <= a < pv + ZiStmtDP.ZSTRM_SIZE') \/ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12).

Section ZcHkStmtIP.
  Context {rc : runConstT}.

  (** INFINIT_ZC: inflateInit_(strm = pv, "1.3.1", 112) with the stream as uncompress2 leaves it. THE MODEL is
      [zliftD raw_malloc raw_free req_zc G0 (fun hk => inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d] *)
  Definition inflateInit__zcP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word)
           (fc : bv 32) (lo ab pv : Z) (errv nin : word) (junk1 junk2 : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZiStmtDP.ZI_TICKS < 2^31 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) -> ids_ok (d_blocks d) (d_alloc_n d) ->
      (* the z_stream as uncompress2 leaves it: next_in set, avail_in = 0, zalloc = zfree = opaque = 0, the rest junk *)
      rw_cells psegs m pv [C8 nin; C4 (Z_to_bv 64 0); CB 52 junk1; C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0);
                           CB 24 junk2] ->
      pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZiStmtDP.ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZiStmtDP.ZSTRM_SIZE' <= ab)) ->
      pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      implM psegs (zliftD raw_malloc raw_free req_zc G0
                     (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDP.ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziicX pv) m m'
             /\ wr_at psegs m' pv ZiStmtDP.ZSTRM_SIZE'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)
                              (* zlib 1.4 (      ,           ; the     's        1 of board       , as ZcHkStmtIU): the
                                 stream is the model's (zr_strm zr), data_type 0 (1.4's inflateInit_ runs inflateReset,
                                 which stores strm->data_type = 0); 1.3.1: `zs_with_dt (zr_strm zr) (ZcU2DtU.dt_of
                                 junk2)` *)
                              /\ ZiRepP.srep_inf_h ZRepP.HK_ZC m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv
                                   (zr_strm zr) ist
                              /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 ZiStmtDP.P_ZLIB_VERSION_STR')
                 (Z_to_bv 64 ZiStmtDP.ZSTRM_SIZE') a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiStmt2DP.P_INFLATEINIT_) fc None m (seg_rom psegs)).

  (** inflateEnd(strm = pv) at hook kind [hk]: THE MODEL is [zliftD raw_malloc raw_free req G0 (fun hk' => inflateEnd_m hk' s
      (mkZCall [] 0 z)) d] over a stream represented on the D-state's table *)
  Definition inflateEnd_hkP (hk : ZRepP.hook_kind) (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (HA : Z -> option Z)
           (s : inflate_state) (z : zstrm) (pv : Z),
      ZiRepP.srep_inf_h hk m (bmap (d_blocks d) LBL) HA pv z s ->
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZiEndWalkP.IE_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rclient_range LB (bv_unsigned sp) pv ZiStmtDP.ZSTRM_SIZE' -> pv + ZiStmtDP.ZSTRM_SIZE' <= ab ->
      (pv + ZiStmtDP.ZSTRM_SIZE' <= lo \/ bv_unsigned sp <= pv) ->
      implM psegs (zliftD raw_malloc raw_free req G0 (fun hk' => Inflate.inflateEnd_m hk' s (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ zr = zret0 z Z_OK
             /\ d' = sd_alloc_n (sd_blocks d (brems (ZiEndWalkP.ie_frees s) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegs m' (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 0)]
             /\ rpres (LB ++ lrems (ZiEndWalkP.ie_frees s) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrP.o_z_stream__state <= a < pv + AddrP.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrP.f_inflateEnd) fc None m (seg_rom psegs)).
End ZcHkStmtIP.
