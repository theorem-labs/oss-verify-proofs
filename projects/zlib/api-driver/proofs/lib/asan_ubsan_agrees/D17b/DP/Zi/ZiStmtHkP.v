(* mmap-port DRAFT            (uncompress2's P loop,          ): the PLAIN twin of unit-d's                 (        ), by
   hand: ZiStmt2DP's names (srep_inf_h of ZiRepP, zi_hook_pre / zi_hook_post / zi_cursors of ZiStmt2DP, P_INFLATE),
   DP.Tr2.ArmStmtP.prelro_cells0 for urelro, AddrP's image bounds, ZdStmtDP.hook_XP for the fa instance's write set and
   ZcHookU.zc_X's text for the zc one. The r13 premise block is pc-inflate's ZiStmt2DP r13 text (envz24 91676727).
   STATEMENTS ONLY. U header follows. *)
(** * DP/Zi/ZiStmtHkP: inflate_stmtP over a hook instance.

    - The stream is represented by [srep_inf_h (hi_kind hi)] (ZiRepP's three-name layout).
    - The request the model's hooks charge, and the caller-visible write set of one zalloc through the hook, are FIELDS
      of the hook instance, so the fa consumers keep hook_XP while the zc instance (uncompress2's stream: zlib's
      zcalloc / zcfree) has only          's tick cell.
    - The model is [zliftD raw_malloc raw_free (hi_req hi) G0 (fun hk => inflate_hm ..)].
    - PRIME_UNDERFLOW is call-local: the 4 bytes below inp are zero, OR the call starts with fewer than 6 input bytes or
      258 output bytes, so inflate_fast never runs and nothing below inp is read.
    - r13's premise block: CAR, prelro, the z_stream's and the padded input's placement, the 2^31 bounds.
    Otherwise the text is ZiStmt2DP's inflate_stmtP word for word. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.   (* CAR: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)   (* prelro_cells0: qualified *)
Import -(notations) ZIface InflateState GzHeader.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP.   (* hook_kind, HK_FA, HK_ZC: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.   (*      ZdStmtDP -> Tr2 *)   (* hook_XP: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiRepP.   (* srep_inf_h: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)   (* INFL_HP_FITS: head_ranges, ranges_apart *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.   (* INFL_HP_FITS H1: hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require InflPadAt.   (* PRIME_UNDERFLOW: pad_at *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP.   (*      ZiStmtDP ZiStmt2DP -> Tr2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** a hook instance: the kind (entry pcs, header), the request the model's hooks charge, and what one zalloc through the
    hook may write among the caller-visible addresses *)
Record hook_inst : Type := mkHI { hi_kind : ZRepP.hook_kind; hi_req : Z -> Z -> Z; hi_X : Z -> Prop }.
(** zlib's zcalloc / zcfree write          's tick counter only (ZcHookU.zc_X's text) *)
Definition zc_X (a : Z) : Prop := PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12.
(** dsl.c's fa hooks (every dsl stream) *)
Definition HI_FA : hook_inst := mkHI ZRepP.HK_FA req_fa ZdStmtDP.hook_XP.
(** zlib's zcalloc / zcfree (compress2's and uncompress2's own streams) *)
Definition HI_ZC : hook_inst := mkHI ZRepP.HK_ZC req_zc zc_X.

Section ZiStmtHkP.
  Context {rc : runConstT}.
  (** the gz_header record and its footprint, as ZiStmt2DP's Variables *)
  Variable hrep : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

  (** ZiStmt2DP's zi2X with the instance's hook write set *)
  Definition zi2X_h (hi : hook_inst) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (ist : inflate_state)
      (outp ocap hp : Z) (hd : gz_header) (a : Z) : Prop :=
    fp_strm pv a \/ fp_blks L (inf_blks ist) a \/ (outp <= a < outp + ocap) \/ (hp <> 0 /\ hfp HA (is_head ist) hd a)
    \/ hi_X hi a.

  (** inflate(strm = pv, flush) over the instance [hi]; ZiStmt2DP.inflate_stmtP's text otherwise *)
  Definition inflate_stmtP_h (hi : hook_inst) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap hp : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf_h (hi_kind hi) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> hrep m HA (is_head ist) hd) ->
      (* INFL_HP_FITS (                   ; H2               FINAL, ruled       ): the header's fit, placement and apartness *)
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (* r13's block: the carrier, prelro, the z_stream's and the padded input's placement, the 2^31 bounds *)
      InflateCarDef.CAR ist ->
      DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (* PRIME_UNDERFLOW, call-local: the 4 bytes below inp are zero, or the fast path cannot run in this call (have < 6
         or left < 258 from the start), so no byte below inp is read.
                PAD_OBLIV (      ,       ): ONE premise, the 4 bytes are some pd (the call layer reads them as the
         record's pad) with InflatePadOk.pad_ok: InflPadAt.pad_at,                     *)
      InflPadAt.pad_at psegs m inp inb out_cap ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB (                   ): the input ends below the auxv data, as the output *)
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->   (* INFL_OUT_AB (                   ): the output ends below the auxv data, as r9's z_stream *)
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ hfp HA (is_head ist) hd a) /\ ~ hi_X hi a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->   (* INFL_OUT_EMPTY (                   ): the empty output, strictly outside *)
      implM psegs (zliftD raw_malloc raw_free (hi_req hi) G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X_h hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepP.srep_inf_h (hi_kind hi) m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (hp <> 0 -> hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).
End ZiStmtHkP.
