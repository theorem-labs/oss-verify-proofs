(** * DU/Zi/ZiStmtHk0U: inflate over a hook instance at header pointer 0 (      , Part D, C3,           ;             
            DINF becomes the hp = 0 instance, since uncompress2's stream never gets a gz_header).
    [inflate_stmtU_h0 hi] is ZiStmtHkU.inflate_stmtU_h with hrep := True and hfp := False at hp = 0, generated from its text
    by                             the binder hp is dropped and 0 put in its place; nothing else differs. The bridge
    [inflate_stmtU_h0_of] below checks that against ZiStmtHkU's text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarDef.   (* CAR: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.   (* urelro_cells0: qualified *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* hook_kind, HK_FA, HK_ZC: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require HookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiRepU.   (* hook_X; srep_inf_h, srep_inf: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zc Require ZcHookU.   (* zc_X: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU.   (* INFL_HP_FITS: head_ranges, ranges_apart *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.   (* INFL_HP_FITS H1: hfit *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require InflPadAt.   (* PRIME_UNDERFLOW: pad_at *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiStmtHkU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).


Section ZiStmtHk0U.
  Context {rc : runConstT}.

  Definition inflate_stmtU_h0 (hi : ZiStmtHkU.hook_inst) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      (0 <> 0 -> (fun _ _ _ _ => True) m HA (is_head ist) hd) ->
      (* INFL_HP_FITS (                   ; H2               FINAL, ruled       ): the header's fit, placement and apartness *)
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrU.img_lo \/ AddrU.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, (fun _ _ _ _ => False) HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (* r13's block (pc-inflate       ): the carrier (                   ), urelro, the z_stream's and the padded
         input's placement (      ), the 2^31 bounds (      ) *)
      InflateCarDef.CAR ist ->
      ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (* PRIME_UNDERFLOW (r8), call-local (unit-d       ,                             ): the 4 bytes below inp are zero,
         or the fast path cannot run in this call (have < 6 or left < 258 from the start), so no byte below inp is read.
                PAD_OBLIV (      ,       ): ONE premise, the 4 bytes are some pd (the call layer reads them as the
         record's pad) with InflatePadOk.pad_ok: InflPadAt.pad_at,                     *)
      InflPadAt.pad_at psegs m inp inb out_cap ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB (                   ): the input ends below the auxv data, as the output *)
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->   (* INFL_OUT_AB (                   ): the output ends below the auxv data, as r9's z_stream *)
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (0 <> 0 -> ~ (fun _ _ _ _ => False) HA (is_head ist) hd a) /\ ~ ZiStmtHkU.hi_X hi a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->   (* INFL_OUT_EMPTY (                   ): the empty output, strictly outside *)
      implM psegs (zliftD raw_malloc raw_free (ZiStmtHkU.hi_req hi) G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (ZiStmtHkU.zi2X_h (fun _ _ _ _ => False) hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> (fun _ _ _ _ => True) m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).

  (** the instance is ZiStmtHkU's statement at hp = 0 *)
  Lemma inflate_stmtU_h0_of : forall hi,
    ZiStmtHkU.inflate_stmtU_h (fun _ _ _ _ => True) (fun _ _ _ _ => False) hi -> inflate_stmtU_h0 hi.
  Proof.
    intros hi H. unfold inflate_stmtU_h0.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk.
    exact (H d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
             lo ab pv flush inp outp out_cap 0 errv inb z ist hd junk).
  Qed.
End ZiStmtHk0U.
