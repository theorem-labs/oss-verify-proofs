(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require ArmStmtP.    
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require ZRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require AddrU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zi Require ZiRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zc Require ZcHookU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require ZtRepU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).



Record hook_inst : Type := mkHI { hi_kind : ZRepU.hook_kind; hi_req : Z -> Z -> Z; hi_X : Z -> Prop }.
 
Definition HI_FA : hook_inst := mkHI ZRepU.HK_FA req_fa HookU.hook_X.
 
Definition HI_ZC : hook_inst := mkHI ZRepU.HK_ZC req_zc ZcHookU.zc_X.

Section ZiStmtHkU.
  Context {rc : runConstT}.
   
  Variable hrep : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

   
  Definition zi2X_h (hi : hook_inst) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (ist : inflate_state)
      (outp ocap hp : Z) (hd : gz_header) (a : Z) : Prop :=
    fp_strm pv a \/ fp_blks L (inf_blks ist) a \/ (outp <= a < outp + ocap) \/ (hp <> 0 /\ hfp HA (is_head ist) hd a)
    \/ hi_X hi a.

   
  Definition inflate_stmtU_h (hi : hook_inst) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap hp : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepU.srep_inf_h (hi_kind hi) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp ->
      (hp <> 0 -> hrep m HA (is_head ist) hd) ->
       
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
           /\ (fst r + snd r <= AddrU.img_lo \/ AddrU.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      

      InflateCarDef.CAR ist ->
      ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      

      InflPadAt.pad_at psegs m inp inb out_cap ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->    
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->    
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ hfp HA (is_head ist) hd a) /\ ~ hi_X hi a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->    
      implM psegs (zliftD raw_malloc raw_free (hi_req hi) G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X_h hi (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ ZiRepU.srep_inf_h (hi_kind hi) m' L' HA pv (zr_strm zr) ist'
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
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).
End ZiStmtHkU.
