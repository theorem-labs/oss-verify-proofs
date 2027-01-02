(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateHead InflateSync GzHeader InflateInvW InflateCarDef Api14 InflateCarReq.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmStmtS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmt2DP.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiStmt2DPE.
  Context {rc : runConstT}.
   
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable hrep : mem -> (Z -> option Z) -> Z -> gz_header -> Prop.
  Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

   

   
  Definition zi_hook_post_e (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv : word)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state) : Prop :=
    exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (bptr * Z))) (NL : list block) (fr : list N) (LBL' : list block),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
      

      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
           <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI2_TICKS
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
      /\ lbl_rel nb NL /\ lbl_rel (fold_right blk_remove (d_blocks d) fr) LBL'
      /\ match fr with
         | [] => LBL' = LBL
         | [b] => exists blk, bmap (d_blocks d) LBL b = Some blk /\ LBL' = lb_remove (blk_id blk) LBL
         | _ => False
         end
      /\ RHEAP st' (LB ++ NL ++ LBL') m' /\ ps_so st' = ps_so st
      /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
      /\ rpres (LB ++ LBL') (bv_unsigned sp) X m m'
      /\ P m' (bmap (d_blocks d') (NL ++ LBL')) nb fr.

   

  Definition zi_pure_post_e (X : Z -> Prop) (st : PState) (LB : list block) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (m : mem) (errv : word)
      (rv : Z) (z' : zstrm) (ist' : inflate_state) : machine_state -> Prop :=
    fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc'
      /\ RHEAP st LB m' /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) X m m'
      /\ srep_inf m' L HA pv z' ist'.

   

   
  Definition zi_pure_postP_e (X : Z -> Prop) (st : PState) (LB : list block) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (F : bvmap 5 word) (L : N -> option block) (HA : Z -> option Z) (pv lo ab : Z) (m : mem) (errv : word)
      (rv : Z) (z' : zstrm) (ist' : inflate_state) (P : mem -> Prop) : machine_state -> Prop :=
    fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
               F (ret_pc ra) fc' None m' (seg_rom psegsS)
      /\ frm0 fc'
      /\ RHEAP st LB m' /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp)
      /\ rpres LB (bv_unsigned sp) X m m'
      /\ srep_inf m' L HA pv z' ist' /\ P m'.

   

  

  Definition inflate_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap hp : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist hp -> (hp <> 0 -> hrep m HA (is_head ist) hd) ->
       
      (is_head ist <> 0 -> ZiHdKept.hfit hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
           rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsS m (fst r) (snd r)
           /\ (fst r + snd r <= AddrPS.img_lo \/ AddrPS.img_hi <= fst r) /\ fst r + snd r <= ab) ->
      (is_head ist <> 0 -> ZtRepP.ranges_apart (ZtRepP.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfp HA (is_head ist) hd a ->
           ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      InflateCarDef.CAR ist ->    
      

      ArmStmtS.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrPS.img_lo \/ AddrPS.img_hi <= pv) ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      

      bytes_at psegsS m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      

      (inp + zlength inb <= AddrPS.img_lo \/ AddrPS.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->    
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrPS.img_lo \/ AddrPS.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->    
      Z_NO_FLUSH <= flush <= Z_TREES ->
      

      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)
         /\ (hp <> 0 -> ~ hfp HA (is_head ist) hd a) /\ ~ ZdStmtDP.hook_XP a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                            /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->    
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post_e (zi2X hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegsS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (hp <> 0 -> hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegsS)).

   

  

  Definition inflateReset2_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->    
      -2^31 <= wb < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET2) fc None m (seg_rom psegsS)).

   

  

  Definition inflateReset_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->   

      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv z' ist'
                /\ InflateCarReq.CARq ist')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATERESET) fc None m (seg_rom psegsS)).

   

  

  Definition inflateSetDictionary_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv dp : Z) (errv : word) (dc : list Z) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      bytes_at psegsS m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc < 2^31 ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= dp /\ dp + zlength dc <= blk_addr b + blk_size b) ->
      (forall a, dp <= a < dp + zlength dc -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateSetDictionary_m hk ist (mkZCall [] 0 z) dc) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a \/ ZdStmtDP.hook_XP a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength dc)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATESETDICTIONARY) fc None m (seg_rom psegsS)).

   

  

  Definition inflateSync_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv inp no ao : Z) (errv : word) (inb : list Z) (z : zstrm)
           (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->    
      InflateInvW.WCL ist -> is_bits ist < 40 ->    
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      zi_cursors m pv inp (zlength inb) no ao ->
      bytes_at psegsS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^32 ->
      (forall a, inp <= a < inp + zlength inb ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rclient_range LB (bv_unsigned sp) inp (zlength inb) ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateSync.V14.inflateSync_m ivar_16 hk ist (mkZCall inb 0 z)) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist', zr) := res in
           zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ 0 <= zr_consumed zr <= zlength inb
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) no ao
                /\ InflateCarReq.CARq ist')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATESYNC) fc None m (seg_rom psegsS)).

   

  

  Definition inflateCopy_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv pd : Z) (errv : word) (z : zstrm) (ist : inflate_state) (pdj : list byte),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      srep_inf m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARw ist ->
      rw_cells psegsS m pd [CB (Z.to_nat ZSTRM_SIZE') pdj] -> pd mod 8 = 0 -> 0 < pd -> rclient_range (LB ++ LBL) (bv_unsigned sp) pd ZSTRM_SIZE' ->
      (pd + ZSTRM_SIZE' <= AddrPS.img_lo \/ AddrPS.img_hi <= pd) ->
      pd + ZSTRM_SIZE' <= ab ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      (forall a, pd <= a < pd + ZSTRM_SIZE' -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk ist) d) st
        (fun r st' ms' => let '(res, d') := r in let '(od, rcv) := res in
           zi_hook_post_e (fun a => (pd <= a < pd + ZSTRM_SIZE') \/ ZdStmtDP.hook_XP a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => fr = []
                /\ srep_inf m' L' HA pv z ist
                /\ match od with
                   | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks dd) /\ srep_inf m' L' HA pd z dd /\ is_head dd = is_head ist
                   | None => rcv <> Z_OK /\ nb = [] /\ exists pdj', rw_cells psegsS m' pd [CB (Z.to_nat ZSTRM_SIZE') pdj']
                   end)
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATECOPY) fc None m (seg_rom psegsS)).

   

  

  Definition inflateInit__stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv : Z) (errv : word),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      rw_cells psegsS m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) DEF_WBITS) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
              
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
                  <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried
             /\ frm0 fc'
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)
                              /\ srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells'
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT_) fc None m (seg_rom psegsS)).

   

  

  Definition inflateInit2_stmtP_e : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32)
           (lo ab pv wb : Z) (errv : word),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZI_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
       
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZI_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsS m pv fresh_zstream_cells' -> pv mod 8 = 0 -> 0 < pv ->
      ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
       \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) ->
      pv + ZSTRM_SIZE' <= ab ->
       
      -2^31 <= wb < 2^31 ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, zr) := res in
           exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
              
             /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st'))
                  <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
             /\ -2^31 <= zr_rc zr < 2^31
             /\ match os with
                | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)
                              /\ srep_inf m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
                | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells'
                          /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                                       /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)]
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) (Z_to_bv 64 P_ZLIB_VERSION_STR') (Z_to_bv 64 ZSTRM_SIZE') a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATEINIT2_) fc None m (seg_rom psegsS)).

   

  

  Definition inflateGetHeader_stmtP_e : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv hp hid : Z) (z : zstrm) (ist : inflate_state) (h : gz_header),
      zi_pure_pre srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      hid <> 0 -> HA hid = Some hp -> 0 < hp < 2^64 -> hrep m HA hid h ->
      (forall a, hfp HA hid h a -> ~ fp_strm pv a /\ ~ fp_blks L (inf_blks ist) a) ->
      (exists b, In b LB /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) ->
      ZtRepP.ranges_apart (ZtRepP.head_ranges HA (hid, h)) ->
      evt psegsS
        (fun ms' => let '(ist_r, h') := InflateApi2.inflateGetHeader_m ist hid h in let '(ist', rcv) := ist_r in
           -2^31 <= rcv < 2^31
           /\ zi_pure_postP_e (fun a => X_state L ist a \/ hfp HA hid h a) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F
                L HA pv lo ab m errv rcv z ist' (fun m' => hrep m' HA hid h') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEGETHEADER) fc None m (seg_rom psegsS)).

   

   
  Definition inflatePrime_stmtP_e : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv bits value : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc -> -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      evt psegsS
        (fun ms' => let '(ist', rcv) := InflateApi2.inflatePrime_m ist bits value in
           -2^31 <= rcv < 2^31 /\ zi_pure_post_e (X_state L ist) st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rcv z ist' ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEPRIME_) fc None m (seg_rom psegsS)).

   

   
  Definition inflateMark_stmtP_e : Prop :=
    forall (st : PState) (LB : list block) (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32) (errv : word)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo ab pv : Z) (z : zstrm) (ist : inflate_state),
      zi_pure_pre srep_inf st LB L HA pv lo ab z ist m errv ra sp tp fc ->
      evt psegsS
        (fun ms' => -2^63 <= InflateApi2.inflateMark_m ist < 2^63
           /\ zi_pure_post_e X_none st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv (InflateApi2.inflateMark_m ist) z ist ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 P_INFLATEMARK_) fc None m (seg_rom psegsS)).

   
  

  Lemma zi_hook_post_of_e : forall X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms',
    zi_hook_post_e X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    zi_hook_post X d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms'.
  Proof.
    intros X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' H.
    unfold zi_hook_post_e in H. unfold zi_hook_post.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL & fr
                   & LBL' & EMS & _ & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', errv, nb, NL, fr, LBL'.
    exact (conj EMS H).
  Qed.

  Lemma zi_pure_post_of_e : forall X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z' ist' ms',
    zi_pure_post_e X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z' ist' ms' ->
    zi_pure_post srep_inf X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rv z' ist' ms'.
  Proof.
    intros X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z' ist' ms' H.
    unfold zi_pure_post_e in H. unfold zi_pure_post. cbv beta in H |- *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m', errv. exact H.
  Qed.

  Lemma zi_pure_postP_of_e : forall X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z' ist' P ms',
    zi_pure_postP_e X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z' ist' P ms' ->
    zi_pure_postP srep_inf X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m rv z' ist' P ms'.
  Proof.
    intros X st LB ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F L HA pv lo ab m errv rv z' ist' P ms' H.
    unfold zi_pure_postP_e in H. unfold zi_pure_postP. cbv beta in H |- *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & H).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m', errv. exact H.
  Qed.

   
  Lemma inflatePrime_stmtP_of_e : inflatePrime_stmtP_e -> inflatePrime_stmtP srep_inf.
  Proof.
    intros E. unfold inflatePrime_stmtP_e in E. unfold inflatePrime_stmtP.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv bits value z ist.
    intros. eapply evt_mono; [eapply E; eassumption|].
    intros ms' P. cbv beta in P |- *.
    destruct (InflateApi2.inflatePrime_m ist bits value) as [ist' rcv]. cbv beta iota in P |- *.
    destruct P as [R P]. split; [exact R|]. eapply zi_pure_post_of_e. exact P.
  Qed.

  Lemma inflateMark_stmtP_of_e : inflateMark_stmtP_e -> inflateMark_stmtP srep_inf.
  Proof.
    intros E. unfold inflateMark_stmtP_e in E. unfold inflateMark_stmtP.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv z ist.
    intros. eapply evt_mono; [eapply E; eassumption|].
    intros ms' P. cbv beta in P |- *.
    destruct P as [R P]. split; [exact R|]. eapply zi_pure_post_of_e. exact P.
  Qed.

  Lemma inflateGetHeader_stmtP_of_e : inflateGetHeader_stmtP_e -> inflateGetHeader_stmtP srep_inf hrep hfp.
  Proof.
    intros E. unfold inflateGetHeader_stmtP_e in E. unfold inflateGetHeader_stmtP.
    intros st LB L HA m F fc errv ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           lo ab pv hp hid z ist h.
    intros. eapply evt_mono; [eapply E; eassumption|].
    intros ms' P. cbv beta in P |- *.
    destruct (InflateApi2.inflateGetHeader_m ist hid h) as [[ist' rcv] h']. cbv beta iota in P |- *.
    destruct P as [R P]. split; [exact R|]. eapply zi_pure_postP_of_e. exact P.
  Qed.
End ZiStmt2DPE.
