(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate InflateHead.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.    


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
Import -(notations) DeflateApi2 GzHeader DeflateGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZdStmtDU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition U_DEFLATE : Z := AddrUS.f_deflate.
Definition U_DEFLATEPARAMS : Z := AddrUS.f_deflateParams.
Definition U_DEFLATETUNE : Z := AddrUS.f_deflateTune.
Definition U_DEFLATESETDICTIONARY : Z := AddrUS.f_deflateSetDictionary.
Definition U_DEFLATEGETDICTIONARY : Z := AddrUS.f_deflateGetDictionary.
Definition U_DEFLATERESET : Z := AddrUS.f_deflateReset.
Definition U_DEFLATERESETKEEP : Z := AddrUS.f_deflateResetKeep.
Definition U_DEFLATESETHEADER : Z := AddrUS.f_deflateSetHeader.
Definition U_DEFLATEPRIME : Z := AddrUS.f_deflatePrime.
Definition U_DEFLATECOPY : Z := AddrUS.f_deflateCopy.



Definition blk_ivls (L : N -> option block) (ids : list N) : list (Z * Z) :=
  flat_map (fun b => match L b with Some blk => [(blk_addr blk, blk_addr blk + blk_size blk)] | None => [] end) ids.
Definition strm_ivls (L : N -> option block) (pv : Z) (ds : deflate_state) : list (Z * Z) :=
  (pv, pv + ZSTRM_SIZE) :: blk_ivls L (def_blks ds).

 
Definition zd_pre (m : mem) (lo : Z) (sp ra : word) (fc : bv 32) : Prop :=
  mem_inv psegsUS m /\ stk psegsUS m lo (bv_unsigned sp) /\ lo + ZD_STACK_U <= bv_unsigned sp /\ bv_unsigned sp mod 16 = 0
  /\ bv_unsigned ra mod 2 = 0 /\ frm0 fc.



Definition stk_apart (L : N -> option block) (pv : Z) (ds : deflate_state) (lo : Z) (sp : word) : Prop :=
  Forall (fun iv => fst iv >= bv_unsigned sp \/ snd iv <= lo) (strm_ivls L pv ds).



Definition zd_ret (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (W : list (Z * Z))
    (m : mem) (rcv : Z) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ frm0 fc' /\ -2^31 <= rcv < 2^31
    /\ munch (W ++ [(lo, bv_unsigned sp)]) m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp)
    /\ P m'.

 
Definition zs_cursors (m : mem) (pv ni ai no ao : Z) : Prop :=
  rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_in) [C8 (Z_to_bv 64 ni)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__next_out) [C8 (Z_to_bv 64 no)]
  /\ rw_cells psegsUS m (pv + AddrUS.o_z_stream__avail_out) [C4 (Z_to_bv 64 ao)].

Section ZdStmt2DU.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.

   
  #[local] Notation gzh_of t ds := (hd_lookup (zt_heads t) (ds_gzhead ds)).

  

  Definition deflate_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv flush inp outp out_cap : Z) (inb : list Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      zs_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (gzh_of t ds) ds (zlength inb) out_cap flush = false ->
      

      0 < inp -> (bv_unsigned sp <= inp \/ inp + zlength inb <= lo) ->
      (forall a, inp - 1 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
       
      

      (forall a, outp - 1 <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a /\ ~ (inp - 1 <= a < inp + zlength inb)) ->
       
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> inp + zlength inb < 2^63 -> outp + out_cap <= 2^63 ->
      

      DeflateHdrpDef.HDRP (gzh_of t ds) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (gzh_of t ds) = Some l -> In 0 l) /\ (forall l, gzh_comment (gzh_of t ds) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (gzh_of t ds) = Some l -> Z.land (gzh_extra_len (gzh_of t ds)) 65535 <= ZIface.zlength l)) ->
      

      (forall m' : mem, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := deflate_gm (gzh_of t ds) ds (mkZCall inb out_cap z) flush in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ zs_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                         (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ 0 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                        /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (gzh_of t ds) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATE) fc None m (seg_rom psegsUS)).

  

  Definition deflateParams_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (LA : list block) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word)
           (fc : bv 32) (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv level strategy outp out_cap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte),
      srep_def m L HA pv z ds -> trep m t LA HA -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      zs_cursors m pv 0 0 outp out_cap ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) -> 0 < outp -> (bv_unsigned sp <= outp \/ outp + out_cap <= lo) ->
      -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 ->
       
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_flush ds level strategy = false
       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_deflate_bad (gzh_of t ds) ds 0 out_cap Z_BLOCK = false) ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_d2 ds level strategy = false ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.dslp_params_c1 ds level strategy = false ->
       
      (forall a, outp - 1 <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
       
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 -> outp + out_cap <= 2^63 ->
      

      (forall m' : mem, munch (strm_ivls L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m m' ->
         trep m' t LA HA) ->
      

      DeflateHdrpDef.HDRP (gzh_of t ds) ds ->
      (ds_gzhead ds <> 0 ->
         (forall l, gzh_name (gzh_of t ds) = Some l -> In 0 l) /\ (forall l, gzh_comment (gzh_of t ds) = Some l -> In 0 l)
         /\ (forall l, gzh_extra (gzh_of t ds) = Some l -> Z.land (gzh_extra_len (gzh_of t ds)) 65535 <= ZIface.zlength l)) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := deflateParams_pm (gzh_of t ds) ds (mkZCall [] out_cap z) level strategy in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds ++ [(outp, outp + out_cap)]) m
             (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds'
                        /\ zs_cursors m' pv 0 0 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                        /\ (exists junk', rw_cells psegsUS m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                        /\ zlength (zr_output zr) <= out_cap /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
                        /\ DeflateHdrpDef.HDRP (gzh_of t ds) ds')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPARAMS) fc None m (seg_rom psegsUS)).

   
  Definition deflateTune_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv good lazy nice chain : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
       
      (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->
      evt psegsUS
        (fun ms' => let '(ds', rcv) := deflateTune_m ds good lazy nice chain in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (blk_ivls L (def_blks ds)) m rcv
             (fun m' => srep_def m' L HA pv z ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
                 (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATETUNE) fc None m (seg_rom psegsUS)).

  

  Definition deflateSetDictionary_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv dp : Z) (d : list Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
       
      ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      bv_unsigned sp <= 2^63 -> pv + ZSTRM_SIZE <= 2^63 ->
      bytes_at psegsUS m dp (to_bytes d) -> Forall (fun b => 0 <= b < 256) d -> zlength d < 2^32 -> 0 < dp ->
       
      dp + zlength d <= lo ->
       
      (forall a, dp - 1 <= a < dp + zlength d -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) d in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 (zlength d)) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATESETDICTIONARY) fc None m (seg_rom psegsUS)).

  

  Definition deflateGetDictionary_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv dp lp dcap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte) (jl : word),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      rw_cells psegsUS m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
      rw_cells psegsUS m lp [C4 jl] -> lp mod 4 = 0 -> (bv_unsigned sp <= dp \/ dp + dcap <= lo) -> bv_unsigned sp <= lp ->
      (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) -> ~ fp_strm pv a /\ ~ fp_blks L (def_blks ds) a) ->
      (lp + 4 <= dp \/ dp + dcap <= lp) ->
      ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->    
      evt psegsUS
        (fun ms' => let '(rcv, d) := deflateGetDictionary_m ds in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo [(dp, dp + dcap); (lp, lp + 4)] m rcv
             (fun m' => srep_def m' L HA pv z ds
                        /\ rw_cells psegsUS m' lp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength d) else jl)]
                        /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                        /\ exists junk', rw_cells psegsUS m' dp [CB (length d) (to_bytes d); CB (Z.to_nat (dcap - zlength d)) junk'])
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEGETDICTIONARY) fc None m (seg_rom psegsUS)).

   
  Definition deflateReset_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ArmStmtSU.prelro_cells0 m -> ATOP <= lo -> (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATERESET) fc None m (seg_rom psegsUS)).

   
  Definition deflateResetKeep_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->    
      

      ds_lookahead ds = 0 ->
      evt psegsUS
        (fun ms' => let '(ds', zr) := Api14.deflateResetKeep14_m ds (mkZCall [] 0 z) in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (strm_ivls L pv ds) m (zr_rc zr)
             (fun m' => srep_def m' L HA pv (zr_strm zr) ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATERESETKEEP) fc None m (seg_rom psegsUS)).

  

  Definition deflateSetHeader_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv hp hid : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      0 < hid -> HA hid = Some hp -> 0 < hp < 2^64 ->
      evt psegsUS
        (fun ms' => let '(ds', rcv) := deflateSetHeader_m ds hid in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (blk_ivls L (def_blks ds)) m rcv
             (fun m' => srep_def m' L HA pv z ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATESETHEADER) fc None m (seg_rom psegsUS)).

   
  Definition deflatePrime_stmtU : Prop :=
    forall (L : N -> option block) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv bits value : Z) (z : zstrm) (ds : deflate_state),
      srep_def m L HA pv z ds -> zd_pre m lo sp ra fc -> stk_apart L pv ds lo sp ->
      -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) ->
       
      (Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      evt psegsUS
        (fun ms' => let '(ds', rcv) := Api14.deflatePrime14_m ds bits value in
           zd_ret F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (blk_ivls L (def_blks ds)) m rcv
             (fun m' => srep_def m' L HA pv z ds') ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 U_DEFLATEPRIME) fc None m (seg_rom psegsUS)).

  

  Definition deflateCopy_stmtU : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem) (HA : Z -> option Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv pd : Z) (errv : word) (z : zstrm) (ds : deflate_state) (pdj : list byte),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZD_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + ZD_TICKS < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
      srep_def m (bmap (d_blocks d) LBL) HA pv z ds ->
      rw_cells psegsUS m pd [CB (Z.to_nat ZSTRM_SIZE) pdj] -> pd mod 8 = 0 -> 0 < pd -> rclient_range (LB ++ LBL) (bv_unsigned sp) pd ZSTRM_SIZE ->
      

      (pd + ZSTRM_SIZE <= AddrUS.img_lo \/ AddrUS.img_hi <= pd) ->
      pd + ZSTRM_SIZE <= ab ->
      (exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE <= blk_addr b + blk_size b) ->
      (forall a, pd <= a < pd + ZSTRM_SIZE -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a) ->
      implM psegsUS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.deflateCopy14_m hk ds) d) st
        (fun r st' ms' => let '(res, d') := r in let '(od, rcv) := res in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
             /\ frm0 fc' /\ -2^31 <= rcv < 2^31
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZD_TICKS
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ rpres (LB ++ LBL) (bv_unsigned sp) (zdiX pd) m m'
             /\ srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv z ds
             /\ match od with
                | Some dd => rcv = Z_OK /\ Permutation (map fst nb) (def_blks dd)
                             /\ srep_def m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pd z dd
                             /\ ds_gzhead dd = ds_gzhead ds    
                             

                             /\ ds_status dd = ds_status ds /\ ds_wrap dd = ds_wrap ds /\ ds_gzindex dd = ds_gzindex ds
                | None => rcv <> Z_OK /\ nb = [] /\ NL = []
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pd) (Z_to_bv 64 pv) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_DEFLATECOPY) fc None m (seg_rom psegsUS)).

   
  Record zd_lib2DU : Prop := mkZdLib2DU {
    zd2_deflate : deflate_stmtU;
    zd2_params : deflateParams_stmtU;
    zd2_tune : deflateTune_stmtU;
    zd2_setdict : deflateSetDictionary_stmtU;
    zd2_getdict : deflateGetDictionary_stmtU;
    zd2_reset : deflateReset_stmtU;
    zd2_resetkeep : deflateResetKeep_stmtU;
    zd2_setheader : deflateSetHeader_stmtU;
    zd2_prime : deflatePrime_stmtU;
    zd2_copy : deflateCopy_stmtU
  }.
End ZdStmt2DU.
