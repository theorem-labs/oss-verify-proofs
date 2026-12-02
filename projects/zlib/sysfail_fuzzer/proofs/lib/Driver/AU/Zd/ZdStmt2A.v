(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdStmtA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z * Z)%type.

Definition A_DEFLATERESETKEEP : Z := AddrAUS.f_deflateResetKeep.
Definition A_DEFLATERESET : Z := AddrAUS.f_deflateReset.
Definition A_DEFLATESETHEADER : Z := AddrAUS.f_deflateSetHeader.
Definition A_DEFLATEPRIME : Z := AddrAUS.f_deflatePrime.
Definition A_DEFLATETUNE : Z := AddrAUS.f_deflateTune.
Definition A_DEFLATEPENDING : Z := AddrAUS.f_deflatePending.
Definition A_DEFLATEGETDICTIONARY : Z := AddrAUS.f_deflateGetDictionary.

 
Definition RESETKEEP_STACK_A : Z := 48 + 16 + 4096.


Definition RESET_STACK_A : Z := 48 + RESETKEEP_STACK_A.
Definition SETHEADER_STACK_A : Z := 16.
 
Definition PRIME_STACK_A : Z := 128 + 16.
Definition TUNE_STACK_A : Z := 16.
Definition PENDING_STACK_A : Z := 16.
Definition GETDICT_STACK_A : Z := 32 + 4096.

Section ZdStmt2A.
Context {rc : runConstT}.

 
Definition deflateResetKeep_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc RESETKEEP_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp RESETKEEP_STACK_A ->
    ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->    
    

    ds_lookahead ds = 0 ->
    evtF psegsAUS RNG
      (fun ms' => let '(ds', zr) := Api14.deflateResetKeep14_m ds (mkZCall [] 0 z) in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv ds)
           RESETKEEP_STACK_A m (zr_rc zr) (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATERESETKEEP) fc None m (seg_rom psegsAUS)).



Definition deflateReset_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc RESET_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp RESET_STACK_A ->
    DeflPremA.dcfg_okA m ->
    evtF psegsAUS RNG
      (fun ms' => let '(ds', zr) := Api14.deflateReset14_m ds (mkZCall [] 0 z) in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (ZdStmtA.strm_ivlsA L pv ds)
           RESET_STACK_A m (zr_rc zr) (fun m' => ZdRepA.srep_defA m' L HA pv (zr_strm zr) ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATERESET) fc None m (seg_rom psegsAUS)).



Definition deflateSetHeader_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv hp hid : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc SETHEADER_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp SETHEADER_STACK_A ->
    0 < hid -> HA hid = Some hp -> 0 < hp < 2^64 ->
    evtF psegsAUS RNG
      (fun ms' => let '(ds', rcv) := DeflateApi2.deflateSetHeader_m ds hid in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) SETHEADER_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATESETHEADER) fc None m (seg_rom psegsAUS)).

 
Definition deflatePrime_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv bits value : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc PRIME_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp PRIME_STACK_A ->
    -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 -> (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) ->
     
    (Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
    evtF psegsAUS RNG
      (fun ms' => let '(ds', rcv) := Api14.deflatePrime14_m ds bits value in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) PRIME_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 bits) (Z_to_bv 64 value) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEPRIME) fc None m (seg_rom psegsAUS)).



Definition deflateTune_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv good lazy nice chain : Z) (z : zstrm) (ds : deflate_state),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc TUNE_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp TUNE_STACK_A ->
    -2^31 <= good < 2^31 -> -2^31 <= lazy < 2^31 -> -2^31 <= nice < 2^31 -> -2^31 <= chain < 2^31 ->
    (0 <= good <= 258 /\ 0 <= lazy <= 258 /\ 0 <= nice <= 258 /\ 0 <= chain <= 4096 /\ (ds_level ds <> 0 -> 1 <= chain)) ->
    evtF psegsAUS RNG
      (fun ms' => let '(ds', rcv) := DeflateApi2.deflateTune_m ds good lazy nice chain in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           (ZdDeflRepA.blk_ivlsA L (LibRepA.def_blksA ds)) TUNE_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds') ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
               (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATETUNE) fc None m (seg_rom psegsAUS)).



Definition deflatePending_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv pendc bitsc : Z) (z : zstrm) (ds : deflate_state) (jp jb : word),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc PENDING_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp PENDING_STACK_A ->
    rw_cells psegsAUS m pendc [C4 jp] -> rw_cells psegsAUS m bitsc [C4 jb] -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
    AddrAUS.img_hi <= pendc -> AddrAUS.img_hi <= bitsc ->    
    (pendc + 4 <= lo \/ bv_unsigned sp <= pendc) -> (bitsc + 4 <= lo \/ bv_unsigned sp <= bitsc) ->
    (pendc + 4 <= bitsc \/ bitsc + 4 <= pendc) ->
    (forall a, (pendc <= a < pendc + 4 \/ bitsc <= a < bitsc + 4) ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    ZdStmtA.slice_okA RNG m pendc 4 -> ZdStmtA.slice_okA RNG m bitsc 4 ->
    evtF psegsAUS RNG
      (fun ms' => let '(rcv, pending, bits) := DeflateApi2.deflatePending14_m ds in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           [(pendc, pendc + 4); (bitsc, bitsc + 4)] PENDING_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
                      /\ rw_cells psegsAUS m' pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
                      /\ rw_cells psegsAUS m' bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)]) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 pendc) (Z_to_bv 64 bitsc) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEPENDING) fc None m (seg_rom psegsAUS)).



Definition deflateGetDictionary_stmtA : Prop :=
  forall (RNG : footprint) (L : N -> option ablk3) (HA : Z -> option Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
         (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (lo pv dp lp dcap : Z) (z : zstrm) (ds : deflate_state) (junk : list byte) (jl : word),
    ZdRepA.srep_defA m L HA pv z ds -> ZdStmtA.zd_preA m lo sp ra fc GETDICT_STACK_A ->
    ZdStmtA.stk_apartA L pv ds lo sp -> ZdStmtA.zd_fpA RNG m L pv ds sp GETDICT_STACK_A ->
    rw_cells psegsAUS m dp [CB (Z.to_nat dcap) junk] -> 32768 <= dcap < 2^32 -> 0 < dp ->
    rw_cells psegsAUS m lp [C4 jl] -> lp mod 4 = 0 -> AddrAUS.img_hi <= dp -> AddrAUS.img_hi <= lp ->    
    (dp + dcap <= lo \/ bv_unsigned sp <= dp) -> (lp + 4 <= lo \/ bv_unsigned sp <= lp) ->
    (forall a, (dp <= a < dp + dcap \/ lp <= a < lp + 4) ->
               ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) ->
    (lp + 4 <= dp \/ dp + dcap <= lp) ->
    ZdStmtA.slice_okA RNG m dp dcap -> ZdStmtA.slice_okA RNG m lp 4 ->
    ds_strstart ds + ds_lookahead ds <= ds_high_water ds ->    
    evtF psegsAUS RNG
      (fun ms' => let '(rcv, d) := DeflateApi2.deflateGetDictionary_m ds in
         ZdStmtA.zd_retA F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
           [(dp, dp + dcap); (lp, lp + 4)] GETDICT_STACK_A m rcv
           (fun m' => ZdRepA.srep_defA m' L HA pv z ds
                      /\ rw_cells psegsAUS m' lp [C4 (if rcv =? Z_OK then Z_to_bv 64 (zlength d) else jl)]
                      /\ zlength d <= dcap /\ Forall (fun b => 0 <= b < 256) d
                      /\ exists junk', rw_cells psegsAUS m' dp [CB (length d) (Stdio.to_bytes d);
                                                            CB (Z.to_nat (dcap - zlength d)) junk']) ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 lp) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 A_DEFLATEGETDICTIONARY) fc None m (seg_rom psegsAUS)).

End ZdStmt2A.
