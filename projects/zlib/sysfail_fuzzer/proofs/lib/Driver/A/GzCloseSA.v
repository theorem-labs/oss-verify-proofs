(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
Local Notation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.

Section GzCloseSA.
   
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.

   
  Definition gzc_geoA (K sp lo : Z) : Prop :=
    lo + K <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - K /\ AddrAS.img_hi <= lo.

   
  Definition gzc_fpA (RNG : footprint) (K sp : Z) : Prop :=
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) /\ rng RNG (sp - K) K.

   
   
   
  Definition gzclose_null_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
    fun ms' => exists (a1' a2' : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsAS)
      /\ (forall a, 0 <= a < 2 ^ 64 -> ~ (bv_unsigned sp - 16 <= a < bv_unsigned sp) -> m' (wa a) = m (wa a))
      /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp).

  Definition gzclose_null_spec_sA_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (RNG : footprint) (lo : Z),
      bv_unsigned a0 = 0 ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      gzc_geoA 16 (bv_unsigned sp) lo -> gzc_fpA RNG 16 (bv_unsigned sp) ->
      evtF psegsAS RNG
        (gzclose_null_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a3 a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzclose) fc None m (seg_rom psegsAS)).

   
   
   
  

  Definition gzclose_mis_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word)
      (fc : bv 32) (a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 : word) (m : mem) (lo : Z) : machine_state -> Prop :=
    fun ms' => exists (a1' a2' a3' : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegsAS)
      /\ (forall a, 0 <= a < 2 ^ 64 -> ~ (bv_unsigned sp - 32 <= a < bv_unsigned sp) -> m' (wa a) = m (wa a))
      /\ mem_inv psegsAS m' /\ stk psegsAS m' lo (bv_unsigned sp).

   
  Definition gzclose_r_mis_spec_sA_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option block) (p : Z) (g : gzst)
           (RNG : footprint) (lo : Z),
      bv_unsigned a0 = p ->
      gz_mode g <> GZ_READ ->
      gz_handle_inv psegsAS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsAS) m L p g ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      gzc_geoA 32 (bv_unsigned sp) lo -> gzc_fpA RNG 32 (bv_unsigned sp) ->
      (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) ->    
      (p = 0 \/ (shbase_ok psegsAS m /\ gz_blkA m p /\ gz_fpA RNG p)) ->
      evtF psegsAS RNG
        (gzclose_mis_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzclose_r) fc None m (seg_rom psegsAS)).

   
  Definition gzclose_w_mis_spec_sA_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (L : N -> option block) (p : Z) (g : gzst)
           (RNG : footprint) (lo : Z),
      bv_unsigned a0 = p ->
      gz_mode g <> GZ_WRITE ->
      gz_handle_inv psegsAS gz_defrep gz_infrep gz_rhinv (GzCallP.gz_whinv psegsAS) m L p g ->
      mem_inv psegsAS m -> stk psegsAS m lo (bv_unsigned sp) ->
      gzc_geoA 32 (bv_unsigned sp) lo -> gzc_fpA RNG 32 (bv_unsigned sp) ->
      (p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p) ->    
      (p = 0 \/ (shbase_ok psegsAS m /\ gz_blkA m p /\ gz_fpA RNG p)) ->
      evtF psegsAS RNG
        (gzclose_mis_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a4 a5 a6 a7 t0 t1 t2 t3 t4 t5 t6 m lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAS.f_gzclose_w) fc None m (seg_rom psegsAS)).
End GzCloseSA.
