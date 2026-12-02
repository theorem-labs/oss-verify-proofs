(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(** * Plain/F_extenddftf2 — compiler-rt [__extenddftf2] in our PLAIN binary (       ..       ), a leaf

    double -> binary128.  Input: the double's bit pattern in fa0, i.e. the
    word [reg_get F 10] of the (symbolic) FP register file (FRAMEWORK §9);
    the routine starts with [fmv.x.d a1,fa0].  Result a0:a1 = lo:hi of
    [SoftFloat.f128_of_d (bv_unsigned (reg_get F 10))]; F is unchanged.
    The inlined clz64 emulation (       ..       ) is walked with Lib/Walk's
    [model_reg] and closed by [model_eval] (as Agent/F_sf_helpers.v does for
    the outlined copy); [subw] is bridged by Agent/SFW1_lemmas.v.
<<
                                                                                        
                                                                                                      
                                                    
   4efe4..4f008: inf/NaN   hi = INF_HI | aSig>>4 | sign ; lo = aSig<<60 ; ret
                              
                                                                                                  
                                                                                               
                                                                                                       
   4f0d0..4f0f8: normal    hi = (aExp+0x3c00)<<48 | aSig>>4 | sign ; lo = aSig<<60 ; ret
   4f0fc..4f110: zero      hi = sign ; lo = 0 ; ret
                                                                                                          
                                                                                                
                                                                                                        
                                                                                                                    
>> *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFW1_lemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
Import ListNotations.
Open Scope bv_scope.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SF_buildtac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* build time: [lia]'s post-zify cleanup pass (even Lib/LiaTuning's cheap one)
   destructs every [0 <= x < _] range fact of the walk context on every call;
   nothing in this file needs it (no Section hypotheses, no implications). *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
(* build time: literal ranges by computation, lean [blia] for deciding the
   model's tests (Agent/SF_buildtac) *)
Local Ltac flia ::= flia_fast.
Local Ltac blia ::= blia_fast.
(* build time: [step]/[zsimp] fast paths for straight-line integer code (Agent/SF_buildtac §5) *)
Local Ltac step ::= step_fast.
Local Ltac zsimp ::= zsimp_fast.

(* unused in this slice, removed at assembly: extenddftf2_entry *)
Definition extenddftf2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (lo64 R)) (Z_to_bv 64 (hi64 R)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

(** the common denormal tail        ..        *)
Local Ltac extend_tail shM64 :=
  zstep; zstep; rewrite (srai63_word shM64) by lia; decide_tests_b;
  do 11 zstep.

Lemma extenddftf2_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv psegs m ->
  evt psegs (extenddftf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (f128_of_d (bv_unsigned (reg_get F 10))) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f___extenddftf2) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI.
  pose proof (munch_refl [] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold f128_of_d.
  cbv beta delta [add64 sub64 shl64 not64 is_neg64 sra63 lo64 hi64 wrap64 b2z ONES64 IMPLICIT_HI INF_HI]. zb_fold_lits.
  zstep. remember (reg_get F 10) as dw eqn:Edw.
  assert (Rdw : (0 <= bv_unsigned dw < 2^64)%Z) by apply (zr_word dw).
  rewrite (land_W64_small (bv_unsigned dw)) by lia.
  do 4 zstep. name_reg 12%Z aExp. name_reg 10%Z aSig.
  zstep. if_cases K0; zify_cond K0; decide_tests_b.
  - (* aExp = 0 *)
    zstep. if_cases K2; zify_cond K2; decide_tests_b.
    + (* zero *) do 6 zstep. sf_finish.
    + (* denormal: inlined clz64_mirror aSig *)
      zstep. model_reg 12%Z half (Z.shiftr aSig 1).
      do 5 zstep. model_reg 17%Z x1 (Z.lor aSig half).
      do 6 zstep. model_reg 17%Z x2 (Z.lor x1 (Z.shiftr x1 2)).
      do 10 zstep. model_reg 17%Z x3 (Z.lor x2 (Z.shiftr x2 4)).
      do 2 zstep. model_reg 17%Z x4 (Z.lor x3 (Z.shiftr x3 8)).
      do 2 zstep. model_reg 17%Z x5 (Z.lor x4 (Z.shiftr x4 16)).
      do 2 zstep. model_reg 17%Z x6 (Z.lor x5 (Z.shiftr x5 32)).
      zstep. model_reg 17%Z y (Z.lxor x6 W64).
      do 3 zstep. model_reg 13%Z c1 (Z.land (y - Z.land (Z.shiftr y 1) 6148914691236517205) W64).
      do 4 zstep. model_reg 13%Z c2 (Z.land (Z.land c1 3689348814741910323 + Z.land (Z.shiftr c1 2) 3689348814741910323) W64).
      do 4 zstep. model_reg 13%Z c3 (Z.land (Z.land (c2 + Z.shiftr c2 4) W64) 1085102592571150095).
      do 2 zstep. model_reg 13%Z c4 (Z.shiftr (Z.land (c3 * 72340172838076673) W64) 56).
      replace (Z_to_bv 64 c4) with (Z_to_bv 64 (clz64_mirror aSig)) by (f_equal; model_eval; reflexivity).
      name_as_by clz (clz64_mirror aSig) (apply clz64_mirror_range).
      zstep. zstep. model_reg 16%Z shM64 (Z.land (clz - 15) W64).
      zstep. model_reg 15%Z sh (Z.land (clz + 49) W64).
      zstep. if_cases K3; zify_cond K3; decide_tests_b.
      * (* shM64 < 0: hi0 = half >> (14 - clz) *)
        zstep. zstep. rewrite Z_to_bv_swrap32. rewrite (sext32_land64 (14 - clz)).
        name_as_by t14 (sext32 (14 - clz)) (apply sext32_range).
        zstep. name_as_by hi0 (Z.shiftr half (Z.land t14 63))
          (change (inr64 (Z.shiftr half (Z.land t14 63))); apply zr_shiftr; [zrange | apply Z.land_nonneg; right; lia]).
        extend_tail shM64. sf_finish.
      * (* shM64 >= 0: hi0 = aSig << shM64 *)
        zstep. zstep.
        extend_tail shM64. sf_finish.
  - (* aExp <> 0 *)
    zstep. zstep. if_cases K1; zify_cond K1; decide_tests_b.
    + (* normal *) do 11 zstep. sf_finish.
    + (* inf / NaN *) do 10 zstep. sf_finish.
Qed.
