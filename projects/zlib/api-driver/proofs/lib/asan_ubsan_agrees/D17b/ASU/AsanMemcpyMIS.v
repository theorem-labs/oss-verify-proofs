                                                                                                                                                                                                                                                                                
                                              
                                  
                                                   
                                  
                                  
                                  
                                  
                                  
                                  
                                  
                                  
                                  

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanMemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanMemcpyAL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import Asan_code_memcpy.
                                  
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.                                     
Import ListNotations.
Open Scope bv_scope.

                                  
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section MIS.
  Variable mem0 : word -> option byte.
  Variables dst src : word.
  Variable n : Z.
  Variable bs : list byte.
  Variable rom : word -> option byte.
  Hypothesis HOK : mcH mem0 dst src n bs.

  #[local] Notation MK := (memk mem0 dst bs).
  #[local] Notation SB := (sb_ bs).
  #[local] Notation B := (b_ bs).
  Let Hn0 : (0 <= n < 2 ^ 64)%Z := Hn _ _ _ _ _ HOK.
  Let Hnws : (bv_unsigned src + n < 2 ^ 64)%Z := Hnws _ _ _ _ _ HOK.
  Let Hnwd : (bv_unsigned dst + n < 2 ^ 64)%Z := Hnwd _ _ _ _ _ HOK.

                                    
  Ltac mlw F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lw _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
  Ltac mlbu F D jj :=
    chain_step; [reflexivity
      | eapply (mc_lbu _ _ _ _ _ HOK) with (j := jj);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia | lia | lia | lia]
      | step_simpl]; vnorm.
                                    
  Ltac mk_at kk := match goal with |- msteps _ (mkst _ _ (MK ?a) _) _ =>
                     first [constr_eq a kk | replace (MK a) with (MK kk) by (f_equal; lia)] end.
  Ltac msw F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sw _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].
  Ltac msb F D kk valtac :=
    mk_at kk;
    chain_step; [reflexivity
      | eapply (mc_sb _ _ _ _ _ HOK) with (k := kk);
        [exact F | reflexivity | exact D | gres; rwH; rewrite ?at_addi; reflexivity | imm_norm; lia
        | gres; rwH; reflexivity | valtac | lia | lia]
      | step_simpl].

                                    
  Ltac cond :=
    rwH; unfold c_eq, c_ltu, bv_eqb, bv_ltu; rewrite ?u_andi by lia; imm_norm; unorm;
    first [apply Z.eqb_eq | apply Z.eqb_neq | apply Z.ltb_lt | apply Z.ltb_ge];
    rewrite ?land_3 by lia; lia.
  Ltac mk_eq := match goal with |- context [mkst _ _ (MK ?a) _] =>
                  match goal with |- msteps _ _ (mkst _ _ (MK ?b) _) => replace (MK a) with (MK b) by (f_equal; lia) end end.

  Ltac post := repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity; try solve_keeps.
  Ltac sbp := apply sb_val_plain.

                                    
                                    
  Lemma b4_blk : forall regs (ret : word) k (a2 : word),
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = a2 ->
    (0 <= k)%Z -> (k + 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x394)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 4) /\ getr regs' 13 = at_ dst (k + 4)
      /\ getr regs' 12 = a2 /\ keeps regs regs'.
  Proof.
    intros regs ret k a2 H1 H11 H13 H12 Hk Hk4. eexists. split.
    - mlbu F_memcpy__394 D_memcpy__394 k. mlbu F_memcpy__398 D_memcpy__398 (k+1)%Z. mlbu F_memcpy__39c D_memcpy__39c (k+2)%Z. mlbu F_memcpy__3a0 D_memcpy__3a0 (k+3)%Z.
      stepn F_memcpy__3a4 D_memcpy__3a4.                                                              
      stepn F_memcpy__3a8 D_memcpy__3a8.                                                              
      msb F_memcpy__3ac D_memcpy__3ac k ltac:(sbp). msb F_memcpy__3b0 D_memcpy__3b0 (k+1)%Z ltac:(sbp).
      msb F_memcpy__3b4 D_memcpy__3b4 (k+2)%Z ltac:(sbp). msb F_memcpy__3b8 D_memcpy__3b8 (k+3)%Z ltac:(sbp).
      stepn F_memcpy__3bc D_memcpy__3bc.                                                              
      mk_eq. apply mst_refl.
    - post.
  Qed.

                                    
  Lemma b8_blk : forall regs (ret : word) k (a2 : word),
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = a2 ->
    (0 <= k)%Z -> (k + 8 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x340)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x38c)) : word) (MK (k + 8)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 8) /\ getr regs' 13 = at_ dst (k + 8)
      /\ getr regs' 12 = a2 /\ keeps regs regs'.
  Proof.
    intros regs ret k a2 H1 H11 H13 H12 Hk Hk8. eexists. split.
    - mlbu F_memcpy__340 D_memcpy__340 k. mlbu F_memcpy__344 D_memcpy__344 (k+1)%Z. mlbu F_memcpy__348 D_memcpy__348 (k+2)%Z. mlbu F_memcpy__34c D_memcpy__34c (k+3)%Z.
      mlbu F_memcpy__350 D_memcpy__350 (k+4)%Z. mlbu F_memcpy__354 D_memcpy__354 (k+5)%Z. mlbu F_memcpy__358 D_memcpy__358 (k+6)%Z. mlbu F_memcpy__35c D_memcpy__35c (k+7)%Z.
      stepn F_memcpy__360 D_memcpy__360.                                                              
      msb F_memcpy__364 D_memcpy__364 k ltac:(sbp). msb F_memcpy__368 D_memcpy__368 (k+1)%Z ltac:(sbp).
      msb F_memcpy__36c D_memcpy__36c (k+2)%Z ltac:(sbp). msb F_memcpy__370 D_memcpy__370 (k+3)%Z ltac:(sbp).
      stepn F_memcpy__374 D_memcpy__374.                                                              
      msb F_memcpy__378 D_memcpy__378 (k+4)%Z ltac:(sbp). msb F_memcpy__37c D_memcpy__37c (k+5)%Z ltac:(sbp).
      msb F_memcpy__380 D_memcpy__380 (k+6)%Z ltac:(sbp). msb F_memcpy__384 D_memcpy__384 (k+7)%Z ltac:(sbp).
      stepn F_memcpy__388 D_memcpy__388.                                                              
      mk_eq. apply mst_refl.
    - post.
  Qed.

                                    
  Lemma b16_blk : forall regs (ret : word) k (a2 : word),
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = a2 ->
    (0 <= k)%Z -> (k + 16 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x2ac)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x338)) : word) (MK (k + 16)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 16) /\ getr regs' 13 = at_ dst (k + 16)
      /\ getr regs' 12 = a2 /\ keeps regs regs'.
  Proof.
    intros regs ret k a2 H1 H11 H13 H12 Hk Hk16. eexists. split.
    - mlbu F_memcpy__2ac D_memcpy__2ac k. mlbu F_memcpy__2b0 D_memcpy__2b0 (k+1)%Z. mlbu F_memcpy__2b4 D_memcpy__2b4 (k+2)%Z. mlbu F_memcpy__2b8 D_memcpy__2b8 (k+3)%Z.
      mlbu F_memcpy__2bc D_memcpy__2bc (k+4)%Z. mlbu F_memcpy__2c0 D_memcpy__2c0 (k+5)%Z. mlbu F_memcpy__2c4 D_memcpy__2c4 (k+6)%Z. mlbu F_memcpy__2c8 D_memcpy__2c8 (k+7)%Z.
      msb F_memcpy__2cc D_memcpy__2cc k ltac:(sbp). msb F_memcpy__2d0 D_memcpy__2d0 (k+1)%Z ltac:(sbp).
      msb F_memcpy__2d4 D_memcpy__2d4 (k+2)%Z ltac:(sbp). msb F_memcpy__2d8 D_memcpy__2d8 (k+3)%Z ltac:(sbp).
      mlbu F_memcpy__2dc D_memcpy__2dc (k+8)%Z. mlbu F_memcpy__2e0 D_memcpy__2e0 (k+9)%Z. mlbu F_memcpy__2e4 D_memcpy__2e4 (k+10)%Z. mlbu F_memcpy__2e8 D_memcpy__2e8 (k+11)%Z.
      msb F_memcpy__2ec D_memcpy__2ec (k+4)%Z ltac:(sbp). msb F_memcpy__2f0 D_memcpy__2f0 (k+5)%Z ltac:(sbp).
      msb F_memcpy__2f4 D_memcpy__2f4 (k+6)%Z ltac:(sbp). msb F_memcpy__2f8 D_memcpy__2f8 (k+7)%Z ltac:(sbp).
      mlbu F_memcpy__2fc D_memcpy__2fc (k+12)%Z. mlbu F_memcpy__300 D_memcpy__300 (k+13)%Z. mlbu F_memcpy__304 D_memcpy__304 (k+14)%Z. mlbu F_memcpy__308 D_memcpy__308 (k+15)%Z.
      stepn F_memcpy__30c D_memcpy__30c.                                                              
      msb F_memcpy__310 D_memcpy__310 (k+8)%Z ltac:(sbp). msb F_memcpy__314 D_memcpy__314 (k+9)%Z ltac:(sbp).
      msb F_memcpy__318 D_memcpy__318 (k+10)%Z ltac:(sbp). msb F_memcpy__31c D_memcpy__31c (k+11)%Z ltac:(sbp).
      stepn F_memcpy__320 D_memcpy__320.                                                              
      msb F_memcpy__324 D_memcpy__324 (k+12)%Z ltac:(sbp). msb F_memcpy__328 D_memcpy__328 (k+13)%Z ltac:(sbp).
      msb F_memcpy__32c D_memcpy__32c (k+14)%Z ltac:(sbp). msb F_memcpy__330 D_memcpy__330 (k+15)%Z ltac:(sbp).
      stepn F_memcpy__334 D_memcpy__334.                                                              
      mk_eq. apply mst_refl.
    - post.
  Qed.

                                    
  Lemma t4_run : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 4 = 0 \/ Z.land m 4 = 4 /\ k + 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x68)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 4) /\ getr regs' 13 = at_ dst (k + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk [HL|[HL H4]].
    - eexists. split.
      + stepn F_memcpy__68 D_memcpy__68.                                                            
        stepb_ft F_memcpy__6c D_memcpy__6c ltac:(cond).                                             
        stepn F_memcpy__70 D_memcpy__70.                                                            
        mk_eq. apply mst_refl.
      + post.
    - eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x394)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__68 D_memcpy__68.
          stepb_tk F_memcpy__6c D_memcpy__6c ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (b4_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

                                    
  Lemma b8_tail : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 4 = 0 \/ Z.land m 4 = 4 /\ k + 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x38c)) : word) (MK k) rom) (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 4) /\ getr regs' 13 = at_ dst (k + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk [HL|[HL H4]].
    - eexists. split.
      + stepn F_memcpy__38c D_memcpy__38c.                                                            
        stepb_tk F_memcpy__390 D_memcpy__390 ltac:(cond).                                             
        mk_eq. apply mst_refl.
      + post.
    - eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x394)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__38c D_memcpy__38c.
          stepb_ft F_memcpy__390 D_memcpy__390 ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (b4_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

                                    
  Lemma t8_run : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 8 = 0 \/ Z.land m 8 = 8)%Z -> (Z.land m 4 = 0 \/ Z.land m 4 = 4)%Z ->
    (k + Z.land m 8 + Z.land m 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x60)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk HL8 HL4 Hkn.
    assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    destruct HL8 as [HL8|HL8].
    -                                   
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x68)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__60 D_memcpy__60.                                                          
          stepb_ft F_memcpy__64 D_memcpy__64 ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t4_run r1 ret k m R1 R11 R13 R12 Hm Hk ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL8, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    -                                   
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x340)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__60 D_memcpy__60.
          stepb_tk F_memcpy__64 D_memcpy__64 ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x38c)) : word) (MK (k + 8)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 8) /\ getr r 13 = at_ dst (k + 8) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (b8_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b8_tail r2 ret (k + 8)%Z m S1 S11 S13 S12 Hm ltac:(lia) ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL8. replace (k + 8 + Z.land m 4)%Z with (k + 8 + Z.land m 4)%Z by lia.
          split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

                                    
  Lemma b16_tail : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 8 = 0 \/ Z.land m 8 = 8)%Z -> (Z.land m 4 = 0 \/ Z.land m 4 = 4)%Z ->
    (k + Z.land m 8 + Z.land m 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x338)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk HL8 HL4 Hkn.
    assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    destruct HL8 as [HL8|HL8].
    - eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x68)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__338 D_memcpy__338.                                                          
          stepb_tk F_memcpy__33c D_memcpy__33c ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t4_run r1 ret k m R1 R11 R13 R12 Hm Hk ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL8, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    - eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x340)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__338 D_memcpy__338.
          stepb_ft F_memcpy__33c D_memcpy__33c ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x38c)) : word) (MK (k + 8)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 8) /\ getr r 13 = at_ dst (k + 8) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (b8_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b8_tail r2 ret (k + 8)%Z m S1 S11 S13 S12 Hm ltac:(lia) ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL8. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

                                    
  Lemma t16_run : forall regs (ret : word) k m,
    getr regs 1 = ret -> getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 32)%Z -> (0 <= k)%Z ->
    (k + Z.land m 16 + Z.land m 8 + Z.land m 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x58)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 16 + Z.land m 8 + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 16 + Z.land m 8 + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 16 + Z.land m 8 + Z.land m 4)
      /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk Hkn.
    destruct (bits_lt32 m Hm) as (B16 & B8 & B4 & B2 & B1 & Bsum).
    assert (0 <= Z.land m 8)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 4)%Z by (apply Z.land_nonneg; lia).
    assert (0 <= Z.land m 2)%Z by (apply Z.land_nonneg; lia). assert (0 <= Z.land m 1)%Z by (apply Z.land_nonneg; lia).
    destruct B16 as [HL16|HL16].
    -                                   
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x60)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__58 D_memcpy__58.                                                          
          stepb_ft F_memcpy__5c D_memcpy__5c ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        destruct (t8_run r1 ret k m R1 R11 R13 R12 ltac:(lia) Hk B8 B4 ltac:(lia)) as (r2 & RUN & P).
        exists r2. rewrite HL16, Z.add_0_r. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
    -                                   
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x2ac)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__58 D_memcpy__58.
          stepb_tk F_memcpy__5c D_memcpy__5c ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. post.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & K1).
        eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x338)) : word) (MK (k + 16)) rom)
                 (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 16) /\ getr r 13 = at_ dst (k + 16) /\ getr r 12 = Z_to_bv 64 m /\ keeps regs r)).
        * destruct (b16_blk r1 ret k _ R1 R11 R13 R12 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
          exists r2. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
        * cbv beta. intros r2 (S1 & S11 & S13 & S12 & K2).
          destruct (b16_tail r2 ret (k + 16)%Z m S1 S11 S13 S12 ltac:(lia) ltac:(lia) B8 B4 ltac:(lia)) as (r3 & RUN & P).
          exists r3. rewrite HL16. split; [exact RUN|]. decompose [and] P. post. eapply keeps_trans; eassumption.
  Qed.

End MIS.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
