                                                                                                                                                                                                                                                                               
                                              
                                  
                                                   
                                  
                                  
                                  
                                  
                                  
                                  
                                  
                                  
                                  

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import StepTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import Hoare. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import WalkTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import MmapSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanMemcpyBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import Asan_code_memcpy.
                                  
From Stdlib Require Import Zify.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_AsanMemcpyAL () := KReplay.lz_vm "##`_C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00C99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees2AS5Hoare6ret_okI!t_+4Init5Logic2eq!t1a8PropExec4getrK!uFD!v[>1Z!vT/!ts-4True01C!t'@4BvWf!sIA7Z_to_bvI!tQ?0C56Stdlib6ZArith6BinInt1Z6modulo!t2A;bv_unsigned!ua@1!w<h9u64_range!xM83and!uH>2le!sB>t!sB<3powC!t>76eq_ind!tZ29Datatypes6option00C:!usZ4D17b3ASU>AsanMemcpyBase4mem!{I;x00I!w3^6CatSim6msteps!u2^5WorldRTgt_checksum_fuzzer_dsl_!sV,1M?loaded_segments!}Yimkst!w@e<!w@,AL>asanreflect_fx!tv_<Ref!s}%Lib5keeps!z@<=mod_pos_boundK!#51:1C4!sg&9micromega9SatDivModCZ_mod_nonneg!s,&!t@<>pow!t@$!sN%I!#4W<!|~=:pow!sf&K!|1;4list01I!u/5:ZM!s1';!t#%!w#$00I!srA0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eK!#3?>4uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!#7qs9bits_lt32!|3B2K!|3M2!x;D5Psatz06!sOK!tl=3nat!sEC1!u2N1!taK4!{;>3Pol!#B\A3!#3/?!sDA2!#3/E8!|_I3!}QE!v{=!#?H&2!t:I1!u,F5!sJF3!#?a8or!#8\=4land!#BB<add!#BB79False_i!sb>;lan!#:v&!sj83iff!uLF9!sJF6!wtE!v;95!u>$!#KD`!#>q/:runs_trans!#MKd3at_!wb=subC;!#A~o2AL8al_entry!#@]9x!}u/!x;/and01!xV87and!y@$!sC78!#H{$_r!sD<!vj%!u|;7sub_0_r!v$x16_run!y2l;keep!y3'!t~t7al8_run!{qE7!vl=div_mo!wq93no!#NL=mul!sC=div!#Gl@neg!#Gl$!sM+5!u0$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#:|M3!#:|J5!sOK7!#4eE7!wrE5!sIE4!ybx4!{a$!t$t6t2!|bc7CatExec6wbytes!#D%s6memk_n".
Unset Lia Cache.
                                  
Local Ltac Stdlib.micromega.Lia.lia ::=
  first [ intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (Zify.zify_iter_specs); Zify.zify_saturate; Zify.zify_post_hook; xlia zchecker
        | Zify.zify; xlia zchecker ].
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.                                     
Import ListNotations.
Open Scope bv_scope.

                                  
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section AL.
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

                                    
                                    
  Lemma al_entry : forall regs (mem : word -> option byte),
    getr regs 10 = dst -> getr regs 11 = src ->
    (bv_unsigned src mod 4 = 0)%Z -> (bv_unsigned dst mod 4 = 0)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy)) : word) mem rom) (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x120)) : word) mem rom)
      /\ getr regs' 13 = at_ dst 0 /\ getr regs' 11 = at_ src 0 /\ getr regs' 12 = getr regs 12
      /\ getr regs' 1 = getr regs 1 /\ keeps regs regs'.
  Proof.
    intros regs mem H10 H11 Hs4 Hd4.
    generalize HOK; intros _.                                     
    pose proof (u64_range src). pose proof (u64_range dst).
    eexists. split.
    - stepn F_memcpy__0 D_memcpy__0.                                                         
      stepb_tk F_memcpy__4 D_memcpy__4                                                       
        ltac:(rwH; unfold c_eq, bv_eqb; rewrite u_andi by lia; unorm; rewrite land_3 by lia; apply Z.eqb_eq; lia).
      stepn F_memcpy__114 D_memcpy__114.                                                         
      stepn F_memcpy__118 D_memcpy__118.                                                         
      stepb_ft F_memcpy__11c D_memcpy__11c                                                       
        ltac:(rwH; unfold c_eq, bv_eqb; rewrite u_andi by lia; unorm; rewrite land_3 by lia; apply Z.eqb_eq; lia).
      apply mst_refl.
    - repeat split; gres; rwH; rewrite ?at_0; try reflexivity. solve_keeps.
  Qed.

                                    
                                    
  Lemma b1_run : forall regs (ret : word) k,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k ->
    (0 <= k)%Z -> (k + 1 = n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x3f8)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k Hret H1 H11 H13 Hk Hkn.
    eexists. split.
    - mlbu F_memcpy__3f8 D_memcpy__3f8 k.                                                        
      msb F_memcpy__3fc D_memcpy__3fc k ltac:(apply sb_val_plain).                                     
      replace (k + 1)%Z with n by lia.
      stepret F_memcpy__400 D_memcpy__400 ret ltac:(exact H1).
      apply mst_refl.
    - solve_keeps.
  Qed.


                                    
                                    
  Lemma t2_run : forall regs (ret : word) k m,
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z ->
    (Z.land m 2 = 0 \/ Z.land m 2 = 2)%Z -> (Z.land m 1 = 0 \/ Z.land m 1 = 1)%Z ->
    (0 <= k)%Z -> (n - k = Z.land m 2 + Z.land m 1)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK k) rom) (mkst regs' ret (MK n) rom)
      /\ keeps regs regs'.
  Proof.
    intros regs ret k m Hret H1 H11 H13 H12 Hm [HL2|HL2] [HL1|HL1] Hk Hrem.
    -                                   
      eexists. split.
      + stepn F_memcpy__3c0 D_memcpy__3c0.                                                            
        stepb_ft F_memcpy__3c4 D_memcpy__3c4 ltac:(cond).                                             
        stepn F_memcpy__3c8 D_memcpy__3c8.                                                            
        stepb_ft F_memcpy__3cc D_memcpy__3cc ltac:(cond).                                             
        stepret F_memcpy__3d0 D_memcpy__3d0 ret ltac:(exact H1).
        mk_eq. apply mst_refl.
      + solve_keeps.
    -                                   
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x3f8)) : word) (MK k) rom)
                (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__3c0 D_memcpy__3c0.
          stepb_ft F_memcpy__3c4 D_memcpy__3c4 ltac:(cond).
          stepn F_memcpy__3c8 D_memcpy__3c8.
          stepb_tk F_memcpy__3cc D_memcpy__3cc ltac:(cond).                                           
          apply mst_refl.
        * cbv beta. repeat split; [gres; exact H1 | gres; exact H11 | gres; exact H13 | solve_keeps].
      + cbv beta. intros r1 (R1 & R11 & R13 & K1).
        destruct (b1_run r1 ret k Hret R1 R11 R13 ltac:(lia) ltac:(lia)) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
    -                                   
      eexists. split.
      + stepn F_memcpy__3c0 D_memcpy__3c0.
        stepb_tk F_memcpy__3c4 D_memcpy__3c4 ltac:(cond).                                             
        mlbu F_memcpy__3d4 D_memcpy__3d4 k.                                                           
        mlbu F_memcpy__3d8 D_memcpy__3d8 (k + 1)%Z.                                                   
        stepn F_memcpy__3dc D_memcpy__3dc.                                                            
        stepn F_memcpy__3e0 D_memcpy__3e0.                                                            
        msb F_memcpy__3e4 D_memcpy__3e4 k ltac:(apply sb_val_plain).                                            
        msb F_memcpy__3e8 D_memcpy__3e8 (k + 1)%Z ltac:(apply sb_val_plain).                                    
        stepn F_memcpy__3ec D_memcpy__3ec.                                                            
        stepn F_memcpy__3f0 D_memcpy__3f0.                                                            
        stepb_tk F_memcpy__3f4 D_memcpy__3f4 ltac:(cond).                                             
        stepret F_memcpy__3d0 D_memcpy__3d0 ret ltac:(exact H1).
        mk_eq. apply mst_refl.
      + solve_keeps.
    -                                   
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x3f8)) : word) (MK (k + 2)) rom)
                (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 2) /\ getr r 13 = at_ dst (k + 2) /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__3c0 D_memcpy__3c0.
          stepb_tk F_memcpy__3c4 D_memcpy__3c4 ltac:(cond).
          mlbu F_memcpy__3d4 D_memcpy__3d4 k.
          mlbu F_memcpy__3d8 D_memcpy__3d8 (k + 1)%Z.
          stepn F_memcpy__3dc D_memcpy__3dc.
          stepn F_memcpy__3e0 D_memcpy__3e0.
          msb F_memcpy__3e4 D_memcpy__3e4 k ltac:(apply sb_val_plain).
          msb F_memcpy__3e8 D_memcpy__3e8 (k + 1)%Z ltac:(apply sb_val_plain).
          stepn F_memcpy__3ec D_memcpy__3ec.
          stepn F_memcpy__3f0 D_memcpy__3f0.
          stepb_ft F_memcpy__3f4 D_memcpy__3f4 ltac:(cond).                                           
          mk_eq. apply mst_refl.
        * cbv beta. repeat split; [gres; exact H1 | gres; rwH; rewrite ?at_addi; reflexivity
                                 | gres; rwH; rewrite ?at_addi; reflexivity | solve_keeps].
      + cbv beta. intros r1 (R1 & R11 & R13 & K1).
        destruct (b1_run r1 ret (k + 2)%Z Hret R1 R11 R13 ltac:(lia) ltac:(lia)) as (r2 & RUN & K2).
        exists r2. split; [exact RUN | eapply keeps_trans; eassumption].
  Qed.


                                    
                                    
  Lemma al4_run : forall regs (ret : word) k m,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (Z.land m 4 = 0 \/ Z.land m 4 = 4 /\ k + 4 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x17c)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x3c0)) : word) (MK (k + Z.land m 4)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + Z.land m 4)
      /\ getr regs' 13 = at_ dst (k + Z.land m 4) /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m H1 H11 H13 H12 Hm Hk [HL4|[HL4 Hk4]].
    - eexists. split.
      + stepn F_memcpy__17c D_memcpy__17c.                                                            
        stepb_tk F_memcpy__180 D_memcpy__180 ltac:(cond).                                             
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; try (f_equal; lia); try reflexivity. solve_keeps.
    - eexists. split.
      + stepn F_memcpy__17c D_memcpy__17c.
        stepb_ft F_memcpy__180 D_memcpy__180 ltac:(cond).                                             
        mlw F_memcpy__184 D_memcpy__184 k.                                                            
        stepn F_memcpy__188 D_memcpy__188.                                                            
        msw F_memcpy__18c D_memcpy__18c k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                     
        stepn F_memcpy__190 D_memcpy__190.                                                            
        stepn F_memcpy__194 D_memcpy__194.                                                            
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity. solve_keeps.
  Qed.

                                    
                                    
  Lemma al8_run : forall regs (ret : word) k m e8,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 m ->
    (0 <= m < 2 ^ 64)%Z -> (0 <= k)%Z ->
    (m < 8 /\ e8 = 0 \/ 8 <= m /\ e8 = 8 /\ k + 8 <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x15c)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x17c)) : word) (MK (k + e8)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + e8)
      /\ getr regs' 13 = at_ dst (k + e8) /\ getr regs' 12 = Z_to_bv 64 m /\ keeps regs regs'.
  Proof.
    intros regs ret k m e8 H1 H11 H13 H12 Hm Hk [[HL8 He]|[HL8 [He Hk8]]]; subst e8.
    - eexists. split.
      + stepn F_memcpy__15c D_memcpy__15c.                                                            
        stepb_tk F_memcpy__160 D_memcpy__160 ltac:(cond).                                             
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; try (f_equal; lia); try reflexivity. solve_keeps.
    - eexists. split.
      + stepn F_memcpy__15c D_memcpy__15c.
        stepb_ft F_memcpy__160 D_memcpy__160 ltac:(cond).
        mlw F_memcpy__164 D_memcpy__164 k.                                                            
        mlw F_memcpy__168 D_memcpy__168 (k + 4)%Z.                                                    
        msw F_memcpy__16c D_memcpy__16c k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                           
        msw F_memcpy__170 D_memcpy__170 (k + 4)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                   
        stepn F_memcpy__174 D_memcpy__174.                                                            
        stepn F_memcpy__178 D_memcpy__178.                                                            
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity. solve_keeps.
  Qed.

                                    
                                    
  Lemma al_loop : forall (q : nat) regs (ret : word) k,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    getr regs 14 = Z_to_bv 64 15 ->
    (0 <= k)%Z -> (16 * (Z.of_nat q + 1) <= n - k < 16 * (Z.of_nat q + 1) + 16)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x12c)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x15c)) : word) (MK (k + 16 * (Z.of_nat q + 1))) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (k + 16 * (Z.of_nat q + 1))
      /\ getr regs' 13 = at_ dst (k + 16 * (Z.of_nat q + 1))
      /\ getr regs' 12 = Z_to_bv 64 (n - (k + 16 * (Z.of_nat q + 1))) /\ keeps regs regs'.
  Proof.
    induction q as [|q IH]; intros regs ret k H1 H11 H13 H12 H14 Hk Hq.
    -                                   
      eexists. split.
      + mlw F_memcpy__12c D_memcpy__12c k.                                                            
        mlw F_memcpy__130 D_memcpy__130 (k + 4)%Z.                                                    
        mlw F_memcpy__134 D_memcpy__134 (k + 8)%Z.                                                    
        mlw F_memcpy__138 D_memcpy__138 (k + 12)%Z.                                                   
        stepn F_memcpy__13c D_memcpy__13c.                                                            
        stepn F_memcpy__140 D_memcpy__140.                                                            
        msw F_memcpy__144 D_memcpy__144 k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                            
        msw F_memcpy__148 D_memcpy__148 (k + 4)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                    
        msw F_memcpy__14c D_memcpy__14c (k + 8)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                    
        msw F_memcpy__150 D_memcpy__150 (k + 12)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).                                   
        stepn F_memcpy__154 D_memcpy__154.                                                            
        stepb_ft F_memcpy__158 D_memcpy__158 ltac:(unfold v_addi; cond).                                     
        mk_eq. apply mst_refl.
      + repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity.
        * unfold v_addi. unorm. f_equal. lia.
        * solve_keeps.
    - eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x12c)) : word) (MK (k + 16)) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src (k + 16) /\ getr r 13 = at_ dst (k + 16)
                         /\ getr r 12 = Z_to_bv 64 (n - (k + 16)) /\ getr r 14 = Z_to_bv 64 15 /\ keeps regs r)).
      + eexists. split.
        * mlw F_memcpy__12c D_memcpy__12c k.
          mlw F_memcpy__130 D_memcpy__130 (k + 4)%Z.
          mlw F_memcpy__134 D_memcpy__134 (k + 8)%Z.
          mlw F_memcpy__138 D_memcpy__138 (k + 12)%Z.
          stepn F_memcpy__13c D_memcpy__13c.
          stepn F_memcpy__140 D_memcpy__140.
          msw F_memcpy__144 D_memcpy__144 k ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          msw F_memcpy__148 D_memcpy__148 (k + 4)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          msw F_memcpy__14c D_memcpy__14c (k + 8)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          msw F_memcpy__150 D_memcpy__150 (k + 12)%Z ltac:(apply (sw_val_plain _ _ _ _ _ HOK); lia).
          stepn F_memcpy__154 D_memcpy__154.
          stepb_tk F_memcpy__158 D_memcpy__158 ltac:(unfold v_addi; cond).                                     
          mk_eq. apply mst_refl.
        * cbv beta. repeat split; gres; rwH; rewrite ?at_addi; try (f_equal; lia); try reflexivity.
          -- unfold v_addi. unorm. f_equal. lia.
          -- solve_keeps.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R14 & K1).
        destruct (IH r1 ret (k + 16)%Z R1 R11 R13 R12 R14 ltac:(lia) ltac:(lia)) as (r2 & RUN & P).
        exists r2. split.
        * replace (k + 16 * (Z.of_nat (S q) + 1))%Z with (k + 16 + 16 * (Z.of_nat q + 1))%Z by lia. exact RUN.
        * replace (k + 16 * (Z.of_nat (S q) + 1))%Z with (k + 16 + 16 * (Z.of_nat q + 1))%Z by lia.
          decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption.
  Qed.

  Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

                                    
  Lemma al16_run : forall regs (ret : word) k,
    getr regs 1 = ret ->
    getr regs 11 = at_ src k -> getr regs 13 = at_ dst k -> getr regs 12 = Z_to_bv 64 (n - k) ->
    (0 <= k <= n)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy + 0x120)) : word) (MK k) rom)
                   (mkst regs' ((waddr! (AddrAU.f_memcpy + 0x15c)) : word) (MK (n - (n - k) mod 16)) rom)
      /\ getr regs' 1 = ret /\ getr regs' 11 = at_ src (n - (n - k) mod 16)
      /\ getr regs' 13 = at_ dst (n - (n - k) mod 16)
      /\ getr regs' 12 = Z_to_bv 64 ((n - k) mod 16) /\ keeps regs regs'.
  Proof.
    intros regs ret k H1 H11 H13 H12 Hk.
    destruct (Z.lt_ge_cases (n - k) 16) as [Hsmall|Hbig].
    -                                   
      eexists. split.
      + stepn F_memcpy__120 D_memcpy__120.                                                            
        stepb_tk F_memcpy__124 D_memcpy__124 ltac:(cond).                                             
        replace (n - (n - k) mod 16)%Z with k by (rewrite Z.mod_small; lia).
        apply mst_refl.
      + rewrite (Z.mod_small (n - k) 16) by lia. replace (n - (n - k))%Z with k by lia.
        repeat split; gres; rwH; try reflexivity. solve_keeps.
    - set (q := Z.to_nat ((n - k) / 16 - 1)).
      assert (Hq : (16 * (Z.of_nat q + 1) <= n - k < 16 * (Z.of_nat q + 1) + 16)%Z).
      { subst q. rewrite Z2Nat.id by (apply Z.le_0_sub, Z.div_le_lower_bound; lia).
        pose proof (Z.div_mod (n - k) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (n - k) 16 ltac:(lia)). lia. }
      assert (Hk' : (k + 16 * (Z.of_nat q + 1) = n - (n - k) mod 16)%Z).
      { subst q. rewrite Z2Nat.id by (apply Z.le_0_sub, Z.div_le_lower_bound; lia).
        pose proof (Z.div_mod (n - k) 16 ltac:(lia)). lia. }
      eapply (runs_trans ASEGS _ (fun r => mkst r ((waddr! (AddrAU.f_memcpy + 0x12c)) : word) (MK k) rom)
               (fun r => getr r 1 = ret /\ getr r 11 = at_ src k /\ getr r 13 = at_ dst k
                         /\ getr r 12 = Z_to_bv 64 (n - k) /\ getr r 14 = Z_to_bv 64 15 /\ keeps regs r)).
      + eexists. split.
        * stepn F_memcpy__120 D_memcpy__120.                                                          
          stepb_ft F_memcpy__124 D_memcpy__124 ltac:(cond).                                           
          stepn F_memcpy__128 D_memcpy__128.                                                          
          apply mst_refl.
        * cbv beta. repeat split; gres; rwH; try reflexivity. solve_keeps.
      + cbv beta. intros r1 (R1 & R11 & R13 & R12 & R14 & K1).
        destruct (al_loop q r1 ret k R1 R11 R13 R12 R14 ltac:(lia) Hq) as (r2 & RUN & P).
        exists r2. rewrite <- Hk'. replace ((n - k) mod 16)%Z with (n - (k + 16 * (Z.of_nat q + 1)))%Z by lia.
        decompose [and] P. repeat split; try assumption. eapply keeps_trans; eassumption.
  Qed.

                                    
                                    
  Theorem memcpy_aligned : forall regs (ret : word),
    ret_ok ret -> getr regs 1 = ret ->
    getr regs 10 = dst -> getr regs 11 = src -> getr regs 12 = Z_to_bv 64 n ->
    (bv_unsigned src mod 4 = 0)%Z -> (bv_unsigned dst mod 4 = 0)%Z ->
    exists regs',
      msteps ASEGS (mkst regs ((waddr! (AddrAU.f_memcpy)) : word) mem0 rom) (mkst regs' ret (wbytes mem0 dst bs) rom)
      /\ keeps regs regs'.
  Proof.
    ltac2:(KReplay.run1z (kr_t_AsanMemcpyAL ()) [] "#,nwp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003Lf0O1g004US1?!s:%4oS1@f2g0069S1AQ!tD$6\S1B!t/$g007:S1Cg007VS1DQ15Q!sA&O2dO3S1EO2f1O3Q!sw$Q1@f3Q!sm$!sM$2Q!uA%FO1S1GQ1CQ!si&G!sd$O2p,3dst!se/4!se-1!se&HO1S1I!se-I!tK&J!sh$src!sh/5!tO12!sn$!vK&KO1S1LO1S1M!su-M!su&NO2g0089S1OQ1<p,1nO2S1P!t'$g008_S1Qg009=S1Rg009]S1S!sO$!tQ$2S1T!tC$!wX$UO2S1Vg00:GS1W!tn&QQ1RQ!sZ'dstO2S1XQ!sR%YQ1WO3g00:eS1Z!sz&1g00<4S1[g00<OS1\Q1WQ1TO2S1]g00<kS1^Q1Tg00=G!ug'!ua&_!s6$!xx$`O2S1aO2S1bO2Q!t'$dstO1Q1[Q!sy&XO2S1cQ1^Q1XQ!sR%d!v+$=dS1e!yB%>@Q!zK&8O1!t3%fpB1000S1gg00>bS1hp,4mem0!t1%p,2bs!vf$4S1iQ!sL$@8S1jQ1>!s%$[g00@RS1kg00A^S1lg00CRS1mg00D\S1nf<!x<$<!x<-!x?%!s%+2!s+'2!s211Q1L!tu%!ty%oO1S1p!s8,!s$/S1qQ1CO3S1r!u6,romO5Q1mQ1nf0f;f1!s:'!wl$F:S1sf<f0O2O2i205regs'pB0120O2i211o!s3$1Q1Rp,1n!u7$!}X$!xd$uQ!ya$GIS1v!sE%tg00H0S1w!y=$uO2S1x!yK%f0Q1uO3S1yeQ1yg00HJS1zQ!yP+{Q1c!x6'!s7$|!s4'YO2S1}!wj%!wp'~Q1zQ1T!sQ%20Q1]Q!sW,VO2S21!sW022g00I;Q1_Q!y_$23!y<$WQ1_O2!s^'`O2!s<'aO2!sf14!sK'_O2S25g00IcS26g00J?!s|%f1O3pB0000i222Ha!vW$2S27Q25Q26!sf'!t$/!sF$8Q1z!v[&O2S29!sO%!}n&2:!s^'!sC$;!s4'uO2S2<!tq1=g00JcS2>g00KCS2?!}/$KoS2@Q!s3&LOS2AQ1Q!s3%mS2B!s3'MKS2Cg00MoS2D!s;'NZS2Eg00O9S2FQ2Fg00OYS2Gg00P9S2H!xm%PdS2I!x^$WO2S2Jg00QGS2KQ!s<&!u0$LO4g00QnS2MO7g00RNQ!t6&Q2GO2S2Ng00S0S2Of0f2Q1wg00SbS2Pg00TBS2QO2S2RQ1?Q!s9%bf0f2O2Q2QO3dg00UN!tP%f1O3S2SO4S2Ti234__ffpB2123i248__varmap!s8$4i255__wit!s5$5!xj'!t~$Uf0i267__arith!sG$6i277__sat13!s7$7i28!s7&4!s7$8i29!s7&5!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<5heq_m!s5$<O3Q1[Q2<!t[$u!t[$O2S2Vg00Umf1Q!|]+1!|]%2WeQ2WQ1{Q1~Q20Q22Q23Q24Q27Q28Q29Q2=p-0!s%+!vD$!s%,g00WHS2XQ2?g00WhS2Yg00XTS2Z!sD%Y=S2[!s1&fS2\Q!s%-g00ZES2]O1O1S2^O1S2_O1S2`O1S2aO2S2bQ!sn$Q!si$Q2!}0$c!s4']O2S2dO3O3S2eg00ZdS2fO2S2gQ!t_$Q2Y!se1\Q2aO1S2hO2S2iQ!tq'[PS2j!s1%\9!s-&Z!#=t%S2kQ2bO3S2lQ2dO3S2mO3Q2fO2Q2>!{|$O3O3Q!|0,]8S2n!t<$n!sq%]VS2oQ1Qf4O2S2pf2Q!|P&O4f1!sL%!s8'f3Q!sQ%5O2S2qO4O4Q!|p,^4S2r!{[,EQ!|a$Q2GQ!s=;C!s=9H!tA$Jg00^XS2sg00_?S2t!x?$2!un+uO4Q2MO7S2vg00_bS2wQ2FO1!t<ZQ2sQ2L!sz&Q!sr+!s[F!tg%1!#@O+O2S2x!tl+yO8O8Q!tk`!t0%3O2S2zg00`DS2{Q!t1+!t&Bg00`kS2|!sB:aOS2}!sB7f7O6!tfBxQ2K!vS,!tXDQ!tS9!w'N7O2S2~!vy'30Q!u1:8O6!t\~!t\'!x^&2S31!ta+2!ta;9!ta_v!s|;:!s|1!uH]z!u8+3!sVBzQ!#;@+BQ1:O1S34O2!xs+O8!s$,Q2NQ2T!#:=$!#:1$!#:$$i2=4__x1pB012=i2>4__x2!s4$>i2?4__x3!s4$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__p!sl%Bi2C4__p!sl%Ci2D4__p!sl%Di2E4__p!sl%E!#8}=!#?e$f!xC$5Q!#?u&f6O2S36!#?t-!#:C&f5O3Q1[f7Q1^f6!#:m%Q1[Q36f9!s0+;!s0+=!s0'!sV%!vX$!#Bh/!s+>12=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$Ef0Q1^!#B[$aO2S37Q1bQ1dQ2<Q1uQ1XQ1Tp,1nf8f1f6f7f9f:p,3Hn0O?!#>Q$!#=Z&F!#=k%8!s7$Fi2G!s7&9!s7$Gi2H!s7%20!s7$Hi2I!s7&1!s7$I!#>=%2!#Jm$b3S38!vc%g00bMS39f1!#@%$3:Q!#NI,3:Q1tO3!vU&!sY&Q!sT%BQ18O1S3;O2S3<!s\0<Q3;!s\:UO2S3=!sT0=Q1U!sT:_O2S3>!sT0>Q1_!t`=!~q&?!sY0?!sA+!s^$!yR%g00bkS3@Q!s%,:Q3<O2Q3=O2Q3>O2Q3?O2O3O2!s$'!tB32!vR&A!t=0A!vR:2Q!vJ%B!sT0B!vJ:2!vJ&C!sT0C!vJ:2!vJ&D!sT0D!vJ:2!vJ/E!sY0E!vJ62Q!vE0AQ3BO2Q3CO2Q3DO2Q3E!vE/Q!#Qq,Q1kQ1l!#P/%?Q1rQ!#R\6Q1WO4S3F!#P_3>Q1hQ!s>$!#S/13G!#Pw+Q1sf?!#Pr$!#Pi&f0!ue04!wm&H!u`0H!wm:5!wm&I!sT0I!wm:5!wm&J!sT0J!wm:5!wm&K!sT0K!wm:!#\6,S3L!sY0L!wm65!wm1!sf$tO2Q3IO2Q3JO2Q3KO2Q3L!wt1!tB16!ut&M!t=0M!ut:6!ut&N!sT0N!ut:6!ut&O!sT0O!ut:6!ut/P!sY0P!ut66!ut3!#8^$Q3MO2Q3NO2Q3OO2Q3P!ut,!zh<CQ1rQ!zN6BQ!z73Cf0O2S3Q!z:<8!vn&R!u70R!vn:9!vn&S!sT0S!vn:9!vn&T!sT0T!vn:9!vn/U!sY0U!vn69!vn39!vn&9f9!uJ$O2Q3SO2Q3TO2Q3U!vu/!tG1:!uK&V!tB0V!uK::!uK&W!sT0W!uK::!uK/X!sY0X!uK6:!uK3:!uK+:!uK+VO2Q3WO2Q3X!uK'!y@<G!y@:F!y@4G!#4Q?<!vB&Y!u90Y!vB:=!vB&Z!sT0Z!vB:=!vB/[!sY0[!vB6=!vB3=!vB+=!vB+!s<$U!s2%ZO2Q3[!vI,!tL1>!tz&\!tG0\!tz:>!tz/]!sY0]!tz6>!tz3>!tz+>!tz->!tz+\O2Q3]!tz%!xC<K!xC:J!xC4K!xC@@!uq&^!u>0^!uq:A!uq/_!sY0_!uq6A!uq3A!uq+A!uq-A!uq+!s2$_!s2%_!ux'!tQ1B!tQ/`!tQ0`!tQ6B!tQ3B!tQ+B!tQ-B!tQ-B!tQ+`O2O3!wI<O!wI:N!wI4O!wI@D!uH/a!uH0a!uH6E!uH3E!uH+E!uH-E!uH-E!uH+!s2$!t<'!uT$!tX/F!#?k%b!tS$S3c!sA'bQ1t!td,9fG!sO&d!sO&efAQ3ef0i2J1E!u]$Jf0O1!sW'd!se$g00cH!sj,H!u,%1!#p<$cgS3ffH!u7$g00dLS3g!#fi%!sR$!uO'8!#N/%HO2S3h!sH';O2S3i!sH%ffI!uq$Q!sg/I!v++!sg'IO2Q1|!sY'J!v@$!sY0J!vS+!sY'JO2Q25!sY'K!vg,!s^0!s>-!sc/KO2S3j!#i4&!x_,k!sM$!#c['L!#c[$3leQ3l!#c[L!#Qb9!s%1!#b2;!s%8hO1S3mO1S3nO1S3oO1S3pO1S3qO1S3r!#]^$!sq'j!s+$k!sz&3oO2S3sO3S3t!sH:nO2S3!u`$v!sH:mO2S3wO3S3x!sH4iO3S3y!s='l!sF4cO3S3z!uX'_O2S3{O3!s$/Q2fO2S3|!v3&!s/~!s/J!#eb+!s$?!#e~&Q!#ey,!s+'oQ1Q!#W/$}f:!s5&:O2O4f2!sI08O2S3~f4!#fE+!#fG-!sO-7O2S40f:!#fn,3!sG09O2S41f5!sp/!#fp+!#cQ^LO2S42Q2{!s7'KO2S43!#cWKdeS44!#`LaHO2S45!#^5&46g00eIS47!sf9!#_e8<O6S48!tCH!#^o'!~w%49!tH+:!#diF!uedFO2S4;!tC+<Q!u`:!uEP_O2S4=!s{+>!u@~!u@,1Q17!vb%?!yG'!uBgUO2S4@!uB+A!uB~!uB,8O2S4B!tC+C!u@g3;O2S4D!s{+E!#kaG!t+?!}a$g00emS4F!s7$!s+42xQ4BO3Q4?O3Q4;O3Q45O!~/J!uk;!tbA5Q2{Q2J!u]+!sVH!},+!tcz;!tc2H!sVG!|P+!tcz?!tc2I!sVG!{q+!tczB!tc2J!sVG!{<+!{7b2x!tL$L!z^J!#pf:!#8c8=O6S4K!uEB3!#v9h!#sv<>O6S4LO7S4M!#s|s?!#tz]33!s|;@!s|1!sK9AO6!#sg-!s$5!#sy:!#sq$!#si$!#sa$!#sY$!#sQ&K4__x6!s4$Ki2L4__x7!s4$Li2M4__x8!s4$Mi2N4__x9!s4$Ni2O5__x10!s5$O!s+$B!s+$C!s+$D!s+$Ei2P4__p!tS%Pi2Q4__p!t;%Q!#I^S!#Jh$9f3O3!#K`'!#C2$NQ38f;Q!#K;%3gQ!s8%<!#LE'!s8'=!#M2'!s8'>Q!#Mw%!t+%!#W|/f9f:O2S4Of;O2f<O2f=!#Pj/f!#p,$S4P!s6,!#R6+S4QQ38Q!sC/_!s>%R!s>3!#\X$!s;1!#c+&!sJ'tO3Q1[fFQ1^!#Ya%S4S!#VF$!v$%>O2S4TfH!s:%4TfJ!s0+LO2fN!#vkI!s+Y!#wIBK!s+$L!s+$M!s+$N!s+$O!#wg:!s+$P!s+$Qf0g00fPS4UQ!#wo/!um$SO2fSQ39fS!#Qo-!s5$_!s0+U!s0'3;!s:+tO2!#xZ06f7f8f9f:f=f>fBfFfJf;fRfTfU!#xj%O!#xj-!#x_$!#xT$!#xI$!#x>-i2R2H!$8:$Ri2S2H!}E%Si2T2H!}W%Ti2U2H2!s2$U!#Y=%Jf0O1n20010!s#$2!s-$11000Q3cg00fmS4V!#ZK+R!#ZK2>!#ZN&!$E/<!$Dx-1Q!$Dc&S4W!$Df34X!$Df$4Y!t2-S4Zi2V1r!t~$V!#\/&!$Ke&0!$LO0KO1S4[O1S4\!sq&]O2S4^g00hAS4_!#sf$Q1WO2S4`O3S4a!su9I!se&bO2S4cQ!s`$src!s`&dO3S4e!s`9M!s`&fO2S4gQ1OQ1<g00iGS4h!#~`$!si$iO2S4jO3S4k!uG<3O1!ss&lO2S4mfR!#^G$Sf0O2S4nO!#r8%S4o!v<-!#^~%R!#^~,i2W2r!x`%WQ1sfRO1g00idfRQ3FfNfMfKfJO6!#`2;S!xL'q!$ON&<Q1qO2dO3Q1=e!#`M5!sW&!x@$!sW&4X!sW+S4p!sZ-O3!ux8!x1$!$Pc%4\!$RA%S4qQ4`!sX5JO2S4rQ4d!sA5NO2S4sQ1@fS!s3$!sH5EO2S4t!sH&E!sH$!v{,!#bO+!v=<T!{|24Z!t2%!ys%!y?/4gQ1@fTQ4f!tV14m!s>&l!s>%sfT!#cs$!tR1!tP<U!tPF!z#/4mfT!t6%U!yb%u!t9,i2X2r!$1c$XO2f0!t=6V!ugRV!ug:V!ug-V!tW%v!tW,!tD3W!#gP71Q!#35/!xL21Q!~`%w!yL$S4x!sD3!~?$y!yO$S4z!sD3!}{${Q1@fW!u94!sH%!}P$|!sH&!uC+Wf1!u>/!w|:Y!uG1S4}!x#GX!t1%Y!y76!wv&!t1$4}!t4&3!v?1S4~!u<24!vB%50!|h54!v?%51!v?%52!sD3fO2S53Q1@fZ!v?74!v?%54!sH&!v?+Zf4!u2,g00k?S55!vD9\!{BU[!t3%\!vA7f5g00kYS56!t40[!ys85!ys@5!vW&7!ys%58!sD3!vZ$9!vZ&:!sD3!vZ$;Q4jO3S5<!sD3!vV$=f!uc$sf[f5O2S5>!uB'f1f0Q1[Q!tB%!t&/5;Q1@f[!wT45=!s>&!wJ%!sq,!tG06!uI&?!xz56!uF&@!#6d46!uC&AQ1@f\!xw76!uG&B!sH&!xw+\f6!xw0l4S5C!s^,7!t^&D!w%&E!s|07!ta&F!w%&G!sD3!td$HQ1@f]!td77!td&I!sH&!td+]f7O2S5J!v@,!tH%!t0/5H!x%$!s7-If\O3Q!s\'O2Q!t}28!t}&K!v`58!tz&LQ1@f^!tz78!tz&M!sH&!tz+^f8!t?,!vY-9!t<&N!v;&O!su09!t?&PQ1@f_!t?79!t?&Q!sH&!t?+_f9O2S5R!yS49!ws&S!yS+!tC/5P!{Q&T!s:-Qf^O3Q!sr%!u8%!tu1:!tu&UQ1@f`!tu7:!th$!sE&!tr+`f:!v16;!st&VQ1@fa!st&S5W!sw0;!un&X!sK&!sz+af;O2S5Y!ul2;!ul&Z!|A5;!wI&[!x_25V!v%&\!s:-Xf`O3Q5Y!v%,!tf1<!tf&]Q1@fb!tf-bf<!u`4=!sS&^Q1@fc!sS&S5_Q1sfcf=O2S5`!t+0=!u<&a!u<5=!u<&b!zu5=!vo&c!{q3^fbO3Q5`!uC,!tI$df>!~D%QQ1Q!#G4$Q!sw0@!tU$!tR5@!tR$!tO5@!tO$!#H4$f0!y34@!up$fe!vG%ff@!t^'O2i2Y1zpB012YQ56!sY,?!v#&d!tS5?!v#&e!|`&f!sD3!v&$gQ1PO3S5h!sD3!wW$if!sa$jQ1sfef?O2S5kO2S5!sC$mO2f7Q56Q5fQ5mf5!s1$hQ5lg00loS5n!vz$gQ1@fe!uo&Pf3f_O6!sP$jQ5kQ!sK&i!sK&lO2fdf1fbO6f0!#s`$O4Q4ig00mMS5op,1nO1O6i2Z2H!#Z$$Z!s+$Rf0O5i2[2H!#Y7$[!s+$Tf0O!#YU$R!s+$S!s6+T!s+$U!s\%\7_TmpHyp!s;$\f0O!$J|$UO4O4i2]1P!s?$]i2^1!so%^f1f0O2n211!#Q:$01!#QC$0!#[:$U!s+$V!sL%i2_1xn20!sQ-12_000i2`1e!t8$`Q1>Q4oQ1[Q!#C{$!#Cc-4{!zn24|fS!y:%T!#C@+!#C>54~!#Mv'U!$,v04v!#?G%W!#Bb$!xf'3!{71!#Ax-53!|D34fV!tT%W!#AU+Q!#=v'!#>b-5=fW!sQ%Xf5!t}<!tz%7!#@S0!u8+Y!$003Z!$00,!u>%!#;7/L!t~3M!#@,+8!t|-!#8/0!#Bk'9!tt@;!tt:]!tt4^!tt5!#6F-]f^!sN%_!#5n%!sA,^f_!sA%`!$U7$!$KE;!tY9a!tY4b!tY4!t8&ifa!sH%cf@O2Q!#Y:-A!t+3!#Y:<!$w7-1Q4WO1S5!$vs1S5!$vk%5!$MH9!#Vt$fZO2S5sO4!tE'!|]%!us'!{k%mf!#6]/!#XF-5s!#6Z04^Q!#YD'!sB4!#XD%fZ!#:@&e!#HW-S5t!tK-!vy&d!vy-!vl%Q1sfdO1g00mnfAfcQ1Wf1f9f=f5!$1^+Y!$1^$5ueQ5u!$1^CQ1Q!$+P&!$+0+oQ1Qf1O2!$&NC!#k-R3!$a&j!#qs&Q33O7!#k@GB!#iT&!#f'&0O2S5v!u]$!s:'Q1WO2Q35!$xU/!#e+$Bf0Q37p,1n!#bg%3!#bgLO8!|e<BQ!#[=/!{\25!#\J,5!#\J+S5w!{>?Q1RQ4i!#hn$5xO2S5yO4S5z!#Np64t!{F2r!{F-yO2S5{!sE0q!{I-!sE$|!sE0s!{L%Q!tE%}!{P%B!w1%~!{U,!wW$!#\+>C!#3t8Q5rQ!u>,S60!tK0m!#@b$!}a-5{O3S61!}Y05|O3S62!}Q05}O3S63Q3Q!tr3!tp<D!tp=!#3y>\O2S64O4S65!wU8mff!#3u:64!#3u<!sB4!#3u&\!#3u&g!wK$66!uW2!#]d:E!uU2!w14g!s6%!v{%!vm%6!t7$E!t7%7!t7,!t&3F!vY81!xK1!t=0|fh!s60yQ!zU2wQ!zG2{Q!z<'Ff1O2S6!#Ov+!x@;H!#[Z169!xCK`O2S6:!#9>+!vI2j!x@<:!x@>:!x@:!$Ip%sfk!#^'A!u6+3!vx=54fk!s601!vx250!vx253!vx+If4O2S6;!vx+!#]D:K!vx3<!vxKcO2S6=!vx<m!vx<=!vx>=O2S6>!v{8!t>$?!uU%n!#^h8Q1eQ1QQ4iQ1Q!w0'!uF'6!uFBQ1Rf0!#7?$6@O2S6A!uQ/!t0$Yf1!sP$!#KL+!vi0J!|J85!tFDuO2S6BO4S6C!vj/!uA/!xP+IfnO3S6D!s9-F!vy-A!vy15D!vy-!sB3H!#8^%6@!zt'Lf7O2S6E!vu0!uk7!sj+B!xU15@!tZ-BO2S6F!sE0?!t]-!sE$G!sE0A!t`&!v0%H!tc%Kf6O2S6I!{0,!w<1L!w<87Q5rQ!vn1[Q!vU26FO3S6J!vM06GO3S6K!vE06HO3S6LQ1sfof!#6:,!#cZ&!s}%!so%!sa%6LQ!vd,!sr-Mfo!ug0KQ!v?1!#^u$]O2S6MQ!v;2LQ!v0'Mf8O2S6N!v0,!#Y?&5QfpO3S6!#]\-N!u^&P!s:-S!u^&!yp/P!u^&RQ1sfNf9O2S6S!u8,!sz%!sl%!s^%!sP%q!#M=$!sO&6!#^L3bO2!u[5:!u[&T!u[3U!u[+Of:O2S6U!uY4[!uF&V!s]-Z!uF&!#\o,5V!uF&XQ1sfPf;O2S6Y!wV2Xfr!y0&!st$!sf%!sX%sf;!uN/V!u60<!#S'$!u31!s>%fO2S6Z!u=+Qf<O2S6[!u;2a!u#&!#On-c!u#&]Q1sfRf=O2S6^!#Ou1t!vL0b!vx+!so%!sa%uf=!u0/\!tp0>!#Y}$!tm'Sf>O2S6_!tk0g!tW&`Q1sfTf?!tR0ifv!tR0e!xL25d!v5+!sg%wf?!t]/!s:$Uf@!~#&!tf'A!#[@$x!vo2A!yW,S6a!sA3!wJ'S6b!sA3!u['S6cQ1sfyfAO2S6dO2S6eO2S6f!#]P&6aQ6f!#]P$6bQ6ef3!s1$cQ6df1g00oIS6gfyfVfAfEf0O5!#]&&pB!#\i0!s0$!#\cM!s0$!#\X/!s-$]!s+$^!t-&]!s+$!#\ZO!#\U6!#\P+5t!vH,4|!#Hc1y!#7d+!#=z%[O2S6h!#=F1w!#7l,!sB3{!#=C%[!#9J&f!#]6?!#A;,!#?Q>]O2!#<{+!#@-&fg!#X,3h!#X,9!#]n$lO2S6i!#GD&!zm&1!uj4^O2S6j!#;s10!uj-!sB33!uj&^!uj'i!#^L0!sM&9!t84_O2S6k!st27!t8-!sB3;!t8&_!t8'j!#_3E!vzBaO2S6l!v}6k!v}4l!#\+:!#?i-l!u&16M!uF,!t@&b!u%$!uN/L!uN&b!uN'm!#`--!sK&SQ!#DG05PQ!#D=+!#`:B!u{B!~r$m!u{6o!u{4p!u{;Z!x#-m!u{2Z!uW&!#rm%sfq!#`z3c!sI&g!sI'r!#a&A!uIBi!|B8s!uF4t!uF;!#HF&i!t_'u!#aQ5!tSBkO2S6n!tV/!#asE1Q!#ak36o!#ak$6p!t=93@!t@'!~C$qQ39fl!$ll%S6rO4S6s!tR'!#6'$!vq'!ub$4m!#:t0!#Ku/rO2S6!#<g/!#Kx/!sE$u!sE0!vX'!tZ$!t#$sfw!#b1/6w!tT-!wa&v!#b17vO1g010^fAfuQ6nfkQ39fk!uQ$f=f9f5!%QR-k!#b=$6x!$lqI!$J&<!$le33s!s/'u!s/'w!$j_&iQ2eO!$j@/6y!sf4!$lA&!$l$'!$kg'!$kY43zQ!%QW%6z!t#2{!t#&!s/,y!s/4!sJ~!sJ~!sJZ!$lpH!s$C!$m8>qf4Q41!$m#,40f9!$l'+S6|!$lx33}!sH1}!$lq'3~!s@1~!$ljF4J!$Z5`zQ2{Q!$bA:4B!$b<1Q42O3S70!$bD~2!$]=071!sVG!$bD,S72!tfZ!$cWI!$ar+S73!t9[!$c,H!$aH+S74!t9[!$b[H!$`v+S75!$\XZ!%U5;;O6S7!$]Y]2Q48!$al\vQ4K!#qwD!%SNGg0128!vU$=Q1<!$k6'!%SK0!$^V,!%gb$2RQ2SO4S77!#rK?!$^e5!s+$K!s+$L!s+$M!s+$N!s+$!$^6/S78!$]fH?Q1Qf4!%/=,f1!$\j/5f6O2f7O2f8O2f9O2!$\g-!%OP$S79!s6,!%/w,38Q!s@/_!s;7U!s;6!%@g+4N!#S\&4NfA!s0+C!s0'Q1^f9Q1a!#Bw$1!$[z~!$[z4!$[t/S7:f0!$[]+39fr!$[N0r!$[N'r!$[N'r!$s2$7;!s=&tO2!$[N,rf[f\f]fafefifsft!#w[%E!#w[LQ1xQ!#@sBg012[S7<p!%rA'7=g013<S7>!wY%Q1t!xV&?!%3;&!sS$3@g013US7@Q1tg0142S7A!sm-BO2Q1uO2O3!w2%S7CQ!%w-'O2S7DQ2UQ2V!sD'Eg014OS7F!sI-GQ1^!tN&!#I{$!s4%uO!%uk$u!s?$!xk'S7Hg0156S7I!si-JQ7?!u?&7!%S?$!sT'Kg015\S7L!sT-M!sT,1up,1n!sU,N!sf$Q!tD$QQ7<!%x-'7OQ!vJ,!%G>$S7PO1S7!|o&Q1TQ3@Q7@Q1UQ7A!s_,RO2Q1V!vA/SQ1v!sF,T!%rR&!s4$UQ1[Q21!s:$V!%61%!s^'VQ7F!s^,W!sJ$!tY$2S7X!vX'U!t;$!vX$V!vX2YQ7I!sf,ZQ7!$g%%Q7R!vR0[Q7L!sN,\!sN,1VQ1T!sN,]!s_$!s=%!vK%!%|7%7^Q!v5,X!v51!sI'_O2Q1Y!v5/`!v5$!sF'aQ!v&%1}!uM$Y!v&2b!v&$!sS'cQ!uw0Y!uw&Y!uw2d!uw$!s['e!uw-_!uw0f!uw$!sN'g!uw-YQ1X!sN,h!s_$!s=%QQ1[Q4TQ4S!$'&%!#NC$p+01HO2S7iO2p+01F!tu$cQ1d!sM4JO2S7j!sM%!#kP$]Q1b!sM4LO2S7k!sM%M!#36$!yJ$:Q37O2S7l!s4+!sa4OO2S7mO2f0fNf1O1Q2;Q3h!uD%fSf7O1!&$P'f;O2S7n!sB+6!sB/C!vq,o!#Ne$p+01]O1Q1fQ1!#M^Ag016BS7p!#Lr3w!#LW&7qQ!sE+!%:%%pO2S7r!#N>3v!#N>6!s/%!%xE'c!sJ'{!%:+&^O2S7s!#Ig+S7t!s/'u!%=36]O1O2S7v!tn$!#N:$7wO2O2S7x!#KD%!s/HpQ7q!t-+g016n!s-%7W!v>$tO2!%xn$7yQ7u!t8&O2!t0O!s/S!%;9dpf9Q3~O4f2Q6}O4S7z!%:g2qf9Q41O4S7{f9!#ML+3!%:QP3!#HGC!s=9g018@!sV9!#D%?L!#K[/O6S7|!tO,!#MwIg018d!st't!un$[O2O3S7}Q2x!#Dy+!%yqauQ!%yaM!#PNc!t<$!#OwK!#NYD!#MhD!#LwD!#L--!$<CCg019GS7~!ws'uO3S8!uF'!#IK8!#I<lQ!#5t=5vQ7?Q4U!#6Y%8!#Bf%!%jw$7@Q1tf:O2S82f4!#;}+!sJ&3f4!#IS'6!#I`-!%fm/f7!#IX&f:O2f;!#I`0!%qT$S83!s6,!#I`0!s@/_!s;7UO3O2S84!s>2!#Ic$S85!#:/'!%$}$!#IG~!#IG4f0fMQ39p+01U!#I-/!s8&_!s3/UO2S86!s6+3;O2S87!sF,tO2fL!s2$p!$}f$RfXf}f~p+01@p+01Dp+01H!#=F$B!#ID$i2a3ro!&5z$a!#I?3;!$|y,!#u%'i2b1!sQ%b!sE7!s:Ki2c2r!z|%ci2d2q!#vf$di2e3H!%xm%ei2f3H!%y3%fi2g3H!&8,%gi2h3H!&8K%hi2i3H!&8i%ii2j2r!#vQ$ji2k2q!s2%ki2l3H!&9G%li2m3H!&9e%mi2n2H!t@%ni2o2H!t?%o!s+$Z!s+$Vi2p1q!s1$!&;'$[!s+$R!s+$S!s+$!$G%$U!s+$!#M6B3ffk!x?$!%Uz/!s9%O!%Uu,kO!%W5-l!%W54l!%W53l!%W5/m!%W59m!%W58mO2Q!%Vz2n!#i'$88eQ88!&;W[!s%0!#>'$2YQ2m!#@I$89!s:-!#@x$!%Td&7rO3S8:!#Ag&!#hu@m!#>]&S8;!#AM&8<!t&&!t3+!s8+!t<,lQ7v!sW+=!sW4=!s/E!sr+!#DA5u!#DA>7v!#@f0!tQ$>!t,'>!tQN!t~6!ur=!s8,9!sSF!v1X!u<~!u<~!u<~!u<~!u<q!tL>!u<A!#oTh!s$~!s$8!#Jk>!&EY%!#pq$S8?f2Q!#p_85!%^O/!#pGI!%U_[4!&;@&!#k8:76Q!%[i$S8@!#HNC!tU946!t'?>!t'%A!t'[<!t'?AO7S8B!#JXEI!#JX`!#t$@?Q2u!#t$3!#K+~!#K+S!#u3V!#N[%!#u3'8C!sVG!%[`+8D!#ok\!{?E!%]x%4O2S8E!tA+F!#q1^30!#q11!vj:!%RP+!vu;|!yyYK!v\,Q8CO7!soX4D!&GX/!sj;8D!smB!{A$!#Py$31Q2zO3Q4DO3Q2sQ!&Jo'!s$&8!s$9!%S2X!#Q5:!s+$!%R[5!#D{J!%R&'8O2S8GQ38f9!%R&,!s8%:!%R&,!s8%;!#H#&!#Fd$8!#Pw%!%z%%f4!%R$15!#QV+f<!#QZ0!&CZ$S8I!s6,!%Q},8JQ38Q!sC/!%Q}$8K!s>3!#Q`%L!t$,9!t$&M!s6+!#tR+!uj%=O2S8!#tH'8NfE!s0+G!#IO%[Q1^!#RO$2Q8I!sc+3;f!&G<$!tO+3;O3!s@$@Q4hf>!sE$3;O2f!%6Y'!#Ry[!#S3g!s+$!&K38!#uW'!v4%uO2Q39fu!#ua0u!#ua'u!#N:%!s0$!#uT/!s:%!#Sa$Ofu!%R1%^f_f`fdfhflfvfw!#ug%!#O3$!#ugG!s+$!#P5/O<!$nV=!$mz:6q!$>14!$<V%6o!$nm+6o!$nm+8PQ!$;a+!$:d/t!$;Z1rQ!$;L1qQ!$;>1sQ6vO3Q!$mdQ!$?%AmO2S8Q!uN6!$>J=8Q!#Qz$!$>?%8R!$c+;w!$>5:8RO2S8S!$>5:!sE%T!$>57!u$$UO!$nqQ!u}BnO2S8V!u}RVQ39fn!u}+WO4S8X!v$:x!v$<W!$FK0!u}0!sB3!uz'n!$Dc&yf0O2S8Y!v$2!$oB<!u~BoO2S8Z!u~RZQ39fo!u~+[O4S8\!u~:y!u~<[!u~>[!u~:o!s>$!$q$@!uhBpO2S8]!uh41!uh@]Q39fp!uh+^!{g:|fz!s60!$UX,8^O2S8_!sE0!$UP,!sE%!%9$/!$US'!u$$aO3Q!$r8G!uuBrO2S8b!u6,S8c!xbHbQ7;O2S8dO4S8e!x[:|!x[<d!x[>d!x[:r!{['}!$r]A!u9+3Q6pQ!tl954f}!s60!$WP,!$L]+s!#:E$s!xX+fO2S8!$X10!$Wb,8!%M;2!$Wb&!%/9$!$s6G!wvBuO2S8h!}WRhQ8OO2S8i!#7O:p+01@!ws<iO2S8j!wv<!sE$k!wy8!t|$l!w|$p+01A!$s^9!$n21J!u{CtO2S8!$VN45!u{@mQ39ft!x8+n!v&95=f~O3S8o!s9-!$\I,8nO2O3S8p!sE-!$\A,8nO2S8qO3S8r!sH-!$\G&!u-$sO3S8t!v0&@!$\P&O!$oX,!tK%!t2%!sn%!sV$fJf5O2S8!%_C'!t0-B!x045@Q!wz15?Q!wl15AQ!wb$!$r[-!$ht'I!wv$O3S8v!sX-F!|37v!|3%v!vy+w!vB%!%^[,!$v$-!sE'y!sE-!$v'%fv!sA%z!$r>'!us$!tP$!su%!s\%8z!v]&B!$s7-Q!ty0K!ty7w!ty%w!ty+{!}g1!$_5-8{O2S8!$~@0!$_0&!u9$Q!$s&&!vU-N!tD7x!tD%x!tD+}!u]%~!t$-S!tG-!sE%90!sE-P!tG&xO2S91O3S92Q!$sF$!sK-Qp+01C!u#%!t'%!sj%92!vM&D!$sT/!tN/6T!tN,!u/,y!u/%y!u/&!#531U!tb&yO2S93O3Q!$sU$!v+-Z!s{7z!s{%z!v+'94!ue%5!t%-V!t%&z!sA%6Q6!%S,/5Xp+01E!t\0[!w@,9!%21'!s{%96!uv&F!$s|/!t@/!$ay'{O2S97O3Q6[!uA0!$av&|!t`%8Q6^!tK-^p+01!$vj0b!xx7|!ur%|!ur+9!vr2a!vP,!sB,98!u6&H!$t&/98Q6_!$rE+5ip+01I!su0e!tS7~!tS%~!tS+:!uJ%;!s_-d!tV-!sE&!%JM-!#8-&~O2S9=O3S9>!tq&Jf?O2S9!s'$@O2S9A!$ri&9;Q9A!#8;$9<Q9@!$ri$9>Q9?f1Q6g!sd%Tf?fC!$rg~!sz+!$r[s6w!v@,4|!#Lj1yQ!#L\1wQ!#LN1{Q8UO3Q1sfx!$r3G6pQ!#H4+!#>E&fy!$hP3z!$hP96i!#H[051Q!#Ef050Q!#EX053Q8!%KN%{!$q:B!z,,q!z,%q!z,+B!{Z2!#<-,!sB4!#<$&q!s>%sf|!$qIE!#>D:8f!$ky5}!vO4~!$q><!#D%06MQ8q!t}0LQ8sO!#@|&@!$pt7!#<r1PQ!#AV/!$pwB!uQ<{!uQ5p+01!&mO3p+01C!$pr<!#;606ZQ91!s]+D!$pc593!sE+E!$p_A!$msD{!y@%{!#9e&!uH8F!uH7G!$pt<97!sL+H!$pp5!tdE}!td%}!#],$9CO2S9D!$q&H!'L<-!$q<1o!$q90!$qC,9E!$qC$9F!th<9:!#7g$!$--$S9GO4S9H!t`'!#4`$!wJ'!u~$!#IX$!#8j/!#IX-9GO2S9!sE1!#IX,!sE%J!sE0gQ9=!vw+J!$q4/9K!tP-!x#,I!$q76!te%1g019jfA!wk$Q9Df}!$q34}Q1uO3!$/#@Q78Q!$YH2!zY$!$7C3E!$7C-!&e+$S9L!s6+!xY%M!sF,!#c+/!{T%mfnfofsfwf{!zV$!zF$!$YcU3f!yr&!$2@+9CO!$24,}O2S9N!&=@'!v/'~!$27$9OeQ9O!v6C=Q7CQ7DQ7EQ7GQ7HQ7JQ7KQ7MQ!$WF2OQ7SQ7TQ7VQ7WQ7YQ7ZQ7[Q7\Q!$TK2^Q7`Q7aQ7bQ7cQ7dQ7eQ7fQ7gQ!$Q|@!|i+p+01[!wL+[!#E<'p+01Y!us&@O2S9PQ1^!&m}%S9!%;\$!$RM,!sv0!xD,_!sv0_!sY'!$Rb0!sb0c!sb+c!sb0d!sY%!$Rw%!$Rl4!sk0h!sk+h!sk+f0!sV%fV!$S%&!uS%P!$RS'9Rf[f;O1Q7of[f8!$Rx$3j!sD'S!|G%p+02!sB$f!$7HG!$Ro+t!$4y2!$7F+vO3!$P1$9TO3O3S9U!$S03qO2S9V!$5v3tQ!$RC'9WQ!$Qu%9X!tK&!s/t7pQ9U!$7N,yQ9W!$R02!swK!$Q[W!$Q>,7{f3Q6|O4S9Y!$Pw|Q!$P/UQ7}Q4B!$Oop!&]A'!$,BY32!$,B>EO7S9ZO7S9[!$,E~!uD,!$,E<31!$,E~!$,E~!$,E<31!$,E/!sSG!$wn-9\!zAJ!$5,$!vh$80!vh$S9]!$Ra;!$$Ty!#5l@5vQ!$R`082f5O!$RV45!&Si-5O2!&ST$!#<n%!$$1'!'7^/f9f7!$$138JQ8KQ!$#8-;!$#8$9^!s6+!$#8&!#9?+f:!si+2!#}|~!#}|>f0!t`%p+020O2fU!#:q$20!#B#220!#B#,20!#}o&!s3&tO2fT!s5+3;O2!s0$p,1nf6fZf`fap+01Yp+01Zp+01[p+01_p+01cp+01gOD!#B#,!$R?5i2q3H2!&#8$qi2r3H!yW&r!#T_'!$Qp3!s`$bi2s3H2!#U`$si2t1H!s1$t!s^=i2u3H2!%\Y$ui2v2H!#Ux$v!sY?w3H2!#K]$wi2x3H2!&FH$x!sZ?y2r!{r%y!s+$di2z3H!'M7%z!s+$!&#z$!'f?$g!s+$!'ea$j!s+$k!s+$i!s+$l!s+$!$Uw$n!s+$!$Ru$V!s+$!$Rj$!$S%$!$Rp:!$&9FU!#FC$!$R=3}!$R=,9N!$R6,~!$R69~!$R68~O!$R6'3fp+01@!#GW1!#BO$!s<%S9_!sb-!s>$O2!#Gd2p+01A!#Gg%`eQ9`!$Rxn!$H`42YQ8;!$P&$9a!sC'!$IvO!sS'!se,!s\F!t:x!$JBX!$Hr78?!%:S-6!'$J8q!$H]b30Q9Z!#=YD!$H6D!$GSEH!#@/_!#<m%!#@/:;Q2~O3!$>2%!#@/~!#@/9!$F+Wz!$F+09b!#FIG!&}$'9c!$F+~!',S+!$Ev]8F!$EvG!%8g=L!sd-!w':9b!sg;9c!$D`F!$Df-2u!#Fh$!yd$4@!$Dk$!'p$'!$Di<!$Dg~!$Dg]!$mL$f9!#82&!&oD':!&oz3;!#9z&!$Br'!#CL0:f7O2f4!#CL5!#CI'7!$oq-7Q!'LV+8NfB!s0+D!s0%7nfF!#;E%!#s5'Qf;!s\$Q!$C2$!#Cz$<f=!$C0$Q1U!#D'&!$C7i!$C1~p!%,a$!#<n%H!#_M3H!#_M-H!#_,,!s9+!#=H$d!s3$p!$CH$!sR&UO2S9e!$CI%pfqfrfvfzp+01Ip+01J!#_Q%!#?t$!$CMZ;!$CM=8P!#eW89:!$CM;9E!$CM+9E!$CM+9fQ!#ev+!#dv/tp!#eo3rQ!#ea1qQ!#eS1s!#eS$!$CPQ!#iaC!#Ab&9_O2S9g!u\6!#hb>g!#Bd'!#he&h!$35>J!#h[;hO2S9i!#h[;!sE$!$3T0!#z,%!u6&S9k!$CdR!v9HA!{0+!'Q^&S9l!vCRl!sh+!vC'mO4S9n!vF=K!vF<!%cL1!vC0!sB3!v@-!&#O%sp+01Lf0O2S9o!vI2!$D,<!vGHB!vG+!'ST&S9p!vGRp!sh+!vG'qO4S9r!vG=L!vG<q!vG>q!vG=!#z&$!$DK@!v-HC!v-+C!v-+s!$D`5!v-?s!sh+!v-'t!$Dc:p+01M!s90!$Df,9tO2S9!$P#0!$Df,!sE%!$Ph0{!v1,CO2S9w!$DiJ!v;HEO2Q9MO2S9x!$Dt,9y!y<HxQ9LO2S9zO4S9{!y2=O!y2<z!y2>z!y2=E!|S-P!$D}A!uB+3Q9FQ!tu954!sp$!s90!$E$0!vS0F!yh+F!yh&!s5+!y5'|O2S9!$Ey0!$E@,9|!$&G13!uR,F!{^%!$5A'!$EC=!xP>7iQ9dO2S9~!~XR~Q9eO2S:0!#94>R!x?;:0O2S:1!xB;!sE%!xE<HO2S:!$$a+S!$EFJ!{PHG!wl+G!~e':4!$E[5!v;>:4!sh+!xV&:5!$E^:p+01QO3S:!&7x-!$0p,:5O2O3S:7!sE-!$0Y,:5O2S:8O3S:9!sH-;!vK,GO2S::O3S:;!vN&R!$Ed6!tN%!t5%!sq%:;Q!$E[<!xH05@Q!x:15?Q!x+15AQ!ww$!$E[<SO3S:!$9s-F!|f=I!wi+I!|f1!'aa&S:=!vT%!$&;,!$Es-!sE'?!sE-H!vQ,I!sD%@!$Ev/!tk%!sx%!s_%:@!vo&T!$Ev/!u<0K!u<37j!tz&J!u11J!u1+!&>a1!$F'-:AO2S:B!vx0L!u-,J!~q%!$F-B!vj0K!tP+K!t_1K!t_+C!v,%!&=N-!$FF,!sE'!&td,!$FF&!t-&S:FO3S:G!$FI9U!uE%!t-%!sm%:G!vx&V!$FI/!tQ/!$FI13@Q7k!u0&L!u?1L!u?&!#6I1U!tr,LO2S:H!$FYD!vW0M!t/+M!t>1M!vW+!y^&!&@k-V!tD,M!sD%K!$Ft7W!tz0!$Ft,!s{%!vC$!s~$:K!vI&X!$Ft/!tC/!$Ft&p+01NO2S:L!$Fw;p!%UB$O3S:M!$Fz5Y!td0b!{B4m!uy&O!v01O!v0+!'5`1!$G/-!sB,:M!uI&Z!$G//:M!$G/5[!su0e!{N=Q!t\+Q!tk1!'[d%:OO2S:P!ur%!&Bq-!$GJ,!sE'R!sE-!#:5,Q!sD%S!u4&\f?O2S:TO2S:!t0$V!$GJ&:QQ:V!#:?$:RQ:U!$GJ$:SQ:T!$GJ'\!$GJ~!$GJ~Q1>Q9!&I2,!#Fh$!#PV0yQ!#PH1wQ!#P:1{Q9kO!#=w&K!$GPG9FQ!#K?+!#@R&p!~n%!$?24M!$GV;p!#Kl251Q!#HY050Q!#HK053Q9w!t%+N!$G\E!zZ0D!zK+D!zZ1D!|G+!$m91!#>A/!sB3!#>;,DO!#G#+O!$GzE!#@c:9|!$C,8P!vy7Q!$H$<!#Fi06MQ:8!u10LQ::!sn+R!$H$7!#??1PQ!#D8/!$H$B!uW;:A!uW9T!uW7U!$H$<!#=306ZQ:F!s]+V!$H$5:H!sE+W!$H$A!#EG=!yd0N!yU+N!yd1N!#;O&!u`8X!u`7Y!$H@<:L!sL+Zf@O2g01;D!$Cc$Z!tb4P!tS+P!#b&$:X!s8-!te%!s2$!tC%!$DE2!sM&uO3S:Y!$DKX!'}O-:Z!s;,_O2S:[!s6,UO2S:\!s6+!t{%]!sF,tO2S:^!$DT0!#z]$p+01!uu$Bp!$DW&Jp+01Np+01X!uO$!$DfTf~fz!#|<%!vX%!#|<+!va%!#|/,!w'$!+&$&p!#:y'!sX-O!sX2QO!%Qp'!w1/R!w1&_eQ:_!$EJ~!$EJu!z50n!y{+n!{q1n!#DB'p+01lQ9PQ!$EH7!st/2!se+22!st022!st/22!$EZ;!st06!se+6!st16!st07!$ElD!s}0;!sn+;!s}1;!s}+!$E~1!$Ek4!$E_-K!$E_U!%U_+s!$E_3sO3Q!$EZ$O3S:`!$E\3r!+,o'!$Eb'8:!$EY+:a!$EY&:b!tE&!s/G7pQ:`!$E+/:a!$E+2!swP!s/K!%p6d!%LI'!%p;,f1Q!$Eh~!$Eh[?!$Ehq?!$Eha0Q!%KeF!$EhEH!uDg!$+_<!#}~,!$+_~!$+_n~!$EFM!sS%!'ykM!$EeV9]!v`$S:c!$Ee=!$Eg~!$EgO6O!$Eg46!$Eg$36!$E`$!'q|+!s8%=!#=s&!&:l'7!#8L%!s%$f;!%qY'!'q|+4QQ4RQ84Q!%pQ'!#8~&f;!sM'!%Dh$!$$S~!$$SD!$E`-C!$E`,C!$E`3C!$E`-C!$ES0!#q+$!s3+3!$E`%Cp!$E`,fbp+01lp+01mp+0!#=p%p+026p+02:!#B{/!$Eb7{3H2!'F2${!s+$q!$E[B!sL$!'ma$!$EO=!sF$s!s+$v!sLBu!s+$w!$E4>|2r!%px$|!s+$d!s+$x!s+$!$E3:!$E,-!$E?$!$E3:!$E,-!%q6-!$E34!$'qF!$'k%Q1xQ:YeQ!#IWB!%nzN!,&&,6z!,%/;!#<d53~!&Su+3}!$@6240!$@6F71!#9'~2!#9',8EO3Q43!#9'K!$9Y94CQ!&MO]2y!%[D_3!$<L1!v9?!&&a':cO3!vD,8E!u{/!$:o~!$:o1!zPG!$VO'!+nl/f9f3!$:%%5O!#8d%Q!&KN$!+xe%4N!+xe&!$;M$4O2!&K}$?!xu$h!&'-'4h!&Me0O2Q4O!#9Z&!#7Zv!s+$!$9/%!#Sv-!#R|&Q:ZQ:[Q:\Q:]p+0!,=+$p!#S0/!#Rt/A!w\$!'CvH>!$7w=9f!#[%9P!#XG8[Q1i!#XG,5~!$6eG!#Z+JR!#Q&'R!#Q90R!#Z+?\!tc1!+l0+!$55=!taKS!tR+S!ta1S!ta@]!#[g6!'Ru4!th5E!thLT!tY+T!th1T!th@^!vK167O!$1z5!tRKUO2Q87O2Q86!t>61p!$sl$!t>0!'KD<H!tELWO2Q:]O2Q:\!tE/S:d!u`/a!wJ7!'Uf5!tQ$!sa+3!sa%!u'1;!$+_=!u'KZ!wg+Z!wv1Z!wv@d!u<7e!u</!$'D6!tcKY!tT+Y!tc1Y!tc;5p!$x[$!tc5df5O2!#qJ'dfJf5f9!#qJ&!ty$!#pJ2!#Bj$!#pJYi2}2K!s~%}i2~3U1!v-%~!#Cq1!t,4i303U13pB0130!#q~Bi313U11!sS$1!sSE22U!sR%2!u57!sR/!s+$yQ!#r_%!{y:2Q9FQ!$AA+!y-/K!wI19o!{;,!#:M,XeO8i332K!ue%3i343T!vG%34!vGE53T!vG&5!uFCi363T!vG&6!sSE72T!sR%7!vGHcQ!%>L%!vG<6pQ!%a`+!vG'fx!vD18Y!vD>82K!v7%8i393S!vD&9!vDE:3S!vD&:!uoE;3S!vD&;!sSE<2S!sR%<!vDHWQ!'5G%!vD<5rQ!'UB+!vD+f!vD166!vD>=2K!ta%=i3>2R!s2%>!vCE?3R!vp&?!sSE@3R!vC&@!vCEA3R!wE&A!vDHXQ!'n7%!vD<!'h'8!#u514u!vD>B4Hl!&Bj$3Bi3C4Bsum!tq$Ci3D2B!uR%D!v#EE2B!vS%E!u~EF2B4!sR$F!sREG2B8!sR$G!sREH3B16!sS$H!sS?212bi3I4Hm!uo&Ii3J1m!s1$Jg01<]!#:-4O3g01=!#:G23srcp,1n!sI$p,3HOKO6O!#Fk$v!s+$ti3K3Hd!ue%Ki3L3Hs!s3%Li3M3H!z$&Mi3N3H!y`&Ni3O3H!+Po$3Oi3P2H!s?%Pi3Q4Hret!s4$Qi3R3!s3'Ri3S4regs!s4$So").
Qed.

End AL.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
