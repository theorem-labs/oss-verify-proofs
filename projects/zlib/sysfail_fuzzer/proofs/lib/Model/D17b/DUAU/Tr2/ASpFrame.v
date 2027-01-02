(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition A_TARGET_RUN : Z := AddrAU.f_target_run.
Definition A_TR_REAL : Z := 640.                
Definition A_TR_SAVES : Z := 104.               
Definition A_TR_FKC : Z := 5.                   
Definition A_TR_FKN : Z := 1568.                
Definition A_TR_MAGIC : Z := 1102416563.        
Definition A_TR_RETIRED : Z := 1172321806.      
Definition A_TR_DESC : Z := AddrAU.a_target_run_3.    
Definition A_TR_V : Z := 480.                   
Definition A_TR_LINE : Z := 1264.               
Definition A_TR_LOCALS : Z := 32.               
Definition A_TR_LOCALS_N : Z := 448.
Definition A_TR_SLOT_FR : Z := 32.              
Definition A_TR_SLOT_FKR : Z := 48.             
Definition A_TR_SLOT_FR2 : Z := 496.            
 
Definition A_FNV_PRIME : Z := 1099511628211.    
Definition A_FNV_BASIS : Z := 1469598103934665603.    
Definition A_FNV_BASIS_A : Z := AddrAU.a_target_run_5.
Definition A_RNG_XOR : Z := 11400714819323198485.     
Definition A_RNG_XOR_A : Z := AddrAU.a_target_run_4.  
 
Definition A_KFFFFF : Z := 1048575.            Definition A_KFF80 : Z := 65408.


Definition A_SCI_BASE : Z := AddrAU.p_target_run__4fc.  Definition A_SCO_BASE : Z := AddrAU.p_target_run__504.
Definition A_SCD_BASE : Z := AddrAU.p_target_run__50c.  Definition A_SCW_BASE : Z := AddrAU.p_target_run__514.
Lemma sc_bases : A_SCI_BASE + 1192 = AddrAU.d_sc_in /\ A_SCO_BASE + 1216 = AddrAU.d_sc_out
                 /\ A_SCD_BASE + 1240 = AddrAU.d_sc_dict /\ A_SCW_BASE + 1264 = AddrAU.d_sc_win.
Proof. vm_compute. repeat split. Qed.


Definition A_FAR_BASE : Z := AddrAU.p_target_run__3bc.
Lemma far_base : A_FAR_BASE + 1384 = AddrAU.d_fa_ready /\ AddrAU.p_target_run__3a8 + 1372 = AddrAU.d_dsl_alloc_armed.
Proof. vm_compute. split; reflexivity. Qed.

 
Definition tr_s1 (SPE : Z) : Z := Z.land (SPE - A_TR_REAL) (-32).

Lemma tr_s1_cases : forall SPE, 1024 <= SPE -> SPE mod 16 = 0 ->
  (tr_s1 SPE = SPE - 640 \/ tr_s1 SPE = SPE - 656) /\ tr_s1 SPE mod 32 = 0.
Proof.
  intros SPE H1 H2. unfold tr_s1, A_TR_REAL.
  assert (E : Z.land (SPE - 640) (-32) = (SPE - 640) - (SPE - 640) mod 32).
  { change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    change (2 ^ 5) with 32. Z.div_mod_to_equations. lia. }
  rewrite E. split; [| Z.div_mod_to_equations; lia].
  assert (C : (SPE - 640) mod 32 = 0 \/ (SPE - 640) mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C]; rewrite C; [left|right]; lia.
Qed.



Record trslotsA : Type := TRSA {
   
  ta_vp96 : Z;       
  ta_nvh : Z;        
  ta_c8 : Z;         
  ta_c : Z;          
  ta_fr : Z;         
  ta_shv : Z;        
  ta_fkr : Z;        
  ta_slen38 : Z;     
  ta_far : Z;        
  ta_st : Z;         
  ta_dlen : Z;       
  ta_kff80 : Z;      
  ta_bits496 : Z;    
  ta_pend495 : Z;    
   
  ta_dlen37 : Z;     
  ta_pend360 : Z;    
  ta_pbits : Z;      
  ta_bits : Z;       
  ta_pend : Z;       
  ta_dlen699 : Z;    
  ta_kfffff : Z;     
   
  ta_any_failed : Z;   
  ta_fmt4 : Z;       
  ta_vpc : Z;        
  ta_step_max : Z; ta_terse : Z; ta_repeats : Z;    
  ta_cfg : Z;        
  ta_pay : Z; ta_pay_len : Z;    
  ta_rng : Z;        
  ta_rep_last : Z;   
  ta_cfg_len : Z;    
  ta_ihdr : Z;       
  ta_vp104 : Z; ta_vp88 : Z;    
   
  ta_dlen223 : Z;    
  ta_line : Z;       
  ta_fmt3 : Z;       
  ta_shoff : Z;      
  ta_varena : Z;     
  ta_scw : Z; ta_scd : Z; ta_sco : Z;    
  ta_rep : Z;        
  ta_sci : Z;        
  ta_vp80 : Z;       
  ta_vh : Z;         
  ta_fnvp : Z;       
  ta_fnvb : Z }.     

Definition slotsA_run1 (s : trslotsA) : list Z :=
  [ta_vp96 s; ta_nvh s; ta_c8 s; ta_c s; ta_fr s; ta_shv s; ta_fkr s; ta_slen38 s; ta_far s; ta_st s; ta_dlen s; ta_kff80 s;
   ta_bits496 s; ta_pend495 s].
Definition slotsA_run2 (s : trslotsA) : list Z :=
  [ta_dlen37 s; ta_pend360 s; ta_pbits s; ta_bits s; ta_pend s; ta_dlen699 s; ta_kfffff s].
Definition slotsA_run3 (s : trslotsA) : list Z :=
  [ta_any_failed s; ta_fmt4 s; ta_vpc s; ta_step_max s; ta_terse s; ta_repeats s; ta_cfg s; ta_pay s; ta_pay_len s; ta_rng s;
   ta_rep_last s; ta_cfg_len s; ta_ihdr s; ta_vp104 s; ta_vp88 s].
Definition slotsA_run4 (s : trslotsA) : list Z :=
  [ta_dlen223 s; ta_line s; ta_fmt3 s; ta_shoff s; ta_varena s; ta_scw s; ta_scd s; ta_sco s; ta_rep s; ta_sci s; ta_vp80 s;
   ta_vh s; ta_fnvp s; ta_fnvb s].
Definition wcells (zs : list Z) : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
  map (fun z => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 z)) zs.
 
Definition A_SLOT_RUN1 : Z := 0.     Definition A_SLOT_RUN2 : Z := 176.
Definition A_SLOT_RUN3 : Z := 240.   Definition A_SLOT_RUN4 : Z := 368.


Definition A_SCR1 : Z := 112.  Definition A_SCR1_N : Z := 64.
Definition A_SCR2 : Z := 232.  Definition A_SCR3 : Z := 360.
Definition A_SCR4 : Z := 504.  Definition A_SCR4_N : Z := 32.

Lemma slotsA_runs_size : forall s,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size (wcells (slotsA_run1 s)) = 112%nat
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size (wcells (slotsA_run2 s)) = 56%nat
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size (wcells (slotsA_run3 s)) = 120%nat
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size (wcells (slotsA_run4 s)) = 112%nat.
Proof. intros s. repeat split. Qed.

 
Definition serA_cells (h n t : Z) : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell := [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 h); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 n); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (Z_to_bv 64 t)].

 
 
Definition fkhdr_cells : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 A_TR_MAGIC); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 A_TR_DESC); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 A_TARGET_RUN)].


Definition fkband_sh : list Z :=
  repeat 0xf8 1 ++ repeat 0xf2 3 ++ repeat 0xf8 1 ++ repeat 0xf2 3 ++ repeat 0xf8 1 ++ repeat 0xf2 3      
  ++ concat (repeat [0xf8; 0xf2] 8)                                                                        
  ++ repeat 0xf8 14 ++ repeat 0xf2 4                                                                       
  ++ repeat 0xf8 6 ++ repeat 0xf2 4.                                                                       
Lemma fkband_sh_length : length fkband_sh = 56%nat. Proof. reflexivity. Qed.


Definition fksh_bytes : list Z :=
  repeat 0xf1 4 ++ fkband_sh ++ repeat 0 81 ++ repeat 0xf2 17 ++ repeat 0xf8 30 ++ repeat 0xf3 8.
Lemma fksh_bytes_length : length fksh_bytes = 196%nat. Proof. reflexivity. Qed.
Definition fksh_cells : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell := map (fun v => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 v)) fksh_bytes.
Definition fkband_cells : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cell := map (fun v => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 (Z_to_bv 8 v)) fkband_sh.

 
Lemma rw_cells_cb_wordsA : forall m A pre k junk post,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m A (pre ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (8 * k) junk :: post) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m A (pre ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.zcells (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.zjunks k junk) ++ post).
Proof.
  intros m A pre k junk post H.
  assert (L : length junk = (8 * k)%nat).
  { destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [_ [W _]]. exact W. }
  eapply rw_cells_recast; [exact H| | |].
  - destruct H as [[W _] _]. apply cells_wf_app in W. destruct W as [W1 [_ W2]].
    apply cells_wf_app. split; [exact W1|]. apply cells_wf_app. split; [apply zcells_wf| exact W2].
  - rewrite !cells_bytes_app. cbn [cells_bytes cbytes]. rewrite zcells_bytes_junks by exact L. reflexivity.
  - rewrite !cells_size_app. cbn [cells_size csize]. rewrite zcells_size, zjunks_length. lia.
Qed.

 
Lemma vzero_recastA : forall m A j0,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 16 j0; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vzero_tail (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.zjunk (firstn 8 j0)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2.PSpFrame.zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytes by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8 (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8 (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.
