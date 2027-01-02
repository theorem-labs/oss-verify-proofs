(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition A_TARGET_RUN : Z := AddrA.f_target_run.
Definition A_TR_REAL : Z := 704.                
Definition A_TR_SAVES : Z := 104.               
Definition A_TR_FKC : Z := 5.                   
Definition A_TR_FKN : Z := 1568.                
Definition A_TR_MAGIC : Z := 1102416563.        
Definition A_TR_DESC : Z := AddrA.a_target_run_3.  

Definition A_TR_LOC : Z := 32.                  
Definition A_TR_V : Z := 480.                   
Definition A_TR_LINE : Z := 1264.               
Definition A_TR_SLOT_FR : Z := 560.             
Definition A_TR_SLOT_SM : Z := 56.              
Definition A_FNV_PRIME : Z := 1099511628211.    
 
Definition A_FNV_BASIS : Z := 1469598103934665603.
Definition A_RNG_XOR_A : Z := AddrA.a_target_run_4.    
Definition A_FNV_BASIS_A : Z := AddrA.a_target_run_5.  
Definition A_OP_TABLE : Z := AddrA.a_target_run_6.    

Definition A_VOP_TABLE : Z := AddrA.a_target_run_7.    


Definition A_ZCAP_4010 : Z := 18446744073709551616 - 4177905.   Definition A_ZCAP_2010 : Z := 18446744073709551616 - 4186097.
Definition A_ZCAP_8010 : Z := 18446744073709551616 - 4161521.   Definition A_ZCAP_80 : Z := 18446744073709551616 - 4194177.
Definition A_ZCAP_CMP : Z := 18446744073709551616 - 4194305.


Definition A_SCI_BASE : Z := AddrA.p_target_run__514.  Definition A_SCO_BASE : Z := AddrA.p_target_run__51c.
Definition A_SCD_BASE : Z := AddrA.p_target_run__524.  Definition A_SCW_BASE : Z := AddrA.p_target_run__52c.
Lemma sc_bases : A_SCI_BASE + 4 = AddrA.d_sc_in /\ A_SCO_BASE + 28 = AddrA.d_sc_out
                 /\ A_SCD_BASE + 52 = AddrA.d_sc_dict /\ A_SCW_BASE + 76 = AddrA.d_sc_win.
Proof. vm_compute. repeat split. Qed.


Definition A_ARMED_BASE : Z := AddrA.p_target_run__37c.  Definition A_FAR_BASE : Z := AddrA.p_target_run__394.
Lemma flag_bases : A_ARMED_BASE + 252 = AddrA.d_dsl_alloc_armed /\ A_FAR_BASE + 260 = AddrA.d_fa_ready.
Proof. vm_compute. repeat split. Qed.

 
Definition tr_s1 (SPE : Z) : Z := Z.land (SPE - A_TR_REAL) (-32).

Lemma tr_s1_cases : forall SPE, 704 <= SPE -> SPE mod 16 = 0 ->
  (tr_s1 SPE = SPE - 704 \/ tr_s1 SPE = SPE - 720) /\ tr_s1 SPE mod 32 = 0.
Proof.
  intros SPE H1 H2. unfold tr_s1, A_TR_REAL.
  assert (E : Z.land (SPE - 704) (-32) = (SPE - 704) - (SPE - 704) mod 32).
  { change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    change (2 ^ 5) with 32. Z.div_mod_to_equations. lia. }
  rewrite E. split; [| Z.div_mod_to_equations; lia].
  assert (C : (SPE - 704) mod 32 = 0 \/ (SPE - 704) mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C]; rewrite C; [left|right]; lia.
Qed.



Lemma tr_s1_top : forall SPE, 704 <= SPE -> SPE mod 16 = 0 ->
  tr_s1 SPE + A_TR_REAL = SPE \/ tr_s1 SPE + A_TR_REAL = SPE - 16.
Proof. intros SPE H1 H2. destruct (tr_s1_cases SPE H1 H2) as [[E|E] _]; unfold A_TR_REAL; rewrite E; [left|right]; lia. Qed.



Definition serA_cells (h n t : Z) : list cell := [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)].

 
 
Definition fkhdr_cells : list cell :=
  [C8 (Z_to_bv 64 A_TR_MAGIC); C8 (Z_to_bv 64 A_TR_DESC); C8 (Z_to_bv 64 A_TARGET_RUN)].


Definition fksh_hd_bytes : list Z := repeat 0xf1 4.
Definition fksh_tl_bytes : list Z := repeat 0xf2 17 ++ repeat 0xf8 30 ++ repeat 0xf3 8.
Definition A_FKSH_TL : Z := 141.
Lemma fksh_tl_bytes_length : length fksh_tl_bytes = 55%nat. Proof. reflexivity. Qed.
Definition fksh_hd_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) fksh_hd_bytes.
Definition fksh_tl_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) fksh_tl_bytes.

 
Lemma rw_cells_cb_wordsA : forall m A pre k junk post,
  rw_cells psegs m A (pre ++ CB (8 * k) junk :: post) ->
  rw_cells psegs m A (pre ++ zcells (zjunks k junk) ++ post).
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
  rw_cells psegs m A [CB 16 j0; CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  VAT psegs m A (vzero_tail (zjunk (firstn 8 j0)) (zjunk (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytes by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8 (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8 (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.
