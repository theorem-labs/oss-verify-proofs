(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SAU_TARGET_RUN : Z := AddrAUS.f_target_run.
Definition SAU_DSL_STEP : Z := AddrAUS.f_dsl_step.



Definition SAU_DS_FRAME : Z := 224.
Definition SAU_DS_SAVES_OFF : Z := 120.
Definition SAU_DS_SLOT_SM : Z := 88.           
Definition SAU_DS_SLOT_FR : Z := 96.           
Lemma SAU_DS_saves_top : SAU_DS_SAVES_OFF + 8 * 13 = SAU_DS_FRAME. Proof. reflexivity. Qed.
Definition sau_ds_s1 (SPE : Z) : Z := Z.land (SPE - SAU_DS_FRAME) (-32).
Lemma sau_ds_s1_al : forall SPE, SPE mod 32 = 0 -> sau_ds_s1 SPE = SPE - SAU_DS_FRAME.
Proof.
  intros SPE H. unfold sau_ds_s1, SAU_DS_FRAME.
  change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 5) with 32. Z.div_mod_to_equations. lia.
Qed.



Definition SAU_DS_FKC : Z := 4.
Definition SAU_DS_FKN : Z := 864.
Definition SAU_DS_MAGIC : Z := 1102416563.
Definition SAU_DS_RETIRED : Z := 1172321806.
Definition SAU_DS_DESC : Z := AddrAUS.a_dsl_step_3.
Definition SAU_UAR_GOT : Z := AddrAUS.a_dsl_step_1.      
Definition SAU_SHB_GOT : Z := AddrAUS.a_dsl_step_2.      


Definition SAU_DS_LOC : Z := 32.
Definition SAU_DS_LOCSZ : nat := 832%nat.


Definition SAU_DS_SHPAT : list Z :=
  [-15; -15; -15; -15; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -14; -8; -14; -8; -14; -14; -14; -8; -14; -14; -14; -8; -14; -14; -14; -8; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -8; -8; -8;
   -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14; -8; -8; -8; -8;
   -8; -8; -14; -14; -14; -14; -8; -8; -14; -14; -8; -8; -14; -14; -8; -13; -13; -13].
Lemma SAU_DS_SHPAT_length : Z.of_nat (length SAU_DS_SHPAT) * 8 = SAU_DS_FKN. Proof. reflexivity. Qed.
Definition sau_ds_shcells : list cell := map (fun v => C1 (Z_to_bv 8 v)) SAU_DS_SHPAT.
Lemma sau_ds_shcells_size : cells_size sau_ds_shcells = 108%nat. Proof. reflexivity. Qed.



Definition SAU_OP_TABLE : Z := AddrAUS.a_dsl_step_4.
Definition SAU_SEEK_TABLE : Z := AddrAUS.a_dsl_step_6.
Definition SAU_PF_TABLE : Z := AddrAUS.a_dsl_step_8.
Lemma SAU_SEEK_TABLE_in_run : SAU_SEEK_TABLE = SAU_OP_TABLE + 4 * 59. Proof. vm_compute. reflexivity. Qed.
Lemma SAU_PF_TABLE_in_run : SAU_PF_TABLE = SAU_OP_TABLE + 4 * 64. Proof. vm_compute. reflexivity. Qed.
Definition SAU_FMT_FILECAP : Z := AddrAUS.d___str__37.      

 
Definition SAU_DENTRY : Z := AddrAUS.f_dsl_step.
Definition SAU_DSM_CALL : Z := (addr! (AddrAUS.f_dsl_step + 0x70)).    
Definition SAU_DSM_RET : Z := (addr! (AddrAUS.f_dsl_step + 0x74)).    
Definition SAU_DHDR : Z := (addr! (AddrAUS.f_dsl_step + 0xa4)).    
Definition SAU_DFCAP : Z := (addr! (AddrAUS.f_dsl_step + 0x298)).    
Definition SAU_DOVER : Z := (addr! (AddrAUS.f_dsl_step + 0x2ac)).    
Definition SAU_DDISP : Z := (addr! (AddrAUS.f_dsl_step + 0x2e0)).    
Definition SAU_DJR : Z := (addr! (AddrAUS.f_dsl_step + 0x30c)).    
Definition SAU_DEPI : Z := (addr! (AddrAUS.f_dsl_step + 0x3c1c)).    
Definition SAU_DEPI_RET : Z := (addr! (AddrAUS.f_dsl_step + 0x3c90)).    
Definition SAU_TRAP_D : Z := (addr! (AddrAUS.f_dsl_step + 0x3ea0)).    
Definition SAU_ARM_ENTRIES : list Z :=
  [ (addr! (AddrAUS.f_dsl_step + 0x310));
    (addr! (AddrAUS.f_dsl_step + 0x166c));
    (addr! (AddrAUS.f_dsl_step + 0x1478));
    (addr! (AddrAUS.f_dsl_step + 0x154c));
    (addr! (AddrAUS.f_dsl_step + 0xec0));
    (addr! (AddrAUS.f_dsl_step + 0x1b38));
    (addr! (AddrAUS.f_dsl_step + 0x1cbc));
    (addr! (AddrAUS.f_dsl_step + 0x15cc));
    (addr! (AddrAUS.f_dsl_step + 0x20cc));
    (addr! (AddrAUS.f_dsl_step + 0x11f8));
    (addr! (AddrAUS.f_dsl_step + 0x1ddc));
    (addr! (AddrAUS.f_dsl_step + 0xd6c));
    (addr! (AddrAUS.f_dsl_step + 0x118c));
    (addr! (AddrAUS.f_dsl_step + 0x1c34));
    (addr! (AddrAUS.f_dsl_step + 0xaa0));
    (addr! (AddrAUS.f_dsl_step + 0x1504));
    (addr! (AddrAUS.f_dsl_step + 0x968));
    (addr! (AddrAUS.f_dsl_step + 0x1708));
    (addr! (AddrAUS.f_dsl_step + 0x1d50));
    (addr! (AddrAUS.f_dsl_step + 0x2778));
    (addr! (AddrAUS.f_dsl_step + 0x18ac));
    (addr! (AddrAUS.f_dsl_step + 0x1bf4));
    (addr! (AddrAUS.f_dsl_step + 0x2584));
    (addr! (AddrAUS.f_dsl_step + 0x28ec));
    (addr! (AddrAUS.f_dsl_step + 0x134c));
    (addr! (AddrAUS.f_dsl_step + 0x1318));
    (addr! (AddrAUS.f_dsl_step + 0x2af4));
    (addr! (AddrAUS.f_dsl_step + 0x810));
    (addr! (AddrAUS.f_dsl_step + 0x2960));
    (addr! (AddrAUS.f_dsl_step + 0x29e4));
    (addr! (AddrAUS.f_dsl_step + 0x23c8));
    (addr! (AddrAUS.f_dsl_step + 0x16d8));
    (addr! (AddrAUS.f_dsl_step + 0x2444));
    (addr! (AddrAUS.f_dsl_step + 0xb0c));
    (addr! (AddrAUS.f_dsl_step + 0x8f0));
    (addr! (AddrAUS.f_dsl_step + 0x720));
    (addr! (AddrAUS.f_dsl_step + 0x7c4));
    (addr! (AddrAUS.f_dsl_step + 0x4f0));
    (addr! (AddrAUS.f_dsl_step + 0x2a18));
    (addr! (AddrAUS.f_dsl_step + 0x2690));
    (addr! (AddrAUS.f_dsl_step + 0x1120));
    (addr! (AddrAUS.f_dsl_step + 0x17a8));
    (addr! (AddrAUS.f_dsl_step + 0x2874));
    (addr! (AddrAUS.f_dsl_step + 0x430));
    (addr! (AddrAUS.f_dsl_step + 0x9e0));
    (addr! (AddrAUS.f_dsl_step + 0x24f0));
    (addr! (AddrAUS.f_dsl_step + 0x2e3c));
    (addr! (AddrAUS.f_dsl_step + 0x634));
    (addr! (AddrAUS.f_dsl_step + 0xbf0));
    (addr! (AddrAUS.f_dsl_step + 0xe24));
    (addr! (AddrAUS.f_dsl_step + 0x36c));
    (addr! (AddrAUS.f_dsl_step + 0x2eb8));
    (addr! (AddrAUS.f_dsl_step + 0x2e04));
    (addr! (AddrAUS.f_dsl_step + 0x5cc));
    (addr! (AddrAUS.f_dsl_step + 0x2d70));
    (addr! (AddrAUS.f_dsl_step + 0x2da4));
    (addr! (AddrAUS.f_dsl_step + 0x6b8));
    (addr! (AddrAUS.f_dsl_step + 0x27fc));
    (addr! (AddrAUS.f_dsl_step + 0xcf8)) ].
Definition SAU_ARM_ENTRY (k : N) : Z := nth (N.to_nat k) SAU_ARM_ENTRIES 0.
Lemma SAU_ARM_ENTRIES_length : length SAU_ARM_ENTRIES = 59%nat. Proof. reflexivity. Qed.



Definition SAU_TR_FRAME : Z := 448.
Definition SAU_TR_FKC : Z := 5.
Definition SAU_TR_FKN : Z := 1120.
Definition SAU_V_OFF : Z := 32.
Definition SAU_V_SIZE : Z := 648.
Definition SAU_DCALL : Z := (addr! (AddrAUS.f_target_run + 0x524)).    
Definition SAU_DRET : Z := (addr! (AddrAUS.f_target_run + 0x528)).    

 


Definition SAU_TR_SAVES : Z := 104.
Definition sau_tr_s1 (SPE : Z) : Z := Z.land (SPE - SAU_TR_FRAME) (-32).
Lemma sau_tr_s1_cases : forall SPE, 448 <= SPE -> SPE mod 16 = 0 ->
  (sau_tr_s1 SPE = SPE - 448 \/ sau_tr_s1 SPE = SPE - 464) /\ sau_tr_s1 SPE mod 32 = 0.
Proof.
  intros SPE H1 H2. unfold sau_tr_s1, SAU_TR_FRAME.
  assert (E : Z.land (SPE - 448) (-32) = (SPE - 448) - (SPE - 448) mod 32).
  { change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    change (2 ^ 5) with 32. Z.div_mod_to_equations. lia. }
  rewrite E. split; [| Z.div_mod_to_equations; lia].
  assert (C : (SPE - 448) mod 32 = 0 \/ (SPE - 448) mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C]; rewrite C; [left|right]; lia.
Qed.



Record trslotsSAU : Type := TRSSAU {
  ta_vp96 : Z;         
  ta_nvh : Z;          
  ta_vp80 : Z;         
  ta_fr : Z;           
  ta_fkr : Z;          
  ta_shv : Z;          
  ta_any_failed : Z;   
  ta_fmt_snap : Z;     
  ta_fmt_allocs : Z;   
  ta_cfg : Z;          
  ta_ihdr : Z;         
  ta_vpc : Z;          
  ta_step_max : Z; ta_terse : Z; ta_repeats : Z;    
  ta_pay : Z; ta_pay_len : Z;                       
  ta_rng : Z;          
  ta_rep_last : Z;     
  ta_cfg_len : Z;      
  ta_vp104 : Z; ta_vp88 : Z;    
  ta_line : Z;         
  ta_fmt_short : Z;    
  ta_varena : Z;       
  ta_scw : Z; ta_scd : Z; ta_sco : Z; ta_sci : Z;   
  ta_str_trunc : Z;    
  ta_rep : Z;          
  ta_fnvp : Z;         
  ta_fnvb : Z }.       
Definition slotsSAU_list (s : trslotsSAU) : list Z :=
  [ta_vp96 s; ta_nvh s; ta_vp80 s; ta_fr s; ta_fkr s; ta_shv s; ta_any_failed s; ta_fmt_snap s; ta_fmt_allocs s;
   ta_cfg s; ta_ihdr s; ta_vpc s; ta_step_max s; ta_terse s; ta_repeats s; ta_pay s; ta_pay_len s; ta_rng s;
   ta_rep_last s; ta_cfg_len s; ta_vp104 s; ta_vp88 s; ta_line s; ta_fmt_short s; ta_varena s; ta_scw s; ta_scd s;
   ta_sco s; ta_sci s; ta_str_trunc s; ta_rep s; ta_fnvp s; ta_fnvb s].
Definition SAU_SLOT_OFF : Z := 24.
Definition SAU_SLOT_END : Z := 288.
Definition slotsSAU_cells (s : trslotsSAU) : list cell := map (fun z => C8 (Z_to_bv 64 z)) (slotsSAU_list s).
Lemma slotsSAU_cells_size : forall s, cells_size (slotsSAU_cells s) = 264%nat. Proof. intros s. reflexivity. Qed.
Lemma SAU_SLOT_run : SAU_SLOT_OFF + 264 = SAU_SLOT_END. Proof. reflexivity. Qed.


Definition SAU_SCR_N : nat := 24%nat.
Definition SAU_GAP_OFF : Z := 288.          Definition SAU_GAP_N : nat := 24%nat.
Definition SAU_SLOT_FR2 : Z := 312.
Definition SAU_S_OFF : Z := 320.
Definition serSAU_cells (h n t : Z) : list cell := [C8 (Z_to_bv 64 h); C8 (Z_to_bv 64 n); C4 (Z_to_bv 64 t)].

 
Definition SAU_SCI_BASE : Z := AddrAUS.p_target_run__338.   Definition SAU_SCO_BASE : Z := AddrAUS.p_target_run__340.
Definition SAU_SCD_BASE : Z := AddrAUS.p_target_run__348.   Definition SAU_SCW_BASE : Z := AddrAUS.p_target_run__39c.
Lemma sau_sc_bases : SAU_SCI_BASE + (-1468) = AddrAUS.d_sc_in /\ SAU_SCO_BASE + (-1444) = AddrAUS.d_sc_out
                     /\ SAU_SCD_BASE + (-1420) = AddrAUS.d_sc_dict /\ SAU_SCW_BASE + (-1472) = AddrAUS.d_sc_win.
Proof. vm_compute. repeat split. Qed.
Lemma sau_far_base : AddrAUS.p_target_run__2b8 + (-1468) = AddrAUS.d_fa_ready
                     /\ AddrAUS.p_target_run__294 + (-1464) = AddrAUS.d_dsl_alloc_armed.
Proof. vm_compute. split; reflexivity. Qed.
Lemma sau_ihdr_base : AddrAUS.p_target_run__334 + (-1560) = AddrAUS.d_ihdr /\ AddrAUS.p_target_run__e00 + (-228) = AddrAUS.d_ihdr.
Proof. vm_compute. split; reflexivity. Qed.

 
Definition SAU_TR_UAR_GOT : Z := AddrAUS.a_target_run_1.      
Definition SAU_TR_SHB_GOT : Z := AddrAUS.a_target_run_2.      
Lemma SAU_TR_GOT_step : SAU_TR_UAR_GOT = SAU_UAR_GOT /\ SAU_TR_SHB_GOT = SAU_SHB_GOT.
Proof. vm_compute. split; reflexivity. Qed.
Definition SAU_TR_DESC : Z := AddrAUS.a_target_run_3.         
Definition SAU_RNG_XOR_A : Z := AddrAUS.a_target_run_4.       
Definition SAU_FNV_BASIS_A : Z := AddrAUS.a_target_run_5.     
Definition SAU_VOP_TABLE : Z := AddrAUS.a_target_run_6.       
Definition SAU_STDOUT_GOT : Z := AddrAUS.a_target_run_7.      
Lemma sau_tr_words : AddrAUS.p_target_run__1f4 + 240 = SAU_RNG_XOR_A /\ AddrAUS.p_target_run__2f4 + 72 = SAU_FNV_BASIS_A
                     /\ AddrAUS.p_target_run__6d8 + 560 = SAU_VOP_TABLE /\ AddrAUS.p_target_run__f48 + (-1172) = SAU_STDOUT_GOT
                     /\ AddrAUS.p_target_run__54 + (-520) = SAU_TR_SHB_GOT /\ AddrAUS.p_target_run__58 + (-436) = SAU_TR_UAR_GOT
                     /\ AddrAUS.p_target_run__b4 + 57 = SAU_TR_DESC /\ AddrAUS.p_target_run__b8 + (-184) = SAU_TARGET_RUN.
Proof. vm_compute. repeat split. Qed.
Definition SAU_FMT_SNAP : Z := AddrAUS.d___str__32.
Definition SAU_FMT_ALLOCS : Z := AddrAUS.d_dsl____str__4.
Definition SAU_FMT_SHORT : Z := AddrAUS.d_dsl____str__3.
Definition SAU_STR_TRUNC : Z := AddrAUS.d___str__27.
Definition SAU_FNV_PRIME : Z := 2 ^ 40 + 435.



Definition SAU_TR_MAGIC : Z := SAU_DS_MAGIC.
Definition SAU_TR_RETIRED : Z := SAU_DS_RETIRED.
Definition SAU_TR_MID : Z := 680.           Definition SAU_TR_MID_N : nat := 136%nat.
Definition SAU_TR_LINE : Z := 816.          Definition SAU_TR_LINE_N : nat := 240%nat.
Definition SAU_TR_RZ : Z := 1056.
Definition SAU_TR_SLOTSZ : Z := 2048.        
Definition SAU_TR_FLAGW : Z := 2040.         
Lemma SAU_TR_layout : SAU_V_OFF + SAU_V_SIZE = SAU_TR_MID /\ SAU_TR_MID + Z.of_nat SAU_TR_MID_N = SAU_TR_LINE
                      /\ SAU_TR_LINE + Z.of_nat SAU_TR_LINE_N = SAU_TR_RZ /\ SAU_TR_RZ + 64 = SAU_TR_FKN
                      /\ SAU_TR_FLAGW + 8 = SAU_TR_SLOTSZ.
Proof. repeat split. Qed.
Definition fkhdrSAU_cells : list cell :=
  [C8 (Z_to_bv 64 SAU_TR_MAGIC); C8 (Z_to_bv 64 SAU_TR_DESC); C8 (Z_to_bv 64 SAU_TARGET_RUN)].


Definition SAU_TR_SH_LEFT : list Z := repeat (-15) 4.
Definition SAU_TR_SH_TAIL : list Z := repeat (-14) 17 ++ repeat (-8) 30 ++ repeat (-13) 8.
Definition SAU_TR_SH_TAIL_OFF : Z := 85.
Definition SAU_TR_SH_LINE_OFF : Z := 102.    
Definition sau_tr_shpat : list Z := SAU_TR_SH_LEFT ++ repeat 0 81 ++ SAU_TR_SH_TAIL.
Lemma sau_tr_shpat_length : Z.of_nat (length sau_tr_shpat) * 8 = SAU_TR_FKN. Proof. reflexivity. Qed.
Lemma SAU_TR_SH_offsets : 4 + 81 = SAU_TR_SH_TAIL_OFF /\ SAU_TR_SH_TAIL_OFF + 17 = SAU_TR_SH_LINE_OFF
                          /\ SAU_V_OFF = 8 * 4 /\ SAU_V_SIZE = 8 * 81 /\ SAU_TR_LINE = 8 * SAU_TR_SH_LINE_OFF.
Proof. repeat split. Qed.
Definition shcellsSAU (l : list Z) : list cell := map (fun v => C1 (Z_to_bv 8 v)) l.

 
Definition SAU_TR_SM_CALL : Z := (addr! (AddrAUS.f_target_run + 0x78)).     
Definition SAU_TR_HDR : Z := (addr! (AddrAUS.f_target_run + 0xac)).         
Definition SAU_REPEAT_HEAD : Z := (addr! (AddrAUS.f_target_run + 0x3b4)).   
Definition SAU_LOOP_HEAD : Z := (addr! (AddrAUS.f_target_run + 0x48c)).
Definition SAU_VOP_HEAD : Z := (addr! (AddrAUS.f_target_run + 0x4b8)).
Definition SAU_DISPATCH : Z := (addr! (AddrAUS.f_target_run + 0x4f0)).
Definition SAU_V_FETCH : Z := (addr! (AddrAUS.f_target_run + 0x558)).
Definition SAU_JOIN : Z := (addr! (AddrAUS.f_target_run + 0x68c)).
Definition SAU_FAIL_TAIL : Z := (addr! (AddrAUS.f_target_run + 0xb98)).
Definition SAU_UNREACHED : Z := (addr! (AddrAUS.f_target_run + 0xcd4)).
Definition SAU_TD_HEAD : Z := (addr! (AddrAUS.f_target_run + 0xd90)).
Definition SAU_TD_OHEAD : Z := (addr! (AddrAUS.f_target_run + 0xd94)).      
Definition SAU_TD_ISTEP : Z := (addr! (AddrAUS.f_target_run + 0xda0)).      
Definition SAU_TD_ITAIL : Z := (addr! (AddrAUS.f_target_run + 0xdb4)).      
Definition SAU_TD_OTAIL : Z := (addr! (AddrAUS.f_target_run + 0xdc0)).      
Definition SAU_TD2_HEAD : Z := (addr! (AddrAUS.f_target_run + 0xdc8)).      
Definition SAU_TD2_STEP : Z := (addr! (AddrAUS.f_target_run + 0xdcc)).      
Definition SAU_TD2_TAIL : Z := (addr! (AddrAUS.f_target_run + 0xdd8)).      
Definition SAU_E0 : Z := (addr! (AddrAUS.f_target_run + 0xde0)).
Definition SAU_E0_FREE : Z := (addr! (AddrAUS.f_target_run + 0xe18)).       
Definition SAU_S0 : Z := (addr! (AddrAUS.f_target_run + 0xe50)).
Definition SAU_RE : Z := (addr! (AddrAUS.f_target_run + 0xfec)).            
Definition SAU_X : Z := (addr! (AddrAUS.f_target_run + 0x100c)).
Definition SAU_X_RET : Z := (addr! (AddrAUS.f_target_run + 0x1098)).
Definition SAU_TRAP_T : Z := (addr! (AddrAUS.f_target_run + 0x109c)).       
 
Definition SAU_DSL_FRAME_HDR : Z := AddrAUS.f_dsl_frame_hdr.   Definition SAU_DSL_HCLEAR : Z := AddrAUS.f_dsl_hclear.
Definition SAU_DSL_VNOTE : Z := AddrAUS.f_dsl_vnote.           Definition SAU_DSL_SERIALIZE : Z := AddrAUS.f_dsl_serialize.
Definition SAU_DSL_U8 : Z := AddrAUS.f_dsl_u8.                 Definition SAU_DSL_U32 : Z := AddrAUS.f_dsl_u32.
Definition SAU_DSL_ZALLOC : Z := AddrAUS.f_dsl_zalloc.         Definition SAU_AEF_EXTEND : Z := AddrAUS.f_tramp_alloc_extend.
Definition SAU_AEF_COUNT : Z := AddrAUS.f_tramp_alloc_count.   Definition SAU_SYSM_RESET : Z := AddrAUS.f_tramp_sysm_reset.

 
Definition SAU_RNG_XOR : Z := 11400714819323198485.
Lemma SAU_RNG_XOR_image : option_map bytes_le_to_Z (image_bytes DAUSImg.psegsAUS SAU_RNG_XOR_A 8) = Some SAU_RNG_XOR.
Proof. vm_compute. reflexivity. Qed.



Definition SAU_ZSZ_A : Z := 8192 + 16.
Definition SAU_ZSZ_B : Z := 16384 + 16.
Definition SAU_ZSZ_C : Z := 32768 + 16.
 
Definition SAU_LUI_A1 : Z := 1463.


Lemma SAU_ZSZ_image :
  option_map bytes_le_to_Z (image_bytes DAUSImg.psegsAUS (addr! (AddrAUS.f_target_run + 0x42c)) 4)
    = Some (SAU_ZSZ_A - 16 + SAU_LUI_A1)
  /\ option_map bytes_le_to_Z (image_bytes DAUSImg.psegsAUS (addr! (AddrAUS.f_target_run + 0x440)) 4)
    = Some (SAU_ZSZ_B - 16 + SAU_LUI_A1)
  /\ option_map bytes_le_to_Z (image_bytes DAUSImg.psegsAUS (addr! (AddrAUS.f_target_run + 0x454)) 4)
    = Some (SAU_ZSZ_C - 16 + SAU_LUI_A1)
  /\ option_map bytes_le_to_Z (image_bytes DAUSImg.psegsAUS (addr! (AddrAUS.f_target_run + 0x468)) 4)
    = Some (SAU_ZSZ_C - 16 + SAU_LUI_A1).
Proof. vm_compute. repeat split. Qed.
