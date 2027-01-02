(* Machine-generated data computed from the task's compiled program image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Mem Bytes InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SA_TARGET_RUN : Z := AddrAS.f_target_run.
Definition SA_DSL_STEP : Z := AddrAS.f_dsl_step.



Definition SA_DS_FRAME : Z := 224.
Definition SA_DS_SAVES_OFF : Z := 120.
Definition SA_DS_SLOT_SM : Z := 88.           
Definition SA_DS_SLOT_FR : Z := 96.           
Lemma SA_DS_saves_top : SA_DS_SAVES_OFF + 8 * 13 = SA_DS_FRAME. Proof. reflexivity. Qed.
Definition sa_ds_s1 (SPE : Z) : Z := Z.land (SPE - SA_DS_FRAME) (-32).
Lemma sa_ds_s1_al : forall SPE, SPE mod 32 = 0 -> sa_ds_s1 SPE = SPE - SA_DS_FRAME.
Proof.
  intros SPE H. unfold sa_ds_s1, SA_DS_FRAME.
  change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
  rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 5) with 32. Z.div_mod_to_equations. lia.
Qed.



Definition SA_DS_FKC : Z := 4.
Definition SA_DS_FKN : Z := 864.
Definition SA_DS_MAGIC : Z := 1102416563.
Definition SA_DS_RETIRED : Z := 1172321806.
Definition SA_DS_DESC : Z := AddrAS.a_dsl_step_3.
Definition SA_UAR_GOT : Z := AddrAS.a_dsl_step_1.      
Definition SA_SHB_GOT : Z := AddrAS.a_dsl_step_2.      


Definition SA_DS_LOC : Z := 32.
Definition SA_DS_LOCSZ : nat := 832%nat.


Definition SA_DS_SHPAT : list Z :=
  [-15; -15; -15; -15; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -14; -8; -14; -8; -14; -14; -14; -8; -14; -14; -14; -8; -14; -14; -14; -8; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -8; -8; -8;
   -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14; -8; -8; -8; -8;
   -8; -8; -14; -14; -14; -14; -8; -8; -14; -14; -8; -8; -14; -14; -8; -13; -13; -13].
Lemma SA_DS_SHPAT_length : Z.of_nat (length SA_DS_SHPAT) * 8 = SA_DS_FKN. Proof. reflexivity. Qed.
Definition sa_ds_shcells : list cell := map (fun v => C1 (Z_to_bv 8 v)) SA_DS_SHPAT.
Lemma sa_ds_shcells_size : cells_size sa_ds_shcells = 108%nat. Proof. reflexivity. Qed.



Definition SA_OP_TABLE : Z := AddrAS.a_dsl_step_4.
Definition SA_SEEK_TABLE : Z := AddrAS.a_dsl_step_8.
Definition SA_PF_TABLE : Z := AddrAS.a_dsl_step_9.
Lemma SA_SEEK_TABLE_in_run : SA_SEEK_TABLE = SA_OP_TABLE + 4 * 59. Proof. vm_compute. reflexivity. Qed.
Lemma SA_PF_TABLE_in_run : SA_PF_TABLE = SA_OP_TABLE + 4 * 64. Proof. vm_compute. reflexivity. Qed.
Definition SA_FMT_FILECAP : Z := AddrAS.d___str__36.      

 
Definition SA_DENTRY : Z := AddrAS.f_dsl_step.
Definition SA_DSM_CALL : Z := (addr! (AddrAS.f_dsl_step + 0x70)).    
Definition SA_DSM_RET : Z := (addr! (AddrAS.f_dsl_step + 0x74)).    
Definition SA_DHDR : Z := (addr! (AddrAS.f_dsl_step + 0xa4)).    
Definition SA_DFCAP : Z := (addr! (AddrAS.f_dsl_step + 0x29c)).    
Definition SA_DOVER : Z := (addr! (AddrAS.f_dsl_step + 0x2b0)).    
Definition SA_DDISP : Z := (addr! (AddrAS.f_dsl_step + 0x2e4)).    
Definition SA_DJR : Z := (addr! (AddrAS.f_dsl_step + 0x310)).    
Definition SA_DEPI : Z := (addr! (AddrAS.f_dsl_step + 0x5090)).    
Definition SA_DEPI_RET : Z := (addr! (AddrAS.f_dsl_step + 0x5108)).    
Definition SA_ARM_ENTRIES : list Z :=
  [ (addr! (AddrAS.f_dsl_step + 0x314));
    (addr! (AddrAS.f_dsl_step + 0x1648));
    (addr! (AddrAS.f_dsl_step + 0x132c));
    (addr! (AddrAS.f_dsl_step + 0x14f8));
    (addr! (AddrAS.f_dsl_step + 0xf5c));
    (addr! (AddrAS.f_dsl_step + 0x194c));
    (addr! (AddrAS.f_dsl_step + 0x1aac));
    (addr! (AddrAS.f_dsl_step + 0x15a8));
    (addr! (AddrAS.f_dsl_step + 0x1d04));
    (addr! (AddrAS.f_dsl_step + 0x1158));
    (addr! (AddrAS.f_dsl_step + 0x1bec));
    (addr! (AddrAS.f_dsl_step + 0xde4));
    (addr! (AddrAS.f_dsl_step + 0x10ec));
    (addr! (AddrAS.f_dsl_step + 0x1a4c));
    (addr! (AddrAS.f_dsl_step + 0xb30));
    (addr! (AddrAS.f_dsl_step + 0x13e0));
    (addr! (AddrAS.f_dsl_step + 0x9f8));
    (addr! (AddrAS.f_dsl_step + 0x16e4));
    (addr! (AddrAS.f_dsl_step + 0x1b34));
    (addr! (AddrAS.f_dsl_step + 0x21f4));
    (addr! (AddrAS.f_dsl_step + 0x1848));
    (addr! (AddrAS.f_dsl_step + 0x1a0c));
    (addr! (AddrAS.f_dsl_step + 0x1ff8));
    (addr! (AddrAS.f_dsl_step + 0x23c8));
    (addr! (AddrAS.f_dsl_step + 0x1248));
    (addr! (AddrAS.f_dsl_step + 0x1214));
    (addr! (AddrAS.f_dsl_step + 0x26a8));
    (addr! (AddrAS.f_dsl_step + 0x8dc));
    (addr! (AddrAS.f_dsl_step + 0x243c));
    (addr! (AddrAS.f_dsl_step + 0x24f8));
    (addr! (AddrAS.f_dsl_step + 0x1dcc));
    (addr! (AddrAS.f_dsl_step + 0x16b4));
    (addr! (AddrAS.f_dsl_step + 0x1e60));
    (addr! (AddrAS.f_dsl_step + 0xbc0));
    (addr! (AddrAS.f_dsl_step + 0x994));
    (addr! (AddrAS.f_dsl_step + 0x71c));
    (addr! (AddrAS.f_dsl_step + 0x7c0));
    (addr! (AddrAS.f_dsl_step + 0x4f4));
    (addr! (AddrAS.f_dsl_step + 0x25e0));
    (addr! (AddrAS.f_dsl_step + 0x20ec));
    (addr! (AddrAS.f_dsl_step + 0x1030));
    (addr! (AddrAS.f_dsl_step + 0x1784));
    (addr! (AddrAS.f_dsl_step + 0x232c));
    (addr! (AddrAS.f_dsl_step + 0x418));
    (addr! (AddrAS.f_dsl_step + 0xa70));
    (addr! (AddrAS.f_dsl_step + 0x1f08));
    (addr! (AddrAS.f_dsl_step + 0x29c8));
    (addr! (AddrAS.f_dsl_step + 0x630));
    (addr! (AddrAS.f_dsl_step + 0xc68));
    (addr! (AddrAS.f_dsl_step + 0xe9c));
    (addr! (AddrAS.f_dsl_step + 0x370));
    (addr! (AddrAS.f_dsl_step + 0x2a48));
    (addr! (AddrAS.f_dsl_step + 0x298c));
    (addr! (AddrAS.f_dsl_step + 0x5c8));
    (addr! (AddrAS.f_dsl_step + 0x28f4));
    (addr! (AddrAS.f_dsl_step + 0x2928));
    (addr! (AddrAS.f_dsl_step + 0x6b4));
    (addr! (AddrAS.f_dsl_step + 0x22b0));
    (addr! (AddrAS.f_dsl_step + 0xd24)) ].
Definition SA_ARM_ENTRY (k : N) : Z := nth (N.to_nat k) SA_ARM_ENTRIES 0.
Lemma SA_ARM_ENTRIES_length : length SA_ARM_ENTRIES = 59%nat. Proof. reflexivity. Qed.



Definition SA_TR_FRAME : Z := 512.
Definition SA_TR_FKC : Z := 5.
Definition SA_TR_FKN : Z := 1120.
Definition SA_V_OFF : Z := 32.
Definition SA_V_SIZE : Z := 648.
Definition SA_DCALL : Z := (addr! (AddrAS.f_target_run + 0x774)).    
Definition SA_DRET : Z := (addr! (AddrAS.f_target_run + 0x778)).    

 
#[local] Notation wz z := (Z_to_bv 64 z).



Definition SA_TR_SAVES : Z := 104.
Definition sa_tr_s1 (SPE : Z) : Z := Z.land (SPE - SA_TR_FRAME) (-32).

Lemma sa_tr_s1_cases : forall SPE, 512 <= SPE -> SPE mod 16 = 0 ->
  (sa_tr_s1 SPE = SPE - 512 \/ sa_tr_s1 SPE = SPE - 528) /\ sa_tr_s1 SPE mod 32 = 0.
Proof.
  intros SPE H1 H2. unfold sa_tr_s1, SA_TR_FRAME.
  assert (E : Z.land (SPE - 512) (-32) = (SPE - 512) - (SPE - 512) mod 32).
  { change (-32) with (Z.lnot (Z.ones 5)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    change (2 ^ 5) with 32. Z.div_mod_to_equations. lia. }
  rewrite E. split; [| Z.div_mod_to_equations; lia].
  assert (C : (SPE - 512) mod 32 = 0 \/ (SPE - 512) mod 32 = 16) by (Z.div_mod_to_equations; lia).
  destruct C as [C|C]; rewrite C; [left|right]; lia.
Qed.

 
Definition sa_saves_cells (x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
Lemma sa_saves_cells_size : forall x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1,
  Z.of_nat (cells_size (sa_saves_cells x27 x26 x25 x24 x23 x22 x21 x20 x19 x18 x9 x8 x1)) = SA_TR_SAVES.
Proof. reflexivity. Qed.



Definition SA_TR_UAR_GOT : Z := AddrAS.a_target_run_1.    
Definition SA_TR_SHB_GOT : Z := AddrAS.a_target_run_2.    
Definition SA_TR_DESC : Z := AddrAS.a_target_run_3.       
Definition SA_VH_OFF : Z := 224.                          
Definition SA_VH_END : Z := 608.                          
Definition SA_TR_LINE : Z := 816.
Definition SA_TR_LINE_SZ : Z := 240.
Lemma SA_VH_in_V : SA_VH_OFF = SA_V_OFF + 192 /\ SA_VH_END = SA_V_OFF + 576 /\ SA_VH_END - SA_VH_OFF = 16 * 24.
Proof. repeat split. Qed.
Definition sa_tr_fkhdr_cells : list cell :=
  [C8 (wz SA_DS_MAGIC); C8 (wz SA_TR_DESC); C8 (wz SA_TARGET_RUN)].



Definition SA_TR_SH_V : Z := 4.
Definition SA_TR_SH_VN : Z := 81.
Definition SA_TR_SH_TL : Z := 85.
Definition SA_TR_SH_LINE : Z := 102.
Definition SA_TR_SH_LINEN : Z := 30.
Definition sa_tr_sh_hd : list Z := repeat (-15) 4.
Definition sa_tr_sh_tl : list Z := repeat (-14) 17 ++ repeat (-8) 30 ++ repeat (-13) 8.
Definition sa_tr_sh_tl_live : list Z := repeat (-14) 17 ++ repeat 0 30 ++ repeat (-13) 8.    
Definition sa_tr_sh_hd_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) sa_tr_sh_hd.
Definition sa_tr_sh_tl_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) sa_tr_sh_tl.
Definition sa_tr_sh_tl_live_cells : list cell := map (fun v => C1 (Z_to_bv 8 v)) sa_tr_sh_tl_live.
Lemma sa_tr_sh_total :
  (Z.of_nat (length sa_tr_sh_hd) + SA_TR_SH_VN + Z.of_nat (length sa_tr_sh_tl)) * 8 = SA_TR_FKN
  /\ SA_TR_SH_V * 8 = SA_V_OFF /\ SA_TR_SH_VN * 8 = SA_V_SIZE /\ SA_TR_SH_TL = SA_TR_SH_V + SA_TR_SH_VN
  /\ SA_TR_SH_LINE * 8 = SA_TR_LINE /\ SA_TR_SH_LINEN * 8 = SA_TR_LINE_SZ
  /\ length sa_tr_sh_tl_live = length sa_tr_sh_tl.
Proof. repeat split. Qed.

 
Definition SA_RNG_XOR_A : Z := AddrAS.a_target_run_4.      
Definition SA_FNV_BASIS_A : Z := AddrAS.a_target_run_5.    
Definition SA_FNV_BASIS : Z := 1469598103934665603.
Definition SA_FNV_PRIME : Z := 2 ^ 40 + 435.
Definition SA_VOP_TABLE : Z := AddrAS.a_target_run_6.      
Definition SA_STDOUT_GOT : Z := AddrAS.a_target_run_7.     
Definition SA_IHDR : Z := AddrAS.d_ihdr.
Definition SA_FMT_SHORT : Z := AddrAS.d_dsl____str__3.     
Definition SA_FMT_ALLOCS : Z := AddrAS.d_dsl____str__4.    
Definition SA_FMT_UNKNOWN : Z := AddrAS.d___str__31.       


Definition SA_ZSZ_A : Z := 8192 + 16.
Definition SA_ZSZ_B : Z := 16384 + 16.
Definition SA_ZSZ_C : Z := 32768 + 16.
Definition SA_ZCAP_CMP : Z := 2 ^ 64 - (2 ^ 22 + 1).
Definition SA_ZCAP_A : Z := SA_ZCAP_CMP + SA_ZSZ_A.
Definition SA_ZCAP_B : Z := SA_ZCAP_CMP + SA_ZSZ_B.
Definition SA_ZCAP_C : Z := SA_ZCAP_CMP + SA_ZSZ_C.
 
Definition SA_SCI_BASE : Z := AddrAS.p_target_run__3c0.   Definition SA_SCO_BASE : Z := AddrAS.p_target_run__3c8.
Definition SA_SCD_BASE : Z := AddrAS.p_target_run__3d0.   Definition SA_SCW_BASE : Z := AddrAS.p_target_run__3d8.
Lemma sa_sc_bases : SA_SCI_BASE - 1408 = AddrAS.d_sc_in /\ SA_SCO_BASE - 1384 = AddrAS.d_sc_out
                    /\ SA_SCD_BASE - 1360 = AddrAS.d_sc_dict /\ SA_SCW_BASE - 1336 = AddrAS.d_sc_win.
Proof. vm_compute. repeat split. Qed.
Definition SA_ARMED_BASE : Z := AddrAS.p_target_run__284.  Definition SA_FAR_BASE : Z := AddrAS.p_target_run__2a8.
Lemma sa_flag_bases : SA_ARMED_BASE - 1252 = AddrAS.d_dsl_alloc_armed /\ SA_FAR_BASE - 1256 = AddrAS.d_fa_ready.
Proof. vm_compute. repeat split. Qed.

 
Definition cfg_repeats (c0 : Z) : Z := Z.land c0 3 + 1.
Definition cfg_terse (c0 : Z) : Z := Z.land (Z.shiftr c0 2) 1.
Definition cfg_scale2 (c0 : Z) : Z := Z.land (Z.shiftr c0 2) 6.
Definition cfg_step_max (c0 : Z) : Z := Z.shiftl 1024 (cfg_scale2 c0).

Lemma cfg_repeats_range : forall c0, 0 <= c0 < 256 -> 1 <= cfg_repeats c0 <= 4.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => (1 <=? cfg_repeats c) && (cfg_repeats c <=? 4))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply andb_prop in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
Qed.
Lemma cfg_terse_range : forall c0, 0 <= c0 < 256 -> cfg_terse c0 = 0 \/ cfg_terse c0 = 1.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => (cfg_terse c =? 0) || (cfg_terse c =? 1))%bool ltac:(vm_compute; reflexivity) c0 H) as E.
  apply Bool.orb_prop in E. destruct E as [E|E]; apply Z.eqb_eq in E; lia.
Qed.
Lemma cfg_scale2_cases : forall c0, 0 <= c0 < 256 -> cfg_scale2 c0 = 0 \/ cfg_scale2 c0 = 2 \/ cfg_scale2 c0 = 4 \/ cfg_scale2 c0 = 6.
Proof.
  intros c0 H. pose proof (byte_cases (fun c => (cfg_scale2 c =? 0) || (cfg_scale2 c =? 2) || (cfg_scale2 c =? 4) || (cfg_scale2 c =? 6))%bool
                ltac:(vm_compute; reflexivity) c0 H) as E.
  repeat (apply Bool.orb_prop in E; destruct E as [E|E]); apply Z.eqb_eq in E; lia.
Qed.
Lemma cfg_step_max_val : forall c0, 0 <= c0 < 256 -> cfg_step_max c0 = 1024 * 2 ^ (cfg_scale2 c0) /\ 1024 <= cfg_step_max c0 <= 65536.
Proof.
  intros c0 H. unfold cfg_step_max. pose proof (cfg_scale2_cases c0 H) as C.
  rewrite Z.shiftl_mul_pow2 by lia. split; [reflexivity|].
  destruct C as [E|[E|[E|E]]]; rewrite E; cbn; lia.
Qed.

Record saconst : Type := SACONST {
  pk_c0 : Z;         
  pk_cfg : Z;        
  pk_cfg_len : Z;
  pk_pay : Z;        
  pk_pay_len : Z;
  pk_seed : Z }.     

 
Record sascr : Type := SASCR {
  sx_0 : word; sx_8 : word; sx_16 : word; sx_24 : word; sx_32 : word; sx_56 : word;
  sx_352 : word; sx_360 : word; sx_368 : word }.



Definition sa_tr_slot_cells (FK SHF SM : Z) (k : saconst) (af rep : Z) (X : sascr) (sh sn st : word) (pad : list byte)
    : list cell :=
  [C8 (sx_0 X); C8 (sx_8 X); C8 (sx_16 X); C8 (sx_24 X); C8 (sx_32 X);
   C8 (wz (FK + 128)); C8 (wz (FK + 112)); C8 (sx_56 X);
   C8 (wz (SHF + SA_TR_SH_V)); C8 (wz FK); C8 (wz SM);
   C8 (wz SA_FMT_UNKNOWN); C8 (wz SA_VOP_TABLE); C8 (wz SA_FMT_ALLOCS);
   C8 (wz af);
   C8 (wz SA_ZSZ_A); C8 (wz SA_ZSZ_B); C8 (wz (FK + SA_V_OFF + 16));
   C8 (wz SA_ZCAP_B); C8 (wz SA_ZCAP_A); C8 (wz SA_IHDR);
   C8 (wz (cfg_step_max (pk_c0 k))); C8 (wz (cfg_terse (pk_c0 k))); C8 (wz (cfg_repeats (pk_c0 k)));
   C8 (wz (pk_cfg k)); C8 (wz (pk_cfg_len k)); C8 (wz (pk_pay k)); C8 (wz (pk_pay_len k));
   C8 (wz (pk_seed k)); C8 (wz (Z.land (pk_c0 k) 3));
   C8 (wz (FK + 136)); C8 (wz (FK + 120)); C8 (wz (FK + SA_TR_LINE)); C8 (wz SA_FMT_SHORT);
   C8 (wz SA_SCW_BASE); C8 (wz SA_SCD_BASE); C8 (wz SA_SCO_BASE); C8 (wz SA_SCI_BASE);
   C8 (wz SA_ZCAP_C); C8 (wz SA_ZSZ_C);
   C8 (wz rep);
   C8 (wz (FK + SA_V_OFF + 176)); C8 (wz SA_ZCAP_CMP); C8 (wz SA_FNV_PRIME);
   C8 (sx_352 X); C8 (sx_360 X); C8 (sx_368 X);
   C8 (wz FK);
   C8 sh; C8 sn; C4 st; CB 4 pad].
Lemma sa_tr_slot_cells_size : forall FK SHF SM k af rep X sh sn st pad,
  Z.of_nat (cells_size (sa_tr_slot_cells FK SHF SM k af rep X sh sn st pad)) + SA_TR_SAVES = SA_TR_FRAME.
Proof. reflexivity. Qed.
 
Definition SA_TR_SLOT_AF : Z := 112.      
Definition SA_TR_SLOT_REP : Z := 320.     
Definition SA_TR_SLOT_SM : Z := 80.       
Definition SA_TR_SLOT_FR : Z := 72.       
Definition SA_TR_SER : Z := 384.          



Definition slregsSA (S1 SPE SHB SHF FK : Z)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz S1) x3 x4 x5 x6 x7 (wz SPE) (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
      (wz SHB) x19 x20 x21 (wz SA_FNV_BASIS) (wz SHF) (wz (FK + SA_VH_END)) (wz (FK + SA_V_OFF)) (wz (FK + SA_VH_OFF))
      (wz 1) x28 x29 x30 x31.

 
Definition SA_TR_SM_CALL : Z := (addr! (AddrAS.f_target_run + 0x78)).    
Definition SA_TR_SM_RET : Z := (addr! (AddrAS.f_target_run + 0x7c)).     
Definition SA_TR_HDR : Z := (addr! (AddrAS.f_target_run + 0xac)).        
Definition SA_REPEAT_HEAD : Z := (addr! (AddrAS.f_target_run + 0x3e8)).  
Definition SA_LOOP_HEAD : Z := (addr! (AddrAS.f_target_run + 0x6dc)).
Definition SA_VOP_HEAD : Z := (addr! (AddrAS.f_target_run + 0x708)).
Definition SA_DISPATCH : Z := (addr! (AddrAS.f_target_run + 0x740)).
Definition SA_FAIL_TAIL : Z := (addr! (AddrAS.f_target_run + 0x11f8)).
Definition SA_JOIN : Z := (addr! (AddrAS.f_target_run + 0x900)).
Definition SA_UNREACHED : Z := (addr! (AddrAS.f_target_run + 0x147c)).
Definition SA_TD_HEAD : Z := (addr! (AddrAS.f_target_run + 0x1520)).
Definition SA_E0 : Z := (addr! (AddrAS.f_target_run + 0x1574)).
Definition SA_S0 : Z := (addr! (AddrAS.f_target_run + 0x15dc)).
Definition SA_X : Z := (addr! (AddrAS.f_target_run + 0x179c)).
Definition SA_X_RET : Z := (addr! (AddrAS.f_target_run + 0x1828)).
 
Definition SA_DSL_FRAME_HDR : Z := AddrAS.f_dsl_frame_hdr.   Definition SA_DSL_HCLEAR : Z := AddrAS.f_dsl_hclear.
Definition SA_DSL_VNOTE : Z := AddrAS.f_dsl_vnote.           Definition SA_DSL_SERIALIZE : Z := AddrAS.f_dsl_serialize.
Definition SA_DSL_U64 : Z := AddrAS.f_dsl_vop_u64.           Definition SA_AEF_EXTEND : Z := AddrAS.f_tramp_alloc_extend.

 
Definition SA_RNG_XOR : Z := 11400714819323198485.
Lemma SA_RNG_XOR_image : option_map bytes_le_to_Z (image_bytes DASImg.psegsAS SA_RNG_XOR_A 8) = Some SA_RNG_XOR.
Proof. vm_compute. reflexivity. Qed.

 
Lemma SA_FNV_BASIS_image : option_map bytes_le_to_Z (image_bytes DASImg.psegsAS SA_FNV_BASIS_A 8) = Some SA_FNV_BASIS.
Proof. vm_compute. reflexivity. Qed.

 
Definition SA_TD_OHEAD : Z := (addr! (AddrAS.f_target_run + 0x1524)).    
Definition SA_TD_ISTEP : Z := (addr! (AddrAS.f_target_run + 0x1530)).    
Definition SA_TD_ITAIL : Z := (addr! (AddrAS.f_target_run + 0x1544)).    
Definition SA_TD_OTAIL : Z := (addr! (AddrAS.f_target_run + 0x1550)).    
Definition SA_TD2_STEP : Z := (addr! (AddrAS.f_target_run + 0x1560)).    
Definition SA_TD2_TAIL : Z := (addr! (AddrAS.f_target_run + 0x156c)).    
Definition SA_E0_FREE : Z := (addr! (AddrAS.f_target_run + 0x15ac)).    
Definition SA_RE : Z := (addr! (AddrAS.f_target_run + 0x1778)).
