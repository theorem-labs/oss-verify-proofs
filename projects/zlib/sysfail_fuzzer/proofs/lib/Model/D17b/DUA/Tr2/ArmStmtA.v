(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require PenvA.    


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require ASpPure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export DslZlibDA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).
 
Local Notation ablk3 := (aptrA * Z * Z)%type.
Definition ab3_addr (b : ablk3) : Z := snd (fst b).
Definition ab3_size (b : ablk3) : Z := snd b.
Definition to_ablock (b : ablk3) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b).

 
 
 


Definition A_ARM_ENTRIES : list Z :=
  [(addr! (AddrA.f_target_run + 0x8ec)); (addr! (AddrA.f_target_run + 0x117c)); (addr! (AddrA.f_target_run + 0xf50));
   (addr! (AddrA.f_target_run + 0x1070)); (addr! (AddrA.f_target_run + 0xc70)); (addr! (AddrA.f_target_run + 0x1344));
   (addr! (AddrA.f_target_run + 0x1464)); (addr! (AddrA.f_target_run + 0x10d0)); (addr! (AddrA.f_target_run + 0x1678));
   (addr! (AddrA.f_target_run + 0xdd8)); (addr! (AddrA.f_target_run + 0x15e8)); (addr! (AddrA.f_target_run + 0xbe0));
   (addr! (AddrA.f_target_run + 0xcf4)); (addr! (AddrA.f_target_run + 0x1404)); (addr! (AddrA.f_target_run + 0xba4));
   (addr! (AddrA.f_target_run + 0xfd0)); (addr! (AddrA.f_target_run + 0xb24)); (addr! (AddrA.f_target_run + 0x1204));
   (addr! (AddrA.f_target_run + 0x14f8)); (addr! (AddrA.f_target_run + 0x1814)); (addr! (AddrA.f_target_run + 0x12b4));
   (addr! (AddrA.f_target_run + 0x13c4)); (addr! (AddrA.f_target_run + 0x1704)); (addr! (AddrA.f_target_run + 0x1878));
   (addr! (AddrA.f_target_run + 0xebc)); (addr! (AddrA.f_target_run + 0xe80)); (addr! (AddrA.f_target_run + 0x195c));
   (addr! (AddrA.f_target_run + 0xaec))].
Definition A_ARM_ENTRY (k : N) : Z := nth (N.to_nat k) A_ARM_ENTRIES 0.
Definition A_ARM_EXIT      : Z := (addr! (AddrA.f_target_run + 0x56cc)).
Definition A_TRF_SIZE      : Z := 704.        
Definition A_V_OFF         : Z := 480.        
Definition A_V_SIZE        : Z := 648.
Definition A_FK_LOC        : Z := 32.         
Definition A_FK_LOCSZ      : nat := 448%nat.



Record atrsA : Type := ATRSA {
  at_j0 : Z; at_j8 : Z; at_j16 : Z;                            
  at_f256 : Z;                                                 
  at_repeats : Z;                                              
  at_step_max : Z; at_terse : Z;                               
  at_cfg : Z; at_cfg_len : Z; at_pay : Z; at_pay_len : Z;      
  at_seed : Z; at_c03 : Z;                                     
  at_rep : Z;                                                 

  at_j544 : Z; at_j552 : Z }.                                  


Record ascrA : Type := ASCRA {
  ax_112 : Z; ax_120 : Z; ax_128 : Z; ax_136 : Z; ax_144 : Z; ax_152 : Z; ax_160 : Z;
  ax_168 : Z; ax_176 : Z; ax_248 : Z; ax_424 : Z }.



Definition aflo_cells (FB : Z) (T : atrsA) (X : ascrA) : list cell :=
  map (fun z => C8 (Z_to_bv 64 z))
    [at_j0 T; at_j8 T; at_j16 T;                                                      
     FB + 576; FB + 408;                                                              
     shadow_of FB + 60; FB; FB;                                                       
     FB + 400; FB + 96; FB + 256; FB + 224; FB + 208; FB + 64;                        
     ax_112 X; ax_120 X; ax_128 X; ax_136 X; ax_144 X; ax_152 X; ax_160 X;            
     ax_168 X; ax_176 X;                                                              
     AddrA.p_target_run__394;                                                         
     FB + A_V_OFF + 208; FB + 192; FB + 32; FB + 240; FB + 144; FB + 128; FB + 176;   
     ax_248 X; at_f256 T;                                                             
     18446744073709551616 - 4194177; FB + A_V_OFF + 16; at_repeats T;                 
     18446744073709551616 - 4177905; 18446744073709551616 - 4186097;                  
     16400; at_step_max T; at_terse T;                                                
     at_cfg T; at_cfg_len T; at_pay T; at_pay_len T; at_seed T; at_c03 T;             
     AddrA.d_ihdr; FB + 568; 8208; FB + 1264; 32784; FB + 584;                        
     ax_424 X;                                                                        
     AddrA.d_dsl____str__3; 18446744073709551616 - 4161521; AddrA.p_target_run__52c;  
     SHB; AddrA.p_target_run__524; AddrA.p_target_run__51c;                           
     at_rep T; AddrA.p_target_run__514;                                               
     FB + A_V_OFF + 176; FB + 560; 18446744073709551616 - 4194305; FB + 160;          
     fnv_prime; fnv_basis;                                                            
     at_j544 T; at_j552 T; FB].                                                       
Lemma aflo_cells_size : forall FB T X, cells_size (aflo_cells FB T X) = 568%nat.
Proof. reflexivity. Qed.


Definition afhi_cells (sn st h2 : word) (fsv : list cell) : list cell := C8 sn :: C8 st :: C8 h2 :: fsv.
Definition aframe_cells (FB : Z) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) : list cell :=
  aflo_cells FB T X ++ C8 hv :: afhi_cells sn st h2 fsv.


Lemma aframe_cells_at_hv : forall lo FB T X hv sn st h2 fsv,
  lo ++ aframe_cells FB T X hv sn st h2 fsv = (lo ++ aflo_cells FB T X) ++ C8 hv :: afhi_cells sn st h2 fsv.
Proof. intros. unfold aframe_cells. apply app_assoc. Qed.
Lemma aframe_cells_size : forall FB T X hv sn st h2 fsv, cells_size fsv = 104%nat ->
  cells_size (aframe_cells FB T X hv sn st h2 fsv) = 704%nat.
Proof.
  intros FB T X hv sn st h2 fsv H. unfold aframe_cells. rewrite cells_size_app, aflo_cells_size.
  cbn [afhi_cells cells_size csize]. rewrite H. reflexivity.
Qed.



Definition A_FKLOC_SHPAT : list Z :=
  [-8; -14; -14; -14; -8; -14; -14; -14; -8; -14; -14; -14;
   -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14; -8; -14;
   -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14; -8; -8; -8; -8; -8; -8; -14; -14; -14; -14].
Definition fkloc_shcells : list cell := map (fun v => C1 (Z_to_bv 8 v)) A_FKLOC_SHPAT.
Lemma fkloc_shcells_size : cells_size fkloc_shcells = 56%nat. Proof. reflexivity. Qed.
Definition A_DSLC_LO : Z := AddrA.d_fa_n.
Definition A_DSLC_HI : Z := AddrA.d_environ.


Definition alib_w (a : Z) : Prop :=
  (A_DSLC_LO <= a < A_DSLC_HI) \/ (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024)
  \/ (RERRNO_A <= a < RERRNO_A + 4).
 
Definition A_GOT_STDOUT : Z := AddrA.a_dsl_vnote_v_4.      
Definition A_STDOUT_CONST : Z := AddrA.d_stdout.
Definition astdout_ptr_cells (m : mem) : Prop :=
  rw_cells psegs m A_GOT_STDOUT [C8 (wz A_STDOUT_CONST)] /\ rw_cells psegs m A_STDOUT_CONST [C8 (wz RSTDOUT)].


Definition ARM_STACK_A  : Z := 131072.


Definition vhullA_lo (vA : Z) : Z := 64 * (vA / 64).
Definition vhullA_hi (vA : Z) : Z := 64 * ((vA + VSIZE + 63) / 64).
Definition vhull_okA (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (m : mem) (vA : Z) : Prop :=
  shw psegs m (vhullA_lo vA) (vhullA_hi vA - vhullA_lo vA)
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (vhullA_lo vA))
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (vhullA_hi vA)
        - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (vhullA_lo vA)).

Section ArmStmtA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
   
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
   
  

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
   
  Variable glob_shzA : mem -> Prop.

   
  Record actxA : Type := ACTXA {
    ac_sp : Z;          

    ac_s1 : Z;           
    ac_fr : Z;           
    ac_gp : Z;
    ac_buf : ablk3;      
    ac_lb : list ablk3;  
    ac_fk : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock;    
    ac_pay : Z;
    ac_cfg : Z;
    ac_lo : Z;           
    ac_ab : Z;           
    ac_L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout
  }.
  Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
  Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.

  Definition scratch_okA (m : mem) (d : DS) (LA : list ablk3) : Prop :=
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\ zt_dict_ok (d_t d) = true /\ zt_win_ok (d_t d) = true
    /\ exists (LA0 : list ablk3) (p1 p2 p3 p4 : aptrA) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
          
         /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz (A1 + 16))] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz (A2 + 16))]
         /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz (A3 + 16))] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz (A4 + 16))]
         /\ rw_cells psegs m (A1 + 16) [CB 8192 j1] /\ rw_cells psegs m (A2 + 16) [CB 16384 j2] /\ rw_cells psegs m (A3 + 16) [CB 32768 j3].
  Definition pws (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).
  Definition V_A (F : actxA) : Z := ac_fr F + A_V_OFF.

   
  Definition MemInvAc (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc) : Prop :=
    exists (LA LBL : list ablk3) (errv : word),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ glob_shzA m
       
      /\ vhull_okA RNG m (V_A F)
       
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA RNG m.
  Definition MemInvA (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) : Prop :=
    exists c : vmc, MemInvAc F RNG d s m c.

  

  Definition aclientA (F : actxA) (W : Z -> Prop) (a : Z) : Prop :=
    

    (ac_sp F <= a < 2^47 /\ ~ W a)
    \/ (exists b, In b (ac_lb F) /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= a
                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b /\ ~ W a)
     
    \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a
        /\ ~ alib_w a)
    

    \/ (exists a', ((ac_sp F <= a' < 2^47)
                    \/ (exists b, In b (ac_fk F) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= a'
                                  < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                    + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b))
                   /\ ~ W a' /\ a = shadow_of a').
  Definition presFA (F : actxA) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> aclientA F W a -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition winVA (F : actxA) (a : Z) : Prop := V_A F <= a < V_A F + A_V_SIZE.

   
  Definition sm_free2A (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout)
      (LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock) (c : Z) : Prop :=
    exists pos1 pos2, 0 <= pos1 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_nframes c
      /\ 0 <= pos2 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_nframes c /\ pos1 <> pos2
      /\ ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame L c pos1)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) LB
      /\ ~ In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame L c pos2)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) LB.

  

  Definition ATRACES_A : list (list Z) :=
    [[OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_fa_zalloc_hook + 0x5c];
     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateInit2_ + 0x2a8];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x14c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x19c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x1ec];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x23c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateEnd + 0x270];
      
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateEnd + 0x128];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateEnd + 0x15c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateReset2 + 0x184];
      
     

     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateCopy + 0x1e0];
     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x1c0];
     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x35c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x3a4];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x3ec];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_deflateInit2_ + 0x478];
      
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_inflateInit2_ + 0x13c];
     

     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3a8; AddrA.f_uncompress2 + 0x68];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3ec; AddrA.f_uncompress2 + 0x68];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3a8; AddrA.f_uncompress + 0x48];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_updatewindow + 0xd8; AddrA.f_uncompress2_z + 0x3ec; AddrA.f_uncompress + 0x48];
     

     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateBackEnd + 0x7c];
     

     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x634];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x664];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x690];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x6c0];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_deflateCopy + 0x6e0];
     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateReset + 0x178];
     

     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateSync + 0x5dc; AddrA.f_target_run + 0x178c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC; AddrA.f_inflateSync + 0x5dc; AddrA.f_target_run + 0x178c;
      AddrA.f_main + 0x174];
     

     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x2288];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x2288; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4944];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4944; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x508c];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x508c; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0xd38];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0xd38; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1b44];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1b44; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1544];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x1544; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4840];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x4840; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5394];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5394; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5488];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x5488; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x18bc];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x18bc; AddrA.f_main + 0x174];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x3994];
     [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; AddrA.f_target_run + 0x3994; AddrA.f_main + 0x174]].
  Definition atraces_okA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout) : Prop :=
    Forall (fun t => In t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ATRACES_A.
   
  Lemma atraces_inA : forall L t, atraces_okA L -> In t ATRACES_A ->
    In t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U L).
  Proof. intros L t H I. unfold atraces_okA in H. rewrite Forall_forall in H. exact (H t I). Qed.

   
  Definition A_MAIN_TR_RA : Z := AddrA.f_main + 0x174.
  

  

  Definition trrec_okA (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout) (m : mem) (sp s0 : Z) : Prop :=
    sp + 16 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L /\ sp + 16 <= s0
    /\ (forall (p : Z) (k : nat), p <= sp -> (0 < k)%nat ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L)
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC p s0 k
            (if s0 + 16 <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L then [A_MAIN_TR_RA] else []))
    

    /\ (forall (p : Z) (k : nat), p <= sp -> (0 < k)%nat ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L)
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC p s0 k
            (if s0 + 16 <? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top L then [A_MAIN_TR_RA] else [])).

  Definition actx_okA (F : actxA) : Prop :=
     
    ac_sp F mod 32 = 0 /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    

    /\ ac_sp F - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)    
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b))
    

    /\ (exists c, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ A_V_OFF + A_V_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)
     
    

    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 3
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    

    /\ amem_rng (V_A F) A_V_SIZE /\ AddrA.img_hi <= V_A F
     
    /\ V_A F + A_V_SIZE <= ac_ab F
    

    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 0
    /\ sm_free2A (ac_L F) (ac_fk F) 3
     
    /\ atraces_okA (ac_L F).

  

  Definition actx_siteA (F : actxA) : Prop :=
    ac_sp F mod 32 = 0 /\ ATOP + 4096 <= ac_lo F /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47
    /\ ac_fr F mod 32 = 0 /\ In (ac_buf F) (ac_lb F)
    /\ ac_sp F - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)    
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F))
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake (ac_L F) + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ)
    /\ (forall b, In b (ac_fk F) ->
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b))
    /\ (exists c, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake c)
                        (ac_fr F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)) (ac_fk F)
                  /\ A_V_OFF + A_V_SIZE <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize c)
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U (ac_L F))
    /\ amem_rng (V_A F) A_V_SIZE /\ AddrA.img_hi <= V_A F
    /\ V_A F + A_V_SIZE <= ac_ab F
    

    /\ atraces_okA (ac_L F).

  Lemma actx_okA_site : forall F, actx_okA F -> actx_siteA F.
  Proof.
    intros F (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & _ & A13 & A14 & A15 & A16 & A17 & _ & _ & AT).
    repeat (split; [assumption|]). exact AT.
  Qed.

   
  Definition push_fkA (F : actxA) (b : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock) : actxA :=
    ACTXA (ac_sp F) (ac_s1 F) (ac_fr F) (ac_gp F) (ac_buf F) (ac_lb F) (b :: ac_fk F) (ac_pay F) (ac_cfg F) (ac_lo F)
          (ac_ab F) (ac_L F).

   
  Lemma actx_site_pushA : forall F F',
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk F' (F' + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3) ->
    actx_siteA (push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3))).
  Proof.
    intros F F' (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & (c & A11 & A11') & _ & A13 & A14 & A15 & A16 & A17
                 & _ & _ & AT) BK.
    unfold actx_siteA, push_fkA, V_A. cbn [ac_sp ac_s1 ac_fr ac_gp ac_buf ac_lb ac_fk ac_pay ac_cfg ac_lo ac_ab ac_L].
    repeat (split; [assumption|]).
    split; [intros b [<- | Hb]; [exact BK| exact (A10 b Hb)]|].
    split; [exists c; split; [right; exact A11| exact A11']|].
    repeat (split; [assumption|]). exact AT.
  Qed.

  

  Lemma push_sm_freeA : forall F F', actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F)
      (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3)))) 0
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F)
         (ac_fk (push_fkA F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ABFake 3) F'
                               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 3)))) 3.
  Proof.
    intros F F' AOK.
    pose proof AOK as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S0 & S3 & _).
    unfold push_fkA. cbn [ac_fk]. split.
    - destruct S0 as (pos & Hp & NI). exists pos. split; [exact Hp|].
      intros [E|H]; [injection E; intros; lia| exact (NI H)].
    - destruct S3 as (p1 & p2 & H1 & H2 & NE & N1 & N2).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize_pos 3 ltac:(lia)) as FS.
      destruct (Z.eq_dec F' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame (ac_L F) 3 p1)) as [E1|E1].
      + exists p2. split; [exact H2|]. intros [E|H]; [| exact (N2 H)].
        injection E; intros EF. apply NE. rewrite E1 in EF.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.fk_frame in EF. nia.
      + exists p1. split; [exact H1|]. intros [E|H]; [| exact (N1 H)].
        injection E; intros EF. apply E1. exact EF.
  Qed.

  

  Definition fpA (F : actxA) (RNG : footprint) : Prop :=
    rng RNG (ac_lo F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F) - ac_lo F)
    /\ rng RNG (shadow_of (ac_lo F))
         (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)) - shadow_of (ac_lo F))
    /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)
    /\ rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng (ac_L F) RNG
    /\ rng RNG (V_A F) A_V_SIZE /\ rng RNG (shadow_of (V_A F)) (Z.of_nat (nshz (V_A F) A_V_SIZE))
     
    /\ rng RNG (ac_fr F) 2048 /\ rng RNG (shadow_of (ac_fr F)) 256.

   
   
   
  

  Definition aframeA (F : actxA) (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell) (m : mem) : Prop :=
    rw_cells psegs m (ac_s1 F) (aframe_cells (ac_fr F) T X hv sn st h2 fsv).
   
  Definition afkA (F : actxA) (m : mem) : Prop :=
    (exists bs : list byte, rw_cells psegs m (ac_fr F + A_FK_LOC) [CB A_FK_LOCSZ bs])
    /\ rw_cells psegs m (shadow_of (ac_fr F) + 4) fkloc_shcells.
  

  Definition winArmA (F : actxA) (a : Z) : Prop := ac_fr F + A_FK_LOC <= a < V_A F + A_V_SIZE.

  

  Definition arm_regsA (F : actxA) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
      : bvmap 5 word :=
    mkR ra (wz (ac_s1 F)) gp tp t0 t1 t2 s0 (wz (ac_s1 F)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
        (wz SHB) (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 160)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
        t3 t4 t5 t6.

  

  Definition arm_postA (F : actxA) (k : N) (T : atrsA) (sn st : word) (fsv : list cell) (d : DS) (m : mem)
      (gp tp s0 : word) (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    exists (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word) (X' : ascrA) (hv' h2' : word)
           (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
               FR' (wz A_ARM_EXIT) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvA F RNG' d' s' m' /\ aframeA F T X' hv' sn st h2' fsv m' /\ afkA F m'
      /\ presFA F (winArmA F) m m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp.ASpPure.fl_relA (Z.of_N k) d d'.

  

  Definition arm_roomA (d : DS) : Prop := arm_room d /\ 0 < zlength (d_prog d).

  

  Definition arm_actA (k : N) : MD PStateA aptrA zt zobj unit :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.bindD
      (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) k)
      (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslRunD.accountD (Z.of_N k) r).

  

  Definition arm_stmtA (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc ->
      ImplA.implMDA RNG (arm_actA k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Definition mutate_stmtA : Prop := arm_stmtA 27%N.

  

  Variable exit_kitA : mem -> Prop.

  

  Definition arm_stmtAx (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc -> exit_kitA m ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      ImplA.implMDA RNG (arm_actA k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Lemma arm_stmtAx_of : forall k, arm_stmtA k -> arm_stmtAx k.
  Proof. intros k H. unfold arm_stmtAx. intros. eapply H; eassumption. Qed.    

  

  

  Definition arm_stmtAxT (k : N) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
           (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
           (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA F RNG d s m ->
      cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
      dinv d -> arm_roomA d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d -> d_nbits d = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> s4 = wz (Z.of_N k) -> frm0 fc -> exit_kitA m ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free (ac_L F) (ac_fk F) 2 ->
      trrec_okA (ac_L F) m (ac_s1 F) (bv_unsigned s0) ->
      ImplA.implMDA RNG (arm_actA k d) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ arm_postA F k T sn st fsv d m gp tp s0 r s' RNG' ms')
            (MS (arm_regsA F ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6)
                FR (wz (A_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Lemma arm_stmtAxT_of : forall k, arm_stmtAx k -> arm_stmtAxT k.
  Proof. intros k H. unfold arm_stmtAxT. intros. eapply H; eassumption. Qed.

   
   
   
  Definition MemInvKcA (F : actxA) (RNG : footprint) (i : N) (pv : Z) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (LA LBL : list ablk3) : Prop :=
    exists (errv : word),
      VAT psegs m (V_A F) c /\ vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c /\ vm_wf d
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_okA m d LA
      /\ AHEAPa (ac_L F) RNG (psa_m s) (map to_ablock (ac_lb F ++ LA ++ LBL) ++ ac_fk F) m
      /\ librep m d (set_nthN i (pws c) pv) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (psa_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ ab3_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= ab3_addr (ac_buf F) + ab3_size (ac_buf F)
      /\ rw_cells psegs m RERRNO_A [C4 errv] /\ astdout_ptr_cells m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_okA m (ac_ab F)
      /\ RtCellsA.rt_cellsA m
      /\ stk_shz0 psegs m (ac_sp F) ARM_STACK_A /\ stk_shw psegs m (ac_sp F) ARM_STACK_A
      /\ shz0 psegs m (V_A F) A_V_SIZE /\ glob_shzA m
       
      /\ vhull_okA RNG m (V_A F)
       
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA RNG m.
  Definition in_ablk3 (LB : list ablk3) (a : Z) : Prop := exists b, In b LB /\ ab3_addr b <= a < ab3_addr b + ab3_size b.
   
  Definition presArA (LA : list ablk3) (pv : Z) (m m' : mem) : Prop :=
    forall a, in_ablk3 LA a -> ~ (pv <= a < pv + 112) -> m' (wa a) = m (wa a).
  Definition KILL_STACK_A : Z := 32768.
  Definition kill_postA (F : actxA) (LA : list ablk3) (pv : Z) (c : vmc) (dc : DS) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvAc F RNG' (snd r) s' m' c /\ presFA F (fun _ => False) m m' /\ presArA LA pv m m'
      

      /\ (forall a, bv_unsigned sp <= a < 2^47 -> m' (wa a) = m (wa a))
      /\ dinv (snd r) /\ kill_frame dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_ablk3 (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition kill_stmtA (entry : Z) (act : DS -> Monad.M PStateA (unit * DS)) (pv : Z) (F : actxA) (i : N) (d : DS) : Prop :=
    forall (RNG : footprint) (s : PStateA)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list ablk3),
      actx_siteA F -> fpA F RNG -> MemInvKcA F RNG i pv d s m c LA LBL -> dinv d ->
      ac_sp F - ARM_STACK_A + KILL_STACK_A <= bv_unsigned sp <= ac_sp F - 32 ->    
      bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      ImplA.implMDA RNG (act (hclr i d)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG'
                                  /\ kill_postA F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r s' RNG' ms')
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegs)).

   
   
   
   
  

  Definition A_S_OFF : Z := 568.
  Definition A_SER_RA_SNAP : Z := (addr! (AddrA.f_target_run + 0xa00)).
  Definition A_SER_RA_OBJ  : Z := (addr! (AddrA.f_target_run + 0x4680)).
  

  Definition ser_frameA (F : actxA) (m m' : mem) : Prop :=
    forall a, ac_s1 F <= a < ac_sp F -> ~ (ac_s1 F + A_S_OFF <= a < ac_s1 F + A_S_OFF + 20) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition S_A (F : actxA) : Z := ac_s1 F + A_S_OFF.
  Definition winVSA (F : actxA) (a : Z) : Prop := winVA F a \/ S_A F <= a < S_A F + 20.
  Definition S_cells0A (m : mem) (F : actxA) : Prop :=
    rw_cells psegs m (S_A F) [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)].
  Definition S_cellsNA (m : mem) (F : actxA) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    rw_cells psegs m (S_A F)
      [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz (if zlength stream <=? 4194304 then 0 else 1))].
  Definition ser_postA (F : actxA) (RNG : footprint) (m : mem) (stream : list Z) (d : DS) (s : PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvA F RNG d s m' /\ S_cellsNA m' F stream /\ presFA F (winVSA F) m m'
       
      /\ shz0 psegs m' (S_A F) 20 /\ shw psegs m' (S_A F) 20
       
      /\ ser_frameA F m m'.
   
  

  Definition ser_stmtA (kind : Z) (streamf : DS -> zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (c : vmc) (i : N) (o : zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> fpA F RNG -> MemInvAc F RNG d s m c -> dinv d -> S_cells0A m F ->
      

      ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)
      -> shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_s1 F) -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
      (ra = wz A_SER_RA_SNAP \/ ra = wz A_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG
          (ser_postA F RNG m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).
  

  Definition ser_none_postA (F : actxA) (RNG : footprint) (m : mem) (d : DS) (s : PStateA)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 1) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvA F RNG d s m' /\ S_cells0A m' F /\ presFA F (winVSA F) m m'
      /\ shz0 psegs m' (S_A F) 20 /\ shw psegs m' (S_A F) 20
       
      /\ ser_frameA F m m'.
  Definition ser_none_stmtA : Prop :=
    forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA) (c : vmc) (i : N) (kind n : Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      actx_okA F -> fpA F RNG -> MemInvAc F RNG d s m c -> dinv d -> S_cells0A m F ->
      

      ac_sp F = ac_s1 F + A_TRF_SIZE -> S_A F + 20 <= ac_ab F
      -> S_A F + 20 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top (ac_L F)
      -> shz0 psegs m (S_A F) 20 -> shw psegs m (S_A F) 20 ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := None; h_n := n |} -> kind <> 0 ->
      sp = wz (ac_s1 F) -> gp = wz (ac_gp F) -> tp = wz RATP_A ->
      (ra = wz A_SER_RA_SNAP \/ ra = wz A_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (S_A F) -> frm0 fc ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF psegs RNG
          (ser_none_postA F RNG m d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz AddrA.f_dsl_serialize) fc None m (seg_rom psegs)).

  

End ArmStmtA.
