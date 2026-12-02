                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                     
                                                                                                                    
                                                                                                                          
                                                                                                                       
                         
                                                                                                                      
                                                                                                                   
                                                                                                                    
                                                                                                             
                                           
                                                                                                                  
                                                                                                                 
                                                      
                                                                     
                                                                                                                 
                                                                                                            
                                                                                                      
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwbodyF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_uwFromWinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_uwhookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcUwKitA.
                                                                                                               
                                                                                                       
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinFW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookAW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD.             
Local Unset Lia Cache. Local Unset Nia Cache. Local Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le.

Section UwHookZ.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  Variable garb : Z -> Z -> Z.
                                                                                                     
  Hypothesis UWE0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_enter0.
  Hypothesis UWZ0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_za0.
  Hypothesis UWZW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_zaW.
  Hypothesis UWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.auwA_from_win.
  Hypothesis MC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.
  Hypothesis ZH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.zc_zalloc_hookA AI RESV garb.

                                                                                                                     
                                                                                                                                   
                                                                                                                       
                                         
  Definition uw_hook_postZA (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA)
      (LB : list ablock) (sp lo S copy wbits wsize whave wnext : Z) (dcb : list byte) (m : mem)
      (r : option (N * (Z -> Z)) * DS) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z))) (NL : list ablock),
      d' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (nb ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.m32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 1))
      /\ AHEAPa L RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s') (NL ++ LB) m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m' d'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ rt_cellsA m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 112) AM_STK
      /\ (exists errv', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv'])
      /\ (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
            ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a -> ~ (S + 68 <= a < S + 96) -> ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - AM_STK) <= a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112)) ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.eqonU m m' a)
      /\ match o with
         | None =>
             nb = [] /\ NL = []
             /\ ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
             /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits wsize whave wnext 0
         | Some (b, _) =>
             b = Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
             /\ exists (p : aptrA) (A wh' wn' : Z) (body bs' : list byte),
                  nb = [(b, (p, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc (2 ^ wbits) 1))] /\ NL = [HB p A (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc (2 ^ wbits) 1)]
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_out wbits wsize whave wnext copy body dcb = (wh', wn', bs')
                  /\ ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
                                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m'
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits (2 ^ wbits) wh' wn' A
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) bs']
         end.

                                                                          
                                                                                           
                                                                          
  Lemma blk_boundsU : forall L RNG st LB m p A k, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    1 <= k /\ A mod 16 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= A /\ A + k <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A (A + k) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG A k.
  Proof.
    intros L RNG st LB m p A k HA IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & _) & (BK & BN0 & BT & BM) & RA & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA IN) as (B1 & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in B1.
    split; [lia|]. split; [exact BM|]. split; [exact B1|]. split; [exact BT|]. split; [exact BK| exact RA].
  Qed.

  Lemma shz0_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3 H4 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    eapply (shz0_of_ablockU m A k P len SB); [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H3| exact H4
                                            | exact H1| exact H2| exact H5].
  Qed.

  Lemma shz_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 < len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H5.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as (_ & (BK & BN0 & BT & BM) & _ & _ & SB & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in BK.
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m A k P len SB);
      [lia| unfold ATOP_MAX in *; lia| Z.div_mod_to_equations; lia| exact H1| exact H2| exact H5].
  Qed.

  Lemma asan_win_blkU : forall L RNG st LB m p A k P len, AHEAPa L RNG st LB m -> In (HB p A k) LB ->
    A <= P -> P + len <= A + k -> 0 <= len -> asan_win m P len.
  Proof.
    intros L RNG st LB m p A k P len HA IN H1 H2 H3.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA IN)
      as ((N1 & N2) & (BK & BN0 & BT & BM) & _ & _ & _ & _ & _ & (RLO & RHI & RL0 & RH0 & RLA & RHA & RRW & WRW)).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX in *.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
    split; [unfold amem_rng, SHB, HIGHMEM_LO; unfold ATOP_MAX, ATOP_MIN in *; lia|].
    split; [lia|]. exists RLO, RHI. split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
    split; [lia|]. split; [lia|]. unfold shw. change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs.
    replace (shadow_of RLO) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad RLO)
      by (unfold shadow_of, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF, SHB; lia).
    replace (Z.of_nat (nshz RLO (RHI - RLO))) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen (RHI - RLO)); [exact WRW|].
    unfold nshz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
  Qed.

                                                                                                                  
                                            
  Lemma client_notinU : forall L RNG st LB m sp a X Y, AHEAPa L RNG st LB m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    Y <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI <= X ->
    (forall b, In b LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b
                          + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b <= X
                          \/ Y <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b) ->
    (Y <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= X) ->
    ~ (X <= a < Y).
  Proof.
    intros L RNG st LB m sp a X Y HA HC HY HX HB HS R.
    pose proof (@ATOP_hi rc) as AH.
    destruct HC as [HC|[HC|[(b & Hb & Hr)|(a' & Ha' & Ea)]]].
    - lia.
    - destruct HC as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv). lia.
    - destruct (HB b Hb); lia.
    - assert (A' : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [Ha'|[(iv & Hiv & Hr)|(cls & A & n & Hin & Hr)]].
        - lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv).
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in *. lia.
        - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hin) as (B1 & B2 & B3).
          cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in B1, B2, B3.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, ATOP_MAX in *. lia. }
      subst a. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in R.
      rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold SHB, HIGHMEM_LO in HS.
      Z.div_mod_to_equations. lia.
  Qed.

  Lemma client_monoU : forall LB sp sp' a, sp' <= sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp' a.
  Proof. intros LB sp sp' a H [X|X]; [left; lia| right; exact X]. Qed.

                                                                        
  Lemma zcXA_imgU : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtIA.zcXA a -> a < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi.
  Proof. intros a H. pose proof (ZcUwKitA.zcXA_imgZ a H). lia. Qed.

                                                                          
                                                                                        
                                                                          
                                                                                                                  
                                                                                                            
  Lemma aunw_fp1_anyZ : forall (m m' : mem) L RNG lo PC (sp ra : word) tr,
    1 <= bv_unsigned sp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo PC sp (Z_to_bv 64 1) ra tr ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m' L RNG lo PC sp (Z_to_bv 64 1) ra tr.
  Proof.
    intros m m' L RNG lo PC sp ra tr SP1 [(A1 & UC & LEN & UIN & FS) | H]; [left | right; exact H].
    split; [exact A1|]. split; [| split; [exact LEN | split; [exact UIN | exact FS]]].
    pose proof (eq_refl : bv_unsigned (Z_to_bv 64 1) = 1) as E1.
    inversion UC; subst;
      [apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.uc_stop; assumption | exfalso; lia | exfalso; lia].
  Qed.

  Lemma uw_hookZA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB : list ablock) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (sp lo pv S e copy wbits wsize whave wnext opq : Z) (dcb : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
                                                                                                 
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_fp RNG sp pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 S)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 64) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.A_ZCALLOC)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 opq)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits wsize whave wnext 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 56) 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) 28 ->
    8 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave <= wsize -> 0 <= wnext <= wsize ->
    0 <= opq < 2 ^ 64 -> 0 <= copy < 2 ^ 31 -> copy <= e -> e < 2 ^ 64 -> x4 = Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) AM_STK ->
                                             
    AHEAPa L RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) LB m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo <= sp - 112 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK -> sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
                                                                                                                    
                                                                 
                                                                                                          
                                                                                                              
                               
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.zc_ci_errnoA AI -> (exists errv, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 errv]) ->
    (exists tr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC (Z_to_bv 64 (sp - 112)) (Z_to_bv 64 1) (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW_RA_ZA) tr) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m d ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d < 2^32 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) ->
    2 ^ wbits <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
                                                                                                                     
                                                                               
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.in_lbU LB S 96 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
    (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (e - copy) copy ->
    (0 < copy -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwhookA.in_lbU LB (e - copy) copy \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcUwKitA.fksrcU LB m RNG (e - copy) copy)
                 /\ (e <= S + 68 \/ S + 96 <= e - copy)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc garb (fun hk => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zalloc hk (2 ^ wbits) 1) d) s
      (uw_hook_postZA x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc L RNG d s LB sp lo S copy wbits wsize whave
         wnext dcb m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16
               x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG d s LB m F fc sp lo pv S e copy wbits wsize whave wnext opq dcb
      x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      GEO FPU ST MI RT PS PZ PO SC SZP SZS WB WS WH WN OPQ CP CE EB X4 SSZ
      HA RV HCI ALO LOS STOP ECI ERR0 AUW AEF SCH ALN CFGB REQ RLO INS BYC LC CPL RCP CPF.
    subst x4.
    pose proof GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15).
    pose proof FPU as (F1 & F2 & F3 & F4 & F5 & F6).
    pose proof (@ATOP_hi rc) as AH. pose proof (@ATOP_lo rc) as AL.
    unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
    destruct INS as (pS & AS & kS & INS & SA1 & SA2).
    pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INS) as (SK1 & SM16 & SIMG & STOPb & SBK & SRNG).
    assert (WSZ : 2 ^ 8 <= 2 ^ wbits <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
    change (2 ^ 8) with 256 in WSZ. change (2 ^ 15) with 32768 in WSZ.
    assert (WM8 : (2 ^ wbits) mod 8 = 0).
    { replace wbits with ((wbits - 3) + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8.
      apply Z.mod_mul. lia. }
    set (ws := 2 ^ wbits) in *.
    apply A_zallocA.implMDA_prefix.
    eapply (UWE0 RNG F fc sp lo pv S _ m e copy wbits wsize whave wnext opq ZcHookA.A_ZCALLOC
              x1 x3 (Z_to_bv 64 RATP_A) x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              x28 x29 x30 x31 GEO FPU ST MI RT PS PZ PO SC SZP SZS);
      [ lia | exact OPQ | unfold ZcHookA.A_ZCALLOC; lia | unfold ZcHookA.A_ZCALLOC; reflexivity | lia | lia | ].
    intros m1 junk MU1 WM1 MI1 RT1 ST1 FR1 PS1 PZ1 PO1 SC1 SZP1 SZS1.
    apply ExecF.evtF_done.
                                    
    assert (E01 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 112 <= a < sp) -> eqonU m m1 a).
    { intros a Ha Hn. eapply munch_eqonU; [exact MU1| exact WM1| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
    assert (HA1 : AHEAPa L RNG (psa_m s) LB m1).
    { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 [(sp - 112, sp)] HA MU1 WM1).
      constructor; [| constructor]. left. left. cbn [fst snd]. lia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_eqonU; [exact AEF|]. intros a Ha. apply E01; lia. }
                                                                                          
    assert (EIMG : 0 <= RERRNO_A /\ RERRNO_A + 4 <= AddrAU.img_hi) by (vm_compute; split; discriminate).
    assert (ERR1 : exists errv, rw_cells psegs m1 RERRNO_A [C4 errv]).
    { destruct ERR0 as (errv & ERRm). exists errv. eapply rw_cells_eqonU; [exact ERRm|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E01; lia. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA) as (_ & _ & T47 & _).
    destruct AUW as (tr1 & AUM).
                                                                                       
    assert (AUM1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m1 L RNG lo OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC (Z_to_bv 64 (sp - 112))
                     (Z_to_bv 64 1) (Z_to_bv 64 A_UW_RA_ZA) tr1).
    { apply (aunw_fp1_anyZ m m1 L RNG lo _ _ _ tr1); [| exact AUM]. rewrite unsigned_lit by lia. lia. }
    eapply implMDA_post_evtU.
    { eapply (ZH L RNG d s LB m1 (Z_to_bv 64 A_UW_RA_ZA) x3 x5 x6 x7 (Z_to_bv 64 1) (Z_to_bv 64 e) (Z_to_bv 64 opq)
                (Z_to_bv 64 ZcHookA.A_ZCALLOC) x14 x15 x16 x17  (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy ) x20
                (Z_to_bv 64 SHB) (Z_to_bv 64 S)  (Z_to_bv 64 (shadow_of (S + 88))) x24 x25 x26 x27 x28 x29 x30 x31 F fc
                (sp - 112) lo ws 1 tr1);
        [ exact HA1 | exact RV | exact HCI | exact ECI | exact MI1 | exact ST1 | exact ALO | exact LOS
        | Z.div_mod_to_equations; lia | lia | exact AUM1 | rewrite unsigned_lit by lia; lia | vm_compute; discriminate | vm_compute; discriminate
        | exact RT1 | exact ERR1 | exact AEF1 | exact SCH | exact ALN
        | exact CFGB | lia | lia | rewrite Z.mul_1_r; lia | exact RLO | exact F1 ]. }
    intros [o d'] s' RNG' ms' POST.
    destruct POST as (LE & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & nb & NL & EMS & ED & EO
                      & HA2 & SO2 & BLK & AEF2 & MI2 & ST2 & RT2 & ERR2 & HP2).
    subst ms'.
    rewrite (ret_pc_even A_UW_RA_ZA ltac:(unfold A_UW_RA_ZA; lia) ltac:(unfold A_UW_RA_ZA; reflexivity)).
    pose proof (uwA_fp_le _ _ _ _ _ LE FPU) as FPU2.
    pose proof FPU2 as (F1' & F2' & F3' & F4' & F5' & F6').
                                                                                
    assert (E12 : forall a, 0 <= a < 2 ^ 64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a -> ~ ZcHkStmtIA.zcXA a ->
                  eqonU m1 m2 a)
      by (intros a Ha Hc Hx; exact (HP2 a Ha Hc Hx)).
    assert (FR2 : uwA_frame sp m2 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold uwA_frame in *. eapply rw_cells_eqonU; [exact FR1|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
      apply E12; [lia| left; lia| intros HX; apply zcXA_imgU in HX; lia]. }
    assert (INS2 : In (HB pS AS kS) (NL ++ LB)) by (apply in_or_app; right; exact INS).
    assert (SC2 : uw_blk m2 S wbits wsize whave wnext 0).
    { destruct SC1 as [SCa SCb]. split.
      - eapply rw_cells_eqonU; [exact SCa|]. intros a Ha. unfold uw_cells in Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply E12.
        + lia.
        + right; right; left; exists (HB pS AS kS); cbn; split; [exact INS| lia].
        + intros HX; apply zcXA_imgU in HX; lia.
      - eapply rw_cells_eqonU; [exact SCb|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply E12.
        + lia.
        + right; right; left; exists (HB pS AS kS); cbn; split; [exact INS| lia].
        + intros HX; apply zcXA_imgU in HX; lia. }
    assert (SZS2 : shz0 psegs m2 (S + 68) 28)
      by (apply shz0_6468U; [exact G10| lia|];
          eapply (shz0_blkU _ _ _ _ _ _ _ _ _ _ HA2 INS2); [lia| lia| Z.div_mod_to_equations; lia| reflexivity| lia]).
                                                                                                                   
    assert (ESH : forall a, shadow_of (sp - 112 - 4096) <= a < shadow_of (sp - 112 - 4096) + Z.of_nat (nshz (sp - 112 - 4096) 4096) ->
                  0 <= a < 2 ^ 64 /\ a < HIGHMEM_LO /\ SHB <= a
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a).
    { intros a Ha. destruct (shadow_back_rangeU (sp - 112 - 4096) 4096 a ltac:(lia) ltac:(lia)
                               ltac:(Z.div_mod_to_equations; lia) Ha) as (H1 & H2 & H3).
      split; [unfold SHB in *; lia|]. split; [unfold SHB, HIGHMEM_LO in *; lia|]. split; [exact H1|].
      right; right; right. exists (8 * (a - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF)).
      split; [| symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.shad_unshad].
      left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF. unfold SHB in *. lia. }
    assert (SSZ2 : stk_shz0 psegs m2 (sp - 112) 4096).
    { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ|]. rewrite repeat_length. intros a Ha.
      destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc).
      apply (eqonU_trans m m1 m2 a); [apply E01; [exact Ha0| lia]| apply E12; [exact Ha0| exact Hc|]].
      intros HX. apply zcXA_imgU in HX. unfold SHB in Ha2. lia. }
    destruct o as [[b f]|].
    2:{                                                         
      destruct EO as (-> & ->).
      apply (UWZ0 RNG' F fc sp lo pv S _ m2 e copy wbits wsize whave wnext junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
               x27 (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2  a1 a2 a3 a4 a5 a6 a7 x20 x24 x25 x26 x27
               t3 t4 t5 t6 GEO FPU2 ST2 MI2 FR2 SC2 SZS2).
      intros m3 b1 b2 MU3 WM3 MI3 ST3 SC3 SZS3.
      assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (S + 88 <= a < S + 96) -> eqonU m2 m3 a).
      { intros a Ha Hn. eapply munch_eqonU; [exact MU3| exact WM3| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
      split; [exact LE|].
      exists t0, t1, t2, b1, b2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m3, [], [].
      split; [exact ED|].
      split.
      { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 [(S + 88, S + 96)] HA2 MU3 WM3).
        constructor; [| constructor]. right; left. exists (HB pS AS kS). cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. split; [exact INS| lia]. }
      split; [exact SO2|].
      split; [eapply aef_cells_eqonU; [exact AEF2| intros a Ha; apply E23; lia]|].
      split; [exact MI3|].
      split; [exact (A_updwinF.rt_cellsA_munch _ _ _ _ RT2 MU3 ltac:(lia))|].
      split; [exact ST3|].
      split.
      { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ2|]. rewrite repeat_length. intros a Ha.
        destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc). apply E23; [exact Ha0|].
        unfold amem_rng in G11. unfold SHB, HIGHMEM_LO in G11, Ha1, Ha2. lia. }
      split.
      {                                                                       
        destruct ERR2 as (errv & ERRm2). exists errv. eapply rw_cells_eqonU; [exact ERRm2|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E23; lia. }
      split.
      { intros a Ha Hc Hx Hs Hsh. apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|].
        - apply E01; [exact Ha|].
          eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | right; lia].
          intros b' Hb'. left.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb') as (_ & _ & B3).
          lia.
        - apply E12; [exact Ha| exact (client_monoU LB sp (sp - 112) a ltac:(lia) Hc)| exact Hx].
        - apply E23; [exact Ha| lia]. }
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity| exact SC3]. }
    subst ws.
                                                                                                       
    destruct EO as (Eb & p & A & Enb & ENL). subst nb NL.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr].
    assert (INN : In (HB p A (req_zc (2 ^ wbits) 1)) ([HB p A (req_zc (2 ^ wbits) 1)] ++ LB)) by (left; reflexivity).
    pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA2 INN) as (NK1 & NM16 & NIMG & NTOP & NBK & NRNG).
    destruct (BLK _ (or_introl eq_refl)) as ((body & BODY) & NRNG' & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in BODY, NRNG'.
    rewrite Z.mul_1_r in BODY.
    unfold ATOP_MAX, ATOP_MIN in *.
    rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)) in NK1, NTOP, NBK, NRNG, NRNG'.
    rewrite Z.mul_1_r in NK1, NTOP, NBK, NRNG, NRNG'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in NIMG.
                                       
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HA2) as ND.
    assert (NIN : ~ In (HB p A (req_zc (2 ^ wbits) 1)) LB) by (cbn [app] in ND; inversion ND; assumption).
    assert (DJN : forall b', In b' LB ->
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b' + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size b' <= A
               \/ A + (2 ^ wbits) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr b').
    { intros b' Hb'. assert (NE : HB p A (req_zc (2 ^ wbits) 1) <> b') by (intros E; apply NIN; rewrite E; exact Hb').
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HA2 INN
                    (in_or_app _ _ _ (or_intror Hb')) NE) as D.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in D.
      rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r in D. lia. }
    pose proof (DJN _ INS) as DJS.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJS.
                                                                      
    apply hideU_intro in DJS. apply hideU_intro in G8. apply hideU_intro in G13. apply hideU_intro in WS.
    apply hideU_intro in CPL. apply hideU_intro in NBK.
                                
    apply (UWZW RNG' F fc sp lo pv S _ m2 e copy wbits wsize whave wnext A
             (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7 x20 x24 x25 x26 x27 t3 t4 t5 t6
             GEO FPU2 ltac:(lia) SC2 SZS2).
    intros m3 c1 MU3 WM3 SC3 SZS3.
    assert (E23 : forall a, 0 <= a < 2 ^ 64 -> ~ (S + 88 <= a < S + 96) -> eqonU m2 m3 a).
    { intros a Ha Hn. eapply munch_eqonU; [exact MU3| exact WM3| exact Ha|]. cbn [outside]. split; [lia| exact I]. }
    assert (ST3 : stk psegs m3 lo (sp - 112)) by (eapply stk_eqonU; [exact ST2| intros a Ha; apply E23; lia]).
    assert (MI3 : mem_inv psegs m3) by (eapply mem_inv_munch1U; [exact MI2| exact MU3| lia]).
    assert (RT3 : rt_cellsA m3) by exact (A_updwinF.rt_cellsA_munch _ _ _ _ RT2 MU3 ltac:(lia)).
    assert (SSZ3 : stk_shz0 psegs m3 (sp - 112) 4096).
    { unfold stk_shz0, shz0 in *. eapply u8ro_eqonU; [exact SSZ2|]. rewrite repeat_length. intros a Ha.
      destruct (ESH a Ha) as (Ha0 & Ha1 & Ha2 & Hc). apply E23; [exact Ha0|].
      unfold amem_rng in G11. unfold SHB, HIGHMEM_LO in G11, Ha1, Ha2. lia. }
    assert (FR3 : uwA_frame sp m3 junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27).
    { unfold uwA_frame in *. eapply rw_cells_eqonU; [exact FR2|]. intros a Ha.
      cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha. apply E23; lia. }
    assert (WB3 : rw_cells psegs m3 A [CB (Z.to_nat (2 ^ wbits)) body]).
    { eapply rw_cells_eqonU; [exact BODY|]. intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      rewrite ?Nat.add_0_r in Ha. rewrite Z2Nat.id in Ha by lia. unfold hideU in DJS. apply E23; lia. }
    assert (SHW3 : shz0 psegs m3 A (2 ^ wbits)).
    { assert (A32 : A mod 8 = 0) by (clear - NM16; Z.div_mod_to_equations; lia).
      pose proof (shz0_blkU _ _ _ _ _ _ _ _ A (2 ^ wbits) HA2 INN ltac:(lia)
                    ltac:(rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia) A32 WM8 ltac:(lia)) as SH2.
      unfold shz0 in SH2 |- *. eapply u8ro_eqonU; [exact SH2|]. rewrite repeat_length. intros a Ha.
      assert (Hr : SHB <= a < HIGHMEM_LO).
      { clear - Ha NIMG NTOP AH WSZ. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
        change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
        unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
      apply E23; [unfold SHB, HIGHMEM_LO in Hr; lia|].
      clear - Hr G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
    assert (AW3 : asan_win m3 A (2 ^ wbits)).
    { eapply A_uwbodyF.asan_win_wmono; [| exact WM3].
      eapply (asan_win_blkU _ _ _ _ _ _ _ _ A (2 ^ wbits) HA2 INN); [lia| rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia| lia]. }
    assert (WSR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG' A (2 ^ wbits))
      by (eapply (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ p A (req_zc (2 ^ wbits) 1) A (2 ^ wbits) HA2 INN);
          [lia| rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia| lia]).
    assert (RW3 : rng RNG' A (2 ^ wbits)) by (eapply ExecF.rng_sub'; [exact NRNG'| lia]).
                                                                                      
    assert (CPB : 0 < copy -> exists bC, In bC LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bC <= e - copy
                                         /\ e <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bC
                                                 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bC
                                         /\ (e <= S + 68 \/ S + 96 <= e - copy)).
    { intros Hc. destruct (CPF Hc) as ([(pC & AC & kC & INC & C1 & C2) | ((cF & AF & kF & INF & FC1 & FC2 & _ & _) & _)] & C3).
      - exists (HB pC AC kC). cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        split; [exact INC|]. split; [lia|]. split; [lia| exact C3].
      - exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake cF) AF kF).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
        split; [exact INF|]. split; [lia|]. split; [lia| exact C3]. }
    assert (BY3 : bytes_at psegs m3 (e - copy) dcb).
    { eapply bytes_at_eqonU; [exact BYC|]. intros a Ha. rewrite LC in Ha.
      destruct (CPB ltac:(lia)) as (bC & INC & C1 & C2 & C3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INC)
        as (CIMG & _ & CTOP).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in CIMG.
      refine (proj1 (eqonU_trans m m2 m3 a (eqonU_trans m m1 m2 a _ _) _)).
      - unfold hideU in CPL. apply E01; lia.
      - apply E12; [lia| right; right; left; exists bC; split; [exact INC| lia]|].
        intros HX. apply zcXA_imgU in HX. lia.
      - apply E23; lia. }
                                                                                                                  
                                                          
    assert (PZC : 0 < copy -> 0 < e - copy).
    { intros Hc. destruct (CPB Hc) as (bC & INC & C1 & C2 & C3).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INC)
        as (CIMG & _ & CTOP).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in CIMG. lia. } apply (UWF MC RNG' F fc sp lo pv S _ m3 e copy wbits wsize whave wnext A body dcb junk
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             (Z_to_bv 64 A_UW_RA_ZA) x3 (Z_to_bv 64 RATP_A) t0 t1 t2 (Z_to_bv 64 1) (Z_to_bv 64 A) c1 a2 a3 a4 a5 a6 a7 x20 x24
             x25 x26 x27 t3 t4 t5 t6
             GEO FPU2 ST3 MI3 RT3 SSZ3 FR3 SC3 SZS3 WB3 BY3 LC ltac:(lia) WS WH WN CP CE EB PZC ltac:(lia)
             ltac:(unfold SHB in *; lia)
             ltac:(clear - NBK WSZ; unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in NBK;
                   unfold amem_rng, SHB, HIGHMEM_LO; lia)
             ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; left; lia)
             ltac:(clear - DJS SA1 SA2; unfold hideU in DJS; lia)).
    - destruct (Z.eq_dec copy 0) as [C0|C0]; [left; exact C0| right].
      destruct (CPB ltac:(lia)) as (bC & INC & C1 & C2 & C3).
      destruct (DJN _ INC) as [D|D]; lia.
    - exact SHW3.
    - exact AW3.
    - exact RW3.
    - exact WSR.
    - exact CPL.
    - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP].
    - intros Hc. destruct (CPF Hc) as ([(pC & AC & kC & INC & C1 & C2) | FKS] & C3).
      2:{                                                                                                            
                                                                     
        destruct FKS as ((cF & AF & kF & INF & FC1 & FC2 & FA64 & FK64) & SHZm & AWm & WSm).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA INF)
          as (FIMG & _ & FTOP).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
          in FIMG, FTOP.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FIMG.
        assert (KSH : forall a, SHB <= a < HIGHMEM_LO ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB (sp - 112) a -> eqonU m m3 a).
        { intros a Ha Hcl. apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|].
          - apply E01; [unfold SHB, HIGHMEM_LO in Ha; lia|]. unfold HIGHMEM_LO in G4, Ha. lia.
          - apply E12; [unfold SHB, HIGHMEM_LO in Ha; lia| exact Hcl|].
            intros HX. apply zcXA_imgU in HX. unfold SHB in Ha. lia.
          - apply E23; [unfold SHB, HIGHMEM_LO in Ha; lia|]. clear - Ha G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
        split; [destruct AWm as (AMR & _); unfold amem_rng in *; lia|].
        split; [exact CPL|]. split; [exact C3|].
        split.
        { apply (ZcUwKitA.shz_keepZ m m3 (e - copy) copy ltac:(lia) Hc SHZm). intros a Ha.
          apply KSH; [exact (ZcUwKitA.sh_lowZ (e - copy) copy a ltac:(lia) Hc ltac:(lia) Ha)|].
          exact (ZcUwKitA.fk_sh_clientZ CI LB (sp - 112) cF AF kF (e - copy) copy a INF FC1 ltac:(lia) ltac:(lia) Hc Ha). }
        split.
        { apply (ZcUwKitA.asan_win_keep_fkZ m m3 CI LB (sp - 112) cF AF kF (e - copy) copy INF FA64 FK64 FC1 ltac:(lia) Hc
                   ltac:(lia) ltac:(lia) AWm). intros x Hx.
          apply KSH; [| exact (ZcUwKitA.fk_sh_client1Z CI LB (sp - 112) cF AF kF x INF Hx)].
          apply (ZcUwKitA.sh_lowZ x 1 (shadow_of x)); [lia | lia | lia |].
          rewrite ZcUwKitA.nshz_eqZ by lia. Z.to_euclidean_division_equations; lia. }
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP]|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng in *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact WSm]. }
      assert (INC2 : In (HB pC AC kC) ([HB p A (req_zc (2 ^ wbits) 1)] ++ LB)) by (apply in_or_app; right; exact INC).
      pose proof (blk_boundsU _ _ _ _ _ _ _ _ HA INC) as (CK1 & CM16 & CIMG & CTOP & CBK & CRNG).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in CBK, CIMG.
      split; [unfold amem_rng, SHB, HIGHMEM_LO; lia|]. split; [exact CPL|]. split; [exact C3|].
      split.
      { pose proof (shz_blkU _ _ _ _ _ _ _ _ (e - copy) copy HA2 INC2 C1 ltac:(lia) Hc) as SH2.
        destruct SH2 as (r & RL & SH2). exists r. split; [exact RL|].
        eapply u8ro_eqonU; [exact SH2|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
        intros a Ha.
        assert (Hr : SHB <= a < HIGHMEM_LO).
        { pose proof (nshz_pos (e - copy) copy ltac:(lia) Hc) as NP.
          rewrite Nat.add_1_r, Nat.succ_pred_pos in Ha by lia.
          clear - Ha C1 C2 CTOP AH CIMG Hc CE. unfold shadow_of, nshz in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia.
          change (2 ^ 3) with 8 in Ha. rewrite Z2Nat.id in Ha by (Z.div_mod_to_equations; lia).
          unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
        apply E23; [unfold SHB, HIGHMEM_LO in Hr; lia|].
        clear - Hr G11. unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
      split; [eapply A_uwbodyF.asan_win_wmono; [| exact WM3];
              eapply (asan_win_blkU _ _ _ _ _ _ _ _ (e - copy) copy HA2 INC2); lia|].
      split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.rng_fp_le; [exact LE| exact RCP]|].
      eapply (A_zallocA.win_shad_rng_blk AI _ _ _ _ _ pC AC kC (e - copy) copy HA2 INC2); lia.
    - intros m4 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 wh' wn' bs' UO MU4 WM4 MI4 RT4 ST4 SSZ4 SC4 WC4.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU4, SSZ4.
      assert (E34 : forall a, 0 <= a < 2 ^ 64 -> ~ (sp - 112 - 4096 <= a < sp - 104) ->
                    ~ (shadow_of (sp - 112 - 4096) <= a < shadow_of (sp - 112)) -> ~ (S + 68 <= a < S + 96) ->
                    ~ (A <= a < A + (2 ^ wbits)) -> eqonU m3 m4 a).
      { intros a Ha H1 H2 H3 H4. eapply munch_eqonU; [exact MU4| exact WM4| exact Ha|].
        cbn [outside]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia| exact I]. }
      split; [exact LE|].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m4, [(b, (p, req_zc (2 ^ wbits) 1))], [HB p A (req_zc (2 ^ wbits) 1)].
      split; [exact ED|].
      split.
      { assert (HA3 : AHEAPa L RNG' (psa_m s') ([HB p A (req_zc (2 ^ wbits) 1)] ++ LB) m3).
        { eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 [(S + 88, S + 96)] HA2 MU3 WM3).
          constructor; [| constructor]. right; left. exists (HB pS AS kS).
          cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
          split; [exact INS2| lia]. }
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m3 m4 _ HA3 MU4 WM4).
        - constructor; [| constructor; [| constructor; [| constructor; [| constructor]]]].
          + left. left. cbn [fst snd]. lia.
          + right; right. left. cbn [fst snd]. clear - G1 G3 ALO AL AH.
            unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF.
            rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
          + right; left. exists (HB pS AS kS).
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
            split; [exact INS2| lia].
          + right; left. exists (HB p A (req_zc (2 ^ wbits) 1)).
            cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size].
            split; [exact INN| rewrite (ZcHookA.zc_reqA (2 ^ wbits) 1 ltac:(lia) ltac:(lia) ltac:(lia)), Z.mul_1_r; lia]. }
      split; [exact SO2|].
      split.
      { eapply aef_cells_eqonU; [exact AEF2|]. intros a Ha. apply (eqonU_trans m2 m3 m4 a); [apply E23; lia|].
        apply E34; [lia| lia| clear - Ha G4; unfold HIGHMEM_LO in G4; unfold shadow_of, SHB; rewrite !Z.shiftr_div_pow2 by lia;
                                change (2 ^ 3) with 8;
                                Z.div_mod_to_equations; lia| lia| lia]. }
      split; [exact MI4|]. split; [exact RT4|]. split; [exact ST4|]. split; [exact SSZ4|].
      split.
      {                                                                                       
        destruct ERR2 as (errv & ERRm2). exists errv. eapply rw_cells_eqonU; [exact ERRm2|]. intros a Ha.
        cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Ha.
        apply (eqonU_trans m2 m3 m4 a); [apply E23; lia|].
        apply E34; [lia| lia| clear - Ha EIMG G4; unfold HIGHMEM_LO in G4; unfold shadow_of, SHB;
                                rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                Z.div_mod_to_equations; lia| lia| lia]. }
      split.
      { intros a Ha Hc Hx Hs Hsh. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in Hsh.
        assert (NSTK : ~ (sp - 112 - 4096 <= a < sp)).
        { eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | right; lia].
          intros b' Hb'. left.
          pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HA Hb') as (_ & _ & B3).
          lia. }
        assert (NWIN : ~ (A <= a < A + (2 ^ wbits))).
        { eapply (client_notinU _ _ _ _ _ _ _ _ _ HA Hc); [lia| unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI; lia
                                                        | | clear - NBK WSZ;
                                                          unfold hideU, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
                                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
                                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in NBK;
                                                          unfold SHB, HIGHMEM_LO; lia].
          intros b' Hb'. destruct (DJN b' Hb'); [left| right]; lia. }
        apply (eqonU_trans m m3 m4 a); [apply (eqonU_trans m m2 m3 a); [apply (eqonU_trans m m1 m2 a)|]|].
        - apply E01; [exact Ha| lia].
        - apply E12; [exact Ha| exact (client_monoU LB sp (sp - 112) a ltac:(lia) Hc)| exact Hx].
        - apply E23; [exact Ha| lia].
        - apply E34; [exact Ha| lia| | exact Hs| exact NWIN].
          intros Hr. apply Hsh. split; [lia|]. clear - Hr G3 G4. unfold HIGHMEM_LO in G4.
          unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          unfold shadow_of in Hr. rewrite !Z.shiftr_div_pow2 in Hr by lia. change (2 ^ 3) with 8 in Hr.
          Z.div_mod_to_equations. lia. }
      split; [exact Eb|].
      exists p, A, wh', wn', body, bs'.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact UO|]. split; [reflexivity|].
      split; [exact SC4|].
      exact WC4.
  Qed.

End UwHookZ.

                                                                                                                      
Definition uw_hook_okZA {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT} (AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface)
    (RESV : list (Z * Z)) (garb : Z -> Z -> Z) :=
  uw_hookZA AI RESV garb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinFW.auwA_enter0_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinFW.auwA_za0_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinFW.auwA_zaW_ok
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwFromWinF.auwA_from_win_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookAW.zc_zalloc_hookA_ok AI RESV garb).
