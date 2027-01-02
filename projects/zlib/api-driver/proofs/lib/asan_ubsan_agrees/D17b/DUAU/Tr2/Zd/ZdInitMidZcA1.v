                                                                                                                   
                                                                                                                                                                                                                       
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                           
                                                                                                        
                                                                                             
                                                                                                        
                                                                                                                                                                                              
                                                                                                              
                                                                                                               
                                                                                                        
                                                                                                           
                                                               
                                                                                                                                                                
                                                                                                                 
                                                                                                                        
                                                                                                                        
                                                                                    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2 DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitHookZcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidZcA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkZcA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitFailZcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitPostZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitHookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.             
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ab_addr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr.
#[local] Abbreviation ab_size := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).

                                               
Definition oclA (o : og) (n : nat) : list (Z * list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell) :=
  match o with Some (_, A, b) => [(A, [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n b])] | None => [] end.

Lemma ocl_entryA : forall (m : mem) (LH : list ablock) SP (o : og) n,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.obodyA m o n ->
  (forall p A b, o = Some (p, A, b) -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (p, A, Z.of_nat n)) LH) ->
  Forall (fun c => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (fst c) (snd c)
                   /\ ((exists blk, In blk LH /\ ab_addr blk <= fst c
                                    /\ fst c + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (snd c)) <= ab_addr blk + ab_size blk)
                       \/ (SP <= fst c /\ fst c + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size (snd c)) <= 2^47))) (oclA o n).
Proof.
  intros m LH SP [[[p A] b]|] n OB IN; cbn [oclA]; [| constructor].
  destruct OB as [RW _]. constructor; [| constructor]. cbn [fst snd]. split; [exact RW|].
  left. exists (to_ablock (p, A, Z.of_nat n)). split; [exact (IN p A b eq_refl)|].
  cbn [cells_size csize]. cbn. lia.
Qed.

Lemma ocl_backA : forall (m m' : mem) (o : og) n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.obodyA m o n ->
  Forall (fun c => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (fst c) (snd c)) (oclA o n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.obodyA m' o n.
Proof.
  intros m m' [[[p A] b]|] n OB F; cbn [oclA] in F; [| exact I].
  destruct OB as [_ LN]. apply Forall_cons_iff in F as [RW _]. exact (conj RW LN).
Qed.

Section AfterB.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).
                                                                                   
  Hypothesis HFKB : forall L RNG st LB (m : mem) c F n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake c) F n) LB ->
    F mod 64 = 0 /\ n mod 64 = 0.

  Theorem after_bA {jz0 jz1 : list byte} : forall (L : alayout) (RNG0 RNG4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps4 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m4 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (p0 : aptrA) (A0 : Z) (ow op oh : og) (body : list byte) (bz : ablock)
      (y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31 : word),
                                                                                              
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad level OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED wb ml strat = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA ow ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA op ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.isnoneA oh ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d < 2^32 -> Forall (fun b => 0 <= b < 256) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d) ->
                                                              
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_fp RNG4 sp pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sgeo sp lo pv (A0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sfp RNG4 (A0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.hook_ciZ CI ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; r] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcStmtA.ZC_DMALLOCS ->
    In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
    Forall (fun r => In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; r]
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_FREE_RAS ->
    In bz (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bz ->
                                                                     
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitMidZcA0.midA AI L RNG0 RNG4 ps0 ps4 LB LBL FK
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.onlA oh (HSx ml * 2) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.onlA op (WSx wb * 2) ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.onlA ow (WSx wb * 2)
       ++ [(p0, A0, 1 * 5968)]) m m4 sp lo pv ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.aefE m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_bframe sp (A0) strat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) pv m4 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jz0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 (A0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcalloc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 jz1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (A0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s4 body pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA ow) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA op) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.ovalA oh)) ->
    length body = 5968%nat ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.init_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) 172 0 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.init_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) 5928 0 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m4 (A0) 5968 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.obodyA m4 ow (Z.to_nat (WSx wb * 2)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.obodyA m4 op (Z.to_nat (WSx wb * 2)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.obodyA m4 oh (Z.to_nat (HSx ml * 2)) ->
                                                  
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG0 m pv 112 ->
    (forall ds zr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat = (Some ds, zr) ->
                   forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (wb + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.WB_BIAS) ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG4
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP ((OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelHzU.zev_of_r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.req_zc) (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))
                                     (LBSx ml) 4
                  :: (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd (BITx d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                      then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                           ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                           ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))]
                      else [])))
             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml
                                                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.onbA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) (HSx ml * 2)
                       ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.onbA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) (WSx wb * 2)
                       ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.onbA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) (WSx wb * 2)
                       ++ [(Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d), (p0, 1 * 5968))] ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps4
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitPostZcA.d2z_post0A AI ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK
         lo pv m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.A_DI_RA_B) (wz (sp - 176)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz (pv + 48)) y9 y10 (wz (LBSx ml))
               (wz 4)
               y13 y14 y15 y16 y17
               (wz (A0)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 5896))) y20 y21 (wz (A0 + 112))
               (wz (A0 + 5888)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 120))) (wz (A0 + 5896)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 48))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHookA.A_ZCALLOC) fc None m4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG4 d ps0 ps4 LB LBL FK m m4 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat p0 A0 ow op oh body bz y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y20 y21 y28 y29 y30 y31
      DB B0 B1 B2 B3 AN0 AN1 IDS LREL SCH CFGd GEO FP SGEO SFP LOA LOH LOS SPT FRM0 FSTK FIMGS RV HCI U2 U1 TRS
      IZ Z1 Z2 MID AEF4 FR4 ZS0 ZSW ZS88 DS4 LEN0 SS0 MT0 SHS4 OBW OBP OBH SLE DHO.
    unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibZcA.tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    pose proof SGEO as (S0 & S8 & SAM & SST & SPV & SIH).
    set (n := d_alloc_n d) in *.
    set (WS := WSx wb) in *. set (HS := HSx ml) in *. set (LBS := LBSx ml) in *.
    destruct (A_dikitF.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    assert (WSR : 512 <= WS <= 2 ^ 15).
    { unfold WS. rewrite Z.shiftl_1_l. assert (9 <= Deflate.di_wb9 wb <= 15)
        by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
      split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia. }
    assert (HSR : 256 <= HS <= 2 ^ 16)
      by (unfold HS; rewrite Z.shiftl_1_l; split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia).
    assert (LBR : 128 <= LBS <= 2 ^ 15)
      by (unfold LBS; rewrite Z.shiftl_1_l; split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (A0 + 5968 <= lo \/ sp <= A0)) in SST.
    change (id (pv + 112 <= A0 \/ A0 + 5968 <= pv)) in SPV.
    pose proof MID as (HP4 & SO4 & LE4 & MI4 & RT4 & ST4 & SZ4 & CFG4 & SHE4 & SHZ4 & KEEP4).
    set (NL4 := ZdInitLibZcA.onlA oh (HS * 2) ++ ZdInitLibZcA.onlA op (WS * 2) ++ ZdInitLibZcA.onlA ow (WS * 2)
                ++ [(p0, A0, 1 * 5968)]) in *.
    set (LH4 := map to_ablock (NL4 ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NL4 ++ LB ++ LBL) -> In (to_ablock b) LH4)
      by (intros b Hb; unfold LH4; apply in_or_app; left; apply in_map; exact Hb).
    assert (INS : In (p0, A0, 1 * 5968) NL4)
      by (unfold NL4; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
                                                         
    unfold A_diStmt.adiA_bframe, A_diStmt.adiA_frame in FR4.
    match type of FR4 with rw_cells _ _ _ ?FC =>
      pose (CL := [(sp - 176, FC); (pv, [CB 48 jz0]);
                   (pv + 48, A_diStmt.adi_strm 0 (A0) AddrAU.f_zcalloc AddrAU.f_zcfree 0);
                   (pv + 88, [CB 24 jz1]);
                   (A0, A_diStmt.adi_s4 body pv (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (ZdInitLibZcA.ovalA ow)
                                (ZdInitLibZcA.ovalA op) (ZdInitLibZcA.ovalA oh))]
                  ++ oclA ow (Z.to_nat (WS * 2)) ++ oclA op (Z.to_nat (WS * 2)) ++ oclA oh (Z.to_nat (HS * 2))) end.
    assert (FCL : Forall (fun c => rw_cells psegs m4 (fst c) (snd c)
                                   /\ ((exists blk, In blk LH4 /\ ab_addr blk <= fst c
                                                    /\ fst c + Z.of_nat (cells_size (snd c)) <= ab_addr blk + ab_size blk)
                                       \/ (sp - 176 <= fst c /\ fst c + Z.of_nat (cells_size (snd c)) <= 2^47))) CL).
    { unfold CL. apply Forall_app. split.
      - assert (BZ : In bz LH4) by exact (ZdInitMidZcA0.in_bzA NL4 LB LBL FK bz IZ).
        apply Forall_cons; [split; [exact FR4| right; cbn; lia]|].
        apply Forall_cons; [split; [exact ZS0| left; exists bz; split; [exact BZ| cbn; lia]]|].
        apply Forall_cons; [split; [exact ZSW| left; exists bz; split; [exact BZ| cbn; lia]]|].
        apply Forall_cons; [split; [exact ZS88| left; exists bz; split; [exact BZ| cbn; lia]]|].
        apply Forall_cons; [| apply Forall_nil]. split; [exact DS4|]. left.
        exists (to_ablock (p0, A0, 1 * 5968)). split; [apply INL; apply in_or_app; left; exact INS|].
        cbn [fst snd]. rewrite (ZdInitLibZcA.adi_s4_sizeA body). cbn. lia.
      - apply Forall_app. split; [| apply Forall_app; split].
        + apply ocl_entryA; [exact OBW|]. intros p A b E. rewrite Z2Nat.id by lia. apply INL. apply in_or_app; left.
          unfold NL4. rewrite E. apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; left; reflexivity.
        + apply ocl_entryA; [exact OBP|]. intros p A b E. rewrite Z2Nat.id by lia. apply INL. apply in_or_app; left.
          unfold NL4. rewrite E. apply in_or_app; right; apply in_or_app; left; left; reflexivity.
        + apply ocl_entryA; [exact OBH|]. intros p A b E. rewrite Z2Nat.id by lia. apply INL. apply in_or_app; left.
          unfold NL4. rewrite E. apply in_or_app; left; left; reflexivity. }
    set (D4 := sd_blocks d (ZdInitLibZcA.onbA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) (HS * 2)
                            ++ ZdInitLibZcA.onbA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) (WS * 2)
                            ++ ZdInitLibZcA.onbA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) (WS * 2)
                            ++ [(Z.to_N n, (p0, 1 * 5968))] ++ d_blocks d)).
                                                                                 
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP4
                  (ZdInitMidZcA0.in_bzA NL4 LB LBL FK bz IZ)) as (_ & _ & BZA).
    assert (PVL : pv + 112 <= lo) by lia.
    eapply (ZdInitHookZcA1.hook_stepZ AI RESV (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) L RNG4 D4 ps4 LH4 m4) with (CL := CL)
      (SH := [(A0, 5968)]).
    - exact HP4.
    - exact RV.
    - exact HCI.
    - exact MI4.
    - exact ST4.
    - exact LOA.
    - unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK. lia.
    - clear - SP16. Z.div_mod_to_equations. lia.
    - lia.
    - exact U2.
    - exact U1.
    - exact (proj2 (proj2 (proj2 (proj2 ZdInitHookZcA1.di_ras_inZ)))).
    - rewrite unsigned_lit by (unfold amem_rng, SHB, HIGHMEM_LO in PVR; lia). lia.
    - lia.
    - exact RT4.
    - exact AEF4.
    - exact SCH.
    - rewrite TK4. lia.
    - exact CFGd.
    - lia.
    - lia.
    - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX. lia.
    - lia.
    - exact (ITreeAU2.rng_fp_le _ _ _ _ LE4 FSTK).
    - exact (proj1 FP).
    - exact FCL.
    - apply Forall_cons; [| apply Forall_nil]. cbn [fst snd].
      split; [exact SHS4|].
      split; [exists (to_ablock (p0, A0, 1 * 5968)); split; [apply (INL (p0, A0, 1 * 5968)); apply in_or_app; left; exact INS
                                                            | cbn; lia]|].
      split; [lia| lia].
    -                                        
      intros ob ps5 RNG5 m5 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 BOB LE45 HP5 SO5 OBB AEF5 MI5 ST5 RT5 HPR FCL5 FSH5.
      assert (B4 : BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) = ZdInitLibZcA.isnoneA ob) by (rewrite BOB; reflexivity).
      pose proof (ZdInitMidZcA0.inv_hookA AI L RNG0 RNG4 RNG5 ps0 ps4 ps5 LB LBL FK NL4
                    (ZdInitLibZcA.onlA ob ((LBS * 4))) m m4 m5 sp lo pv bz MID HP5 SO5 LE45 MI5 RT5 ST5 HPR IZ Z1 Z2
                    PV8 ltac:(lia) LOA ltac:(lia) SP47 SP16) as MID5.
      destruct MID5 as (HP5' & SO5' & LE5 & _ & _ & _ & SZ5 & CFG5 & SHE5 & SHZ5 & KEEP5).
      unfold CL in FCL5. apply Forall_app in FCL5 as [FCa FCb].
      apply Forall_cons_iff in FCa as [FR5 FCa]. apply Forall_cons_iff in FCa as [ZS0_5 FCa].
      apply Forall_cons_iff in FCa as [ZSW5 FCa]. apply Forall_cons_iff in FCa as [ZS88_5 FCa].
      apply Forall_cons_iff in FCa as [DS5 _].
      apply Forall_app in FCb as [FW FCb]. apply Forall_app in FCb as [FP' FH].
      pose proof (ocl_backA m4 m5 ow _ OBW FW) as OBW5. pose proof (ocl_backA m4 m5 op _ OBP FP') as OBP5.
      pose proof (ocl_backA m4 m5 oh _ OBH FH) as OBH5.
      apply Forall_cons_iff in FSH5 as [SHS5 _]. cbn [fst snd] in FR5, ZS0_5, ZSW5, ZS88_5, DS5, SHS5.
      assert (FP5 : A_diStmt.adiA_fp RNG5 sp pv).
      { destruct FP as (F1 & F2 & F3 & F4).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE45 F1) (conj (ITreeAU2.rng_fp_le _ _ _ _ LE45 F2)
                 (conj (ITreeAU2.rng_fp_le _ _ _ _ LE45 F3) (ITreeAU2.rng_fp_le _ _ _ _ LE45 F4)))). }
      assert (SFP5 : A_diStmt.adiA_sfp RNG5 (A0)).
      { destruct SFP as (F1 & F2).
        exact (conj (ITreeAU2.rng_fp_le _ _ _ _ LE45 F1) (ITreeAU2.rng_fp_le _ _ _ _ LE45 F2)). }
      assert (ED : sd_blocks D4 (ZdInitLibZcA.onbA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) ((LBS * 4)) ++ d_blocks D4)
                   = sd_blocks d (ZdInitLibZcA.nb5A ow op oh ob n p0 (WS * 2) (HS * 2) (LBS * 4)
                                  ++ d_blocks d)).
      { unfold D4. rewrite ZdEndA4.d_blocks_sdA, ZdEndA4.sd_blocks_sdA. unfold ZdInitLibZcA.nb5A. rewrite <- !app_assoc.
        reflexivity. }
      rewrite ED. clear ED.
      rewrite (ret_pc_even A_diStmt.A_DI_RA_B) by (unfold A_diStmt.A_DI_RA_B; lia).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd (BITx d) n) eqn:AD.
      +                                          
        assert (ANY : (ZdInitLibZcA.isnoneA ow || ZdInitLibZcA.isnoneA op || ZdInitLibZcA.isnoneA oh
                       || ZdInitLibZcA.isnoneA ob)%bool = true)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd in AD; rewrite B1, B2, B3, B4 in AD; exact AD).
        exact (ZdInitFailZcA1.fail_tailA AI RESV L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 FR fc lo sp pv level wb ml strat p0 A0 ow op oh ob body bz (wz A_diStmt.A_DI_RA_B) u0 u1 u2
                 (wz (pv + 48)) y9 b1 b2 b3 b4 b5 b6 b7 y20 y21 u3 u4 u5 u6
                 DB B0 B1 B2 B3 B4 ANY AN0 AN1 IDS LREL GEO FP5 SGEO SFP5 LOA LOH LOS SPT FRM0 FSTK FIMGS LE5 TRS HCI IZ
                 Z1 Z2 SO5' HP5' AEF5 MI5 RT5 ST5 SZ5 FR5 ZSW5 SHZ5 (ZdInitLibZcA.strm_wr_atZ m5 pv _ _ _ _ _ _ _ ZS0_5 ZSW5 ZS88_5)
                 DS5 SHS5 SHE5 KEEP5).
      +                                         
        assert (ALL : ZdInitLibZcA.isnoneA ow = false /\ ZdInitLibZcA.isnoneA op = false /\ ZdInitLibZcA.isnoneA oh = false
                      /\ ZdInitLibZcA.isnoneA ob = false).
        { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd in AD. rewrite B1, B2, B3, B4 in AD.
          destruct (ZdInitLibZcA.isnoneA ow), (ZdInitLibZcA.isnoneA op), (ZdInitLibZcA.isnoneA oh), (ZdInitLibZcA.isnoneA ob);
            cbn in AD; try discriminate AD; repeat split. }
        destruct ALL as (NW & NP & NH & NB).
        destruct ow as [[[pW AW] bW]|]; [| discriminate NW].
        destruct op as [[[pP AP] bP]|]; [| discriminate NP].
        destruct oh as [[[pH AH] bH]|]; [| discriminate NH].
        destruct ob as [[[pB AB] bB]|]; [| discriminate NB].
        destruct OBW5 as [CW LW]. destruct OBP5 as [CP LP]. destruct OBH5 as [CH LH]. destruct OBB as [CB LB'].
        exact (ZdInitOkZcA3.ok_tailA AI RESV HFKB L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 FR fc lo sp pv level wb ml strat p0 pW pP pH pB A0 AW AP AH AB body bW bP bH bB bz
                 (wz A_diStmt.A_DI_RA_B) u0 u1 u2 (wz (pv + 48)) y9 b1 b2 b3 b4 b5 b6 b7 y20 y21 (wz (shadow_of (pv + 48))) u3
                 u4 u5 u6
                 DB B0 B1 B2 B3 B4 AN0 AN1 IDS LREL GEO FP5 SGEO SFP5 LOA LOH LOS SPT FRM0 FSTK FIMGS LE5 IZ Z1 Z2
                 SO5' HP5' AEF5 MI5 RT5 ST5 SZ5 FR5 ZS0_5 ZSW5 ZS88_5 SHZ5 DS5 LEN0 SS0 MT0 SHS5 CW LW CP LP CH LH CB LB' CFG5
                 KEEP5 SLE DHO).
  Qed.
End AfterB.
