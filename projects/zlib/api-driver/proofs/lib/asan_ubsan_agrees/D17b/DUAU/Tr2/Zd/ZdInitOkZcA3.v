                                                                                                                   
                                                                                                                                                                                                                     
                                                                                                                   
                        
                                                                                                                                                                                                                     
                                                                                                                  
                                                                                                              
                                                                                                                   
                                                                                                                   
                                                                                                              
                                                                                                                    
                                                                                                             
                                                                                                    
                                                                                                                   
                                                                                                                  
                                                                                                                  
                                                                                                                   
                                                                                                                        
                                                                                                                    
                                   
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate DeflInitLib DeflateApi2 DeflateLz Trees.
Import -(notations) ZIface DeflateState DeflateLz Trees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHookA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtIA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelHzU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_ksiteA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_di5F. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_d2wStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRsA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkZcA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitOkA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitPostZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitSliceZcA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitMidZcA0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRepZcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitOkU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitCellU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqInitU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdReset2U. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdResetU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffInitU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiPostU.                                                    
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.             
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.prune_arith_ctx; LiaFastL.lia_old.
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
Local Notation wz z := (Z_to_bv 64 z).
Local Notation WSx wb := (Z.shiftl 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb)).
Local Notation HSx ml := (Z.shiftl 1 (ml + 7)).
Local Notation LBSx ml := (Z.shiftl 1 (ml + 6)).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).
                                                                          
Local Notation NB5 d ml wb pB pH pP pW p0 :=
  [(Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)), (pB, LBSx ml * 4));
   (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)), (pH, HSx ml * 2));
   (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)), (pP, WSx wb * 2));
   (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)), (pW, WSx wb * 2));
   (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d), (p0, 1 * 5968))].
Local Notation NL5 ml wb pB pH pP pW p0 AB AH AP AW A0 :=
  [(pB, AB, LBSx ml * 4); (pH, AH, HSx ml * 2); (pP, AP, WSx wb * 2); (pW, AW, WSx wb * 2);
   (p0, A0, 1 * 5968)].

Lemma tk_valsA : forall n, 0 <= n -> n + 5 < 2^31 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n = n + 1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n = n + 2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n = n + 3 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n = n + 4
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n = n + 5.
Proof.
  intros n H0 H1. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1.
  assert (M : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x)
    by (intros x Hx; unfold DslBytes.m32, DslBytes.ones32; change 4294967295 with (Z.ones 32);
        rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite (M (n + 1)) by lia. rewrite (M (n + 1 + 1)) by lia. rewrite (M (n + 1 + 1 + 1)) by lia.
  rewrite (M (n + 1 + 1 + 1 + 1)) by lia. rewrite (M (n + 1 + 1 + 1 + 1 + 1)) by lia. lia.
Qed.

                                             
Lemma wr_at_join3 : forall (m : mem) a n1 n2 n3, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a n1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (a + n1) n2 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (a + n1 + n2) n3 -> 0 <= n1 -> 0 <= n2 -> 0 <= n3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wr_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a (n1 + n2 + n3).
Proof.
  intros m a n1 n2 n3 (A0 & A1 & A) (B0 & B1 & B) (C0 & C1 & C) N1 N2 N3.
  split; [lia|]. split; [lia|]. intros i Hi.
  destruct (Z_lt_le_dec i n1) as [I1|I1]; [apply A; lia|].
  destruct (Z_lt_le_dec i (n1 + n2)) as [I2|I2].
  - replace (a + i) with (a + n1 + (i - n1)) by lia. apply B. lia.
  - replace (a + i) with (a + n1 + n2 + (i - n1 - n2)) by lia. apply C. lia.
Qed.

Section OkTail.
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

  Theorem ok_tailA {jz0 jz1 : list byte} : forall (L : alayout) (RNG0 RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m5 : mem) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv level wb ml strat : Z) (p0 pW pP pH pB : aptrA) (A0 AW AP AH AB : Z) (body bW bP bH bB : list byte)
      (bz : ablock) (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y27 y28 y29 y30 y31 : word),
                                                     
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_bad level OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.Z_DEFLATED wb ml strat = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = false ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_TICKS < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
                                           
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_geo sp lo pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_fp RNG5 sp pv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sgeo sp lo pv (A0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_sfp RNG5 (A0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_LO_A <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ITreeAU2.fp_le RNG0 RNG5 ->
    In bz (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock LB ++ FK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bz ->
                                                  
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so ps0 ->
    AHEAPa L RNG5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m ps5) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (NL5 ml wb pB pH pP pW p0 AB AH AP AW A0 ++ LB ++ LBL) ++ FK) m5 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibZcA.aefE m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m5 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 lo (sp - 176) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_d2wStmt.D2W_STACK_A ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adiA_bframe sp (A0) strat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) pv m5 ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 48 jz0] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 48) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_strm 0 (A0) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcalloc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_zcfree 0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 24 jz1] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.adi_s4 body pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml (AW) (AP)
                                   (AH)) ->
    length body = 5968%nat ->
                                                                                                                
                                                                             
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.init_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) 172 0 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.init_u32 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) 5928 0 = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0) 5968 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AW) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (WSx wb * 2)) bW] -> length bW = Z.to_nat (WSx wb * 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AP) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (WSx wb * 2)) bP] -> length bP = Z.to_nat (WSx wb * 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AH) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (HSx ml * 2)) bH] -> length bH = Z.to_nat (HSx ml * 2) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (AB) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (LBSx ml * 4)) bB] -> length bB = Z.to_nat (LBSx ml * 4) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_configuration_table 160 ->
    (forall a, 0 <= a < 2^64 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) sp a ->
       ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcHkStmtA.d2zX pv a ->
       m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) <> None)) ->
                                                  
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.slice_okA RNG0 m pv 112 ->
                                                                                                                   
    (forall ds zr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level) strat = (Some ds, zr) ->
                   forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtInvU.def_hdr_ok t (wb + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.WB_BIAS) ds) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP []) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                                      (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d)
                                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.cs_init (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.mkZCall [] 0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)
                                                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wrap wb) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_wb9 wb) ml (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Deflate.di_level level)
                                                  strat)))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (NB5 d ml wb pB pH pP pW p0 ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitPostZcA.d2z_post0A AI ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK
         lo pv m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 176)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 y8 y9 (wz (AB)) y11 y12 y13 y14 y15 y16 y17
               (wz (A0)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 5896))) y20 y21 (wz (A0 + 112))
               (wz (A0 + 5888)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 120))) (wz (A0 + 5896)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y27
               y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_diStmt.A_DI_RA_B) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv level wb ml
      strat p0 pW pP pH pB A0 AW AP AH AB body bW bP bH bB bz y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y20 y21 y27 y28 y29
      y30 y31 DB B0 B1 B2 B3 B4 AN0 AN1 IDS LREL GEO FP SGEO SFP LOA LOH LOS SPT FRM0 FSTK FIMGS LE5 IZ Z1 Z2
      SO5 HP5 AEF5 MI5 RT5 ST5 SZ5 FR5 ZS0 ZSW ZS88 SHZ5 DS5 LEN0 SS0 MT0 SHS5 CW LW CP LP CH LH CB LB' CFG5 KEEP5 SLE DHO.
    unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A, A_d2wStmt.D2W_LO_A,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP5)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (tk_valsA (d_alloc_n d) AN0 ltac:(lia)) as (TK1 & TK2 & TK3 & TK4 & TK5).
    destruct (A_dikitF.adi_ok_facts level wb ml strat DB) as (MLR & STR & LVR & DWR & WBL & _).
    assert (WRR : 0 <= Deflate.di_wrap wb <= 2)
      by (unfold Deflate.di_wrap; destruct (wb <? 0); [|destruct (15 <? wb)]; lia).
    assert (WB9 : 9 <= Deflate.di_wb9 wb <= 15)
      by (unfold Deflate.di_wb9; destruct (Z.eqb_spec (Deflate.di_wb wb) 8); lia).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & LOI).
    pose proof SGEO as (S0 & S8 & SAM & SST & SPV & SIH).
    set (n := d_alloc_n d) in *.
    set (WS := WSx wb) in *. set (HS := HSx ml) in *. set (LBS := LBSx ml) in *.
    assert (WSR : 512 <= WS <= 2 ^ 15)
      by (unfold WS; rewrite Z.shiftl_1_l; split; [change 512 with (2 ^ 9)|]; apply Z.pow_le_mono_r; lia).
    assert (HSR : 256 <= HS <= 2 ^ 16)
      by (unfold HS; rewrite Z.shiftl_1_l; split; [change 256 with (2 ^ 8)|]; apply Z.pow_le_mono_r; lia).
    assert (LBR : 128 <= LBS <= 2 ^ 15)
      by (unfold LBS; rewrite Z.shiftl_1_l; split; [change 128 with (2 ^ 7)|]; apply Z.pow_le_mono_r; lia).
                             
    set (LH0 := map to_ablock ([(pB, AB, LBS * 4); (pH, AH, HS * 2); (pP, AP, WS * 2);
                                (pW, AW, WS * 2); (p0, A0, 1 * 5968)] ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b ([(pB, AB, LBS * 4); (pH, AH, HS * 2); (pP, AP, WS * 2);
                                   (pW, AW, WS * 2); (p0, A0, 1 * 5968)] ++ LB ++ LBL) -> In (to_ablock b) LH0)
      by (intros b Hb; unfold LH0; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pB, AB, LBS * 4) HP5 (INL _ ltac:(left; reflexivity)))
      as (KB & _ & TB & MB & _ & _ & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pH, AH, HS * 2) HP5 (INL _ ltac:(right; left; reflexivity)))
      as (KH & _ & TH & MH & _ & _ & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pP, AP, WS * 2) HP5 (INL _ ltac:(right; right; left; reflexivity)))
      as (KP & _ & TP & MP & _ & _ & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pW, AW, WS * 2) HP5
                (INL _ ltac:(right; right; right; left; reflexivity))) as (KW & _ & TW' & MW & _ & _ & _).
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p0, A0, 1 * 5968) HP5
                (INL _ ltac:(right; right; right; right; left; reflexivity))) as (KS & _ & TS & MS & _ & _ & _).
    unfold ab3_addr, ab3_size in KB, TB, MB, KH, TH, MH, KP, TP, MP, KW, TW', MW, KS, TS, MS.
    cbn [fst snd] in KB, TB, MB, KH, TH, MH, KP, TP, MP, KW, TW', MW, KS, TS, MS.
                                                                                              
    assert (IB : forall A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A k -> AddrAU.img_hi <= A)
      by (intros A k X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X; lia).
    apply IB in KB, KH, KP, KW, KS. clear IB.
                                                                              
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (A0 + 5968 <= lo \/ sp <= A0)) in SST.
    change (id (pv + 112 <= A0 \/ A0 + 5968 <= pv)) in SPV.
                                                     
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP5) as NDH.
    unfold LH0 in NDH. rewrite !map_app in NDH. apply NoDup_app_remove_r in NDH.
    rewrite app_assoc in NDH. apply NoDup_app_remove_r in NDH. apply NoDup_app_remove_r in NDH.
    cbn [map] in NDH.
    assert (APS : Forall (fun bk => A0 + 5968 <= fst bk \/ fst bk + snd bk <= A0)
                    [(AW, WS * 2); (AP, WS * 2); (AH, HS * 2); (AB, LBS * 4)]).
    { apply (ZdInitOkZcA1.apart_oneA AI L RNG5 (psa_m ps5) LH0 m5 (to_ablock (p0, A0, 1 * 5968)) (A0) 5968
               (map to_ablock [(pW, AW, WS * 2); (pP, AP, WS * 2); (pH, AH, HS * 2); (pB, AB, LBS * 4)]));
        [exact HP5| apply INL; right; right; right; right; left; reflexivity
        | intros b' Hb'; apply in_map_iff in Hb' as (k & <- & Hk); apply INL; apply in_or_app; left;
          cbn [In] in Hk |- *; tauto| | cbn; lia| cbn; lia| lia|].
      - apply NoDup_rev in NDH. cbn [rev app] in NDH.
        apply NoDup_cons_iff in NDH as [NI _]. cbn [map In] in NI |- *. tauto.
      - cbn [map]. repeat apply Forall2_cons; try apply Forall2_nil;
          cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size fst snd]; lia. }
    apply Forall_cons_iff in APS as [APW APS]. apply Forall_cons_iff in APS as [APP APS].
    apply Forall_cons_iff in APS as [APH APS]. apply Forall_cons_iff in APS as [APB _].
    cbn [fst snd] in APW, APP, APH, APB.
    match type of APW with ?T => change (id T) in APW end. match type of APP with ?T => change (id T) in APP end.
    match type of APH with ?T => change (id T) in APH end. match type of APB with ?T => change (id T) in APB end.
                                                     
    cbn [replayD]. apply A_hookF.implMDA_ret_then. apply A_zallocA.implMDA_modify_ret.
                                                                                                                     
                                                                                                                       
                                           
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res. rewrite B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd. rewrite B1, B2, B3, B4, !Bool.orb_false_l.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.di_s5_ok G0 (BITx d) (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb)
               (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat B1 B2 B3 B4 WRR).
    cbv beta iota.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.di_res in DHO. rewrite B0 in DHO. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd in DHO.
    rewrite B1, B2, B3, B4, !Bool.orb_false_l in DHO.
    rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.di_s5_ok G0 (BITx d) (Deflate.cs_init (mkZCall [] 0 zstrm0)) n (Deflate.di_wrap wb)
               (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat B1 B2 B3 B4 WRR) in DHO.
    cbv beta iota in DHO. specialize (DHO _ _ eq_refl).
                                                                   
    eapply (A_di5F.adiA_ok_ok RNG5 FR fc sp lo pv (A0) _ m5 AddrAU.f_zcalloc AddrAU.f_zcfree 0
              (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml strat (Deflate.di_level level) (AW) (AP) (AH)
              (AB) body ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact GEO| exact FP| exact SGEO| exact SFP| exact ST5| exact MI5| exact RT5| exact FR5| exact ZSW| exact SHZ5
      | exact DS5| exact SHS5| exact MLR| | | | | | ].
    1: lia.
    1: lia.
    1: lia.
    1: lia.
    1: fold LBS; first [clear - TB LBR AHI; lia | lia].
    intros m6 a1 a2 a3 a4 a5 a6 a7 MU6 WM6 MI6 RT6 ST6 ZSW6 SHZ6 DS6 SHS6.
                                            
    assert (HP6 : AHEAPa L RNG5 (psa_m ps5) LH0 m6).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 m6 _ HP5 MU6 WM6 _).
      repeat (apply Forall_cons; [| try apply Forall_nil]); cbn [fst snd]; right; left;
        exists (to_ablock (p0, A0, 1 * 5968)); (split; [apply INL; right; right; right; right; left; reflexivity|]);
        cbn; lia. }
    assert (DJS : forall X k, 0 <= k -> (X + k <= A0 \/ A0 + 5968 <= X) ->
              disjoint_from [(A0 + 16, A0 + 32); (A0 + 72, A0 + 73); (A0 + 196, A0 + 204);
                             (A0 + 5888, A0 + 5896); (A0 + 5904, A0 + 5908)] X k).
    { intros X k K0 HX. cbn [disjoint_from]. repeat split; lia. }
    pose proof (rw_cells_transport psegs _ m5 m6 _ _ ZS0 MU6 WM6
                  ltac:(apply DJS; [cbn; lia| unfold id in SPV; cbn; lia])) as ZS0_6.
    pose proof (rw_cells_transport psegs _ m5 m6 _ _ ZS88 MU6 WM6
                  ltac:(apply DJS; [cbn; lia| unfold id in SPV; cbn; lia])) as ZS88_6.
    pose proof (rw_cells_transport psegs _ m5 m6 _ _ CW MU6 WM6
                  ltac:(apply DJS; cbn [cells_size csize]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia;
                        [lia| unfold id in APW; lia])) as CW6.
    pose proof (rw_cells_transport psegs _ m5 m6 _ _ CP MU6 WM6
                  ltac:(apply DJS; cbn [cells_size csize]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia;
                        [lia| unfold id in APP; lia])) as CP6.
    pose proof (rw_cells_transport psegs _ m5 m6 _ _ CH MU6 WM6
                  ltac:(apply DJS; cbn [cells_size csize]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia;
                        [lia| unfold id in APH; lia])) as CH6.
    pose proof (rw_cells_transport psegs _ m5 m6 _ _ CB MU6 WM6
                  ltac:(apply DJS; cbn [cells_size csize]; rewrite ?Nat.add_0_r, ?Z2Nat.id by lia;
                        [lia| unfold id in APB; lia])) as CB6.
    assert (BAND6 : forall x, SHB <= x < HIGHMEM_LO ->
              outside [(A0 + 16, A0 + 32); (A0 + 72, A0 + 73); (A0 + 196, A0 + 204);
                       (A0 + 5888, A0 + 5896); (A0 + 5904, A0 + 5908)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, A_diStmt.DI_SIZE, SHB, HIGHMEM_LO in SAM, Hx.
      first [solve [clear - SAM Hx; repeat split; try exact I; lia] | repeat split; try exact I; lia]. }
    pose proof (A_u32.shz0_munch psegs _ m5 m6 AddrAU.d_configuration_table 160 ltac:(lia) ltac:(lia) ltac:(lia) BAND6 CFG5
                  MU6) as CFG6.
    assert (AEF6 : ZdInitLibZcA.aefE m6 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
    { apply (ZdInitLibZcA.aefE_munchI _ m5 m6 _ AEF5 MU6 WM6).
      intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. cbn [disjoint_from].
      repeat split; try exact I.
      1: lia.
      1: lia.
      1: lia.
      1: lia.
      all: lia. }
    assert (SZ6 : stk_shz0 psegs m6 sp 8192).
    { unfold stk_shz0 in *. eapply (A_u32.shz0_munch psegs _ m5 m6); [lia| lia| lia| exact BAND6| exact SZ5| exact MU6]. }
                                                         
    assert (ND5 : List.NoDup [Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                              Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N n]).
    { rewrite TK1, TK2, TK3, TK4.
      assert (N0 : 0 <= n) by lia.
      clear - N0.
      repeat (apply NoDup_cons; [cbn [In]; intros X; repeat (destruct X as [X|X]; [apply Z2N.inj in X; lia|]); exact X|]).
      apply NoDup_nil. }
    pose proof (ZdInitOkZcA1.ok_repA AI L RNG5 (psa_m ps5) LB LBL FK m6 (d_blocks d) (fun _ => None)
                  AddrAU.f_zcalloc AddrAU.f_zcfree (Z.to_N n) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n))
                  p0 pW pP pH pB A0 AW AP AH AB body bW bP bH bB bz (Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0) pv
                  (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat HP6 ND5 IZ Z1 Z2
                  ZS0_6 ZSW6 ZS88_6 DS6 LEN0 CW6 LW CP6 LP CH6 LH CB6 LB' SHZ6 WRR WB9 MLR LVR PV0 PV8 PVR PVI) as SR0.
    cbv zeta in SR0.
                                                                                 
    assert (SLB : forall p A k, In (to_ablock (p, A, k)) LH0 -> ZdStmtA.slice_okA RNG5 m6 A k).
    { intros p A k IN P k' H1 H2 H3. exact (A_ksiteA.blk_factsK AI L RNG5 (psa_m ps5) LH0 m6 p A k P k' HP6 IN H1 H2 H3). }
    assert (IZL : In bz LH0)
      by exact (ZdInitMidZcA0.in_bzA [(pB, AB, LBS * 4); (pH, AH, HS * 2); (pP, AP, WS * 2); (pW, AW, WS * 2);
                                      (p0, A0, 1 * 5968)] LB LBL FK bz IZ).
    assert (SLV : ZdStmtA.slice_okA RNG5 m6 pv 112).
    { destruct bz as [[pz|cz] Az nz]; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
                                            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in Z1, Z2.
      -                                  
        intros P k' H1 H2 H3.
        exact (A_ksiteA.blk_factsK AI L RNG5 (psa_m ps5) LH0 m6 pz Az nz P k' HP6 IZL ltac:(lia) ltac:(lia) H3).
      -                                                                      
        destruct (HFKB _ _ _ _ _ cz Az nz HP6 IZL) as (F64 & N64).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP6 IZL)
          as (BB0 & _ & BBT).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in BB0, BBT.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BB0.
        apply (ZdInitSliceZcA.slice_keep_fakeZ RNG0 RNG5 m m6 Az nz pv 112 SLE LE5 SHZ6 F64 N64 Z1 Z2 ltac:(lia)
                 ltac:(lia)).
        intros x Hx WV.
        assert (XS : SHB <= shadow_of x < HIGHMEM_LO).
        { unfold shadow_of, SHB, HIGHMEM_LO. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. lia. }
        apply WM6. refine (proj2 (KEEP5 (shadow_of x) _ _ _) _).
        + unfold SHB, HIGHMEM_LO in XS. lia.
        + right; right; right. exists x. split.
          * right; right. exists cz, Az, nz. split; [exact (ZdInitMidZcA0.in_bzA [] LB LBL FK _ IZ)| lia].
          * symmetry. apply A_sitesA.shad_shadow_of.
        + unfold ZcHkStmtA.d2zX, LibRepA.fp_strmA, PAEF_BLOCK, RERRNO_A.
          pose proof PVR as PVR'. unfold amem_rng, SHB, HIGHMEM_LO in PVR', XS. lia.
        + exact WV. }
                                              
    eapply (ZdInitRsA4.dr_walkI RNG5 FR fc AddrAU.f_zcalloc AddrAU.f_zcfree 0 m6 _ _ pv (ZdInitRepZcA.zjA jz0 jz1) _ (A0) _ 0
              lo sp); [exact SR0| lia| lia| lia| exact MI6| exact RT6| exact ST6| lia| lia| exact LOH| lia| exact SP16
              | | | | | | exact SLV| | | | | | ].
    -                                     
      unfold stk_shz0 in *. apply (ShadowKitA.shz0_sub psegs m6 (sp - 8192) 8192); [lia| lia| lia| lia| lia| exact SZ6].
    -                                           
      unfold ZdStmtA.strm_ivlsA, ZdDeflRepA.blk_ivlsA.
      change (LibRepA.def_blksA _) with [Z.to_N n; Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                                         Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)].
      destruct (ZdInitOkZcA1.bmap5A (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N n) (pB, LBS * 4) (pH, HS * 2) (pP, WS * 2)
                  (pW, WS * 2) (p0, 1 * 5968) (pB, AB, LBS * 4) (pH, AH, HS * 2) (pP, AP, WS * 2)
                  (pW, AW, WS * 2) (p0, A0, 1 * 5968) (d_blocks d) LBL ND5) as (L4 & L3 & L2 & L1 & L0).
      cbv zeta in L4, L3, L2, L1, L0.
      cbn [flat_map]. rewrite L0, L1, L2, L3, L4. cbn [app].
      unfold id in PVS.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      1-2: lia.
      1-2: lia.
      all: lia.
    -                
      unfold A_diStmt.adiA_fp in FP. destruct FP as (FI & _). unfold Ck6aStmtF.IMG6A_RLO, Ck6aStmtF.IMG6A_RLEN. exact FI.
    -                         
      eapply ITreeAU2.rng_fp_le; [exact LE5|].
      eapply rng_sub; [exact FIMGS| |]; unfold Ck6aStmtF.IMGSH6A_RLO, Ck6aStmtF.IMGSH6A_RLEN, shadow_of, SHB;
        rewrite !Z.shiftr_div_pow2 by lia; vm_compute; congruence.
    -                       
      eapply ITreeAU2.rng_fp_le; [exact LE5|]. eapply rng_sub; [exact FSTK| lia| lia].
    -                              
      intros b blk Hb Lb.
      change (LibRepA.def_blksA _) with [Z.to_N n; Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                                         Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)] in Hb.
      destruct (ZdInitOkZcA1.bmap5A (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N n) (pB, LBS * 4) (pH, HS * 2) (pP, WS * 2)
                  (pW, WS * 2) (p0, 1 * 5968) (pB, AB, LBS * 4) (pH, AH, HS * 2) (pP, AP, WS * 2)
                  (pW, AW, WS * 2) (p0, A0, 1 * 5968) (d_blocks d) LBL ND5) as (L4 & L3 & L2 & L1 & L0).
      cbv zeta in L4, L3, L2, L1, L0.
      destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]].
      + rewrite L0 in Lb. injection Lb as <-. cbn [fst snd]. apply (SLB p0 A0 _). apply INL. apply in_or_app; left.
        right; right; right; right; left; reflexivity.
      + rewrite L1 in Lb. injection Lb as <-. cbn [fst snd]. apply (SLB pW AW _). apply INL. apply in_or_app; left.
        right; right; right; left; reflexivity.
      + rewrite L2 in Lb. injection Lb as <-. cbn [fst snd]. apply (SLB pP AP _). apply INL. apply in_or_app; left.
        right; right; left; reflexivity.
      + rewrite L3 in Lb. injection Lb as <-. cbn [fst snd]. apply (SLB pH AH _). apply INL. apply in_or_app; left.
        right; left; reflexivity.
      + rewrite L4 in Lb. injection Lb as <-. cbn [fst snd]. apply (SLB pB AB _). apply INL. apply in_or_app; left.
        left; reflexivity.
    -                              
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_relro AI _ _ _ _ _ HP6)| exact CFG6].
    - exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.twin_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    -                                                  
      match goal with |- _ <= ?x < _ => assert (E : x = 0) by exact MT0; rewrite E end. lia.
    -                                                   
      match goal with |- _ <= ?x < _ => assert (E : x = 0) by exact SS0; rewrite E end. lia.
    -                           
      intros m7 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 MU7 WM7 MI7 RT7 ST7 SS7 SR7.
      clear SS7.
                                                                                        
                                                                                                              
                          
      assert (ERK : forall X0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end X0 (ZdInitRepZcA.zjA jz0 jz1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end X0 zstrm0)
        by (intros X0; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdResetU.rk_end;
            rewrite (ZdInitRepZcA.rk_mid_zirr X0 (ZdInitRepZcA.zjA jz0 jz1) zstrm0); reflexivity).
      rewrite ERK in SR7.
      assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
      assert (ASP : ATOP <= sp) by lia.
      pose (NBl := [(Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n), (pB, LBS * 4)); (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n), (pH, HS * 2));
                    (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n), (pP, WS * 2)); (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n), (pW, WS * 2));
                    (Z.to_N n, (p0, 1 * 5968))]).
      pose (NLl := [(pB, AB, LBS * 4); (pH, AH, HS * 2); (pP, AP, WS * 2); (pW, AW, WS * 2);
                    (p0, A0, 1 * 5968)]).
                                                                                        
      unfold ZdStmtA.strm_ivlsA, ZdDeflRepA.blk_ivlsA in MU7.
      change (LibRepA.def_blksA _) with [Z.to_N n; Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n);
                                         Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n); Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)] in MU7.
      destruct (ZdInitOkZcA1.bmap5A (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N n) (pB, LBS * 4) (pH, HS * 2) (pP, WS * 2)
                  (pW, WS * 2) (p0, 1 * 5968) (pB, AB, LBS * 4) (pH, AH, HS * 2) (pP, AP, WS * 2)
                  (pW, AW, WS * 2) (p0, A0, 1 * 5968) (d_blocks d) LBL ND5) as (L4 & L3 & L2 & L1 & L0).
      cbv zeta in L4, L3, L2, L1, L0.
      cbn [flat_map] in MU7. rewrite L0, L1, L2, L3, L4 in MU7. cbn [app fst snd] in MU7.
      match type of MU7 with munch ?W _ _ => pose (W7 := W) end.
      match type of MU6 with munch ?W _ _ => pose (W6 := W) end.
                                                         
      assert (FW6 : Forall (ZdInitOkA2.kiv NLl pv sp) W6).
      { unfold W6, ZdInitOkA2.kiv.
        do 2 (try (apply Forall_cons; [left; exists p0, A0, (1 * 5968);
                                    split; [unfold NLl; right; right; right; right; left; reflexivity| cbn [fst snd]; lia]|])).
        repeat (apply Forall_cons; [left; exists p0, A0, (1 * 5968);
                                    split; [unfold NLl; right; right; right; right; left; reflexivity| cbn [fst snd]; lia]|]).
        apply Forall_nil. }
      assert (FW7 : Forall (ZdInitOkA2.kiv NLl pv sp) W7).
      { unfold W7, ZdInitOkA2.kiv.
        apply Forall_cons; [right; left; cbn [fst snd]; lia|].
        apply Forall_cons; [left; exists p0, A0, (1 * 5968);
                            split; [unfold NLl; right; right; right; right; left; reflexivity| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pW, AW, (WS * 2);
                            split; [unfold NLl; right; right; right; left; reflexivity| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pP, AP, (WS * 2);
                            split; [unfold NLl; right; right; left; reflexivity| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pH, AH, (HS * 2);
                            split; [unfold NLl; right; left; reflexivity| cbn [fst snd]; lia]|].
        apply Forall_cons; [left; exists pB, AB, (LBS * 4); split; [unfold NLl; left; reflexivity| cbn [fst snd]; lia]|].
        apply Forall_cons; [right; right; cbn [fst snd]; lia| apply Forall_nil]. }
                                                            
      assert (HP7 : AHEAPa L RNG5 (psa_m ps5) LH0 m7).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m6 m7 _ HP6 MU7 WM7 _).
        apply Forall_cons.
        { cbn [fst snd]. right; left. exists bz. split; [exact IZL| lia]. }
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (p0, A0, 1 * 5968));
          (split; [apply INL; apply in_or_app; left; right; right; right; right; left; reflexivity|]); cbn; lia|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pW, AW, WS * 2));
          (split; [apply INL; apply in_or_app; left; right; right; right; left; reflexivity|]); cbn; lia|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pP, AP, WS * 2));
          (split; [apply INL; apply in_or_app; left; right; right; left; reflexivity|]); cbn; lia|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pH, AH, HS * 2));
          (split; [apply INL; apply in_or_app; left; right; left; reflexivity|]); cbn; lia|].
        apply Forall_cons; [cbn [fst snd]; right; left; exists (to_ablock (pB, AB, LBS * 4));
          (split; [apply INL; apply in_or_app; left; left; reflexivity|]); cbn; lia|].
        apply Forall_cons; [cbn [fst snd]; left; left; lia| apply Forall_nil]. }
                                                                               
      assert (BAND7 : forall x, SHB <= x < HIGHMEM_LO -> outside W7 x).
      { intros x Hx. unfold W7. cbn [outside].
        refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ I))))))).
        - pose proof PVR as PVR'. unfold amem_rng in PVR'. unfold SHB, HIGHMEM_LO in PVR', Hx. lia.
        - exact (ZdInitOkA2.blk_bandA AI _ _ _ _ _ (p0, A0, 1 * 5968) x HP6
                   (INL _ ltac:(apply in_or_app; left; right; right; right; right; left; reflexivity)) Hx).
        - exact (ZdInitOkA2.blk_bandA AI _ _ _ _ _ (pW, AW, WS * 2) x HP6
                   (INL _ ltac:(apply in_or_app; left; right; right; right; left; reflexivity)) Hx).
        - exact (ZdInitOkA2.blk_bandA AI _ _ _ _ _ (pP, AP, WS * 2) x HP6
                   (INL _ ltac:(apply in_or_app; left; right; right; left; reflexivity)) Hx).
        - exact (ZdInitOkA2.blk_bandA AI _ _ _ _ _ (pH, AH, HS * 2) x HP6
                   (INL _ ltac:(apply in_or_app; left; right; left; reflexivity)) Hx).
        - exact (ZdInitOkA2.blk_bandA AI _ _ _ _ _ (pB, AB, LBS * 4) x HP6
                   (INL _ ltac:(apply in_or_app; left; left; reflexivity)) Hx).
        - lia. }
      assert (SZ7 : stk_shz0 psegs m7 sp 8192).
      { unfold stk_shz0 in SZ6 |- *.
        eapply (A_u32.shz0_munch psegs W7 m6 m7); [lia| lia| lia| exact BAND7| exact SZ6| exact MU7]. }
      assert (AEF7 : ZdInitLibZcA.aefE m7 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
      { apply (ZdInitLibZcA.aefE_munchI W7 m6 m7 _ AEF6 MU7 WM7).
        intros X k HX. unfold PAEF_BLOCK, PAEF_EXT, RERRNO_A in HX. unfold W7. cbn [disjoint_from].
        repeat split; try exact I.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        1: lia.
        all: lia. }
                                                       
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.sLM_facts (G0 n) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n))
                  (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Z.to_N n) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Deflate.cs_init (mkZCall [] 0 zstrm0))
                  (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat _ eq_refl WRR MLR LVR
                  ltac:(lia)) as (R4 & LG & SY & GZ & _).
      destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.sLM_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor body) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bW) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bP) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bH)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor bB) (Z.to_N n) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                  (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Deflate.cs_init OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitOkU.zc0)
                  (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat _ eq_refl WRR MLR LVR
                  ltac:(lia)) as (_ & _ & _ & GZt & _).
      pose proof (DeflInitLib.blks_LM (G0 n) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n)) (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n))
                    (G0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Z.to_N n) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n))
                    (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n)) (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n)) (Deflate.cs_init (mkZCall [] 0 zstrm0))
                    (Deflate.di_wrap wb) (Deflate.di_wb9 wb) ml (Deflate.di_level level) strat Z_DEFLATED)
        as (E0 & EW & EP & EH & EB).
                                              
      unfold ZdInitPostZcA.d2z_post0A. cbv beta iota zeta. unfold A_d2wStmt.D2W_TICKS, A_d2wStmt.D2W_STACK_A.
      rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ LE5)|].                     
      exists z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR, fc, m7, NBl, NLl.
      split; [reflexivity|].
      split; [exact FRM0|].
      split; [reflexivity|].
      split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK5; change (d_alloc_n d) with n; lia|].
      split.
      { intros b Hb. unfold NBl in Hb. cbn [map fst In] in Hb. cbn [d_alloc_n sd_alloc_n]. rewrite TK5.
        change (d_alloc_n d) with n. rewrite TK1, TK2, TK3, TK4 in Hb.
        assert (N0 : 0 <= n) by lia.
        clear - N0 Hb.
        destruct Hb as [<-|[<-|[<-|[<-|[<-|[]]]]]]; rewrite Z2N.id by lia; lia. }
      split; [unfold NBl; cbn [map fst]; exact ND5|].
      split; [unfold NBl, NLl; cbn; repeat split|].
      split.
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP7).
        unfold LH0. rewrite !map_app. apply Permutation_app_tail. apply Permutation_app_swap_app. }
      split; [exact SO5|].
      split; [exact (proj1 AEF7)|].
      split; [exact MI7|]. split; [exact RT7|]. split; [exact (proj2 AEF7)|]. split; [exact ST7|]. split; [exact SZ7|].
      split.
      { intros a Ha HC NX. destruct (KEEP5 a Ha HC NX) as [E5 W5].
        assert (NP : ~ (pv <= a < pv + 112)) by (intros X; apply NX; left; exact X).
        split; [| intros X; apply WM7, WM6, W5, X].
        rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m6 m7 W7 sp pv a HP5 ASP MU7 FW7 Ha
                   HC NP).
        rewrite (ZdInitOkA2.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m5 m6 W6 sp pv a HP5 ASP MU6 FW6 Ha
                   HC NP).
        exact E5. }
                                                                                                              
      split.
      { pose proof ZS0_6 as [_ Wa]. pose proof ZSW6 as [_ Wb]. pose proof ZS88_6 as [_ Wc].
        unfold A_diStmt.adi_strm in Wb. cbn [cells_size csize Nat.add] in Wa, Wb, Wc.
        change (Z.of_nat 48) with 48 in Wa. change (Z.of_nat 40) with 40 in Wb. change (Z.of_nat 24) with 24 in Wc.
        unfold A_i2wStmt.ZSTRM_SIZE_A.
        apply (wr_at_transport psegs m6 m7 pv 112); [| exact WM7].
        change 112 with (48 + 40 + 24). apply wr_at_join3; [exact Wa| exact Wb| | lia| lia| lia].
        replace (pv + 48 + 40) with (pv + 88) by lia. exact Wc. }
      split; [cbn [zr_rc zret_of_cs]; cbv [Z_OK]; lia|].
      split; [reflexivity|].
      split.
      { unfold LibRepA.def_blksA. rewrite E0, EW, EP, EH, EB. cbn [LibRepA.oblkA app]. unfold NBl. cbn [map fst].
        match goal with |- Permutation ?l _ => change (Permutation l (rev l)) end. apply Permutation_rev. }
      split.
      { intros HA. unfold ZcHkStmtA.HKA_ZC. cbn [ZRepA.hka_za ZRepA.hka_zf ZRepA.hka_hdr].
        unfold ZdRepA.srep_defA_hz, ZdRepA.srep_defA0_hz.
        rewrite (ZdInitOkA2.lm_twin14A body bW bP bH bB _ _ _ _ _ _ _ _ _ _ _ WRR) in SR7.
        match type of SR7 with ZdRepA.srep_defA_at_hz _ _ _ _ _ _ _ _ ?T _ _ _ => exists T end.
        split; [apply ZdDeqInitU.sLM_deqs; exact WRR|].
        split; [|split; [exact R4| split; [exact LG| split; [exact SY|]]]].
        2: {                                                                                 
             apply ZdRdiPostU.rdi_init; [exact WB9| exact MLR| exact LVR| exact STR| reflexivity| exact WRR|].
             rewrite DeflInitLib.strm_LM. reflexivity. }
        exists (A0), (DSP pv (AW) (AP) (AH) (AB)), 0.
        rewrite !DeflInitLib.strm_LM in SR7 |- *.
        eapply ZdInitOkA2.srep_at_HAA; [exact GZt| exact SR7]. }
      exact GZ.
  Qed.
End OkTail.
