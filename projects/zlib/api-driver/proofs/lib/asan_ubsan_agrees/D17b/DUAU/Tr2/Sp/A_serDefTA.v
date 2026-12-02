(*                         (                   ;                ): NEW AU text, tree path D17b/DUAU/Tr2/Sp/A_serDefTA.v.
   The K_DEF top ser_def_A (SerKindsA r5's ser_def_A_stmt = ASpMachI4's SD), by A_serWrapA.ser_wrap_kA (kind 3, + 0x2f4)
   and A_serDefA.kd_bodyA, and the body's three zlib-call premises from the AU contracts (as A_serInfTA for K_INF):
     [kd_dpP_ofA]: A_serdefW.kd_dpPA for deflatePending from ZdStmt2A.deflatePending_stmtA (pending = F0 + 64, bits =
       F0 + 80: A_serKcallA.kshp_sliceDA at the frame's pattern, bytes 8 / 10 = 4);
     [kd_bndP_ofA]: A_serdefW.kd_bndPA for deflateBound(strm, 0) from A_dbStmt.deflateBound_stmtA (the tables carried to
       the call's memory by LibRepA.TREP_FRAME_A: their footprint is kept by the K walk);
     [kd_gdP_ofA]: A_serdefW.kd_gdPA for deflateGetDictionary from ZdStmt2GDA.deflateGetDictionary_stmtA2 (dp = ser_win's
       32768-byte prefix, lp = dictLength at F0 + 96, byte 12 = 4).
   Statements                   *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA RtCellsHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState Deflate DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdStmtA ZdStmt2A A_dbStmt ZdStmt2GDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Cells Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts VmRepA DState DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsModel ZSerPub.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP ASpMach A_hsiteS A_serZsA A_serWrapA SerKindsA ErrMsgsA A_serDefA A_serInfTopA A_serDefTopA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA A_serKeptA A_serCallA A_ksiteA A_serKcallA A_minvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_serinfW.   (* kw_shz_keep *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_serKkitA A_serdefW.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

Local Lemma kd_wz_unsigned : forall x, 0 <= x < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 x) = x.
Proof.
  intros x Hx. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  apply Z.mod_small. exact Hx.
Qed.

Section KdefTopA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** kd_dpPA (kit r3) for deflatePending from its AU contract: pending at F0 + 64, bits at F0 + 80 *)
  Lemma kd_dpP_ofA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 : word)
      (Lm : N -> option ablk3) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm)
      (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (prc pend bits : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_DEF_FRAME_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.deflatePending_stmtA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (prc, pend, bits) ->
    A_serCallA.ser_geoA L RNG LB1 S SP lo W1 -> 4096 <= W1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m0 Lm HA pv z ds ->
    AHEAPa L RNG ast LB1 m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m0 ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       exists p A n,
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB
         /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
         /\ A <= a < A + n) ->
    (exists p A n,
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
        /\ A <= pv /\ pv + 112 <= A + n) ->
    (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> Lm b = Some blk ->
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LB1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA Lm pv ds lo (wz SP) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a /\ (a < F0 \/ F0 + 128 <= a)) ->
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1)) LB1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16 ->
    kd_dpPA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflatePending prc pend bits RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F
      x3 x8 (-8) (-8) 4 4 4 (-8).
  Proof.
    intros L RNG ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 Lm HA z ds prc pend bits SDF DPS PND G WB LOA SREP0 H0 RT0
      HB HBZ HBB APART RIMG RISH SAPT F0P F64 ABK INF1 RFB RSF.
    unfold kd_dpPA.
    intros Q' m1 fc1 r1 r5 r6 r7 r13 r14 r15 r16 r17 r22 r28 r29 r30 r31 jp jb FRM RA KP WM CM CP CB SHC POST.
    pose proof CM as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & H1 & SZ1 & SZS1).
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA' & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ABK as ABK'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK'.
    assert (USP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply kd_wz_unsigned; lia).
    assert (SREP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m1 Lm HA pv z ds).
    { apply (SDF m0 m1 Lm HA pv z ds SREP0).
      exact (A_serKcallA.ser_keeps_heapA AI L RNG ast LB LB1 WT m0 m1 _ KP WM H0 H1 HB). }
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m0 _ _ _ _ m1 H0 H1 RT0).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflatePending)
        with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.A_DEFLATEPENDING).
      apply (DPS RNG Lm HA m1 F fc1 r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) r13 r14 r15 r16 r17
               (wz F0) (wz S) (wz pv) (wz (F0 + 96)) r22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) r28 r29 r30 r31
               lo pv (F0 + 64) (F0 + 80) z ds jp jb SREP1).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PENDING_STACK_A. rewrite USP.
        split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|]. split; [lia|]. split; [exact LOI|].
        split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [clear - SP32; Z.div_mod_to_equations; lia|].
        split.
        { unfold stk_shz0 in *. eapply shz0_sub; [| | | | | exact SZ1]; lia. }
        split; [exact RA| exact FRM].
      - exact APART.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.PENDING_STACK_A. rewrite USP.
        split; [exact RIMG|]. split; [exact RISH|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]|].
        split.
        { intros P n Q1 Q2 Q3. destruct HBZ as (p & A & k & IN & B1 & B2).
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                   ltac:(lia) ltac:(lia) Q3). }
        intros b [[p A] k] Hb Lb P n Q1 Q2 Q3. pose proof (HBB b _ Hb Lb) as IN.
        cbn [fst snd] in Q1, Q2.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                 ltac:(lia) ltac:(lia) Q3).
      - exact CP.
      - exact CB.
      - clear - F64. Z.div_mod_to_equations. lia.
      - clear - F64. Z.div_mod_to_equations. lia.
      - lia.
      - lia.
      - left. lia.
      - left. lia.
      - left. lia.
      - intros a Ha. split; intros HF;
          [destruct (SAPT a (or_introl HF)) as (X1 & X2)| destruct (SAPT a (or_intror HF)) as (X1 & X2)]; lia.
      - exact (A_serKcallA.kshp_sliceDA RNG m1 F0 8 (-8) (-8) 4 4 4 (-8) F0P F64 ABK RFB RSF SHC
                 (or_introl (conj eq_refl eq_refl))).
      - exact (A_serKcallA.kshp_sliceDA RNG m1 F0 10 (-8) (-8) 4 4 4 (-8) F0P F64 ABK RFB RSF SHC
                 (or_intror (or_introl (conj eq_refl eq_refl)))). }
    intros ms' H. rewrite PND in H. cbv beta iota in H.
    destruct H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM'
                   & RCV' & MU' & WM' & MI' & RT' & ST' & SZ' & (SREP' & PR & BR & CP' & CB')).
    rewrite USP in MU', ST'. cbn [app] in MU'.
    eapply (POST m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FRM').
    - intros x O. apply MU'. cbn [outside] in O |- *. repeat split; try exact I; lia.
    - exact WM'.
    - eapply (A_serKcallA.ser_mem_callA AI L RNG ast LB1 S SP lo W1 m1 m'
                [(F0 + 64, F0 + 64 + 4); (F0 + 80, F0 + 80 + 4)] G WB LOA CM MU' WM' MI' ST' RT').
      + constructor; [| constructor; [| constructor]];
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range;
          left; right; right; exists 1, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1);
          (split; [exact INF1|]);
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128; cbn [fst snd]; lia.
      + intros x Hx. rewrite A_minvA.shadow_of_div in Hx. unfold HIGHMEM_LO, SHB in Hx. cbn [outside].
        repeat split; try exact I; clear - Hx ABK' LOW WB LOA AL; Z.div_mod_to_equations; lia.
    - exact RCV'.
    - exact PR.
    - exact BR.
    - exact CP'.
    - exact CB'.
  Qed.

  (** kd_bndPA for deflateBound(strm, 0) from its AU contract: the tables (trepA) carried to the call's memory over their
      footprint, which the K walk keeps (TFK) *)
  Lemma kd_bndP_ofA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 : word)
      (Lm : N -> option ablk3) (HA : Z -> option Z) (LA : list ablk3) (t : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt)
      (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_DEF_FRAME_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.TREP_FRAME_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.deflateBound_stmtA ->
    A_serCallA.ser_geoA L RNG LB1 S SP lo W1 -> 4096 <= W1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m0 Lm HA pv z ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA m0 t LA HA ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds <> 0 ->
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds) (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t))
       /\ (forall l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads t)
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds)) = Some l -> In 0 l)) ->
    AHEAPa L RNG ast LB1 m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m0 ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       exists p A n,
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB
         /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
         /\ A <= a < A + n) ->
    (exists p A n,
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
        /\ A <= pv /\ pv + 112 <= A + n) ->
    (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> Lm b = Some blk ->
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LB1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA Lm pv ds lo (wz SP) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA t LA HA a -> A_serKeptA.ser_keptA LB WT a) ->
    (forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LB1) ->
    (forall blk, In blk LA -> snd (fst blk) + snd blk <= lo \/ SP <= snd (fst blk)) ->
    kd_bndPA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.dboundA t ds 0) RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8.
  Proof.
    intros L RNG ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 Lm HA LA t z ds SDF TRF DBS G WB LOA SREP0 TREP0 NUL H0 RT0
      HB HBZ HBB APART RIMG RISH TFK LAS LAP.
    unfold kd_bndPA.
    intros Q' m1 fc1 r1 r5 r6 r7 r12 r13 r14 r15 r16 r17 r22 r28 r29 r30 r31 FRM RA KP WM CM POST.
    pose proof CM as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & H1 & SZ1 & SZS1).
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA' & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (USP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply kd_wz_unsigned; lia).
    assert (SREP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m1 Lm HA pv z ds).
    { apply (SDF m0 m1 Lm HA pv z ds SREP0).
      exact (A_serKcallA.ser_keeps_heapA AI L RNG ast LB LB1 WT m0 m1 _ KP WM H0 H1 HB). }
    assert (TREP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA m1 t LA HA).
    { apply (TRF m0 m1 t LA HA TREP0). intros a R Ta.
      split; [exact (KP a R (TFK a R Ta))| intros WV; exact (WM _ WV)]. }
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m0 _ _ _ _ m1 H0 H1 RT0).
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateBound)
        with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.A_DEFLATEBOUND).
      apply (DBS RNG Lm HA LA t m1 F fc1 r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) r12 r13 r14 r15 r16 r17
               (wz F0) (wz S) (wz pv) (wz (F0 + 96)) r22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) r28 r29 r30 r31
               lo pv 0 z ds SREP1 TREP1 NUL).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.BOUND_STACK_A. rewrite USP.
        split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|]. split; [lia|]. split; [exact LOI|].
        split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [clear - SP32; Z.div_mod_to_equations; lia|].
        split.
        { unfold stk_shz0 in *. eapply shz0_sub; [| | | | | exact SZ1]; lia. }
        split; [exact RA| exact FRM].
      - exact APART.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.BOUND_STACK_A. rewrite USP.
        split; [exact RIMG|]. split; [exact RISH|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]|].
        split.
        { intros P n Q1 Q2 Q3. destruct HBZ as (p & A & k & IN & B1 & B2).
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                   ltac:(lia) ltac:(lia) Q3). }
        intros b [[p A] k] Hb Lb P n Q1 Q2 Q3. pose proof (HBB b _ Hb Lb) as IN.
        cbn [fst snd] in Q1, Q2.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                 ltac:(lia) ltac:(lia) Q3).
      - intros [[p A] k] Hb P n Q1 Q2 Q3. pose proof (LAS _ Hb) as IN. cbn [fst snd] in Q1, Q2.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                 ltac:(lia) ltac:(lia) Q3).
      - intros blk Hb. rewrite USP. exact (LAP blk Hb).
      - lia. }
    intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM'
                & BR & MU' & WM' & MI' & RT' & ST' & SZ').
    rewrite USP in MU', ST'.
    apply (POST m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FRM' MU' WM').
    - exact (A_serKcallA.ser_mem_callA AI L RNG ast LB1 S SP lo W1 m1 m' [] G WB LOA CM MU' WM' MI' ST' RT' (Forall_nil _)
               (fun x _ => I)).
    - exact BR.
  Qed.

  (** kd_gdPA (kit r3) for deflateGetDictionary from its AU sibling contract: dp = ser_win's 32768-byte prefix (as
      A_serInfTA.ki_gdP_ofA), lp = dictLength at F0 + 96 (A_serKcallA.kshp_sliceDA, byte 12 = 4) *)
  Lemma kd_gdP_ofA : forall (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout)
      (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ast : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate)
      (LB LB1 : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (WT : list (Z * Z)) (m0 : mem)
      (S SP lo W1 F0 pv : Z) (F : bvmap 5 word) (x3 x8 x22 : word)
      (Lm : N -> option ablk3) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm)
      (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (rcv : Z) (d : list Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.SREP_DEF_FRAME_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2GDA.deflateGetDictionary_stmtA2 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateGetDictionary_m ds = (rcv, d) ->
    A_serCallA.ser_geoA L RNG LB1 S SP lo W1 -> 8544 <= W1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m0 Lm HA pv z ds ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strstart ds + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lookahead ds
      <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_high_water ds ->
    AHEAPa L RNG ast LB1 m0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m0 ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       exists p A n,
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB
         /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
         /\ A <= a < A + n) ->
    (exists p A n,
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n) LB1
        /\ A <= pv /\ pv + 112 <= A + n) ->
    (forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> Lm b = Some blk ->
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LB1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA Lm pv ds lo (wz SP) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo)
      (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a /\ (a < F0 \/ F0 + 128 <= a)) ->
    shz psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768 ->
    (forall x, shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win <= x
               < shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768) + 1 ->
       A_serKeptA.ser_keptA LB WT x) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO) ->
    (exists iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI)
                /\ fst iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI <= snd iv) ->
    0 < F0 -> F0 mod 64 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk F0 (F0 + 128) ->
    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 1) F0
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1)) LB1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16 ->
    kd_gdPA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateGetDictionary rcv d RNG L ast LB LB1 WT m0 S SP lo W1 F0 pv F
      x3 x8 x22 (-8) (-8) 4 4 4 (-8).
  Proof.
    intros L RNG ast LB LB1 WT m0 S SP lo W1 F0 pv F x3 x8 x22 Lm HA z ds rcv d SDF GDS RCVD G WB LOA SREP0 HWI H0 RT0
      HB HBZ HBB APART RIMG RISH SAPT SWZ0 SWK SHWB ACID F0P F64 ABK INF1 RFB RSF.
    unfold kd_gdPA.
    intros Q' m1 fc1 r1 r5 r6 r7 r13 r14 r15 r16 r17 r28 r29 r30 r31 jl junk FRM RA KP WM CM SWC DLC SHC POST.
    pose proof CM as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & H1 & SZ1 & SZS1).
    pose proof G as (S8 & SH & S47 & SPS & SP32 & LOI & LOA' & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ABK as ABK'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABK'.
    assert (USP : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply kd_wz_unsigned; lia).
    assert (SREP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m1 Lm HA pv z ds).
    { apply (SDF m0 m1 Lm HA pv z ds SREP0).
      exact (A_serKcallA.ser_keeps_heapA AI L RNG ast LB LB1 WT m0 m1 _ KP WM H0 H1 HB). }
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m0 _ _ _ _ m1 H0 H1 RT0).
    assert (SWZ1 : shz psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_serinfW.kw_shz_keep LB WT m0 m1 _ _ SWZ0 KP SWK).
    assert (SHW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *. exact (wr_at_transport psegs m0 m1 _ _ SHWB WM). }
    (* ser_win's cell: its 32768-byte prefix, and the rest *)
    assert (SUM : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.sum_nat [Z.to_nat 32768; Z.to_nat 8192]
                  = Z.to_nat OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win).
    { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.sum_nat]. rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia. reflexivity. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_split_CB psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
                  [] _ junk [] _ SWC SUM) as SW2.
    cbn [app OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.mk_CB_cells] in SW2.
    change [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (firstn (Z.to_nat 32768) junk);
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 8192) (firstn (Z.to_nat 8192) (skipn (Z.to_nat 32768) junk))]
      with ([OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 32768) (firstn (Z.to_nat 32768) junk)]
            ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 8192) (firstn (Z.to_nat 8192) (skipn (Z.to_nat 32768) junk))]) in SW2.
    apply A_serKcallA.kc_rw_app_l in SW2 as [SWA SWB].
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in SWB.
    rewrite Nat.add_0_r, Z2Nat.id in SWB by lia.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { change (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflateGetDictionary)
        with (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.A_DEFLATEGETDICTIONARY).
      apply (GDS RNG Lm HA m1 F fc1 r1 (wz SP) x3 (wz RATP_A) r5 r6 r7 x8 (wz SP) r13 r14 r15 r16 r17
               (wz F0) (wz S) (wz pv) (wz (F0 + 96)) x22 (wz (F0 + 80)) (wz (F0 + 64)) (wz (shadow_of F0)) (wz F0) (wz SHB) r28 r29 r30 r31
               lo pv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win (F0 + 96) 32768 z ds
               (firstn (Z.to_nat 32768) junk) jl SREP1).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A. rewrite USP.
        split; [exact MI1|]. split; [exact RT1|]. split; [exact ST1|]. split; [lia|]. split; [exact LOI|].
        split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [clear - SP32; Z.div_mod_to_equations; lia|].
        split.
        { unfold stk_shz0 in *. eapply shz0_sub; [| | | | | exact SZ1]; lia. }
        split; [exact RA| exact FRM].
      - exact APART.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.zd_fpA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmt2A.GETDICT_STACK_A. rewrite USP.
        split; [exact RIMG|]. split; [exact RISH|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RSTK| lia| lia]|].
        split.
        { intros P n Q1 Q2 Q3. destruct HBZ as (p & A & k & IN & B1 & B2).
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                   ltac:(lia) ltac:(lia) Q3). }
        intros b [[p A] k] Hb Lb P n Q1 Q2 Q3. pose proof (HBB b _ Hb Lb) as IN.
        cbn [fst snd] in Q1, Q2.
        exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteA.blk_factsK AI L RNG ast LB1 m1 p A k P n H1 IN
                 ltac:(lia) ltac:(lia) Q3).
      - exact SWA.
      - lia.
      - lia.
      - exact DLC.
      - clear - F64. Z.div_mod_to_equations. lia.
      - right. lia.
      - left. lia.
      - left. lia.
      - left. lia.
      - intros a Ha. split; intros HF;
          [destruct (SAPT a (or_introl HF)) as (X1 & X2)| destruct (SAPT a (or_intror HF)) as (X1 & X2)]; lia.
      - right. lia.
      - exact (A_serKcallA.kser_win_sliceDA RNG m1 SWZ1 SHW1 RIMG RISH).
      - exact (A_serKcallA.kshp_sliceDA RNG m1 F0 12 (-8) (-8) 4 4 4 (-8) F0P F64 ABK RFB RSF SHC
                 (or_intror (or_intror (or_introl (conj eq_refl eq_refl))))).
      - exact HWI. }
    intros ms' H. rewrite RCVD in H. cbv beta iota in H.
    destruct H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM'
                   & RCV' & MU' & WM' & MI' & RT' & ST' & SZ' & (SREP' & DL' & ZLD & FBD & junk' & SW')).
    rewrite USP in MU', ST'. cbn [app] in MU'.
    (* the rest of ser_win's cell, kept by the call *)
    assert (SWB' : rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + 32768)
                     [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 8192) (firstn (Z.to_nat 8192) (skipn (Z.to_nat 32768) junk))]).
    { eapply rw_cells_transport; [exact SWB| exact MU'| exact WM'|].
      cbn [disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. repeat split; try exact I; lia. }
    assert (CS : Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                   [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d);
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (32768 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) junk'])
                 = 32768).
    { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *. lia. }
    assert (SWB'' : rw_cells psegs m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
                      + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                          [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d);
                           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (32768 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) junk']))
                      [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 8192) (firstn (Z.to_nat 8192) (skipn (Z.to_nat 32768) junk))])
      by (rewrite CS; exact SWB').
    pose proof (A_serKcallA.kc_rw_app psegs m' _ _ _ SW' SWB'') as SWJ.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Tac.rw_cells_merge psegs m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (length d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes d)]
                  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (32768 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) junk';
                   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 8192) (firstn (Z.to_nat 8192) (skipn (Z.to_nat 32768) junk))] [] SWJ) as SWM.
    cbn [app] in SWM.
    assert (CSZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size
                    [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (32768 - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)) junk';
                     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat 8192) (firstn (Z.to_nat 8192) (skipn (Z.to_nat 32768) junk))]
                  = Z.to_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength d)).
    { cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize].
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zlength in *. lia. }
    rewrite CSZ in SWM.
    eapply (POST m' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' _ FRM').
    - intros x O. apply MU'. cbn [outside] in O |- *. repeat split; try exact I; lia.
    - exact WM'.
    - assert (WB4 : 4096 <= W1) by lia.
      eapply (A_serKcallA.ser_mem_callA AI L RNG ast LB1 S SP lo W1 m1 m'
                [(OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win + 32768);
                 (F0 + 96, F0 + 96 + 4)] G WB4 LOA CM MU' WM' MI' ST' RT').
      + constructor; [| constructor; [| constructor]].
        * destruct ACID as (iv & Hiv & I1 & I2).
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
          left. right. left. exists iv. split; [exact Hiv|]. cbn [fst snd].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI in I1, I2.
          lia.
        * unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_range,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_app_range.
          left. right. right. exists 1, F0, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1).
          split; [exact INF1|]. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 1) with 128. cbn [fst snd]. lia.
      + intros x Hx. rewrite A_minvA.shadow_of_div in Hx. unfold HIGHMEM_LO, SHB in Hx. cbn [outside].
        repeat split; try exact I; clear - Hx ABK' LOW WB LOA AL; Z.div_mod_to_equations; lia.
    - exact DL'.
    - lia.
    - exact FBD.
    - exact SWM.
  Qed.
End KdefTopA.

Section SerDefTop.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

  (** THE SD TOP: ASpMachI4's SD (SerKindsA r5's ser_def_A_stmt) *)
  Theorem ser_def_A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_def_A_stmt AI glob_shzA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.SerKindsA.ser_def_A_stmt.
    intros REPL ENV GSW ERRM DPS DBS GDS.
    destruct ENV as (LAWS & HSM1 & HSM0 & FREL).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ REPL) as LLAWS.
    pose proof REPL as (SDF & _ & _ & _ & TRF & TFP & _).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_fake_flag AI glob_shzA LAWS) as FFLAG.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_spine AI glob_shzA LAWS) as GSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc AI glob_shzA LAWS) as ACID.
    eapply (A_serWrapA.ser_wrap_kA _ _ AI glob_shzA LLAWS LAWS HSM1 FREL); [right; split; reflexivity|].
    intros F RNG d s c i o n stream m LA LBL errv AOK FP MO DI SC0 S1E SAB Hi NTH SF.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpMach.ser_def_streamfA in SF.
    destruct o as [bs|bs|z ds|z ist]; try discriminate SF.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.dslp_win13 ds) eqn:W13; [discriminate SF|].
    injection SF as <-.
    unfold A_serWrapA.ser_kbodyA.
    intros Q m1 F0 w0 w1 w2 jk x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x23 x24 x28 x29 x30 x31 FR fc ENTF SC1 FC1 SH1 FRM0 POST.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in HP.
    pose proof AOK as (A1 & A2 & A3 & A4 & A5 & _).
    pose proof FP as (FR1 & FR2 & FR3 & FR4 & FRK & _).
    pose proof ENTF as (F0P & F64 & ABK & FKL & FKH & KGEO & CM1 & MUE & FKK & GROW & SSZ1).
    pose proof KGEO as (G & WB & INF & _ & _ & SPS & INC & OWNK & SUBW & CALK & STRK).
    pose proof CM1 as (ST1 & MI1 & SHB1 & UAR1 & UGOT1 & H1 & SZ1 & SZS1).
    pose proof G as (S8 & SH & S47 & SPS' & SP32 & LOI & LOA' & LOW & W32 & SPH & LK & FKR & HTOP & SMF & RSTK & RIMG' & RFK & RS & RQS).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs m m1 GROW) as WM0.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (W1P : 8544 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A - 128) by exact WB.
    (* the slot *)
    set (e := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty) in *.
    assert (INE : In e (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)).
    { unfold e. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth. apply nth_In.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h_len _ WF). lia. }
    assert (NR : 0 <= n < 2^64).
    { pose proof (proj1 (Forall_forall _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.vw_h _ WF) e INE) as (_ & X).
      rewrite NTH in X. exact X. }
    pose proof LR as (HA & LRX).
    pose proof LRX as ((_ & _) & (TREP0 & SLR) & _ & _ & _ & _ & _ & _ & _ & ZTI & _).
    pose proof (SLR (N.to_nat i) ltac:(lia)) as SRi.
    rewrite <- !OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.nthN_nth in SRi. fold e in SRi. rewrite NTH in SRi.
    destruct SRi as (_ & HPV & ([[bp bA] bk] & Hblk & EPV & SZ) & SREP).
    destruct ZTI as (_ & _ & GZN & _).
    assert (HPE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e
                  = Some (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ZO_def z ds)) by (rewrite NTH; reflexivity).
    set (pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.pws c) 0) in *.
    set (Lm := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) in *.
    set (LBA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa F LA LBL) in *.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size fst snd] in EPV, SZ.
    assert (INLA : In (bp, bA, bk) LA).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_hsiteS.pay_arenaA in Hblk.
      rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact Hblk. }
    assert (TOB : forall b, In b LA \/ In b LBL ->
              In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock b) LBA).
    { intros b [Hb|Hb]; unfold LBA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.LBa; apply in_or_app; left;
        apply in_map; apply in_or_app; right; apply in_or_app; [left| right]; exact Hb. }
    assert (INB : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap bp) bA bk) LBA)
      by exact (TOB _ (or_introl INLA)).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ bp bA bk HP INB)
      as (_ & (ABKb & _ & KTb & A16b) & _ & _ & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKb.
    (* the stream's blocks: heap blocks of LBA, below lo, apart from F0's frame *)
    assert (LBLB : forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> Lm b = Some blk ->
              In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) LBA).
    { intros b blk _ Lb. apply TOB. right. exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.bmapA_In _ _ _ _ Lb). }
    assert (HB : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       exists p A k,
         In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k) LBA
         /\ In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k)
                (A_serWrapA.fkb1A F0 :: LBA)
         /\ A <= a < A + k).
    { intros a [Ha|(b & [[p' A'] k'] & Hb & Lb & Ha)].
      - exists bp, bA, bk. split; [exact INB|]. split; [right; exact INB|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA in Ha. lia.
      - pose proof (LBLB b _ Hb Lb) as IN. exists p', A', k'. split; [exact IN|]. split; [right; exact IN|].
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size in Ha.
        cbn [fst snd] in Ha. exact Ha. }
    (* the z_stream's cells at ENT's memory: its block is kept by ENT's fk_keep *)
    assert (KZ : forall a, pv <= a < pv + 112 -> m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa a)).
    { intros a Ha. apply FKK; [lia|]. left.
      exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap bp) bA bk).
      split; [exact INB|].
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]. lia. }
    pose proof SREP as SREPx.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_hz,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA0_hz, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA_at_hz in SREPx.
    destruct SREPx as (ds' & _ & (S' & p' & gh' & ZS & _) & _ & (CK & _) & _ & RDI).
    destruct RDI as (_ & _ & _ & (HW1 & _) & _).
    destruct ZS as (CST & CZA & CZF & COP & CTIN & CTOUT & CDT & CADL & (ma & MOK & CMSG) & _ & RTIN & RTOUT & RADL & RDT & _).
    assert (C16 : rw_cells psegs m1 (pv + 16) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_in z))]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.rw_cells_keepA; [exact CTIN|]. intros a _ Ha.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha. apply KZ. lia. }
    assert (C40 : rw_cells psegs m1 (pv + 40) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_out z))]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.rw_cells_keepA; [exact CTOUT|]. intros a _ Ha.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha. apply KZ. lia. }
    assert (C48 : rw_cells psegs m1 (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ma)]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.rw_cells_keepA; [exact CMSG|]. intros a _ Ha.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha. apply KZ. lia. }
    assert (C48M : rw_cells psegs m1 (pv + 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (ma mod 2 ^ 64))])
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.ZBridge.Z_to_bv_mod64; exact C48).
    assert (C88 : rw_cells psegs m1 (pv + 88) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_data_type z))]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.rw_cells_keepA; [exact CDT|]. intros a _ Ha.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha. apply KZ. lia. }
    assert (C96 : rw_cells psegs m1 (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler z))]).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.rw_cells_keepA; [exact CADL|]. intros a _ Ha.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize] in Ha. apply KZ. lia. }
    (* strm->msg's string, and the head's message option *)
    destruct (A_serDefTopA.kd_kstr_defA AI glob_shzA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F) RNG
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m s) LBA LBA
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ARM_STACK_A - 128)
                F0 m m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_msg z) ma
                ERRM GS MI MOK G W1P ltac:(lia) ABK MUE WM0 CM1 RT HP FR3 FR4) as (str & slack & KS & MOEQ).
    (* ser_win at ENT's memory *)
    assert (SWZ1 : shz psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768).
    { eapply (A_serKeptA.ser_inblk_shzA AI _ RNG _ LBA (A_serWrapA.fkb1A F0 :: LBA) _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768 m m1 SH LOI LOA' ltac:(lia) ltac:(lia) FKR);
        [lia| lia| | exact (GSW m GS)| | intros b Hb; right; exact Hb| exact H1].
      - left. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
      - intros x O. apply MUE. apply A_serWrapA.outside_appLA in O as [O _]. exact O. }
    assert (SWK : forall x, shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win <= x
                  < shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
                    + Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win 32768) + 1 ->
                  A_serKeptA.ser_keptA LBA (A_serWrapA.ser_kwinA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F)
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128) F0) x).
    { intros x Hx. left. apply (A_serInfTopA.ki_img_outWA _ RNG _ _ _ _ _ F0 x G ltac:(lia) ABK). right.
      rewrite A_minvA.nshz_val in Hx by lia. rewrite !A_minvA.shadow_of_div in *. unfold SHB in *. clear - Hx. Z.div_mod_to_equations. lia. }
    assert (RSW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FR3| lia| lia]).
    assert (RSWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win)
                     (Z.of_nat (nshz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_ser_win OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.dz_ser_win))).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FR4| |]; rewrite ?A_minvA.nshz_val by lia;
        rewrite !A_minvA.shadow_of_div; unfold SHB; Z.div_mod_to_equations; lia. }
    (* the zlib calls *)
    assert (RT1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ m _ _ _ _ m1 HP H1 RT).
    assert (SREP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA m1 Lm HA pv z ds).
    { apply (SDF m m1 Lm HA pv z ds SREP).
      exact (A_serInfTopA.ki_keeps_entA AI _ RNG _ LBA (A_serWrapA.fkb1A F0 :: LBA) m m1 _ FKK WM0 HP H1 HB). }
    assert (HBZ : exists p A k,
        In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A k)
           (A_serWrapA.fkb1A F0 :: LBA) /\ A <= pv /\ pv + 112 <= A + k)
      by (exists bp, bA, bk; split; [right; exact INB| lia]).
    assert (HBB : forall b blk, In b (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) -> Lm b = Some blk ->
                    In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) (A_serWrapA.fkb1A F0 :: LBA))
      by (intros b blk Hb Lb; right; exact (LBLB b blk Hb Lb)).
    assert (APART : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdStmtA.stk_apartA Lm pv ds
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128))).
    { apply A_serDefTopA.kd_apartA; [lia|]. intros b [[p'' A'] k'] Hb Lb. pose proof (LBLB b _ Hb Lb) as IN.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (_ & _ & BB).
      cbn in BB |- *. lia. }
    assert (SAPT : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_strmA pv a
               \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.fp_blksA Lm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA ds) a ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a /\ (a < F0 \/ F0 + 128 <= a)).
    { intros a Ha. destruct (HB a Ha) as (p & A & k & IN & _ & Hk).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (B0 & _ & _).
      pose proof (A_serWrapA.ser_f0_apartA AI _ RNG _ LBA F0 m1 _ H1 IN) as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in B0, DJ.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. lia. }
    assert (SHW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO
                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_HI - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.A_DSLC_LO)).
    { destruct (GSP m GS) as (_ & SHWm). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw in *.
      exact (wr_at_transport psegs m m1 _ _ SHWm WM0). }
    assert (RF0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F0 128).
    { destruct RFK as (RF & _). eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact RF| lia| lia]. }
    assert (RSF0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of F0) 16).
    { destruct RFK as (_ & RSF & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKR.
      exact (A_serWrapA.ser_shF0_rngA RNG _ F0 RSF FKL FKH ltac:(lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)). }
    (* deflatePending *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds) as [[prc pend] bits] eqn:PND.
    assert (KDP := kd_dpP_ofA AI _ RNG _ LBA (A_serWrapA.fkb1A F0 :: LBA)
                     (A_serWrapA.ser_kwinA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F)
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128) F0)
                     m1 _ _ _ _ F0 pv FR x3 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)) Lm HA z ds prc pend bits
                     SDF DPS PND G ltac:(lia) A2 SREP1 H1 RT1 HB HBZ HBB APART FR3 FR4 SAPT F0P F64 ABK INF RF0 RSF0).
    (* deflateBound: the tables at ENT's memory, their footprint kept by the walk *)
    assert (INLA3 : forall blk, In blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA LA) -> In blk LA).
    { intros blk Hb. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.lib_arenaA in Hb.
      rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact Hb. }
    assert (TBLK : forall a blk, In blk LA ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk <= a
              < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr blk + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size blk ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.in_block LBA a).
    { intros a blk Hb B. exists (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk).
      split; [exact (TOB _ (or_introl Hb))|].
      destruct blk as [[p'' A'] k']. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size in B.
      cbn [fst snd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock
           OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in B |- *.
      lia. }
    assert (TREP1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA).
    { apply (TRF m m1 _ LA HA TREP0). intros a R Ta. split; [| intros WV; exact (WM0 _ WV)].
      destruct (TFP m _ LA HA a TREP0 Ta) as [IH|(blk & Hb & B)].
      - apply MUE. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa. rewrite kd_wz_unsigned by lia.
        exact (proj2 (A_serDefTopA.kd_ihdr_outA _ RNG _ _ _ _ _ F0 a G ltac:(lia) ABK IH)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)).
      - apply (FKK a R). left. exact (TBLK a blk (INLA3 blk Hb) B). }
    assert (TFK : forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) LA HA a ->
              A_serKeptA.ser_keptA LBA (A_serWrapA.ser_kwinA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128) F0) a).
    { intros a R Ta. destruct (TFP m _ LA HA a TREP0 Ta) as [IH|(blk & Hb & B)].
      - left. exact (proj1 (A_serDefTopA.kd_ihdr_outA _ RNG _ _ _ _ _ F0 a G ltac:(lia) ABK IH)).
      - right. left. exact (TBLK a blk (INLA3 blk Hb) B). }
    assert (NUL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds <> 0 ->
       In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds)
          (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d)))
       /\ (forall l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_name
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d))
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds)) = Some l -> In 0 l)
       /\ (forall l, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.GzHeader.gzh_comment
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.hd_lookup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt_heads (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d))
                          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead ds)) = Some l -> In 0 l)).
    { intros NZ. destruct (GZN e z ds INE HPE) as [Z0|(IN0 & HN & HC)]; [contradiction|].
      split; [exact IN0|]. split; [exact HN| exact HC]. }
    assert (LAS : forall blk, In blk LA -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock blk) (A_serWrapA.fkb1A F0 :: LBA))
      by (intros blk Hb; right; exact (TOB _ (or_introl Hb))).
    assert (LAP : forall blk, In blk LA -> snd (fst blk) + snd blk <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F
                                         \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128 <= snd (fst blk)).
    { intros [[p'' A'] k'] Hb. left. pose proof (TOB _ (or_introl Hb)) as IN.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP IN) as (_ & _ & BB).
      cbn in BB |- *. lia. }
    assert (KBND := kd_bndP_ofA AI _ RNG _ LBA (A_serWrapA.fkb1A F0 :: LBA)
                      (A_serWrapA.ser_kwinA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128) F0)
                      m1 _ _ _ _ F0 pv FR x3 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)) Lm HA LA
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) z ds
                      SDF TRF DBS G ltac:(lia) A2 SREP1 TREP1 NUL H1 RT1 HB HBZ HBB APART FR3 FR4 TFK LAS LAP).
    (* deflateGetDictionary *)
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateGetDictionary_m ds) as [rcv dd] eqn:RCVD.
    assert (KGD := fun x22 => kd_gdP_ofA AI _ RNG _ LBA (A_serWrapA.fkb1A F0 :: LBA)
                      (A_serWrapA.ser_kwinA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_L F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_lo F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F - 128) F0)
                      m1 _ _ _ _ F0 pv FR x3 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F)) x22 Lm HA z ds rcv dd
                      SDF GDS RCVD G W1P A2 SREP1 HW1 H1 RT1 HB HBZ HBB APART FR3 FR4 SAPT SWZ1 SWK SHW1 ACID F0P F64 ABK INF RF0 RSF0).
    pose proof (A_serDefTopA.kd_prc_okA ds prc pend bits CK PND) as PNE.
    pose proof (A_serDefTopA.kd_gd_rcvA ds rcv dd RCVD) as RCVR.
    eapply (A_serDefA.kd_bodyA AI HSM0 FREL FFLAG Q RNG _ _ LBA _ _ _ F0 _ _ pv n
              _ _ _ _ (ma mod 2 ^ 64) prc pend bits
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.dboundA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) ds 0)
              rcv dd str slack []
              w0 w1 w2 _ jk m1 FR fc x1 x3 x5 x6 x7 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ac_sp F))
              x11 x12 x13 x14 x15 x16 x17 x23 x24 x28 x29 x30 x31
              KGEO CM1 SC1 FC1 SH1
              (A_serInfTopA.ki_kobjA AI _ RNG _ LBA _ _ _ _ F0 m1 bp bA bk pv G ltac:(lia) H1 INB EPV ltac:(lia) F0P F64 ABK)
              C16 C40 C48M C88 C96 NR RTIN RTOUT RADL RDT KS
              (fun x Hx K => proj1 (A_serDefTopA.kd_tail_outA AI _ RNG _ LBA _ _ _ _ F0 m1 x G ltac:(lia) H1 F64 ABK Hx K))
              (fun x Hx K => proj2 (A_serDefTopA.kd_tail_outA AI _ RNG _ LBA _ _ _ _ F0 m1 x G ltac:(lia) H1 F64 ABK Hx K))
              FRM0 PNE RCVR SWZ1 SWK RSW RSWS KDP KBND KGD).
    intros m' fc' z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z22 z28 z29 z30 z31 FRM' KI.
    apply (POST m' fc' z1 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17
              (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.S_A F)) (wz pv) (wz (F0 + 96)) z22 (wz (F0 + 80)) (wz (F0 + 64))
              z28 z29 z30 z31 FRM').
    assert (SEQ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) n z ds
                  = [] ++ A_serZsA.zs_hd_outA 68 n (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_in z)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_total_out z)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_adler z)
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zs_data_type z)
                           (if ma mod 2 ^ 64 =? 0 then None else Some (map bv_unsigned str))
                        ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZSerPub.ser_pending (prc, pend, bits)
                        ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.ser_u64
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.dboundA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_t d) ds 0)
                        ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.ser_window (rcv, dd)).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZArmsModel.ZSD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec.ZSerPub.ser_def_pub,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dbStmt.dboundA.
      rewrite PND, RCVD. cbn [app]. f_equal. symmetry. apply A_serZsA.zs_hd_out_zhead. exact MOEQ. }
    rewrite SEQ. exact KI.
  Qed.
End SerDefTop.
