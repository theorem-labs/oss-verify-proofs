(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA FrameA FrameOccA CalleeR6a DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdEndWalk1U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcStmtA ZcHkStmtA ZcDeflStmtA ZcLiftA ZcC2TopA1 ZcC2TopA5 ZcC2LoopA1 ZcC2LoopA2 ZcKitA ZcC2EntA1 ZcC2EntA2 ZcC2EntA3 ZcC2EntA4 ZcC2KeepA CompressClientWrapAU ZcMainKitA ZcHkStmtAE CompressClientStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLogC2D. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLogFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA BlkFactsKA LibRepAP A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcHwlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Cells CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.


Local Ltac disj_any H := first [ exact H | (left; disj_any H) | (right; disj_any H) ].
Local Ltac disj_pick H := first [ disj_any H | (destruct H as [H|H]; [disj_pick H | disj_pick H]) | tauto ].

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Local Notation FKBo c F := (AB.mkABlock (AB.ABFake c) F (AF.fk_fsize c)).
Module BK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.RegsFull.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require CompressClientShadowAU.
Section MainA.
  Context {rc : runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FREL : FrameA.fake_release_a AHEAPa.
  Lemma c2m_failA :
    forall (L : ABase.alayout)
      (RNG : footprint)
      (d : DS)
      (s : PStateA)
      (LB LBL : list ablk3)
      (FK : list ABase.ablock)
      (m : mem) (errv : word) (FR' : bvmap 5 word)
      (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (lo dst dlc src dlen level : Z)
      (inb : list Z)
      (junk : list byte)
      (AH : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m),
    let SP : Z := bv_unsigned sp in
    forall (STK : stk psegsAUS m lo SP)
      (ATL : ATOP + 4096 <= lo)
      (SPT : SP <= ABase.al_top L)
      (SP16 : SP mod 16 = 0)
      (SZ : stk_shz0 psegsAUS m SP 65472)
      (RA2 : bv_unsigned ra mod 2 = 0)
      (RLO : rng RNG lo (ABase.al_top L - lo))
      (RLS : rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo))
      (DSTC : rw_cells psegsAUS m dst [CB (Z.to_nat dlen) junk])
      (DL : 0 <= dlen < 2 ^ 31)
      (DLC : rw_cells psegsAUS m dlc [C8 (Z_to_bv 64 dlen)])
      (D8 : dlc mod 8 = 0)
      (CDST : CompressClientStmtAU.zc_clientA AI LB FK SP (dst - 1) (dlen + 1))
      (CDLC : CompressClientStmtAU.zc_clientA AI LB FK SP dlc 8)
      (AP2 : dlc + 8 <= dst \/ dst + dlen <= dlc)
      (DSTI : AddrAUS.img_hi <= dst - 1)
      (DLCI : AddrAUS.img_hi <= dlc)
      (DST47 : dst + dlen <= 2 ^ 47)
      (DLC47 : dlc + 8 <= 2 ^ 47)
      (DAM : amem_rng dlc 8)
      (DAF : amem_rng (AB.al_fake L) AF.FAKESZ)
      (DA8 : AB.al_fake L mod 8 = 0)
      (F : Z)
      (M : mem),
    let FA : Z := ZcKitA.fz_of SP in
    forall (HA1 : AHEAPa L RNG (psa_m s) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) M)
      (F0 : 0 < F)
      (F64 : F mod 64 = 0)
      (ABK : ZcC2TopA1.AB.ablk F (F + 256))
      (FIN1 : ZcC2TopA1.AB.al_fake L <= F)
      (FIN2 : F + 256 <= ZcC2TopA1.AB.al_fake L + ZcC2TopA1.AF.FAKESZ)
      (SV : forall r o : Z, In (r, o) ZcC2EntA1.c2_saved -> cell Segs6a.s6a_segs M (SP - ZcKitA.ZC_SAVE + o) 8 (bv_unsigned (getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r))))
      (FLW : rw_cells psegsAUS M (F + 248) [C8 (Z_to_bv 64 (ZcC2TopA1.AF.fflag L 2 F))])
      (SWF : ShadowWrA.shw Segs6a.s6a_segs M F 256)
      (FMP : forall x : word, F <= bv_unsigned x < F + 256 -> M x <> None)
      (CDL : cell Segs6a.s6a_segs M dlc 8 0)
      (SZ1 : stk_shz0 Segs6a.s6a_segs M FA 4096)
      (FKK : FrameA.fk_keep_out [(dlc, 8)] (map to_ablock (LB ++ LBL) ++ FK) m M)
      (G1 : forall x : word, m x <> None -> M x <> None)
      (Fa1 : SP - 160 - 31 <= FA <= SP - 160)
      (Fa2 : FA mod 32 = 0)
      (AGM' : agree_out ((FA - 4096, SP - FA + 4096) :: FrameA.fake_out L ++ [(shadow_of (FA - 4096), 512); (dlc, 8)]) m M)
      (Ly3 : ABase.al_top L <= 2 ^ 47)
      (AF1 : AddrAUS.img_hi <= ABase.al_fake L)
      (AF2 : ABase.al_fake L + 11571200 <= ATOP)
      (HHI' : 17594333495296 <= lo)
      (LOSP' : lo + 65472 <= SP)
      (UFA : bv_unsigned (zw FA) = FA)
      (SB3 : d_alloc_n (sd_blocks d []) = d_alloc_n d)
      (RF1 : rng RNG (ABase.al_fake L) AFake_iface.FAKESZ)
      (RF2 : rng RNG (AsanEmbed.shad (ABase.al_fake L)) (AsanEmbed.shlen AFake_iface.FAKESZ)),
    let Q1 : option deflate_state * ZRet * DS -> PStateA -> footprint -> machine_state -> Prop := ZcHkStmtAE.d2z_postA_e AI (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp (zw SP) (zw FA) (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32)) (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) L RNG (sd_blocks d []) s (LB ++ LBL) [] (FKBo 2 F :: FK) lo (F + 32) M level MAX_WBITS DEF_MEM_LEVEL Z_DEFAULT_STRATEGY errv FR' in
    let QT : Z * list Z * Z * DS -> PStateA -> footprint -> machine_state -> Prop := fun (r : Z * list Z * Z * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) => let '(rcv, out, dlen') := r.1 in CompressClientWrapAU.zc_postK AI CompressClientWrapAU.ZC_STACK_Z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK m (if ZHooksS.has_deny (ZHooksSFacts.zlog req_zc G0 (fun hk => compress2_m hk dlen inb level) d) then zw 12 else errv) lo dst dlen dlc 0 rcv out dlen' 0 (sd_blocks r.2 (d_blocks r.2 ++ d_blocks d)) s' RNG' ms' in
    forall (r1 : ZRet)
      (d1 : DS)
      (sF : PStateA)
      (RNGF : footprint)
      (msF : machine_state)
      (SH : CompressClientShadowAU.keep m (ms_mem msF))
      (POSTF : Q1 (None, r1, d1) sF RNGF msF),
    implMDA RNGF (zliftD (amallocD RESV) afreeD req_zc G0 (fun _ : zhooks zghost => sret (zr_rc r1, [], 0)) d1) sF QT msF.
  Proof.
    intros L RNG d s LB LBL FK m errv FR' ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 lo dst dlc src dlen level inb junk AH SP STK ATL SPT SP16 SZ RA2 RLO RLS DSTC DL DLC D8 CDST CDLC AP2 DSTI DLCI DST47 DLC47 DAM DAF DA8 F M FA HA1 F0 F64 ABK FIN1 FIN2 SV FLW SWF FMP CDL SZ1 FKK G1 Fa1 Fa2 AGM' Ly3 AF1 AF2 HHI' LOSP' UFA SB3 RF1 RF2 Q1 QT r1 d1 sF RNGF msF SH POSTF.
    pose proof (@ATOP_lo rc) as ALo. pose proof (@ATOP_hi rc) as AHi.
      unfold Q1, ZcHkStmtAE.d2z_postA_e in POSTF. cbv beta iota zeta in POSTF.
      destruct POSTF as (FPL & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                         & fc' & m' & nb & NL & -> & FRM' & ED1 & TK1 & IDB & NDB & LBR1 & HP2 & SO2 & AEF2 & MI2 & RT2
                         & ERR2 & ST2 & SZ2 & KP2 & WR2 & TT2 & DC2 & CK2 & RCB & RCN & -> & ->).
      rewrite UFA in ST2, SZ2, KP2. rewrite SB3 in TK1.
      apply ZcLiftA.zliftD_retA.
      replace (ret_pc (zw ZcC2EntA3.pcz_c2di_ret)) with (zw ZcC2LoopA1.pcz_c2di_r)
        by (apply bv_eq; vm_compute; reflexivity).
      set (rcv := zr_rc r1) in *.
      assert (RC64 : 0 <= rcv mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
      assert (RCNZ : rcv mod 2 ^ 64 <> 0) by (unfold Z_OK in RCN; clear - RCB RCN; Z.div_mod_to_equations; lia).
      assert (EPB2 : PAEF_BLOCK + 12 <= AddrAUS.img_hi /\ RERRNO_A + 4 <= AddrAUS.img_hi /\ 0 <= PAEF_BLOCK
                     /\ 0 <= RERRNO_A) by (vm_compute; repeat split; discriminate).
      assert (FB : AddrAUS.img_hi <= F /\ F + 256 <= ATOP) by (clear - FIN1 FIN2 AF1 AF2; unfold AF.FAKESZ in *; lia).
       
      destruct (@ZcC2LoopA1.c2_fail (OP.mkFP FR' fc') RNGF m'
                  (mkR (zw ZcC2EntA3.pcz_c2di_ret) (zw FA) gp tp t0' t1' t2' (zw SP) (zw FA) (Z_to_bv 64 rcv) a1' a2' a3'
                       a4' a5' a6' a7' (zw F) (zw dlc) (zw (zlength inb)) (zw dlen) (zw src) (zw level) (zw (F + 32))
                       (zw (ZcC2EntA2.zfsh F)) (zw F) (zw (dlc / 2 ^ 3 + 2147450880)) t3' t4' t5' t6')
                  (rcv mod 2 ^ 64) ltac:(rewrite zw_mod; reflexivity) RC64 RCNZ) as (R' & MSF & FRF).
      rewrite !BK.mkst_MS in MSF.
      pose proof (RF.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNGF _ _ MSF)
                    ltac:(cbn [ms_regs MS]; apply RF.rfull_mkR)) as RFR'.
      cbn [ms_regs MS] in RFR'.
       
      assert (HP3 : AHEAPa L RNGF (psa_m sF) (FKBo 2 F :: map to_ablock (LB ++ LBL) ++ FK) m').
      { eapply (AM.AI_perm AI); [| exact HP2]. rewrite !app_nil_r. apply Permutation_sym, Permutation_middle. }
      assert (KDR : forall A n, AddrAUS.img_hi <= A -> (A + n <= F + 32 \/ F + 144 <= A) ->
                      (forall a, A <= a < A + n ->
                         AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a) ->
                      forall x : word, A <= bv_unsigned x < A + n -> m' x = M x).
      { intros A n HAi HSi HCi x Hx. rewrite <- (zw_u x).
        refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) (HCi _ Hx) _)).
         
        unfold ZcHkStmtAE.writes.
        first [ (clear - HAi HSi Hx EPB2; lia) | idtac "FB28-L413"; lia ]. }
      assert (FRC : forall a, F <= a < F + 256 ->
                      AM.aclient_addr (AM.aci AI) (map to_ablock ((LB ++ LBL) ++ []) ++ FKBo 2 F :: FK) FA a).
      { intros y Hy. right. right. left. exists (FKBo 2 F). split; [apply in_or_app; right; left; reflexivity|].
        cbn [AB.ab_addr AB.ab_size]. rewrite ZcC2TopA1.fk_fsize2. lia. }
      assert (FLW' : rw_cells psegsAUS m' (F + 248) [C8 (Z_to_bv 64 (AF.fflag L 2 F))]).
      {  
        apply (ZcC2KeepA.rw_cells_keep_pw M m');
          [first [ (clear - FB; lia) | idtac "FB29-L419"; lia ] | first [ (cbn; clear - FB AHi; lia) | idtac "FB30-L419"; (cbn; lia) ]
          | | exact FLW].
        intros x Hx. cbn in Hx.
        apply (KDR (F + 248) 8);
          [first [ (clear - FB; lia) | idtac "FB31-L420"; lia ] | first [ (right; clear - FB; lia) | idtac "FB32-L420"; lia ]
          | intros y Hy; apply FRC; first [ (clear - Hy; lia) | idtac "FB33-L420"; lia ]
          | first [ (clear - Hx; lia) | idtac "FB34-L420"; lia ] ]. }
      assert (SV' : forall r o, In (r, o) ZcC2EntA1.c2_saved ->
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell Segs6a.s6a_segs m' (bv_unsigned sp - ZcKitA.ZC_SAVE + o) 8
                  (bv_unsigned (getr (mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 ra ra ra ra) (Z_to_bv 5 r)))).
      { intros r o Hro. pose proof (ZcC2EntA4.c2_saved_off r o Hro) as Ho.
        rewrite <- (ZcMainKitA.c2_saved_regs ra sp gp tp t0 t1 t2 s0 s1 (zw dst) (zw dlc) (zw src) (zw (zlength inb)) (zw level)
                      a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 r o Hro).
         
        apply (ZcC2TopA1.cell_keep_pw M m');
          [first [ (change (bv_unsigned sp) with SP; clear - Ho LOSP' HHI'; unfold ZcKitA.ZC_SAVE; lia)
                 | idtac "FB13-L556"; (unfold ZcKitA.ZC_SAVE; lia) ]
          |first [ (change (bv_unsigned sp) with SP; clear - Ho SPT Ly3; unfold ZcKitA.ZC_SAVE; lia)
                 | idtac "FB14-L556"; (unfold ZcKitA.ZC_SAVE; lia) ]
          | | exact (SV r o Hro)].
        intros x Hx. unfold ZcKitA.ZC_SAVE in Hx.
        apply (KDR (SP - 104) 104);
          [first [ (clear - FB ATL LOSP'; lia) | idtac "FB15-L557"; lia ]
          |first [ (right; clear - FB ATL LOSP'; lia) | idtac "FB16-L557"; lia ]
          |intros y Hy; left; first [ (clear - Hy Fa1 SPT Ly3; lia) | idtac "FB17-L557"; lia ]
          |first [ (change (bv_unsigned sp) with SP in Hx; clear - Hx Ho; lia) | idtac "FB18-L557"; lia ] ]. }
      assert (WF' : forall x : word, F <= bv_unsigned x < F + 8 -> m' x <> None).
      { intros x Hx.
        rewrite (KDR F 8 ltac:(first [ (clear - FB; lia) | idtac "FB19-L559"; lia ])
                         ltac:(first [ (left; clear - FB; lia) | idtac "FB20-L559"; lia ])
                         ltac:(intros y Hy; apply FRC; first [ (clear - Hy; lia) | idtac "FB21-L559"; lia ]) x Hx).
        apply FMP. first [ (clear - Hx; lia) | idtac "FB22-L559"; lia ]. }
      assert (EZ : ZcC2EntA2.zfsh F = shadow_of F) by (rewrite ShadowSym.shadow_of_div; reflexivity).
      assert (WS' : forall x : word, ZcC2EntA2.zfsh F <= bv_unsigned x < ZcC2EntA2.zfsh F + 32 -> m' x <> None).
      { intros x Hx.
        assert (NZ : Z.of_nat (nshz F 256) = 32).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. clear - F64 F0. Z.div_mod_to_equations. lia. }
        assert (MX : M x <> None).
        { unfold ShadowWrA.shw in SWF. rewrite NZ in SWF.
          exact (ZdDeflRepA.mapped_of_wr_atA M _ 32 SWF ltac:(right; rewrite <- EZ; unfold ZcC2EntA2.zfsh;
                   change (2 ^ 3) with 8; clear - F0; Z.div_mod_to_equations; lia) x ltac:(rewrite <- EZ; exact Hx)). }
        rewrite <- (zw_u x). rewrite <- (zw_u x) in MX.
        intros EN0. apply MX. rewrite <- EN0. symmetry.
        refine (proj1 (KP2 (bv_unsigned x) (OP.u64_range x) _ _)).
        - right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
          split; [| symmetry; apply AM.shad_unshad].
          right. right. exists 2, F, (AF.fk_fsize 2). split; [apply in_or_app; right; left; reflexivity|].
          rewrite ZcC2TopA1.fk_fsize2. unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx |- *. change (2 ^ 3) with 8 in Hx.
          clear - Hx F64. Z.div_mod_to_equations. lia.
        - unfold ZcHkStmtAE.writes. unfold ZcC2EntA2.zfsh in Hx. change (2 ^ 3) with 8 in Hx.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF', FIN2.
          clear - Hx DAF' FIN1 FIN2 EPB2. Z.div_mod_to_equations. lia. }
       
       
      assert (RSP : rng RNGF (bv_unsigned sp - 160) 160).
      { apply (ZcC2KeepA.rng_fpk_atop L RNG RNGF _ _ FPL); [clear - LOSP' SPT ATL; lia|].
        apply (rng_sub _ _ _ _ _ RLO); clear - LOSP' SPT; lia. }
      assert (RFF : rng RNGF F 256).
      { apply (ZcC2KeepA.rng_fpk_ablk L RNG RNGF _ _ FPL); [exact ABK|].
        apply (rng_sub _ _ _ _ _ RF1); clear - FIN1 FIN2; unfold AF.FAKESZ in *; lia. }
      assert (RFS : rng RNGF (ZcC2EntA2.zfsh F) 32).
      { apply (ZcC2KeepA.rng_fpk_fake L RNG RNGF _ _ FPL);
          [clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
           rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
          |clear - FIN1 FIN2; unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
           rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia|].
        apply (rng_sub _ _ _ _ _ RF2); clear - FIN1 FIN2 F64 DA8 F0;
          unfold ZcC2EntA2.zfsh, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AF.FAKESZ in *;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia. }
      pose proof (ZcC2TopA5.c2_release AI FREL FFA L RNGF (psa_m sF) (map to_ablock (LB ++ LBL) ++ FK) m' R' FR' fc'
                    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F (rcv mod 2 ^ 64) RFR'
                    (eq_trans (FRF 8%bv) (zw_u sp)) (eq_trans (FRF 10%bv) (eq_sym (zw_mod rcv)))
                    (FRF 25%bv) (FRF 26%bv) (FRF 18%bv)
                    (FRF 3%bv) (FRF 4%bv)
                    ltac:(clear - LOSP' HHI' SPT Ly3; lia) SP16 RA2 RC64 HP3 F0 F64 ABK
                    ltac:(clear - FB ATL LOSP'; lia) ltac:(clear - ATL LOSP'; lia)
                    ltac:(clear - HHI' LOSP' SPT Ly3; unfold amem_rng, SHB, HIGHMEM_LO; lia)
                    FLW' SV' MI2 RT2 WF' WS' RSP RFF RFS) as REL.
      destruct REL as (ms2 & MS2 & Q2).
      exists ms2. split; [eapply mstepsF_trans; [exact MSF| exact MS2]|].
      destruct Q2 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                      & m'' & -> & HP4 & AG4 & G4 & MI4 & RT4).
      destruct (FFA L RNGF (psa_m sF) _ m' 2 F (AF.fk_fsize 2) HP3 (or_introl eq_refl))
        as (_ & _ & _ & FLtop & _ & _ & FLbnd & _ & _).
      assert (IMGR : forall A n, 0 <= A -> A + n <= AddrAUS.img_hi ->
                       disj_franges [(F, 8); (ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] A n).
      { intros A n HA0 HAn x Hx Hin. cbn [in_franges] in Hin. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
        clear - Hx Hin FB FLbnd AF1 HA0 HAn F0. Z.div_mod_to_equations. lia. }
       
      assert (KM : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                     ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) -> ~ (RERRNO_A <= a < RERRNO_A + 4) ->
                     m'' (Z_to_bv 64 a) = M (Z_to_bv 64 a)).
      { intros x Hx HC N2 N3.
        rewrite (ZcC2KeepA.c2_keep_rel AI FFA L RNGF (psa_m sF) _ m' m'' SP F x HP3 DAF FIN1 FIN2 F64
                   ltac:(clear - ATL LOSP'; lia) AG4 Hx HC).
        refine (proj1 (KP2 x Hx _ _)).
        - eapply ZcMainKitA.aclient_addr_mono; [| exact (ZcC2KeepA.aclient_addr_sp _ _ SP FA x ltac:(clear - Fa1; lia) HC)].
          intros b Hb. rewrite ?app_nil_r. apply in_app_or in Hb. apply in_or_app.
          destruct Hb as [Hb|Hb]; [left; exact Hb| right; right; exact Hb].
        - intros [Y|[Y|Y]]; [| exact (N2 Y)| exact (N3 Y)].
          unfold LibRepA.fp_strmA in Y.
          apply (proj1 (ZcC2KeepA.frame_notclient AI FFA L RNG (psa_m s) _ M SP F x HA1 DAF FIN1 FIN2 F64
                          ltac:(clear - ATL LOSP'; lia) HC)).
          clear - Y. lia. }
      assert (KALL : forall a, 0 <= a < 2 ^ 64 -> AM.aclient_addr (AM.aci AI) (map to_ablock (LB ++ LBL) ++ FK) SP a ->
                       ~ (dlc <= a < dlc + 8) -> ~ (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) ->
                       ~ (RERRNO_A <= a < RERRNO_A + 4) -> m'' (Z_to_bv 64 a) = m (Z_to_bv 64 a)).
      { intros x Hx HC N1 N2 N3. rewrite (KM x Hx HC N2 N3).
        exact (ZcC2KeepA.c2_keep_tK AI L RNG (psa_m s) _ m M SP FA lo dlc x 65472 AH DAF AGM' FKK SZ ltac:(clear; lia)
                 SZ1 ATL LOSP'
                 ltac:(clear - SPT Ly3; lia) ltac:(clear - Fa1; lia) Fa2 Hx HC N1). }
       
      assert (KSH : forall P n, ATOP <= P -> P mod 8 = 0 -> 0 < n -> P + n <= 2 ^ 47 ->
                      shz0 Segs6a.s6a_segs m P n -> shz0 Segs6a.s6a_segs m'' P n).
      { intros P n HP1 HP8 Hn HPn S.
        apply (ZcC2KeepA.shz0_keep_pw m m'' P n); [| | | exact S].
        - unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - HP1 ALo. Z.div_mod_to_equations. lia.
        - unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          clear - HP1 ALo Hn HPn. Z.div_mod_to_equations. lia.
        - intros x Hx. rewrite <- (zw_u x).
          assert (XB : ATOP <= 8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF) < 2 ^ 47 /\ 2147450880 <= bv_unsigned x
                       < 17594333495296).
          { unfold nshz, shadow_of, SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF in Hx |- *. rewrite !Z.shiftr_div_pow2 in Hx by lia.
            change (2 ^ 3) with 8 in Hx. clear - Hx HP1 HP8 Hn HPn ALo AHi. Z.div_mod_to_equations. lia. }
          apply KALL; [apply OP.u64_range| | | |].
          + right. right. right. exists (8 * (bv_unsigned x - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF)).
            split; [left; clear - XB; lia| symmetry; apply AM.shad_unshad].
          + clear - XB DAM. unfold amem_rng, SHB, HIGHMEM_LO in DAM. lia.
          + clear - XB EPB2. lia.
          + clear - XB EPB2. lia. }
       
      unfold QT. cbv beta iota. unfold CompressClientWrapAU.zc_postK.
      split; [exact FPL|].
      exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', FR', fc', m'', junk.
      split; [rewrite zw_mod; reflexivity|].
      split; [exact FRM'|].
      assert (EB : d_blocks d1 = []) by (rewrite ED1; destruct d; reflexivity).
      assert (EDD : sd_blocks d1 (d_blocks d1 ++ d_blocks d) = sd_alloc_n d (d_alloc_n d1)).
      { rewrite EB. rewrite ED1 at 1. destruct d; reflexivity. }
      assert (EA : forall k, d_alloc_n (sd_alloc_n d k) = k) by (intros k; destruct d; reflexivity).
      rewrite EDD, !EA.
      split; [reflexivity|].
      split; [clear - TK1; unfold A_d2wStmt.D2W_TICKS, CompressClientStmtAU.ZC_TICKS_A in *; lia|].
      split; [exact HP4|]. split; [exact SO2|].
      split.
      { apply (ZcMainKitA.aef_cells_eqdA m'' d1); [exact (ZcMainKitA.aef_cells_agreeA m' m'' d1 _ AEF2 AG4 IMGR)| | |].
        all: rewrite ED1; destruct d; reflexivity. }
      split; [exact MI4|]. split; [exact RT4|].
      split.
      { rewrite ZcLogC2D.zlc2_compress2_den. unfold ZcHkStmtAE.d2z_errnoA in ERR2.
        rewrite ZcLogC2D.zlc2_zlogD_sdb in ERR2. pose proof ERR2 as HE.
        exact (ZcMainKitA.img_cells_agreeA m' m'' _ _ _ HE AG4 IMGR ltac:(clear - EPB2; lia) ltac:(cbn; clear - EPB2; lia)). }
      split.
      { eapply CompressClientShadowAU.keep_trans; [exact SH|].
        intros A n W _. eapply wr_at_transport; [exact W|exact (ShadowKitA.wmono_grow psegsAUS m' m'' G4)]. }
      split.
      { assert (STKM : stk psegsAUS M FA SP).
        { pose proof (ZcC2TopA0.stk_growZ m M lo SP SP STK G1 ltac:(clear - HHI'; lia) ltac:(lia)) as (S0 & S1 & S2).
          split; [clear - S0 S1 Fa1 LOSP'; lia|]. split; [clear - S0 S1 Fa1 LOSP'; lia|].
          intros y Hy. apply S2. clear - Hy Fa1 LOSP'. lia. }
        assert (STKm' : stk psegsAUS m' FA SP).
        { apply (ZcC2KeepA.stk_keep_pw M m' FA SP STKM ltac:(clear - FB ATL LOSP' Fa1 HHI'; lia)).
          intros x Hx. apply (KDR FA (SP - FA)); [clear - FB ATL LOSP' Fa1 HHI'; lia| clear - FB ATL LOSP' Fa1; lia
                                                  | intros y Hy; left; clear - Hy SPT Ly3; lia| clear - Hx; lia]. }
        apply (ZcC2TopA0.stk_growZ m' m'' lo SP SP); [| exact G4| clear - HHI'; lia| lia].
        exact (stk_merge psegsAUS m' lo FA SP ST2 STKm' ltac:(clear - Fa1 LOSP'; lia)). }
      split.
      { change CompressClientWrapAU.ZC_STACK_Z with 65472. unfold stk_shz0. unfold stk_shz0 in SZ.
        unfold stk_shz0, A_d2wStmt.D2W_STACK_A in SZ2.
        assert (SA : shz0 Segs6a.s6a_segs m (SP - 65472) (FA - 8192 - (SP - 65472))).
        { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
            clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
        assert (SC : shz0 Segs6a.s6a_segs m FA (SP - FA)).
        { eapply (ZcC2EntA4.zc_shz0_mid m (SP - 65472) 65472); [exact SZ | | | | | | reflexivity | |];
            clear - Fa1 Fa2 SP16 LOSP' HHI'; Z.div_mod_to_equations; lia. }
        assert (SB : shz0 Segs6a.s6a_segs m'' (FA - 8192) 8192).
        { eapply (ShadowE1.shz0_agree Segs6a.s6a_segs _ m' m''); [exact AG4| | exact SZ2].
          intros x Hx Hin. cbn [in_franges] in Hin.
          assert (EN : Z.of_nat (nshz (FA - 8192) 8192) = 1024).
          { unfold nshz. rewrite !Z.shiftr_div_pow2 by (clear - LOSP' HHI' Fa1; lia). change (2 ^ 3) with 8.
            clear - Fa2 Fa1 LOSP' HHI'. Z.div_mod_to_equations. lia. }
          rewrite EN in Hx. unfold shadow_of, SHB in Hx. rewrite Z.shiftr_div_pow2 in Hx by (clear - LOSP' HHI' Fa1; lia).
          change (2 ^ 3) with 8 in Hx. unfold ZcC2EntA2.zfsh in Hin. change (2 ^ 3) with 8 in Hin.
          pose proof DAF as DAF'. unfold amem_rng, AF.FAKESZ, SHB, HIGHMEM_LO in DAF'. unfold AF.FAKESZ in FIN2.
          clear - Hx Hin FB FLbnd DAF' FIN1 FIN2 Fa1 LOSP' ATL HHI' F0 SPT Ly3. Z.div_mod_to_equations. lia. }
        assert (E65 : 65472 = (FA - 8192 - (SP - 65472)) + 8192 + (SP - FA)) by lia.
        rewrite E65 at 2.
        apply (ShadowKitA.shz0_app psegsAUS m'' (SP - 65472) (FA - 8192 - (SP - 65472) + 8192) (SP - FA));
          [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| clear - Fa1; lia| clear - SP16; Z.div_mod_to_equations; lia
          | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3; lia| |].
        - apply (ShadowKitA.shz0_app psegsAUS m'' (SP - 65472) (FA - 8192 - (SP - 65472)) 8192);
            [clear - LOSP' HHI'; lia| clear - Fa1 LOSP'; lia| lia| clear - SP16; Z.div_mod_to_equations; lia
            | clear - Fa2; Z.div_mod_to_equations; lia| clear - SPT Ly3 Fa1; lia| |].
          + apply KSH; [clear - LOSP' ATL; lia| clear - SP16; Z.div_mod_to_equations; lia| clear - Fa1 LOSP'; lia
                       | clear - Fa1 SPT Ly3; lia| exact SA].
          + replace (SP - 65472 + (FA - 8192 - (SP - 65472))) with (FA - 8192) by lia. exact SB.
        - replace (SP - 65472 + (FA - 8192 - (SP - 65472) + 8192)) with FA by lia.
          apply KSH; [clear - LOSP' ATL Fa1; lia| clear - Fa2; Z.div_mod_to_equations; lia| clear - Fa1; lia
                     | clear - SPT Ly3; lia| exact SC]. }
      split.
      { intros x Hx HC HX.
        assert (E : m'' (Mem.wa x) = m (Mem.wa x)).
        { apply KALL; [exact Hx| exact HC| | |];    
            intros Y; apply HX; unfold CompressClientStmtAU.zcXA, A_hookStmt.hook_XA; disj_pick Y. }
        split; [exact E|]. intros W. rewrite (ZcC2KeepA.wview_eqA m m'' _ E). exact W. }
      split; [match goal with |- ?z <= _ => replace z with 0 by reflexivity end; clear - DL; lia|]. split; [constructor|].
      split.
      { apply (ZcC2KeepA.rw_cells_recastA m'' dst [CB (Z.to_nat dlen) junk]).
        - apply (ZcC2KeepA.rw_cells_keep_pw m m''); [clear - DSTI; lia| cbn; clear - DL DST47; lia| | exact DSTC].
          intros x Hx. cbn [Lib.Cells.cells_size csize] in Hx. rewrite Nat.add_0_r, Z2Nat.id in Hx by lia.
          rewrite <- (zw_u x). apply KALL; [apply OP.u64_range| | | |].
          + exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDST (bv_unsigned x) ltac:(clear - Hx; lia))).
          + clear - Hx AP2. lia.
          + clear - Hx EPB2 DSTI. lia.
          + clear - Hx EPB2 DSTI. lia.
        - destruct DSTC as [[W _] _]. match goal with |- context [Z.to_nat (dlen - ?z)] => replace (dlen - z) with dlen by (change z with 0; lia) end.
          exact (conj eq_refl (conj (proj1 W) I)).
        - reflexivity. }
      split.
      { assert (DLM : rw_cells psegsAUS M dlc [C8 (Z_to_bv 64 0)])
          by exact (ZdDeflRepA.rw8_of_cellA m M dlc 0 _ DLC (ShadowKitA.wmono_grow psegsAUS m M G1) CDL).
        apply (ZcC2KeepA.rw_cells_keep_pw M m''); [clear - DLCI; lia| cbn; clear - DLC47; lia| | exact DLM].
        intros x Hx. cbn in Hx. rewrite <- (zw_u x). apply KM; [apply OP.u64_range| | |].
        + exact (ZcMainKitA.aclient_addr_mono _ _ _ _ _ (ZcMainKitA.lbk_sub LB LBL FK) (CDLC (bv_unsigned x) ltac:(clear - Hx; lia))).
        + clear - Hx EPB2 DLCI. lia.
        + clear - Hx EPB2 DLCI. lia. }
      split; [intros C; exfalso; exact (C eq_refl)|].
      split; [exact RCB|]. split; [reflexivity|]. split; [apply Z.le_refl| reflexivity].
  Qed.

End MainA.
