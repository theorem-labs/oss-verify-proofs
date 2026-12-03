(*           (                )             retarget to the r2 ASan pin of 11-15        
   D17b/DUA/Sp/A_locCallA.v (md5                                 ) by           's recipe (relabel: no change; repath;
   strmap: no change); names kept (   (c)). HAND PORT (addr-audit flagged the 11-15 layout decimals), proof lines only:
   the callees' stack allowance literal -> (ARM_STACK_A - 704) (same value on r2, ArmStmtA's note); the 11-15 image top
   literal -> AddrA.img_hi (r2's ABase.AIMG_HI; LARGER than the 11-15 value, so the 11-15 IH assert is false on r2 and
   goes, FBi states the bound used); the fake-frame bounds re-derived from r2's actx_okA / actx_siteA (V at
   ac_fr F + 480). Built over       l0rt + my Tr2/Sp/A11_topCA edition 1 (      ). *)
(*                   (G2 piece 4): THE ORIGINAL ASan IMAGE (dsl_step inlined in target_run): ONE GENERAL CALL
   LEMMA FOR THE ARMS WITH int LOCALS, at the CONCRETE representation (the     's word of       ): [pend_locA]:
   deflatePending(s, &l1, &l2) where l1 and l2 are ANY two 4-byte locals of target_run's fake frame (in
   [FB + 32, FB + 480), l1 below l2), from the opened invariant, with the invariant closed over the call's whole
   write set (the two locals and the free stack) at once. It is my arm 11 stage 2 (A11_topCA.q11_c2A; the manner
   of       's arm 7 top) with the two locals' places, the return address and the callee-saved registers as
   parameters, and WITHOUT the arm's own bookkeeping of the locals' rest: the continuation gets a pointwise kept
   fact for the fake frame but the two locals and for the locals' whole shadow run, from which an arm transports
   what it holds. Arm 9 uses it twice (its two deflatePending calls); arm 11's stage 2 is an instance (not yet
   re-stated over it). The three small helpers it stands on are cited from A11_topCA's Section Help11 (my marked
   copies of       's arm 7 helpers; they move with those). No unproved lemma and no assumed constant (r2 port: the
   11-15 sentence reworded for the forbidden-word gate). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA FrameShA FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA .
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA .
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo RelroLawsA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS A_libfullA A_ksiteA A_noteKeepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA .
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A38_kitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_leavesA .                (* r4 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA ZdStmt2A .
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateApi2 Deflate.
   (* r4: the note's line (image-free lemmas of it) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A11_topCA.

Section LocCallA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.

  Lemma pend_locA : forall {B : Type} (k : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
      (F : actxA) (RNG1 : footprint) (m6 : mem) (d3 : DS) (s1 : PStateA) (c3 : vmc) (LA LBL : list ablk3)
      (errv : word) (frame : list cell) (slot : N) (hn pv pendc bitsc ra : Z) (z : zstrm) (ds : deflate_state)
      (jp jb : word)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR3 : bvmap 5 word) (fc3 : bv 32)
      (x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m6 c3 LA LBL errv ->
    rw_cells psegs m6 (ac_s1 F) frame -> ac_s1 F + Z.of_nat (cells_size frame) = ac_sp F ->
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG1 ->
    ac_fr F + 32 <= pendc -> pendc + 4 <= bitsc -> bitsc + 4 <= ac_fr F + 480 -> pendc mod 4 = 0 -> bitsc mod 4 = 0 ->
    rw_cells psegs m6 pendc [C4 jp] -> rw_cells psegs m6 bitsc [C4 jb] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA RNG1 m6 pendc 4 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA RNG1 m6 bitsc 4 ->
    (slot < 16)%N -> nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
    nthN slot (pws c3) 0 = pv -> 0 < pv < 2^64 ->
    0 <= ra < 2^64 -> ra mod 2 = 0 -> frm0 fc3 ->
    (forall (m7 : mem) (rcv pending bits : Z) (LA7 LBL7 : list ablk3) (errv7 : word) (fc7 : bv 32)
            (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       DeflateApi2.deflatePending14_m ds = (rcv, pending, bits) ->
       MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3 LA7 LBL7 errv7 ->
       rw_cells psegs m7 (ac_s1 F) frame ->
       presFA AI F (winArmA F) m6 m7 ->
       (forall a, (ac_fr F + 32 <= a < ac_fr F + 480 /\ ~ (pendc <= a < pendc + 4) /\ ~ (bitsc <= a < bitsc + 4))
                  \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 -> m7 (Mem.wa a) = m6 (Mem.wa a)) ->
       rw_cells psegs m7 pendc [C4 (if rcv =? Z_STREAM_ERROR then jp else wz pending)] ->
       rw_cells psegs m7 bitsc [C4 (if rcv =? Z_STREAM_ERROR then jb else wz bits)] ->
       -2^31 <= rcv < 2^31 -> 0 <= pending < 2^32 -> -2^31 <= bits < 2^31 -> frm0 fc7 ->
       implMDA RNG1 (k d3) s1 Q
         (MS (mkR (wz ra) (wz (ac_s1 F)) x3 x4 t0' t1' t2' x8 (wz (ac_s1 F)) (wz rcv)
                  a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6')
             FR3 (ret_pc (wz ra)) fc7 None m7 (seg_rom psegs))) ->
    implMDA RNG1 (k d3) s1 Q
      (MS (mkR (wz ra) (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz pv) (wz pendc) (wz bitsc) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR3 (wz AddrA.f_deflatePending) fc3 None m6 (seg_rom psegs)).
  Proof.
    intros B k F RNG1 m6 d3 s1 c3 LA LBL errv frame slot hn pv pendc bitsc ra z ds jp jb Q FR3 fc3
           x3 x4 x5 x6 x7 x8 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           MO FRM FSZ AOK ESP FP1 PL1 PL2 PL3 PM4 BM4 CLP CLB SLP SLB SLT NTH3 PWS3 PVR RAR RAE FC3 KK.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    (*           (r2): LAY mirrors         's r2 A38_kitA.layout38A word for word (      ) *)
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO). unfold ARM_STACK_A in S1a.   (* r2: ARM_STACK_A is an atom to lia *)
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    (*           (r2): the 11-15 image-top literal -> AddrA.img_hi (r2's ABase.AIMG_HI, what ablk states) *)
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (SHD : shadow_of (ac_fr F) = ac_fr F / 8 + SHB) by apply shadow_of_div.
    (*           (r2): 11-15's IH (img_hi below the 11-15 image-top literal) is false on r2; FBi states the bound the
       two uses below need, from ablk (FKF) directly *)
    assert (FBi : AddrA.img_hi <= ac_fr F) by (clear - FWIN; lia).
    pose proof FP1 as (FSTK1 & FSTKS1 & FIMG1 & FIMGS1 & _).
    pose proof MO as (V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26 & IB36 & ERR6 & SPC6
                      & MI6 & STK6 & AUX6 & RT6 & SZS6 & SW6 & SZV6 & GS6 & VH6 & PEN6).
    fold (LBa F LA LBL) in HP6.
    (* every heap block of the invariant: apart from target_run's fake frame, and app memory *)
    assert (BF : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                 (ab3_addr b + ab3_size b <= ac_fr F
                  \/ ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf <= ab3_addr b)
                 /\ ((AddrA.img_hi <= ab3_addr b /\ ab3_addr b + ab3_size b <= 2147446784)
                     \/ (17594333495296 <= ab3_addr b /\ ab3_addr b + ab3_size b <= ATOP))).
    { intros b Hb. destruct b as [[pb' Ab'] kb'].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP6
                    (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ INF) ltac:(discriminate)) as D.
      pose proof (blkA_range AI _ _ _ F LA LBL m6 _ HP6 Hb) as (R1 & R2 & R3).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in R1.
      unfold ab3_addr, ab3_size in R1, R2, R3 |- *. cbn in D, R1, R2, R3 |- *. clear - D R1. split; [lia| exact R1]. }
    (* the slot's stream at m6 *)
    destruct (A11_topCA.q11_slotA m6 d3 (pws c3) LA LBL slot hn z ds pv LR6 SLT NTH3 PWS3)
      as (HA & zb & INzb & EPV & ZSZ & SRZ).
    set (L6 := bmapA (d_blocks d3) LBL) in *.
    assert (INzbL : In zb (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. pose proof (LibRepAP.pay_arenaA_sub LA zb INzb) as X0.
      rewrite (lib_scr_tailA LA). apply in_or_app. left. exact X0. }
    destruct (BF _ INzbL) as (DZF & ZBK).
    pose proof (In_LBa_l F LA LBL zb INzbL) as INzbB.
    destruct zb as [[zp zA] zn].
    unfold ab3_addr, ab3_size in EPV, ZSZ, DZF, ZBK. cbn [fst snd] in EPV, ZSZ, DZF, ZBK.
    unfold to_ablock in INzbB. cbn [fst snd] in INzbB.
    assert (ZBL : AddrA.img_hi <= zA /\ zA + zn <= ATOP) by (clear - ZBK AL; lia).
    assert (LBK6 : forall b blk, L6 b = Some blk -> In blk LBL) by (intros b blk H; exact (LibRepAP.bmapA_In _ _ _ _ H)).
    (* the free stack for the call: [ac_lo + 4096, s1) *)
    destruct (stk_split psegs m6 (ac_lo F) (ac_s1 F) (ac_sp F) STK6 ltac:(lia)) as [STL6 STH6].
    destruct (stk_split psegs m6 (ac_lo F) (ac_lo F + 4096) (ac_s1 F) STL6 ltac:(lia)) as [STa STL6'].
    (* ==== deflatePending(s, &l1, &l2) ==== *)
    apply A_zallocA.implMDA_prefix.
    destruct (DeflateApi2.deflatePending14_m ds) as [[rcv pending] bits] eqn:EDP.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_cut.
    { eapply (PEND RNG1 L6 HA m6 FR3 fc3) with (lo := ac_lo F + 4096) (pendc := pendc) (bitsc := bitsc)
                                             (jp := jp) (jb := jb).
      - exact SRZ.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_preA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PENDING_STACK_A.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact MI6|]. split; [exact RT6|]. split; [exact STL6'|]. split; [lia|].
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
        split; [clear - A32 ESPn; Z.div_mod_to_equations; lia|].
        split.
        + unfold stk_shz0 in *.
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.ShadowKitA.shz0_sub psegs m6 (ac_sp F - ARM_STACK_A) ARM_STACK_A);
            [| | | | | exact SZS6]; unfold ARM_STACK_A in *; lia.
        + split; [rewrite (unsigned_lit ra) by lia; exact RAE| exact FC3].
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.stk_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.strm_ivlsA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        constructor; [right; cbn [fst snd]; lia|].
        eapply Forall_impl; [| apply (A11_topCA.blk_ivls_below11 L6 _ (ac_lo F + 4096))]; [intros iv X0; right; exact X0|].
        intros b blk Hb.
        destruct (BF blk ltac:(apply in_or_app; right; apply in_or_app; right; exact (LBK6 b blk Hb))) as (_ & X0).
        unfold ab3_addr, ab3_size in X0. clear - X0 S1c AL. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.zd_fpA.
        rewrite (unsigned_lit (ac_s1 F)) by lia.
        split; [exact FIMG1|].
        split; [exact FIMGS1|].
        split.
        { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| |];
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.PENDING_STACK_A; lia. }
        split.
        + unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m6 zp zA zn P n HP6 INzbB); lia.
        + intros b blk Hb HL. pose proof (LBK6 b blk HL) as HbL.
          pose proof (In_LBa_l F LA LBL blk ltac:(apply in_or_app; right; apply in_or_app; right; exact HbL)) as INBk.
          destruct blk as [[bp bA] bn]. unfold to_ablock in INBk. cbn [fst snd] in INBk |- *.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
          eapply (A_ksiteA.blk_factsK AI _ _ _ _ m6 bp bA bn P n HP6 INBk); lia.
      - exact CLP.
      - exact CLB.
      - exact PM4.
      - exact BM4.
      - clear - FBi PL1. lia.
      - clear - FBi PL1 PL2. lia.
      - left. clear - FBb S1c PL2 PL3. lia.
      - left. clear - FBb S1c PL3. lia.
      - left. exact PL2.
      - intros a Ha. split.
        + unfold fp_strmA. clear - Ha DZF EPV ZSZ FS PL1 PL2 PL3. lia.
        + intros (b & blk & Hb & HL & Hr). pose proof (LBK6 b blk HL) as HbL.
          assert (HbA : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HbL).
          destruct (BF blk HbA) as (DBF & _).
          destruct blk as [[bp bA] bn]. unfold ab3_addr, ab3_size in Hr, DBF. cbn [fst snd] in Hr, DBF.
          clear - Ha Hr DBF FS PL1 PL2 PL3. lia.
      - exact SLP.
      - exact SLB. }
    cbv beta. intros ms7 PO7. rewrite EDP in PO7. cbv beta iota in PO7.
    destruct PO7 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc7 & m7 & -> & FRM7
                     & RCR & MU67 & WM67 & MI7 & RT7 & ST7 & SZ7 & SREP7 & PNR & BTR & LP7 & LB7).
    rewrite (unsigned_lit (ac_s1 F)) in MU67, ST7, SZ7 by lia.
    cbn [app] in MU67.
    (* ---- the invariant after the call: ONE close over the call's write set (the two locals, the free stack) ---- *)
    set (W67 := [(pendc, pendc + 4); (bitsc, bitsc + 4); (ac_lo F + 4096, ac_s1 F)]) in *.
    assert (DJ : forall A n, (A + n <= pendc \/ pendc + 4 <= A) -> (A + n <= bitsc \/ bitsc + 4 <= A) ->
                   (A + n <= ac_lo F + 4096 \/ ac_s1 F <= A) -> disjoint_from W67 A n).
    { intros A n H1 H2 H3. subst W67. cbn [disjoint_from]. clear - H1 H2 H3. repeat split; try exact I; lia. }
    assert (WA67 : warmLA F W67 []).
    { subst W67. apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_loc; [unfold A_FK_LOC; lia| unfold V_A, A_V_OFF, A_V_SIZE; lia|].
      apply warmLA_cons_stk; [lia| lia|]. apply warmLA_nil. }
    assert (SI67 : scr_ivsA LA []) by (intros iv []).
    assert (ST7F : stk psegs m7 (ac_lo F) (ac_sp F)).
    { assert (STa' : stk psegs m7 (ac_lo F) (ac_lo F + 4096)).
      { eapply stk_transport_disjoint; [exact STa| exact MU67| exact WM67|].
        apply DJ; clear - FBa FBb S1a S1c PL1 PL2 PL3; lia. }
      assert (STc' : stk psegs m7 (ac_s1 F) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact STH6| exact MU67| exact WM67|].
        apply DJ; clear - FBa FBb S1a S1c ESPn PL1 PL2 PL3; lia. }
      eapply stk_merge; [eapply stk_merge; [exact STa'| exact ST7| clear - S1a; lia]| exact STc'| clear - S1a ESPn; lia]. }
    assert (SO7 : stdout_file m7 (psa_so s1)).
    { eapply (A_hsiteA.stdout_file_munchA W67 m6 m7); [exact SO6| exact MU67| exact WM67| |];
        apply DJ; clear - FBa FBb S1a S1c AL PL1 PL2 PL3; lia. }
    assert (SZ7F : stk_shz0 psegs m7 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in SZS6 |- *. eapply bytes_at_transport; [exact SZS6| exact MU67|].
      rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia). rewrite shadow_of_div.
      apply DJ; unfold ARM_STACK_A, SHB in *; clear - FWIN AL AH ALO ALS AAB AB47 A32 ESPn S1a S1c PL1 PL2 PL3;
        Z.div_mod_to_equations; lia. }
    assert (SCR7 : scratch_okA m7 d3 LA).
    { eapply (A_hsiteA.scratch_okA_munchA W67 m6 m7 d3 d3 LA); [exact SCR6| reflexivity| exact MU67| exact WM67| | | | |].
      1-4: apply DJ; clear - FBa FBb S1a S1c AL PL1 PL2 PL3; lia.
      intros b Hb.
      destruct (BF b ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (DBF & BBK).
      apply DJ; clear - DBF BBK FS S1c AL PL1 PL2 PL3; lia. }
    assert (V7 : VAT psegs m7 (V_A F) c3).
    { unfold VAT in V6 |- *. eapply rw_cells_transport; [exact V6| exact MU67| exact WM67|]. rewrite vcells_size.
      apply DJ; unfold V_A, A_V_OFF, VSIZE; clear - FBa FBb S1a S1c PL1 PL2 PL3; lia. }
    assert (MC7 : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3).
    { apply (A_minvA.minvc_close_armLA LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
               ACI_FILE ACI_BUF F RNG1 d3 d3 s1 s1 m6 m7 W67 [] c3 c3 LA LBL errv MO AOKs MU67 WM67 WA67 SI67);
        [ exact MI7 | exact ST7F | exact SO7 | reflexivity | exact SZ7F | exact SCR7 | exact V7 | exact REL6 | exact WF6
        | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity ]. }
    assert (PR67 : presFA AI F (winArmA F) m6 m7)
      by exact (A_minvA.presF_armLA AI F RNG1 s1 LA LBL m6 m7 W67 [] HP6 AOKs MU67 WM67 WA67 SI67).
    (* ---- what the call kept of the fake frame and of the locals' shadow ---- *)
    assert (KX : forall a, (ac_fr F + 32 <= a < ac_fr F + 480 /\ ~ (pendc <= a < pendc + 4) /\ ~ (bitsc <= a < bitsc + 4))
                           \/ shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 -> m7 (Mem.wa a) = m6 (Mem.wa a)).
    { intros a Ha. apply MU67.
      rewrite Mem.wa_unsigned by (rewrite SHD in Ha; unfold SHB in Ha; clear - Ha FBa FBb AH; Z.div_mod_to_equations; lia).
      subst W67. cbn [outside]. rewrite SHD in Ha. unfold SHB in Ha. clear - Ha FWIN FBa FBb S1a S1c AL AH PL1 PL2 PL3.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    assert (FRM7c : rw_cells psegs m7 (ac_s1 F) frame).
    { eapply rw_cells_transport; [exact FRM| exact MU67| exact WM67|].
      apply DJ; clear - FSZ FBa FBb S1a S1c ESPn PL1 PL2 PL3; lia. }
    destruct (proj1 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m7 c3) MC7) as (LA7 & LBL7 & errv7 & MO7).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply (KK m7 rcv pending bits LA7 LBL7 errv7 fc7);
      [ reflexivity | exact MO7 | exact FRM7c | exact PR67 | exact KX | exact LP7 | exact LB7 | exact RCR | exact PNR
      | exact BTR | exact FRM7 ].
  Qed.
End LocCallA.
