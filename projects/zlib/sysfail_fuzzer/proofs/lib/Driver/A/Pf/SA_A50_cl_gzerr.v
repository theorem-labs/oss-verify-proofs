(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStateA GzqStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzqLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_frame SA_A50_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmSlotCallSA.

Tactic Notation "dbgE" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section GZERR50cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Variable exit_kitA : mem -> Prop.
  Variable PS50 : actxA -> Z -> footprint -> DS -> PStateA -> mem -> list word -> N -> Z -> gzst -> Z -> Prop.
  Variables kS kN : Z.

   
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.

  

  Definition E50c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv : Z) : Prop :=
    FB mod 64 = 0 /\ (slot < 16)%N /\ 0 < pv < 2^64
    /\ exists c : vmc,
         LK.arm_slotA librep hp AI F FB RNG d s m c sv 96 12 [C4 (wz 0)] [Z_to_bv 8 4]
         /\ h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g') /\ nthN slot (pws c) 0 = pv.

   
  Definition ARM50c :=
    @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.SA_A50_proof rc RESV zstepS zkill_def zkill_inf zkill_gz
      zser_def zser_inf zser_gz zser_fd librep hp AI exit_kitA PS50 E50c kS kN.

   
  Hypothesis LR_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with ?A -> _ => exact A end).
  Hypothesis LR_VM :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> ?A -> _ => exact A end).
  Hypothesis GS_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_FILE :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_BUF :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> _ -> ?A -> _ => exact A end).

  

  Hypothesis LR_GZ50 : forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) (g : gzst),
    librep m d ps LA LBL -> (i < 16)%N ->
    List.NoDup (map fst (d_blocks d)) ->
    List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStateA.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) (nthN i ps 0) g
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) g LBL.

  Local Ltac slot50 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.slot_okA, SA_DS_LOC, SA_DS_FKN; cbn; lia.

   
  Lemma gzerr_pre50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (g : gzst) (pv : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + 1024) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d ->
    0 < pv -> (slot < 16)%N ->
    h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    nthN slot (pws c) 0 = pv ->
    (exists msg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_cells psegsAS m pv
                   (GzStateS.gz_mode g) (GzStateS.gz_err g) msg)
    /\ shbase_ok psegsAS m /\ gz_blkA m pv /\ gz_fpA RNG pv
    /\ pv + 248 <= ATOP
    /\ (forall lo hi, LK.slot_winA FB lo hi -> hi <= pv \/ pv + 248 <= lo)
    /\ stk psegsAS m (ac_lo F) (ac_sp F).
  Proof using LR_GZ50.
    intros F FB RNG d s m c slot g pv BK MC DI PV SL HPG PW.
    first [ destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC)
              as (LA & LBL & errv & MO)
          | dbgE "GE_IFF"; fail 1 ].
    first [ pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI
                              & STK & AUX & RT & REST)
          | dbgE "GE_MO"; fail 1 ].
    assert (ND1 : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (ND2 : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
    { first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL
                       (ac_fk (arm_ctxA F FB))
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP))
            | dbgE "GE_ND2"; fail 1 ]. }
    first [ destruct (LR_GZ50 m d (pws c) LA LBL slot g LR SL ND1 ND2 HPG) as (HI & IH) | dbgE "GE_LRGZ"; fail 1 ].
    rewrite PW in HI.
    pose proof HI as (HR & _).
    assert (SUB : forall k, In k LBL ->
              In (to_ablock k) (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))).
    { intros k Hk. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. right. exact Hk. }
    first [ destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.GzSlotLeafSA.gz_slot_leafA gz_defrep gz_infrep AI _ _ _ _ m _ g
                        LBL pv HP SUB RT HR IH PV) as (_ & _ & GE & SHBK & GB & GF)
          | dbgE "GE_LEAF"; fail 1 ].
    assert (SELF : exists k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL (GzStateS.gz_self g) = Some k
                             /\ ab3_addr k = pv /\ 248 <= ab3_size k).
    { first [ (destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & Hs & _); exact Hs)
            | dbgE "GE_SELF"; fail 1 ]. }
    destruct SELF as (k & Hk & HA & Hn).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzStateA.gz_in_heapA_blk _ g LBL (GzStateS.gz_self g) k IH
                  (or_introl eq_refl) Hk) as KIN.
    assert (IN : In k (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; right; exact KIN).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP IN) as (BB & N1 & TOP).
    split; [exact GE|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|].
    split; [first [ lia | dbgE "GE_TOP"; fail 1 ]|].
    split; [| exact STK].
    intros lo hi WIN.
    assert (P : hi <= ab3_addr k \/ ab3_addr k + ab3_size k <= lo)
      by (eapply LK.slot_blk_apartA; [exact HP| exact IN| exact BK| exact WIN]).
    lia.
  Qed.

   
  Lemma gzerr_close50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m' : mem) (c : vmc)
      (sv : list word) (e : Z),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    FB mod 64 = 0 -> length sv = 13%nat ->
    LK.arm_slotA librep hp AI F FB RNG d s m' c sv 96 12 [C4 (wz e)] [Z_to_bv 8 4] ->
    rw_cells psegsAS m' (FB + 96) [C4 (wz e)]
    /\ rw_cells psegsAS m' (shadow_of FB + 12) [C1 (Z_to_bv 8 4)]
    /\ forall m4 : mem, munch [(shadow_of FB + 12, shadow_of FB + 13)] m' m4 -> wmono psegsAS m' m4 ->
         mem_inv psegsAS m4 -> rw_cells psegsAS m4 (shadow_of FB + 12) [C1 (Z_to_bv 8 (-8))] ->
         (exists (hw' : word) (c4 : vmc),
            fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m4 c4
            /\ ((exists lo mid : list byte, dframeA F FB lo mid sv m4) /\ rw_cells psegsAS m4 (ac_s1 F + 112) [C8 hw'])
            /\ dfkA FB m4 /\ mem_inv psegsAS m4 /\ glob_shzSA m4)
         /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m' m4.
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF.
    intros F FB RNG d s m' c sv e AOK ESP BK F64 LSV SL.
    first [ destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL) as (_ & _ & _ & _ & RL & RS)
          | dbgE "GC_CELLS"; fail 1 ].
    split; [exact RL|]. split; [first [ exact RS | dbgE "GC_RS"; fail 1 ]|].
    intros m4 MU4 WM4 MI4 RS4.
    assert (MU4' : munch [(shadow_of FB + 12, shadow_of FB + 12 + Z.of_nat (length [Z_to_bv 8 4]))] m' m4).
    { first [ (change (Z.of_nat (length [Z_to_bv 8 4])) with 1;
               replace (shadow_of FB + 12 + 1) with (shadow_of FB + 13) by lia; exact MU4)
            | dbgE "GC_MU4"; fail 1 ]. }
    first [ destruct (LK.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m' m4 c sv 96 12
                        [C4 (wz e)] [Z_to_bv 8 4] [Z_to_bv 8 (-8)] AOK ESP BK F64 LSV ltac:(slot50) SL MU4' WM4 MI4 RS4
                        eq_refl) as (SL4 & PR4)
          | dbgE "GC_SH"; fail 1 ].
    split; [| exact PR4].
    assert (E12 : nth (Z.to_nat 12) SA_DS_SHPAT 0 = -8) by (vm_compute; reflexivity).
    pose proof (LK.arm_slot_close1A librep hp AI F FB RNG d s m4 c sv 96 12 [C4 (wz e)] ltac:(slot50)) as CL.
    first [ rewrite E12 in CL | dbgE "GC_E12"; fail 1 ].
    first [ destruct (CL SL4) as (FP4 & MC4 & (lo4 & mid4 & DF4) & DK4) | dbgE "GC_CLOSE"; fail 1 ].
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL4) as (_ & _ & _ & GS4 & _ & _).
    eexists. exists c.
    first [ exact (conj FP4 (conj MC4 (conj (conj (ex_intro _ lo4 (ex_intro _ mid4 DF4))
                     (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo4 mid4 sv m4 DF4))
                     (conj DK4 (conj MI4 GS4)))))
          | dbgE "GC_ST"; fail 1 ].
  Qed.

   
  Lemma GZERR50_cl :
    ltac:(let T := type of ARM50c in
          lazymatch T with
          | _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> _ -> ?P -> _ => exact P
          end).
  Proof using LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF LR_GZ50.
    intros Q F FB RNG d0 d s m sv slot hn g' pv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s9 s10 t3 t4 t5 t6 FR fc
           CTX EE RM FRM K.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    first [ destruct RM as (AR & GZ & MF & DI & CAP) | dbgE "G_RM"; fail 1 ].
    first [ destruct EE as (F64 & SL & PV & c & EE & HPG & PW) | dbgE "G_EE"; fail 1 ].
    pose proof BK as BK1.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in BK1.
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    first [ destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c 96 4 12 1 ltac:(slot50) FP MC) as (R1 & R2)
          | dbgE "G_RNG"; fail 1 ].
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    pose proof (LK.slot_bandsA FB BK1) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBUF & ATP & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (I0 : 0 <= AddrAS.img_hi) by (vm_compute; discriminate).
    first [ destruct (gzerr_pre50 F FB RNG d s m c slot g' pv BK1 MC DI (proj1 PV) SL HPG PW)
              as ((msg & GC) & SHBK & GB & GF & PTOP & PAP & STK)
          | dbgE "G_PRE"; fail 1 ].
    pose proof GC as (_ & _ & _ & ES & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_s32 in ES.
    assert (S1B : ac_lo F + 4096 + 16 <= ac_s1 F /\ ac_s1 F + 224 = ac_sp F /\ 0 <= ac_s1 F /\ ac_s1 F < 2 ^ 64).
    { first [ (unfold ARM_STACK_A, SA_DS_FRAME in *; lia) | dbgE "G_S1B"; fail 1 ]. }
    destruct S1B as (S1a & S1b & S1c & S1d).
    assert (US : bv_unsigned (wz (ac_s1 F)) = ac_s1 F).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned (ac_s1 F) (conj S1c S1d)). }
    destruct (stk_split psegsAS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as (STL & STU).
    assert (P0 : (pv =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (Q0 : (FB + 96 =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (NZ : nshz (FB + 96) 4 = 1%nat).
    { first [ (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
               assert (E : (FB + 96 + 4 - 1) / 8 = (FB + 96) / 8) by (clear - F64; Z.div_mod_to_equations; lia);
               rewrite E; replace ((FB + 96) / 8 - (FB + 96) / 8 + 1) with 1 by lia; reflexivity)
            | dbgE "G_NZ"; fail 1 ]. }
    assert (ESH : shadow_of (FB + 96) = shadow_of FB + 12)
      by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
    assert (RP : ret_pc (wz SA50_RET_ERR) = wz SA50_RET_ERR).
    { first [ (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | (apply bv_eq; vm_compute; reflexivity)
            | dbgE "G_RPC"; fail 1 ]. }
    assert (WSL : LK.slot_winA FB (FB + 96) (FB + 96 + 4))
      by (unfold LK.slot_winA; left; unfold SA_DS_LOC, SA_DS_FKN; lia).
    unfold arm_regsSA.
    first [ eapply (GzqLeafPfA.gzerror_stmtSA_proof RNG Q pv (FB + 96) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                      (ac_lo F) m FR fc)
          | dbgE "G_LEAF"; fail 1 ]; rewrite ?US.
    - exact MI.
    - exact STL.
    - lia.
    - lia.
    - destruct FP as (FP1 & _).
      first [ (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia]) | dbgE "G_P5"; fail 1 ].
    - destruct FP as (_ & _ & FP3 & _). first [ exact FP3 | dbgE "G_P6"; fail 1 ].
    - right. split; [exact GC|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|]. left.
      first [ lia | dbgE "G_P7"; fail 1 ].
    - right. split; [lia|]. split; [lia|].
      split; [exists (wz 0); exact RL|].
      split; [first [ (eapply (LK.shz_scope4A FB m 96); [exact F64| reflexivity| lia| lia| exact RS]) | dbgE "G_SHZ"; fail 1 ]|].
      split; [first [ (unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, HIGHMEM_LO, SHB in *; lia)
                    | dbgE "G_AMEM"; fail 1 ]|].
      split; [exact R1|].
      split; [first [ (rewrite ESH, NZ; exact R2) | dbgE "G_R2"; fail 1 ]|].
      split; [first [ (destruct (PAP _ _ WSL) as [X|X]; [left; lia| right; lia]) | dbgE "G_PAP"; fail 1 ]|].
      left. first [ lia | dbgE "G_P8"; fail 1 ].
    -  
      intros m' y11 y12 y13 y14 y15 y16 NST MU WM MI' STK'. rewrite ?US in *.
      assert (GV : GzqS.gz_valid g' = false).
      { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_stores in NST; rewrite P0, Q0 in NST;
                 cbn [negb andb] in NST; rewrite Bool.andb_true_r in NST; exact NST)
              | dbgE "G_GV0"; fail 1 ]. }
      assert (EN : GzqS.gz_errnum g' = 0) by (unfold GzqS.gz_errnum; rewrite GV; reflexivity).
      assert (RL' : rw_cells psegsAS m' (FB + 96) [C4 (wz 0)]).
      { first [ (eapply rw_cells_transport; [exact RL| exact MU| exact WM|];
                 cbn [cells_size csize]; apply LK.disj1LK; left; lia)
              | dbgE "G_RL0"; fail 1 ]. }
      assert (MU2 : munch [(FB + 96, FB + 96 + 4); (ac_s1 F - 16, ac_s1 F)] m m').
      { first [ (eapply (munch_weaken [(ac_s1 F - 16, ac_s1 F)]); [| exact MU];
                 intros x H; cbn in H; destruct H as [_ H]; cbn; exact H)
              | dbgE "G_MU2"; fail 1 ]. }
      first [ destruct (SC.arm_slot_call2A librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m m' c sv 96 12
                          [C4 (wz 0)] [C4 (wz 0)] [Z_to_bv 8 4] (ac_s1 F - 16) (ac_s1 F)
                          AOK ESP BK F64 LSV ltac:(slot50) EE ltac:(lia) ltac:(lia) ltac:(lia) MU2 WM MI' STK' RL' eq_refl)
                as (SL' & PR')
            | dbgE "G_CALL0"; fail 1 ].
      destruct (gzerr_close50 F FB RNG d s m' c sv 0 AOK ESP BK F64 LSV SL') as (RL2 & RS2 & CLO).
      rewrite RP. apply K.
      first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.gzerr_post50 | dbgE "G_POST0"; fail 1 ].
      eexists. exists fc, m', (Z_to_bv 8 4).
      split.
      { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ret50, arm_regsSA;
                 do 16 eexists; reflexivity)
              | dbgE "G_RET0"; fail 1 ]. }
      split; [exact FRM|].
      first [ rewrite EN | dbgE "G_EN0"; fail 1 ].
      split; [lia|].
      split; [exact MI'|].
      split; [exact RL2|].
      split; [exact RS2|].
      split; [exact R1|].
      split; [exact R2|].
      split; [exact PR'|].
      intros m4 MU4 WM4 MI4 RS4.
      destruct (CLO m4 MU4 WM4 MI4 RS4) as ((hw' & c4 & ST4) & PR4).
      split; [| exact PR4].
      exists hw'. exists c4. first [ exact ST4 | dbgE "G_ST0"; fail 1 ].
    -  
      intros m' y11 y12 y13 y14 y15 y16 ST RLS MU WM MI' STK'. rewrite ?US in *.
      assert (GV : GzqS.gz_valid g' = true).
      { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_stores in ST; rewrite P0, Q0 in ST;
                 cbn [negb andb] in ST; rewrite Bool.andb_true_r in ST; exact ST)
              | dbgE "G_GV1"; fail 1 ]. }
      assert (EN : GzqS.gz_errnum g' = GzStateS.gz_err g') by (unfold GzqS.gz_errnum; rewrite GV; reflexivity).
      first [ destruct (SC.arm_slot_call2A librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m m' c sv 96 12
                          [C4 (wz 0)] [C4 (wz (GzStateS.gz_err g'))] [Z_to_bv 8 4] (ac_s1 F - 16) (ac_s1 F)
                          AOK ESP BK F64 LSV ltac:(slot50) EE ltac:(lia) ltac:(lia) ltac:(lia) MU WM MI' STK' RLS eq_refl)
                as (SL' & PR')
            | dbgE "G_CALL1"; fail 1 ].
      destruct (gzerr_close50 F FB RNG d s m' c sv (GzStateS.gz_err g') AOK ESP BK F64 LSV SL') as (RL2 & RS2 & CLO).
      rewrite RP. apply K.
      first [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.gzerr_post50 | dbgE "G_POST1"; fail 1 ].
      eexists. exists fc, m', (Z_to_bv 8 4).
      split.
      { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ret50, arm_regsSA;
                 do 16 eexists; reflexivity)
              | dbgE "G_RET1"; fail 1 ]. }
      split; [exact FRM|].
      first [ rewrite EN | dbgE "G_EN1"; fail 1 ].
      split; [lia|].
      split; [exact MI'|].
      split; [exact RL2|].
      split; [exact RS2|].
      split; [exact R1|].
      split; [exact R2|].
      split; [exact PR'|].
      intros m4 MU4 WM4 MI4 RS4.
      destruct (CLO m4 MU4 WM4 MI4 RS4) as ((hw' & c4 & ST4) & PR4).
      split; [| exact PR4].
      exists hw'. exists c4. first [ exact ST4 | dbgE "G_ST1"; fail 1 ].
  Qed.
End GZERR50cl.
