(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLeafStateAU GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CharDriverWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharDriverAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSlotCallSA.

Tactic Notation "dbgR" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Local Notation rfd46 d slot g hn :=
  (sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |})).

Lemma mf_sdh46 : forall (d : DS) h', d_pc d <= d_fe d -> mfSA 0 d (sd_h d h').
Proof.
  intros d h' B.
  first [ (destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity); try apply N.le_refl)
        | dbgR "MFSDH46"; fail 1 ].
Qed.
Lemma mf_plus0_46rf : forall k (d d1 d2 : DS), mfSA k d d1 -> mfSA 0 d1 d2 -> 0 <= k -> mfSA k d d2.
Proof.
  intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact M1| exact M2| exact K0| lia].
Qed.

Section Arm46RfGz.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Variable kP : Z.

  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.

  Definition PS46c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv : Z) : Prop :=
    dinv (rfd46 d slot g' hn)
    /\ (slot < 16)%N /\ 0 < pv < 2^64
    /\ h_p (nthN slot (d_h (rfd46 d slot g' hn)) h_empty) = Some (ZO_gz g')
    /\ exists c : vmc,
         fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG (rfd46 d slot g' hn) s m c
         /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m
         /\ nthN slot (pws c) 0 = pv.

  Definition E46c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv : Z) : Prop :=
    (slot < 16)%N /\ 0 < pv < 2^64
    /\ exists c : vmc,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA librep hp AI F FB RNG d s m c sv 160 20
           [C4 (wz 0)] [Z_to_bv 8 4]
         /\ h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g') /\ nthN slot (pws c) 0 = pv.

  Hypothesis LR_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with ?A -> _ => exact A end).
  Hypothesis LR_VM :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> ?A -> _ => exact A end).
  Hypothesis GS_FRAME :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_FILE :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> ?A -> _ => exact A end).
  Hypothesis ACI_BUF :
    ltac:(let T := type of (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_shA rc librep hp AI) in
          lazymatch T with _ -> _ -> _ -> _ -> ?A -> _ => exact A end).

  Hypothesis LR_GZ46 : forall (m : mem) (d : DS) (ps : list Z) (LA LBL : list ablk3) (i : N) (g : gzst),
    librep m d ps LA LBL -> (i < 16)%N ->
    List.NoDup (map fst (d_blocks d)) ->
    List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL) ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLeafStateAU.gz_handle_invA gz_defrep gz_infrep gz_rhinv gz_whinv m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) (nthN i ps 0) g
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateBlkA.gz_in_heapA
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL) g LBL.

  Local Ltac slot46 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.slot_okA, SAU_DS_LOC, SAU_DS_FKN; cbn; lia.

  Lemma presFA_trans46rf : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

  Theorem RF46_cl :
    ltac:(first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt RESV AI PS46c E46c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt rc RESV AI PS46c E46c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt RESV AI PS46c E46c kP)
                | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt RESV librep hp AI PS46c E46c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt rc RESV librep hp AI PS46c E46c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt RESV librep hp AI PS46c E46c kP) ]).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.RF46_stmt.
    intros F FB RNG d0 d s m sv slot hn g' pv CTX PS RM.
    pose proof CTX as (AOK & ESP & BK & FB64 & LSV & RSV).
    destruct PS as (DI2 & SL & PV & HPG & c & FP & MC & DF & DK & PW).
    destruct RM as (AR & GZ & MF & DI & CAP & NB0).

    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA _ _ _ MF) as PC0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_pcA MF) as PC0
          | dbgR "RF_MFPC"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA _ _ _ MF) as FE0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_feA MF) as FE0
          | dbgR "RF_MFFE"; fail 1 ].
    first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_alloc_nA _ _ _ MF) as AN0
          | pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_alloc_nA MF) as AN0
          | dbgR "RF_MFAN"; fail 1 ].
    assert (LE : d_pc d <= d_fe d) by (first [ lia | dbgR "RF_LE"; fail 1 ]).
    assert (KP0 : 0 <= kP) by (first [ lia | dbgR "RF_KP0"; fail 1 ]).
    exists (rfd46 d slot g' hn).
    split.
    { 
      intros s0.
      first [ reflexivity
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.mHS46,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_hstore; reflexivity)
            | dbgR "RF_HSTORE"; fail 1 ]. }
    split.
    { first [ exact (conj AR (conj GZ (conj (mf_plus0_46rf kP d0 d _ MF (mf_sdh46 d _ LE) KP0)
                       (conj DI2 (conj CAP NB0)))))
            | dbgR "RF_ROOM"; fail 1 ]. }

    destruct (LK.arm_slot_open4A librep hp AI F FB RNG (rfd46 d slot g' hn) s m c sv 160 20 ltac:(slot46) FP MC DF DK)
      as (sb & w & SL0).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL0) as (_ & _ & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG (rfd46 d slot g' hn) s m c 160 4 20 1 ltac:(slot46) FP MC)
      as (R1 & R2).
    split; [exact MI|]. split; [exact R2|]. split; [exact R1|].
    exists sb. split; [first [ exact RS | dbgR "RF_RS"; fail 1 ]|].

    intros m1 MU1 WM1 MI1 CS1.
    replace (shadow_of FB + 21) with (shadow_of FB + 20 + Z.of_nat (length [sb])) in MU1 by (cbn; lia).
    destruct (LK.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG (rfd46 d slot g' hn) s m m1
                c sv 160 20 [C4 w] [sb] [Z_to_bv 8 4] AOK ESP BK FB64 LSV ltac:(slot46) SL0 MU1 WM1 MI1 CS1 eq_refl)
      as (SL1 & PR1).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL1) as (_ & _ & _ & _ & RL1 & _).
    exists w. split; [exact RL1|].

    intros m2 MU2 WM2 MI2 CE2.
    replace (FB + 164) with (FB + 160 + Z.of_nat (cells_size [C4 w])) in MU2 by (cbn; lia).
    destruct (LK.arm_slot_locA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG (rfd46 d slot g' hn) s m1 m2
                c sv 160 20 [C4 w] [C4 (wz 0)] [Z_to_bv 8 4] AOK ESP BK FB64 LSV ltac:(slot46) SL1 MU2 WM2 MI2 CE2 eq_refl)
      as (SL2 & PR2).
    split.
    - unfold E46c. split; [exact SL|]. split; [exact PV|]. exists c.
      split; [exact SL2|]. split; [exact HPG| exact PW].
    - exact (presFA_trans46rf _ _ _ _ _ PR1 PR2).
  Qed.

  Lemma gzerr_pre46 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (g : gzst) (pv : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dinv d ->
    0 < pv -> (slot < 16)%N ->
    h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g) ->
    nthN slot (pws c) 0 = pv ->
    (exists msg, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_cells psegsAUS m pv
                   (GzStateS.gz_mode g) (GzStateS.gz_err g) msg)
    /\ shbase_ok psegsAUS m /\ gz_blkA m pv /\ gz_fpA RNG pv
    /\ pv + 248 <= ATOP
    /\ (forall lo hi, LK.slot_winA FB lo hi -> hi <= pv \/ pv + 248 <= lo)
    /\ stk psegsAUS m (ac_lo F) (ac_sp F)
    /\ (GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
  Proof.
    intros F FB RNG d s m c slot g pv BK MC DI PV SL HPG PW.

    pose proof MC as (LA & LBL & errv & V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                      & SPC & MI & STK & AUX & RT & REST).
    assert (ND1 : List.NoDup (map fst (d_blocks d))) by exact (proj2 (di_ids _ DI)).
    assert (ND2 : List.NoDup (map (fun k : ablk3 => fst (fst k)) LBL)).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL
               (ac_fk (arm_ctxA F FB))
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HP)). }
    destruct (LR_GZ46 m d (pws c) LA LBL slot g LR SL ND1 ND2 HPG) as (HI & IH).
    rewrite PW in HI.
    pose proof HI as (HR & _).
    assert (SUB : forall k, In k LBL ->
              In (to_ablock k) (map to_ablock (ac_lb (arm_ctxA F FB) ++ LA ++ LBL) ++ ac_fk (arm_ctxA F FB))).
    { intros k Hk. apply in_or_app. left. apply in_map. apply in_or_app. right. apply in_or_app. right. exact Hk. }
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzSlotLeafSA.gz_slot_leafA gz_defrep gz_infrep AI _ _ _ _ m _ g LBL pv
                HP SUB RT HR IH PV) as (_ & _ & GE & SHBK & GB & GF).
    assert (SELF : exists k, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA (d_blocks d) LBL (GzStateS.gz_self g) = Some k
                             /\ ab3_addr k = pv /\ 248 <= ab3_size k).
    { destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hs & _). exact Hs. }
    assert (MD : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE).
    { first [ (destruct HR as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                               & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm & _); exact Hm)
            | dbgR "GP_MODE"; fail 1 ]. }
    destruct SELF as (k & Hk & HA & Hn).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLeafStateAU.gz_in_heapA_blk _ g LBL (GzStateS.gz_self g) k IH
                  (or_introl eq_refl) Hk) as KIN.
    assert (IN : In k (ac_lb (arm_ctxA F FB) ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; right; exact KIN).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HP IN) as (BB & N1 & TOP).
    split; [exact GE|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|].
    split; [lia|].
    split; [| split; [exact STK| exact MD]].
    intros lo hi WIN.
    assert (P : hi <= ab3_addr k \/ ab3_addr k + ab3_size k <= lo)
      by (eapply LK.slot_blk_apartA; [exact HP| exact IN| exact BK| exact WIN]).
    lia.
  Qed.

  Theorem GZERR46_cl :
    ltac:(first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.GZERR46_stmt RESV librep hp AI E46c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.GZERR46_stmt rc RESV librep hp AI E46c kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.GZERR46_stmt RESV librep hp AI E46c kP) ]).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.GZERR46_stmt.
    intros Q F FB RNG d0 d s m sv slot hn g' pv t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s8 s9 s10 t3 t4 t5 t6 FR fc CTX EE0 RM FRM K.
    pose proof CTX as (AOK & ESP & BK & F64 & LSV & RSV).
    destruct EE0 as (SL & PV & c & EE & HPG & PW).
    destruct RM as (AR & GZ & MF & DI & CAP & NB0).
    pose proof BK as BK1.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in BK1.
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c 160 4 20 1 ltac:(slot46) FP MC) as (R1 & R2).
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    pose proof (LK.slot_bandsA FB BK1) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBUF & ATP & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (I0 : 0 <= AddrAUS.img_hi) by (vm_compute; discriminate).
    destruct (gzerr_pre46 F FB RNG d s m c slot g' pv BK1 MC DI (proj1 PV) SL HPG PW)
      as ((msg & GC) & SHBK & GB & GF & PTOP & PAP & STK & MD).
    pose proof GC as (_ & _ & _ & ES & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gz_s32 in ES.
    assert (MODEOK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
    { first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gz_mode_ok;
               destruct MD as [-> | ->]; [reflexivity| apply orb_true_r])
            | (destruct MD as [E | E]; rewrite E; vm_compute; reflexivity)
            | dbgR "GE_MODEOK"; fail 1 ]. }
    assert (S1B : ac_lo F + 4096 + 16 <= ac_s1 F /\ ac_s1 F + 224 = ac_sp F /\ 0 <= ac_s1 F /\ ac_s1 F < 2 ^ 64).
    { first [ (unfold ARM_STACK_A, SAU_DS_FRAME in *; lia) | dbgR "GE_S1B"; fail 1 ]. }
    destruct S1B as (S1a & S1b & S1c & S1d).
    assert (US : bv_unsigned (wz (ac_s1 F)) = ac_s1 F).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned (ac_s1 F) (conj S1c S1d)). }
    destruct (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as (STL & STU).
    assert (P0 : (pv =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (Q0 : (FB + 160 =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (NZ : nshz (FB + 160) 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (FB + 160 + 4 - 1) / 8 = (FB + 160) / 8) by (clear - F64; Z.div_mod_to_equations; lia).
      rewrite E. replace ((FB + 160) / 8 - (FB + 160) / 8 + 1) with 1 by lia. reflexivity. }
    assert (ESH : shadow_of (FB + 160) = shadow_of FB + 20)
      by (rewrite !shadow_of_div; clear - F64; Z.div_mod_to_equations; lia).
    assert (RP : ret_pc (wz SA46_RET_ERR) = wz SA46_RET_ERR).
    { first [ (apply bv_eq; vm_compute; reflexivity)
            | (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc_even;
               [vm_compute; split; [discriminate| reflexivity]| vm_compute; reflexivity])
            | dbgR "GE_RP"; fail 1 ]. }
    assert (WSL : LK.slot_winA FB (FB + 160) (FB + 160 + 4))
      by (unfold LK.slot_winA; left; unfold SAU_DS_LOC, SAU_DS_FKN; lia).
    unfold arm_regsSAU.
    eapply (GzqLeafPfAU.gzerror_stmtSAU_proof RNG _ pv (FB + 160) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg (ac_lo F) m
              FR fc); rewrite ?US.
    - exact MI.
    - exact STL.
    - lia.
    - lia.
    - destruct FP as (FP1 & _).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact FP1| lia| lia].
    - destruct FP as (_ & _ & FP3 & _). exact FP3.
    - right. split; [exact GC|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|]. left. lia.
    - right. split; [lia|]. split; [lia|].
      split; [exists (wz 0); exact RL|].
      split;[Z.div_mod_to_equations;lia|].
      split; [eapply (LK.shz_scope4A FB m 160); [exact F64| reflexivity| lia| lia| exact RS]|].
      split; [unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO, SHB in *; lia|].
      split; [exact R1|].
      split; [rewrite ESH, NZ; exact R2|].
      split; [destruct (PAP _ _ WSL) as [X|X]; [left; lia| right; lia]|].
      left. lia.
    - 
      intros m' y11 y12 y13 y14 y15 y16 NST MU WM MI' STK'. exfalso.
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_stores in NST; rewrite P0, Q0 in NST;
               cbn [negb andb] in NST; rewrite Bool.andb_true_r in NST; rewrite MODEOK in NST; discriminate NST)
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzqLeaf.gzerror_stores in NST;
               rewrite ?P0, ?Q0, ?MODEOK in NST; cbn in NST; discriminate NST)
            | dbgR "GE_NOSTORE"; fail 1 ].
    - 
      intros m' y11 y12 y13 y14 y15 y16 ST RLS MU WM MI' STK'. rewrite ?US in *.
      destruct (SC.arm_slot_call2A librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m m' c sv 160 20
                  [C4 (wz 0)] [C4 (wz (GzStateS.gz_err g'))] [Z_to_bv 8 4] (ac_s1 F - 16) (ac_s1 F)
                  AOK ESP BK F64 LSV ltac:(slot46) EE ltac:(lia) ltac:(lia) ltac:(lia) MU WM MI' STK' RLS eq_refl)
        as (SL' & PR').
      destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL') as (_ & _ & _ & _ & RL' & RS').
      rewrite RP. apply K.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.gzerr_post46.
      eexists. exists fc, m', (Z_to_bv 8 4).
      split; [first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.ret46, arm_regsSAU;
                       do 16 eexists; reflexivity) | dbgR "GE_RET"; fail 1 ]|].
      split; [exact FRM|].
      split; [first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_errS; lia)
                    | exact ES | dbgR "GE_ERANGE"; fail 1 ]|].
      split; [exact MI'|].
      split; [first [ exact RL' | exact RLS | dbgR "GE_CELL"; fail 1 ]|].
      split; [first [ exact RS' | dbgR "GE_SHCELL"; fail 1 ]|].
      split; [exact R1|]. split; [exact R2|].
      split; [exact PR'|].

      intros m4 MU4 WM4 MI4 CS4.
      replace (shadow_of FB + 21) with (shadow_of FB + 20 + Z.of_nat (length [Z_to_bv 8 4])) in MU4 by (cbn; lia).
      destruct (LK.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG d s m' m4 c sv 160 20
                  [C4 (wz (GzStateS.gz_err g'))] [Z_to_bv 8 4] [Z_to_bv 8 (-8)]
                  AOK ESP BK F64 LSV ltac:(slot46) SL' MU4 WM4 MI4 CS4 eq_refl) as (SL4 & PR4).
      destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL4) as (_ & _ & _ & GS4 & _ & _).
      assert (E8 : nth (Z.to_nat 20) SAU_DS_SHPAT 0 = -8) by reflexivity.
      rewrite <- E8 in SL4.
      destruct (LK.arm_slot_close1A librep hp AI F FB RNG d s m4 c sv 160 20 [C4 (wz (GzStateS.gz_err g'))]
                  ltac:(slot46) SL4) as (FP4 & MC4 & DF4 & DK4).
      split; [| exact PR4].
      first [ (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.st46,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.CharDriverAU.st46c;
               exists c; exact (conj FP4 (conj MC4 (conj DF4 (conj DK4 (conj MI4 GS4))))))
            | dbgR "GE_ST4"; fail 1 ].
  Qed.
End Arm46RfGz.
