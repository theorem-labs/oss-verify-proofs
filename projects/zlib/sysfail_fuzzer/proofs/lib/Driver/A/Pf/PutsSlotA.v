(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import PutsDriverWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PutsDriverA.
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
#[local] Abbreviation K_GZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.

Tactic Notation "dbgR" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Local Notation rfd47 d slot g hn :=
  (sd_h d (set_nthN slot (d_h d) {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |})).

Lemma mf_sdh47 : forall (d : DS) h', d_pc d <= d_fe d -> mfSA 0 d (sd_h d h').
Proof.
  intros d h' B.
  first [ (destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity); try apply N.le_refl)
        | dbgR "MFSDH47"; fail 1 ].
Qed.
Lemma mf_plus0_47rf : forall k (d d1 d2 : DS), mfSA k d d1 -> mfSA 0 d1 d2 -> 0 <= k -> mfSA k d d2.
Proof.
  intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact M1| exact M2| exact K0| lia].
Qed.

Section Arm47Rf.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

  Variables kC kP : Z.

  Variable STR47 : actxA -> footprint -> mem -> Z -> list Z -> Prop.

  Definition PS47c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv svz : Z) (cs : list Z) : Prop :=
    dinv (rfd47 d slot g' hn)
    /\ (slot < 16)%N /\ 0 < pv < 2^64
    /\ h_p (nthN slot (d_h (rfd47 d slot g' hn)) h_empty) = Some (ZO_gz g')
    /\ (exists c : vmc,
         fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG (rfd47 d slot g' hn) s m c
         /\ (exists lo mid : list byte, dframeA F FB lo mid sv m) /\ dfkA FB m
         /\ nthN slot (pws c) 0 = pv)
    /\ STR47 F RNG m svz cs.

  Definition E47c (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem) (sv : list word)
      (slot : N) (hn : Z) (g' : gzst) (pv : Z) : Prop :=
    (slot < 16)%N /\ 0 < pv < 2^64
    /\ exists c : vmc,
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.arm_slotA librep hp AI F FB RNG d s m c sv 144 18
           [C4 (wz 0)] [Z_to_bv 8 4]
         /\ h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g') /\ nthN slot (pws c) 0 = pv.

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

  Local Ltac slot47 :=
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmLocalKitSA.slot_okA, SA_DS_LOC, SA_DS_FKN; cbn; lia.

  Lemma presFA_trans47rf : forall F W m1 m2 m3, presFA AI F W m1 m2 -> presFA AI F W m2 m3 -> presFA AI F W m1 m3.
  Proof.
    intros F W m1 m2 m3 P1 P2 a Ha HC. destruct (P1 a Ha HC) as [E1 W1]. destruct (P2 a Ha HC) as [E2 W2].
    split; [rewrite E2; exact E1| intros X; apply W2, W1, X].
  Qed.

  Theorem RF47_cl :
    ltac:(first [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt RESV AI PS47c E47c kC kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt rc RESV AI PS47c E47c kC kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt RESV AI PS47c E47c kC kP)
                | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt RESV librep hp AI PS47c E47c kC kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt rc RESV librep hp AI PS47c E47c kC kP)
                | exact (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt RESV librep hp AI PS47c E47c kC kP) ]).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.RF47_stmt.
    intros F FB RNG d0 d s m sv slot hn g' pv svz cs CTX PS RM.
    pose proof CTX as (AOK & ESP & BK & FB64 & LSV & RSV).
    destruct PS as (DI2 & SL & PV & HPG & (c & FP & MC & DF & DK & PW) & STRF).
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
    assert (KP0 : 0 <= kC + kP) by (first [ lia | dbgR "RF_KP0"; fail 1 ]).
    exists (rfd47 d slot g' hn).
    split.
    {
      intros s0.
      first [ reflexivity
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.PutsDriverA.mHS47,
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms.GzPutArmsS.gz_hstore; reflexivity)
            | dbgR "RF_HSTORE"; fail 1 ]. }
    split.
    { first [ exact (conj AR (conj GZ (conj (mf_plus0_47rf (kC + kP) d0 d _ MF (mf_sdh47 d _ LE) KP0)
                       (conj DI2 (conj CAP NB0)))))
            | dbgR "RF_ROOM"; fail 1 ]. }

    destruct (LK.arm_slot_open4A librep hp AI F FB RNG (rfd47 d slot g' hn) s m c sv 144 18ltac:(slot47) FP MC DF DK)
      as (sb & w & SL0).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL0) as (_ & _ & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG (rfd47 d slot g' hn) s m c 144 4 18 1 ltac:(slot47) FP MC)
      as (R1 & R2).
    split; [exact MI|]. split; [exact R2|]. split; [exact R1|].
    exists sb. split; [first [ exact RS | dbgR "RF_RS"; fail 1 ]|].

    intros m1 MU1 WM1 MI1 CS1.
    replace (shadow_of FB + 19) with (shadow_of FB + 18 + Z.of_nat (length [sb])) in MU1 by (cbn; lia).
    destruct (LK.arm_slot_shA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG (rfd47 d slot g' hn) s m m1
                c sv 144 18[C4 w] [sb] [Z_to_bv 8 4] AOK ESP BK FB64 LSV ltac:(slot47) SL0 MU1 WM1 MI1 CS1 eq_refl)
      as (SL1 & PR1).
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ SL1) as (_ & _ & _ & _ & RL1 & _).
    exists w. split; [exact RL1|].

    intros m2 MU2 WM2 MI2 CE2.
    replace (FB + 148) with (FB + 144 + Z.of_nat (cells_size [C4 w])) in MU2 by (cbn; lia).
    destruct (LK.arm_slot_locA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF F FB RNG (rfd47 d slot g' hn) s m1 m2
                c sv 144 18[C4 w] [C4 (wz 0)] [Z_to_bv 8 4] AOK ESP BK FB64 LSV ltac:(slot47) SL1 MU2 WM2 MI2 CE2 eq_refl)
      as (SL2 & PR2).
    split.
    - unfold E47c. split; [exact SL|]. split; [exact PV|]. exists c.
      split; [exact SL2|]. split; [exact HPG| exact PW].
    - exact (presFA_trans47rf _ _ _ _ _ PR1 PR2).
  Qed.
End Arm47Rf.
