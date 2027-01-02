(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA Require Import IbArmL6a.
Import ListNotations.
Local Open Scope Z_scope.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section FrS.
  Variable v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ibcv.
  Variable F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v). Local Abbreviation CP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CP v). Local Abbreviation W := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_W v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v)).
  Local Abbreviation CS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_CSP v - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_CSTK).
  Definition ib_mframeS (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges F (bv_unsigned x)
          -> ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 40)
          -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz CS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IB_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 56)
          -> ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48))
          -> ~ (W <= bv_unsigned x < W + WN)
          -> M' x = M x).
  Lemma ib_mframeS_of : forall M M', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M M' -> ib_mframeS M M'.
  Proof.
    intros M M' [G E]. split; [exact G|]. intros x _ A B C D E' G' H I. exact (E x A B C D E' G' H I).
  Qed.
  Lemma ib_mframeS_refl : forall M, ib_mframeS M M.
  Proof. intros M. split; [intros x H; exact H | intros; reflexivity]. Qed.
  Lemma ib_mframeS_trans : forall M1 M2 M3, ib_mframeS M1 M2 -> ib_mframeS M2 M3 -> ib_mframeS M1 M3.
  Proof.
    intros M1 M2 M3 [G1 E1] [G2 E2]. split; [intros x H; exact (G2 x (G1 x H))|].
    intros x Z A B C D E G H I. rewrite (E2 x Z A B C D E G H I). exact (E1 x Z A B C D E G H I).
  Qed.
  Lemma ib_mframeS_trans_l : forall M1 M2 M3, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M1 M2 -> ib_mframeS M2 M3 -> ib_mframeS M1 M3.
  Proof. intros M1 M2 M3 H1 H2. exact (ib_mframeS_trans M1 M2 M3 (ib_mframeS_of M1 M2 H1) H2). Qed.
  Lemma ib_mframeS_trans_r : forall M1 M2 M3, ib_mframeS M1 M2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M2 M3 -> ib_mframeS M1 M3.
  Proof. intros M1 M2 M3 H1 H2. exact (ib_mframeS_trans M1 M2 M3 H1 (ib_mframeS_of M2 M3 H2)). Qed.
  Definition ib_arm_postS {A : Type} (res : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframeS M M' /\
    match res with
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOk _ _ b' => pc' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_disp /\ (exists I0', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b' I0' M') /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBHEAD v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b') R' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b') R'
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')))
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOut _ b' => pc' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_leave /\ (exists I0' p', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bput b' p') I0' M') /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R'
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBVARSL v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b') R'
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')))
                   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')) =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_STREAM_END then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_BUF_ERROR
                                       else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')))
    end.
  Definition ib_arm_postLS {A : Type} (res : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_arm_postS res M R' M' pc'
    \/ (pc' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.pcb_arm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN /\ ib_mframeS M M'
        /\ match res with
           | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOk _ _ b' => (exists I0', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBMEM v b' I0' M') /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBFIX v R' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.IBVARS v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b') R'
                           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN
                           /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v + 108) 3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 19 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v + 120) 3)
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_S v + 136) 3)
                               /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_NF v + 32) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R' 28 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw 2)
                           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.fa_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.bc_sp v) + 376) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.b_w b')))
           | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.BOut _ _ => False
           end).
  Lemma ib_arm_postS_of : forall {A : Type} (res : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) M R' M' pc',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_arm_post v res M R' M' pc' -> ib_arm_postS res M R' M' pc'.
  Proof.
    intros A res M R' M' pc' [MF H]. split; [exact (ib_mframeS_of M M' MF) | exact H].
  Qed.
  Lemma ib_arm_postLS_of : forall {A : Type} (res : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) M R' M' pc',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbArmL6a.ib_arm_postL v res M R' M' pc' -> ib_arm_postLS res M R' M' pc'.
  Proof.
    intros A res M R' M' pc' [H | (Epc & MF & H)].
    - left. exact (ib_arm_postS_of res M R' M' pc' H).
    - right. split; [exact Epc|]. split; [exact (ib_mframeS_of M M' MF) | exact H].
  Qed.
  Lemma ib_arm_postS_pre : forall {A : Type} (res : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) M0 M R' M' pc',
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Back.J6BA.IbCtx6a.ib_mframe v M0 M -> ib_arm_postS res M R' M' pc' -> ib_arm_postS res M0 R' M' pc'.
  Proof.
    intros A res M0 M R' M' pc' MF0 [MF H]. split; [exact (ib_mframeS_trans_l M0 M M' MF0 MF) | exact H].
  Qed.
  Lemma ib_arm_postSS_pre : forall {A : Type} (res : @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InfBack.bres OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst A) M0 M R' M' pc',
    ib_mframeS M0 M -> ib_arm_postS res M R' M' pc' -> ib_arm_postS res M0 R' M' pc'.
  Proof.
    intros A res M0 M R' M' pc' MF0 [MF H]. split; [exact (ib_mframeS_trans M0 M M' MF0 MF) | exact H].
  Qed.
End FrS.
End FXG.
