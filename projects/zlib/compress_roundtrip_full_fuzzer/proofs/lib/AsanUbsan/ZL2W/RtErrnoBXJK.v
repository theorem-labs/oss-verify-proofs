(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* B twin (        ,               s2.2):                    of             (md5                                 ) with the A -> B import
   names of RtMemsetBXJK's B twin (      ->      ,            ->           , RtImageA -> RtImageB, the RtEnvAX* ->
   RtEnvBX* laws, GzCallJ / RtEnvLawsJ / RtGlueJ -> their B twins, RtM2FileDefsA / JK -> RtM2FileDefsB / JKB). The
   walk is on the v6 B image: RtM2FileDefsB.rta_fcallee_pc RFErrno = RtSymsB.s___errno_location + 0, and
   W5B/A/D_defs.ERRNO_A = TP_A - 164 at the B thread pointer. It discharges RtM2FileBX's named premise ERRNOKX. *)
(** * ZL2W.RtErrnoAXJK (          ,           ;                      item 4, part errno): __errno_location's K spec
    at AX.  NEW.
    [errno_loc_walk]: musl's __errno_location on the v6 ASan image (RtM2FileDefsB.rta_fcallee_pc RFErrno =
    RtSymsB.s___errno_location + 0), a leaf: three instructions, a0 := the thread's errno cell, back to ra, memory and
    every callee-saved register kept, at the instance's thread pointer TP_A (D_defs.ERRNO_A = TP_A - 164).
    [errno_specJK_AX2]: RtM2FileDefsJKB.rta_errno_specJK at the AX instance (env envAX, frame frameAX, link
    RtEnvBXLawsJK2.glk2, EA := D_defs.ERRNO_A), for every J instance with MR closed under materialization: the
    walk inside the evt (RtGlueJB.glueJ_evtJ), RtMemsetAXJK's shape with no write: the env and frame at the same memory
    from RtEnvBXLaws.AXL_cwl at no range, the post link from RtEnvBXLawsJK2.envGk2_mono.  It discharges
    RtM2FileAX's named premise ERRNOKX at RTBA. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_small.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_m2s.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_consts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_qck.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtEnvB0 AsanUbsan.ZL2W.RtEnvB5 AsanUbsan.ZL2W.RtEnvBX
  AsanUbsan.ZL2W.RtEnvBXLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.GzCallJB
  AsanUbsan.ZL2W.RtEnvLawsJB AsanUbsan.ZL2W.RtEnvBXLawsJK AsanUbsan.ZL2W.RtEnvBXLawsJK2 AsanUbsan.ZL2W.RtGlueJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2FileDefs
  AsanUbsan.ZL2W.RtM2FileDefsB AsanUbsan.ZL2W.RtM2FileDefsJKB.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation wz := (Z_to_bv 64).

(** the walk's end: back at ra, a0 the errno cell, every callee-saved register and the memory kept *)
Definition errno_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (wz ERRNO_A) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6') F (ret_pc ra) fc None m (seg_rom psegs).

Lemma errno_loc_walk : forall ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt psegs (errno_post ra sp gp (wz TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp (wz TP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2FileDefsB.rta_fcallee_pc
                 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.RFErrno))
        fc None m (seg_rom psegs)).
Proof.
  intros until m.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2FileDefsB.rta_fcallee_pc.
  do 3 zstep.
  finish.
Qed.

Section ErrnoAXJK.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation ARTr := (ART RT).
Local Notation livr := (rt_live RT).
Local Notation frr := (rt_frames RT).
Local Notation sp0r := (rt_sp0 RT).
Local Notation ceilr := (rt_ceil RT).
Local Notation env := (envAX (St := St) addr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvBXLawsJK2.glk2 (St := St) RT addr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                          rt_allowB).

(** the runtime facts the AX laws take (RtMemsetAXJK's) *)
Hypothesis ART_live_place : forall Σ m p n, ARTr Σ m -> In (p, n) (livr Σ) ->
  RTA_SEGTOP <= p /\ p + n <= sp0r Σ - STACK_WIN_X /\ apart_shA (p, p + n).
Hypothesis ART_live_disj : forall Σ m p n q k, ARTr Σ m -> In (p, n) (livr Σ) -> In (q, k) (livr Σ) ->
  (p, n) <> (q, k) -> p + n <= q \/ q + k <= p.
Hypothesis ART_flag_place : forall Σ m f, ARTr Σ m -> rt_slot5 Σ f ->
  RTA_SEGTOP <= rt_flag5 Σ f /\ rt_flag5 Σ f + 1 <= sp0r Σ - STACK_WIN_X /\ apart_shA (rt_flag5 Σ f, rt_flag5 Σ f + 1)
  /\ (forall p n, In (p, n) (livr Σ) -> rt_flag5 Σ f + 1 <= p \/ p + n <= rt_flag5 Σ f)
  /\ (forall g, rt_slot5 Σ g -> rt_flag5 Σ f + 1 <= g \/ g + rta_ff_cls <= rt_flag5 Σ f).
Hypothesis ART_live_ff_apart : forall Σ m p n f, ARTr Σ m -> In (p, n) (livr Σ) ->
  rt_slot5 Σ f -> p + n <= f \/ f + rta_ff_cls <= p.
Hypothesis ART_user_write : forall Σ m m' W, ARTr Σ m -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  Forall (uivX (rts RT) livr sp0r rt_slot5 Σ) W -> Forall apart_shA W -> ARTr Σ m'.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.

(** the instance's callee table entries *)
Variable fstk : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.rt_fcallee -> Z.
Variable costE : list (ptr * Z) -> word -> Z.
Hypothesis costE_nn : forall O x, 0 <= costE O x.

Theorem errno_specJK_AX2 :
  @RtM2FileDefsJKB.rta_errno_specJK step nexit silent MR RT St ptr rcX addr env (frameAX (St := St)) fstk glkF costE
    ERRNO_A.
Proof.
  intros kcr rrm O x HC.
  refine (RtGlueJB.glueJ_evtJ step nexit silent MR RT env (frameAX (St := St)) (glkF kcr rrm)
            (glkF (kcr - costE O x) rrm) MR_mat unit
            (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.ZL2W.RtM2FileDefsB.rta_fcallee_pc
               OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.RFErrno)
            (fstk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.RFErrno) O (Monad.mret
              tt)
            [] (fp_of addr O) (fun _ => O) _ _ tt _ (af_mat_stable RT AF) _).
  - intros s0. reflexivity.
  - intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
      HE HG HP H1 H2 H3.
    destruct HP as (CX & ACC).
    pose proof HG as (((AR & MI & ST & LOSP & SEG & WIN & CE1 & CE2 & BU & INC & FRS & SC & DYN & TOP & AL & OSH & CSH
                      & CBL & FFS & FFL & FFSH & FF5 & SPB & ND & LOC & FFC & STA & TPX & FLG & ALB) & HCR & HRM) & _).
    subst tp.
    eapply evt_mono; [exact (errno_loc_walk ra sp gp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                t3 t4 t5 t6 F fc m)|].
    intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
    destruct (AXL_cwl (St := St) addr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB
                ART_live_place ART_live_disj ART_flag_place ART_live_ff_apart ART_user_write c s m m O sp (wz TP_A) lo
                [] HE (Forall_nil _) (munch_refl _ m) (wmono_refl psegs m) MI) as (HE' & HF).
    pose proof (RtEnvBXLawsJK2.envGk2_mono (St := St) RT addr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                  rt_allowB kcr (kcr - costE O x) rrm rrm Σ c s m O sp (wz TP_A) lo
                  ltac:(pose proof (costE_nn O x); lia) (Z.le_refl rrm)
                  (GzCallJB.envGJ_of_gl RT (glkF kcr rrm) Σ c s m O sp (wz TP_A) lo HG)) as (Σ'' & HL & HQ).
    exists Σ''. split; [exact HQ|]. split; [| exact HL].
    exists u0, u1, u2, (wz ERRNO_A), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m.
    split; [reflexivity|]. split; [exact H3|]. split; [exact HE'|]. split; [exact HF|].
    split; [intros y _; split; [reflexivity| intros Hw; exact Hw]|].
    split; [reflexivity|]. split; [exact CX| exact ACC].
Qed.
End ErrnoAXJK.
