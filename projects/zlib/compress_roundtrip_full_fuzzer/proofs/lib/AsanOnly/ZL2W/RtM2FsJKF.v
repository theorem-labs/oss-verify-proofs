(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FsJKF — the FAKE-ONLY twin of RtM2FsJK.rta_fsm_specJK (            ,           ;           s2, catch 16:
      "add the fake-only statement, so the K post says FF <> 0").  NEW.  STATEMENT + the weakening.
    [rta_fsm_specJKF] is RtM2FsJK.rta_fsm_specJK word for word, except that its post keeps ONLY the fake arm (the
    handed-out slot, FF = FF0 > 0, held at the post); the decline arm (FF = 0, the real stack) is gone.  So a walk that
    takes this form has a dead real arm by the K post itself.
    [rta_fsm_specJK_of_F]: the fake-only form gives RtM2FsJK's form (the post's right disjunct), so no citer of
    rta_fsm_specJK moves.  The Section variables are FsJK's, in its order; ffrel, read only by the decline arm, is not
    a parameter of rta_fsm_specJKF (Rocq abstracts only the variables a definition uses). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2FsA AsanOnly.ZL2W.GzCallJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FsJK.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

Section FsJKF.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable fsstk : Z.
Variable ffresh : Cl -> St -> mem -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
(** the budget-indexed link family (credit floor, room base): RtEnvAXLawsJK.glk at AX *)
Variable glk : Z -> Z -> rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable cost_rta_fsm_spec : Cl -> (list (ptr * Z)) -> Z -> Z -> Z -> mem -> Z.

Local Notation callk k k' R := (call_contractJ2 step nexit silent MR RT env frame (glk k R) (glk k' R)).

(** RtM2FsJK.rta_fsm_specJK with the post's fake arm alone *)
Definition rta_fsm_specJKF : Prop :=
  forall (kcr rrm : Z) (c0 : Cl) (O : list (ptr * Z)) (A n FF0 : Z) (m0 : mem),
  (cost_rta_fsm_spec c0 O A n FF0 m0) <= kcr ->
  callk kcr (kcr - (cost_rta_fsm_spec c0 O A n FF0 m0)) rrm rta_fsm_pc fsstk O (mret tt) ([(FF0 + 24, FF0 + 32); (shad FF0, shad FF0 + rta_ff_sh)] ++ ffcells c0 FF0) []
    (fun _ => O)
    (fun c s m sp a0 _ _ _ _ _ _ _ => c = c0 /\ a0 = wz rta_ff_size /\ client c s sp A n
       /\ m = m0 /\ ffresh c s m FF0 /\ (A + n <= FF0 \/ FF0 + rta_ff_size <= A)
       /\ (A + n <= shad FF0 \/ shad FF0 + rta_ff_sh <= A))
    (fun _ s' m' a0' => exists FF : Z, a0' = wz FF /\ 0 <= FF < 2 ^ 64
       /\ (0 < FF /\ FF + rta_ff_size <= 2 ^ 64 /\ FF mod 32 = 0 /\ ffr c0 s' FF
           /\ (exists jf : list byte, rw_cells psegs m' FF [CB 1568 jf])
           /\ (exists jsh : list byte, rw_cells psegs m' (shad FF) [CB 196 jsh])
           /\ FF = FF0
           /\ (A + n <= FF \/ FF + rta_ff_size <= A)
           /\ (A + n <= shad FF \/ shad FF + rta_ff_sh <= A)
           /\ (FF + rta_ff_size <= rta_img_lo \/ rta_img_hi <= FF)
           /\ (FF + rta_ff_size <= shad 0 \/ shad UTOP <= FF)
           /\ ffheld c0 s' m' FF)).

(** the fake-only form gives RtM2FsJK's (its post's right disjunct) *)
Lemma rta_fsm_specJK_of_F : rta_fsm_specJKF ->
  RtM2FsJK.rta_fsm_specJK step nexit silent MR RT env frame client ffr fsstk ffresh ffrel ffcells ffheld glk
    cost_rta_fsm_spec.
Proof.
  intros H kcr rrm c0 O A n FF0 m0 COST.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ
    HE HG HP H1 H2 H3.
  eapply JM_mono.
  { exact (H kcr rrm c0 O A n FF0 m0 COST ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m c s lo Σ HE HG HP H1 H2 H3). }
  intros r s' Σ' ms' (PO & GL). split; [| exact GL].
  destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F' & fc' & m' & EMS & FRM & ENV
                  & FRAME & KEEP & (FF & EA & RA & ARM)).
  exists u0, u1, u2, b0, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F', fc', m'.
  split; [exact EMS|]. split; [exact FRM|]. split; [exact ENV|]. split; [exact FRAME|]. split; [exact KEEP|].
  exists FF. split; [exact EA|]. split; [exact RA|]. right. exact ARM.
Qed.
End FsJKF.
