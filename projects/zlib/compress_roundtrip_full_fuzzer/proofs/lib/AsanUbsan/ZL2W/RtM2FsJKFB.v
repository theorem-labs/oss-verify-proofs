(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2FsJKFB — NEW, STATEMENT ONLY (       ,           ; the B plan chain's K forms,           s3): the
      fake-stack call's FAKE-ONLY K contract at the both image, RtM2FsJKF.rta_fsm_specJKF word for word over B's texts
      (RtImageB, RtM2ShB, RtM2FsB's rta_fsm_pc         / rta_ff_size / rta_ff_sh, GzCallJB's call_contractJ2, W5B's
      RT_iface, W5E's JM).  Its post keeps only the hand-out (FF = FF0 > 0, held), so the B plan chain at K has no real
      arm (catch 16,           s2: "add the fake-only statement, so the K post says FF <> 0").  The B instance proves
      it, as             's rta_fsm_AXJK does at A. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section FsJKFB.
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
(** the budget-indexed link family (credit floor, room base) *)
Variable glk : Z -> Z -> rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable cost_rta_fsm_spec : Cl -> (list (ptr * Z)) -> Z -> Z -> Z -> mem -> Z.

Local Notation callk k k' R := (call_contractJ2 step nexit silent MR RT env frame (glk k R) (glk k' R)).

(** RtM2FsB.rta_fsm_spec at K with the post's fake arm alone *)
Definition rtb_fsm_specJKF : Prop :=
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

End FsJKFB.
