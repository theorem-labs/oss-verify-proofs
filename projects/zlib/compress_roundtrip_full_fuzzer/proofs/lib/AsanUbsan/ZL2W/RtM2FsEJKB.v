(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2FsEJKB.v from ZL2W/RtM2FsEJK.v, stage md5                                  *)
(** * ZL2W.RtM2FsEJKB — EVT-FORM twins of RtM2FsJKB's two release specs, budget-indexed (g-residue,           ; the JM
      rename of my M2 walks).  NEW.  STATEMENTS ONLY.
    The harness's exits (RtM2MemB / RtM2FileB's mexit) release the frame (__asan_stack_free on the fake arm, the shadow
    clear on the real arm) INSIDE the evt stretch the walks' post ends with (RtM3DefsJKB's mm_postJK: an evt to the
    harness's return).  A JM-form contract (call_contractJ2) cannot be used inside an evt, so the two releases also get
    this form: the model act is [mret tt], so the call is a machine stretch; from env, the pre link at the walk's
    ghost [Σg] (GzCallJB's envGJ) and the pre, the machine reaches gz_post (the model state unchanged) with the post link
    at the SAME ghost [Σg], the floor lowered by the cost.  The A specs (RtM2FsB's rta_fsfree_spec / rta_shclr_spec,
    implM of [mret tt]) are this form without the links. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Exec ubsan_halts.Lib.Step
  ubsan_halts.Lib.Arr ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section FsEJK.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable fsstk : Z.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
(** the budget-indexed link family (credit floor, room base): RtEnvBXLawsJK.glk at AX *)
Variable glk : Z -> Z -> rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
(** the two costs (RtM2FsJKB's names) *)
Variable cost_rta_fsfree_spec : Cl -> (list (ptr * Z)) -> Z -> Z.
Variable cost_rta_shclr_spec : (list (ptr * Z)) -> Z -> Z.

(** a release call as a machine stretch: the model act is [mret tt]; [O] is kept *)
Definition call_contractJE (k k' R : Z) (pc stk : Z) (O : list (ptr * Z)) (X K : list (Z * Z))
    (pre : Cl -> St -> mem -> word -> word -> word -> word -> word -> word -> word -> word -> word -> Prop)
    (Rp : unit -> St -> mem -> word -> Prop) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z) (Σg : rts RT),
  env c s m O sp tp lo ->
  envGJ RT (glk k R) Σg c s m O sp tp lo ->
  pre c s m sp a0 a1 a2 a3 a4 a5 a6 a7 ->
  lo <= bv_unsigned sp - stk -> bv_unsigned sp mod 16 = 0 -> frm0 fc ->
  evt psegs (fun ms' => gz_post psegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K
                          (fun _ : unit => O) Rp tt s ms'
                        /\ envGJ RT (glk k' R) Σg c s (ms_mem ms') O sp tp lo)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz pc) fc None m (seg_rom psegs)).

(** __asan_stack_free(FF, 1568, v6): RtM2FsJKB's rta_fsfree_specJK, word for word, as a machine stretch *)
Definition rta_fsfree_specJKe : Prop :=
  forall (kcr rrm : Z) (c0 : Cl) (O : list (ptr * Z)) (FF : Z),
  (cost_rta_fsfree_spec c0 O FF) <= kcr ->
  call_contractJE kcr (kcr - (cost_rta_fsfree_spec c0 O FF)) rrm rta_fsfree_pc fsstk O
    ([(shad FF, shad FF + rta_ff_sh)] ++ ffcells c0 FF) []
    (fun c s m _ a0 a1 _ _ _ _ _ _ => c = c0 /\ a0 = wz FF /\ a1 = wz rta_ff_size /\ ffr c s FF /\ ffheld c s m FF)
    (fun _ s' m' _ => ffrel s' m').

(** the shadow clear of the real frame: RtM2FsJKB's rta_shclr_specJK, word for word, as a machine stretch *)
Definition rta_shclr_specJKe : Prop :=
  forall (kcr rrm : Z) (O : list (ptr * Z)) (A : Z),
  (cost_rta_shclr_spec O A) <= kcr ->
  call_contractJE kcr (kcr - (cost_rta_shclr_spec O A)) rrm rta_shclr_pc fsstk O [(A, A + rta_ff_sh)] []
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz A /\ a1 = wz rta_ff_sh /\ 0 <= A /\ A + rta_ff_sh <= 2 ^ 64 /\ shad 0 <= A
       /\ A = shad (bv_unsigned sp) /\ bv_unsigned sp mod 8 = 0 /\ client c s sp (bv_unsigned sp) rta_ff_size
       /\ exists j : list byte, rw_cells psegs m A [CB 196 j])
    (fun _ _ m' _ => rw_cells psegs m' A [CB 196 (repeat z8 196)]).

End FsEJK.
