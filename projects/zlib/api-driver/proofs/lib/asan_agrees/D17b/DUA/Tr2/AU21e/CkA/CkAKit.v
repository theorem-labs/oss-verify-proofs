(*                      (claim                       ;           's        recommendation,                      ):
   D17b/DUA/Tr2/AU21e/CkA/CkAKit.v = THE r2 PORT of         D17b/AU21e/CkA/CkAKit.v (replay-free by grep -c).               
   no change;               the four CkA imports D17b.AU21e.CkA -> D17b.DUA.Tr2.AU21e.CkA (         's r2 CkAImg         ,
   CkATables def87488, CkAShadow aacf2ad7, CkAIface 8946f6bd). By hand: CrcATac from its r2 home D17b.DUA.Tr2.AU21e.CkA
   (         's         ;          root AU21e.CkA), and the RE-POINT rule (                 ,    ) for AU21e.LibA Shadow /
   StepF -> LibA Shadow / StepF. Names and statements are the         text's. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Arr Bytes ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require Import CkAImg CkATables CkAShadow CkAIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AU21e.CkA Require Export CrcATac.   (* r2 home;          AU21e.CkA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import Shadow.   (* RE-POINT:         AU21e.LibA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import StepF.    (* RE-POINT:         AU21e.LibA *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* [comment removed for export] *)
Ltac acc_hint_shrng :=
  lazymatch goal with
  | |- acc_in ?RNG (Z_to_bv 64 (Z.shiftr ?a 3 + 2147450880), 1%nat) =>
      match goal with H : shrng RNG ?lo ?hi |- _ => apply (shrng_acc RNG lo hi a H); lia end
  end.

Ltac pose_sp_range sp :=
  let R := fresh "RSP" in
  pose proof (bv_unsigned_in_range 64 sp) as R; unfold bv_modulus in R;
  change (2 ^ Z.of_N 64) with 18446744073709551616 in R.

(* [comment removed for export] *)
Ltac ck_slow_steps :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 _) _ _ _ _) => zstep; ck_slow_steps
  | _ => idtac
  end.

Ltac ck_branch U JOIN CK :=
  ck_join U JOIN;
  [ let K := fresh "K" in let K2 := fresh "K2" in
    if_cases K; zify_cond K;
    [ ck_slow_steps; if_cases K2;
      [ ck_done U
      | exfalso; zify_lts K2; clear - CK K K2; Z.div_mod_to_equations; lia ]
    | ck_done U ]
  | ].

(* [comment removed for export] *)
Tactic Notation "leafcall" uconstr(SPEC) :=
  eapply evtF_cut;
  [ eapply SPEC
  | let ms' := fresh "ms'" in let PO := fresh "POST" in
    intros ms' PO; hnf in PO; destruct_exs PO; subst ms';
    try (lazymatch goal with
    | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
    end) ].
