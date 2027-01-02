(*                      (claim                        ;           's        recommendation,                      ):
   D17b/DUA/Tr2/AU21e/CkA/CrcATac.v (    home) = THE r2 PORT of         ROOT AU21e/CkA/CrcATac.v (a tactic file;
   replay-free by grep -c).               +               no change. ONE change, the RE-POINT rule (                 ,    ):
   the root AU21e.LibA copies are not ported, so
     AU21e.LibA Shadow -> LibA Shadow   (       's two texts differ only in that Shadow Exports AU21e.Spec.AsanEmbed vs
                                         Spec.AsanEmbed;      's LibA/Shadow.v 5cf426bc =        's)
     AU21e.LibA StepF  -> LibA StepF    (       's two texts are byte-identical;      's LibA/StepF.v          =        's)
   AU21e.CkA CrcAGlue stays: it is image-free and placed in       at that root path (647e446f, =        's). Names and
   statements are the         text's. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr Bytes ZBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import Shadow.   (* RE-POINT:         AU21e.LibA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import StepF.    (* RE-POINT:         AU21e.LibA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AU21e.CkA Require Import CrcAGlue.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* [comment removed for export] *)
Ltac show_reg n := let w := getreg n in idtac "x" n "=" w.
Ltac show_pc := lazymatch goal with |- evtF _ _ _ (MS _ _ ?pc _ _ _ _) => idtac "pc =" pc end.

(* [comment removed for export] *)
Ltac zify_lts K :=
  unfold bv_lts in K; rewrite ?land7_mod in K;
  rewrite !signed_lit_small64 in K by (Z.div_mod_to_equations; lia);
  zify_bool K.

(* [comment removed for export] *)
Ltac regs_with R n y :=
  let p := eval vm_compute in (bv_key (Z_to_bv 5 n)) in
  eval cbv beta iota delta [tset mkR] in (tset p y R).

(* [comment removed for export] *)
Ltac ck_join n okpc :=
  lazymatch goal with
  | |- evtF ?segs ?RNG ?Q (MS ?R ?F _ ?fc ?rv ?m ?ro) =>
      let p := eval vm_compute in (bv_key (Z_to_bv 5 n)) in
      let H := fresh "CONT" in
      enough (H : forall y : word, evtF segs RNG Q (MS (tset p y R) F (Z_to_bv 64 okpc) fc rv m ro));
      [ | let y := fresh "y" in intros y;
          let g := lazymatch goal with |- ?g => g end in
          let g' := eval cbv beta iota delta [tset mkR] in g in change g' ]
  end.

(* [comment removed for export] *)
Ltac ck_done n :=
  lazymatch goal with
  | CONT : forall y : word, evtF _ _ _ _ |- _ =>
      let v := reg_val n in exact (CONT v)
  end.

(* [comment removed for export] *)
Lemma sx32_sxz : forall x, 0 <= x < 2^64 -> sx32 (Z_to_bv 64 x) = Z_to_bv 64 (sxz x).
Proof.
  intros x Hx. unfold sx32, sxz. rewrite unsigned_lit by lia. symmetry. apply Z_to_bv_mod64.
Qed.
