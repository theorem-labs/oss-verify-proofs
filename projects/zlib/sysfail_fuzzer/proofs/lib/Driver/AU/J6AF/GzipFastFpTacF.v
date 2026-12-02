(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFastWrites GzipOutputMemory.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IfFpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
Local Open Scope Z_scope.

Ltac acc_coreF :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (shadow_of ?X), ?n) => rewrite (ShadowSym.shadow_of_div X); acc_coreF
  | |- acc_in ?RNG (zw (?X mod 2 ^ 64 / 2 ^ 3 + ?c), ?n) =>
      let b := fp_base X in
      match goal with
      | H : fpsh RNG ?lo _ |- _ => let b' := fp_base lo in constr_eq b b';
          eapply (acc_shf_mod RNG lo _ c X n H); [reflexivity | reflexivity | lia | lia | lia]
      end
  | |- acc_in ?RNG (zw (?E mod 2 ^ 64), ?n) =>
      let b := fp_base E in
      match goal with
      | H : rng RNG ?lo _ |- _ => let b' := fp_base lo in constr_eq b b';
          eapply (acc_base_mod RNG lo _ E n H); [lia | lia | lia]
      end
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      let b := fp_base X in
      match goal with
      | H : fpsh RNG ?lo _ |- _ => let b' := fp_base lo in constr_eq b b';
          eapply (acc_shf RNG lo _ c X n H); [reflexivity | reflexivity | lia | lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      let b := fp_base E in
      first [ match goal with
              | H : rng RNG ?lo _ |- _ => let b' := fp_base lo in constr_eq b b';
                  eapply (acc_base RNG lo _ E n H); [lia | lia | lia]
              end
            | match goal with
              | H : rng RNG AddrAUS.img_lo _ |- _ => eapply (acc_base RNG AddrAUS.img_lo _ E n H); [lia | lia | lia]
              end ]
  end.

Ltac acc_fastF_hook := fail.

Ltac acc_fastF :=
  first [ acc_coreF
        | acc_fastF_hook
        | lazymatch goal with |- ?G => idtac "ACC-LEFT" G; fail end ].
