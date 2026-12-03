(*         (          , normal-mode inflate_fast in the footprint form): J6BA/IfFpTac.acc_fast for the J6AF walks,
   with two changes (IfFpTac itself stays as handed over in        ):
   - an rng / fpsh fact is picked when the leftmost summand of ITS base equals the address's (not only when its base
     IS that summand), so a fact over `faddr WB P0 fr + j` serves the address `faddr WB P0 fr + j + 1`;
   - before giving up, the hook acc_fastF_hook (fail by default; the walk files redefine it locally, e.g. to derive
     the facts of a copy source from its src_ok premise and close the goal with acc_coreF, J6AF/IfShF.faddr_acc). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IfFpTac.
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
              | H : rng RNG 65536 _ |- _ => eapply (acc_base RNG 65536 _ E n H); [lia | lia | lia]
              end ]
  end.

Ltac acc_fastF_hook := fail.

Ltac acc_fastF :=
  first [ acc_coreF
        | acc_fastF_hook
        | lazymatch goal with |- ?G => idtac "ACC-LEFT" G; fail end ].
