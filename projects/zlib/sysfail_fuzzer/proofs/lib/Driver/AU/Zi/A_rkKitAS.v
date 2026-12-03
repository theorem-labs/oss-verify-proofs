(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iinitFS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Ltac sh_rd H k := A_u16.shz_rd H k.
Ltac hide H := let T := type of H in change (id T) in H.
Ltac unhide H := unfold id in H.

Lemma shStkF : forall n sp, 0 <= n -> n mod 16 = 0 -> sp mod 16 = 0 -> 17594333495296 <= sp - n - 4096 -> sp <= 2 ^ 47 ->
  Z.of_nat (nshz (sp - n - 4096) 4096) = 512 /\ shadow_of (sp - n) = shadow_of (sp - n - 4096) + 512
  /\ 2147450880 <= shadow_of (sp - n - 4096) /\ shadow_of (sp - n - 4096) + 512 <= 17594333495296.
Proof.
  intros n sp N0 N16 H16 HL HH. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Lemma sh_apart_stkF : forall n P len sp, 0 <= n -> n mod 16 = 0 -> 0 <= P -> 0 < len -> sp mod 16 = 0 -> n + 4096 <= sp ->
  (P + len <= sp - n - 4096 \/ sp - n <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of (sp - n - 4096) \/ shadow_of (sp - n - 4096) + 512 <= shadow_of P.
Proof.
  intros n P len sp N0 N16 P0 L H16 S0 H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

Ltac rk_stores E X Z0 b :=

  zstep; zstep; sh_atx E X b (b + 12) 1; sh_rd Z0 1; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 24) 3; sh_rd Z0 3; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 28) 3; sh_rd Z0 3; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep;

  zstep; zstep; sh_atx E X b (b + 32) 4; sh_rd Z0 4; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep;

  zstep; zstep; sh_atx E X b (b + 56) 7; sh_rd Z0 7; zstep; zstep; if_false; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 96) 12; sh_rd Z0 12; zstep; zstep; if_false; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 104) 13; sh_rd Z0 13; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 160) 20; sh_rd Z0 20; zstep; zstep; if_false; zstep; zstep; zstep;

  zstep; zstep; sh_atx E X b (b + 128) 16; sh_rd Z0 16; zstep; zstep; if_false; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 120) 15; sh_rd Z0 15; zstep; zstep; if_false; zstep; zstep; zstep; zstep;

  zstep; zstep; sh_atx E X b (b + 7160) 895; sh_rd Z0 895; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep;

  zstep; zstep; zstep; sh_atx E X b (b + 7164) 895; sh_rd Z0 895; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep.
