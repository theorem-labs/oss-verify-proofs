(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From OSSVerify.Proofs.openssl.ct.lib.CtLib Require Import ImageCtA.
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.openssl.ct.lib.Lib Require Import Tac Arr.
From OSSVerify.Proofs.openssl.ct.lib.A Require Import Shadow.
From OSSVerify.Proofs.openssl.ct.lib.BnW Require Import BnTac.
From OSSVerify.Proofs.openssl.ct.lib Require Import BnAsan.AsKit BnAsan.AsLoop.
From OSSVerify.Proofs.openssl.ct.lib.CtKitB Require Import AsStruct.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Ltac shl_with ACC AL :=
  let ad := cur_mem_addr in
  let X := sh_X ad in
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mc _) =>
    lazymatch type of ACC with
    | acc segs ?mb ?a ?n =>
        lazymatch goal with
        | MU : munch ?W mb mc |- _ =>
            let RD := fresh "RDsh" in
            pose proof (acc_rdX segs W mb mc a n X ad ACC MU ltac:(shl_off) AL ltac:(lia) ltac:(shl_gran AL) ltac:(lia) ltac:(lia)
                                ltac:(sh_addr_s)) as RD;
            step; clear RD
        | _ => fail "shl_with: no [munch W mb mc] from the acc fact's memory to the current memory"
        end
    | _ => fail "shl_with: the first argument is not an [acc] fact on this image"
    end
  end.

(* [comment removed for export] *)
Ltac shl_limb ACC AL BD k :=
  let ad := cur_mem_addr in
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mc _) =>
    lazymatch type of ACC with
    | acc segs ?mb ?p (8 * ?n)%Z =>
        lazymatch goal with
        | MU : munch ?W mb mc |- _ =>
            let RD := fresh "RDsh" in
            pose proof (acc_rd_limb segs W mb mc p n 0%Z k ad ACC MU ltac:(shl_off) AL BD eq_refl ltac:(lia) ltac:(lia) ltac:(lia)
                                    ltac:(unfold wa, shad; f_equal; rewrite ?unsigned_lit by lia; rewrite ?Z.shiftr_div_pow2 by (clear; lia);
                                          change (2 ^ 3)%Z with 8%Z; unfold SHB; clear; Z.div_mod_to_equations; lia)) as RD;
            step; clear RD
        | _ => fail "shl_limb: no [munch W mb mc] from the acc fact's memory to the current memory"
        end
    | _ => fail "shl_limb: the first argument is not of the form [acc segs mb p (8 * n)]"
    end
  end.
