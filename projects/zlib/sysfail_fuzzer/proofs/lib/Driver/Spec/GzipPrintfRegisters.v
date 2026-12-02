(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List NArith ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_walk SU_A48_proof.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz z := (Z_to_bv 64 z).
Module P := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.

Definition registers k n str scratch w (a2 a3 a4 : word) : Prop :=
  match k with
  | 0%N | 1%N | 2%N => a2 = wz (bv_swrap 32 n)
  | 3%N => a2 = wz str
  | 4%N => a2 = wz (n mod 256)
  | 5%N => a2 = wz (bv_swrap 32 n) /\ a3 = wz (Z.shiftr n 8 mod 256) /\ a4 = wz (Z.shiftr n 16)
  | 6%N => a2 = wz w /\ a3 = wz scratch
  | 7%N => a2 = wz str /\ a3 = wz str
  | _ => a2 = wz (bv_swrap 32 n) /\ a3 = wz (bv_swrap 32 n)
  end.

Definition argument (string : word -> list Z -> Prop) (slot : word) (a : P.parg) : Prop :=
  match a with
  | P.PA_s bytes => string slot bytes
  | P.PA_i i => -2^31 <= i < 2^31 /\ bv_unsigned slot mod 2^32 = i mod 2^32
  | P.PA_u u => 0 <= u < 2^32 /\ bv_unsigned slot mod 2^32 = u
  | P.PA_li i => -2^63 <= i < 2^63 /\ bv_unsigned slot = i mod 2^64
  | P.PA_lu u => 0 <= u < 2^64 /\ bv_unsigned slot = u
  | P.PA_g d => bv_unsigned slot = d
  end.

Fixpoint arguments string (slots : list word) (args : list P.parg) : Prop :=
  match args with
  | [] => True
  | a :: rest => match slots with [] => False | slot :: more => argument string slot a /\ arguments string more rest end
  end.

Local Lemma signed n : 0 <= n < 2^32 -> bv_swrap 32 n = SU_A48_walk.s32 n.
Proof.
  intro bound. unfold SU_A48_walk.s32.
  change ((n + 2147483648) mod 4294967296 - 2147483648 =
            if n <? 2^31 then n else n - 2^32).
  destruct (Z.ltb_spec n (2^31)).
  - rewrite Z.mod_small; lia.
  - replace (n+2147483648) with (n-2147483648+1*4294967296) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small; lia.
Qed.

Theorem call_arguments k n str scratch w data a2 a3 a4 a5 a6 a7 string :
  (k < 9)%N -> 0 <= n < 2^32 -> 0 <= w <= GzPrintfArmS.ASTR_MAX ->
  registers k n str scratch w a2 a3 a4 ->
  (k = 3%N \/ k = 7%N -> string (wz str) data) ->
  (k = 6%N -> string (wz scratch) (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX))) ->
  arguments string [a2;a3;a4;a5;a6;a7] (GzPrintfArmS.pf_args k n data w).
Proof.
  intros range bound width regs heap global.
  pose proof (SU_A48_proof.sx32_range48 n bound) as sb.
  assert (mask : Z.land n 255 = n mod 256).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
  assert (byte : Z.land (Z.shiftr n 8) 255 = Z.shiftr n 8 mod 256).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. }
  assert (half : Z.land (Z.shiftr n 16) 65535 = Z.shiftr n 16).
  { rewrite SU_A48_proof.half1_48 by exact bound. rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  assert (half_bound : 0 <= Z.shiftr n 16 < 2^31).
  { rewrite Z.shiftr_div_pow2 by lia. change (0 <= n/65536 < 2^31). split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]. }
  assert (w32 : 0 <= w < 2^31) by (unfold GzPrintfArmS.ASTR_MAX in width; lia).
  assert (cases : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/
                  k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
  destruct cases as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]].
  all: cbn [registers] in regs; repeat match type of regs with _ /\ _ => destruct regs as [? regs] end; subst.
  all: cbn [GzPrintfArmS.pf_args arguments argument]; rewrite ?(signed n bound), ?mask, ?byte, ?half.
  all: repeat first [solve [exact I] | solve [apply heap; auto] | solve [apply global; reflexivity]
                    | solve [apply SU_A48_proof.slot_s32_48] | solve [apply SU_A48_proof.slot_s32li_48]
                    | solve [apply SU_A48_proof.slot_s32u_48; exact bound]
                    | solve [apply SU_A48_proof.slot_small48; first [assumption|pose proof (Z.mod_pos_bound n 256 ltac:(lia)); lia|
                          pose proof (Z.mod_pos_bound (Z.shiftr n 8) 256 ltac:(lia)); lia]]
                    | split | lia].
Qed.
