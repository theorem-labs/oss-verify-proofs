(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma gzua_u8ro_one : forall (segs : list Segment) (m : mem) (A : Z) (bs : list byte) (i : nat) (b : byte),
  u8ro segs m A bs -> nth_error bs i = Some b -> u8ro segs m (A + Z.of_nat i) [b].
Proof.
  intros segs m A bs i b (Ha & Hl & H) Hn.
  assert (Hi : (i < length bs)%nat) by (apply nth_error_Some; congruence).
  split; [lia|]. split; [cbn [length]; lia|].
  intros j Hj. cbn [length] in Hj. assert (Ej : j = 0%nat) by lia. subst j. cbn [nth_error].
  replace (A + Z.of_nat i + Z.of_nat 0) with (A + Z.of_nat i) by lia.
  rewrite (H i Hi). exact Hn.
Qed.

Lemma gzua_shz_one : forall (segs : list Segment) (m : mem) (P len x : Z),
  0 <= P -> 0 < len -> P + len <= 2 ^ 60 -> shz segs m P len -> P <= x < P + len ->
  exists k, u8ro segs m (shadow_of x) [Z_to_bv 8 k] /\ addr_ok x k.
Proof.
  intros segs m P len x HP Hl HT HS Hx.
  destruct (shz_read segs m P len x HP Hl HT HS Hx) as (k & RD & AO).
  exists k. split; [|exact AO].
  assert (S0 : 0 <= shadow_of x /\ shadow_of x + 1 <= 2 ^ 64).
  { unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
  split; [lia|]. split; [cbn [length]; lia|].
  intros j Hj. cbn [length] in Hj. assert (Ej : j = 0%nat) by lia. subst j. cbn [nth_error].
  replace (shadow_of x + Z.of_nat 0) with (shadow_of x) by lia. exact RD.
Qed.
