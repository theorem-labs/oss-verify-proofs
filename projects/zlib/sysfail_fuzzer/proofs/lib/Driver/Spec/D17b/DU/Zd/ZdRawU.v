(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma land3_mod4 : forall a, 0 <= a -> a mod 4 = 0 -> Z.land a 3 = 0.
Proof. intros a Ha Hm. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. change (2^2) with 4. exact Hm. Qed.

Definition dstatus_ok (st : Z) : Prop := In st [42; 57; 69; 73; 91; 103; 113; 666].

Lemma dsc_bad_bit : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (72127979962044417 ≫ ((st + -57) mod 64)) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

Lemma dsc_bad_bit2 : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (Z.land (72127979962044417 ≫ Z.land (st + -57) 63) 18446744073709551615) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

Definition dbound_fixed (n : Z) : Z := n + Z.shiftr n 3 + Z.shiftr n 8 + Z.shiftr n 9 + 4.

Definition dbound_store (n : Z) : Z := n + Z.shiftr n 5 + Z.shiftr n 7 + Z.shiftr n 11 + 7.

Definition dbound_res (n wraplen wb hb lvl : Z) : Z :=
  if (wb =? 15) && (hb =? 15) then (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 7 + wraplen) mod 2^64
  else ((if (hb <? wb) || (lvl =? 0) then dbound_store n else dbound_fixed n) + wraplen) mod 2^64.

Lemma dbound_res_tight : forall n w wb hb lvl, wb = 15 -> hb = 15 ->
  dbound_res n w wb hb lvl = (n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 7 + w) mod 2^64.
Proof. intros n w wb hb lvl -> ->. reflexivity. Qed.

Lemma dbound_res_store : forall n w wb hb lvl, ~ (wb = 15 /\ hb = 15) -> (hb < wb \/ lvl = 0) ->
  dbound_res n w wb hb lvl = (dbound_store n + w) mod 2^64.
Proof.
  intros n w wb hb lvl NT C. unfold dbound_res.
  replace ((wb =? 15) && (hb =? 15))%bool with false
    by (symmetry; apply Bool.andb_false_iff; destruct (Z.eqb_spec wb 15); destruct (Z.eqb_spec hb 15); tauto).
  replace ((hb <? wb) || (lvl =? 0))%bool with true
    by (symmetry; apply Bool.orb_true_iff; destruct C; [left; apply Z.ltb_lt| right; apply Z.eqb_eq]; lia).
  reflexivity.
Qed.

Lemma dbound_res_fixed : forall n w wb hb lvl, ~ (wb = 15 /\ hb = 15) -> wb <= hb -> lvl <> 0 ->
  dbound_res n w wb hb lvl = (dbound_fixed n + w) mod 2^64.
Proof.
  intros n w wb hb lvl NT C L. unfold dbound_res.
  replace ((wb =? 15) && (hb =? 15))%bool with false
    by (symmetry; apply Bool.andb_false_iff; destruct (Z.eqb_spec wb 15); destruct (Z.eqb_spec hb 15); tauto).
  replace ((hb <? wb) || (lvl =? 0))%bool with false
    by (symmetry; apply Bool.orb_false_iff; split; [apply Z.ltb_ge| apply Z.eqb_neq]; lia).
  reflexivity.
Qed.

Lemma shr_le : forall n k, 0 <= n -> 0 <= k -> 0 <= Z.shiftr n k <= n.
Proof.
  intros n k Hn Hk. rewrite Z.shiftr_div_pow2 by lia.
  assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [exact P|]. nia.
Qed.

Local Ltac shr_facts n :=
  pose proof (shr_le n 3 ltac:(lia) ltac:(lia)); pose proof (shr_le n 5 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 7 ltac:(lia) ltac:(lia)); pose proof (shr_le n 8 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 9 ltac:(lia) ltac:(lia)); pose proof (shr_le n 11 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 12 ltac:(lia) ltac:(lia)); pose proof (shr_le n 14 ltac:(lia) ltac:(lia));
  pose proof (shr_le n 25 ltac:(lia) ltac:(lia)).

Lemma dbound_rng : forall n, 0 <= n < 2^32 -> n <= dbound_fixed n < 2^35 /\ n <= dbound_store n < 2^35.
Proof. intros n Hn. unfold dbound_fixed, dbound_store. shr_facts n. lia. Qed.

Definition gz_strl (p : Z) (bs : list byte) : Z := if p =? 0 then 0 else Z.of_nat (length bs) + 1.

Definition dwrap_hdr (ex xl nm : Z) (nbs : list byte) (cm : Z) (cbs : list byte) (hc : Z) : Z :=
  18 + (if ex =? 0 then 0 else (xl + 2) mod 2^32) + gz_strl nm nbs + gz_strl cm cbs + (if hc =? 0 then 0 else 2).

Lemma sx32_add2_lo32 : forall xl, 0 <= xl < 2^32 ->
  ((bv_unsigned (sx32 (Z_to_bv 64 xl)) + 2) mod 18446744073709551616) mod 4294967296 = (xl + 2) mod 2^32.
Proof.
  intros xl R. unfold sx32. rewrite !unsigned_lit_wrap. rewrite (Z.mod_small xl (2^64)) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616.
  change (4294967296 `div` 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma hcrc2 : forall hc, -2^31 <= hc < 2^31 ->
  Z.shiftl (Z.b2z (0 <? hc mod 18446744073709551616)) 1 = (if hc =? 0 then 0 else 2).
Proof.
  intros hc R. destruct (Z.eqb_spec hc 0) as [->|NE]; [reflexivity|].
  replace (0 <? hc mod 18446744073709551616) with true; [reflexivity|].
  symmetry. apply Z.ltb_lt. Z.div_mod_to_equations. lia.
Qed.

Definition dwrap_nohdr (wrap sst : Z) : Z :=
  if Z.abs wrap =? 0 then 0 else if Z.abs wrap =? 1 then (if sst =? 0 then 6 else 10) else 18.

Definition dwrap (wrap sst gzh ex xl nm : Z) (nbs : list byte) (cm : Z) (cbs : list byte) (hc : Z) : Z :=
  if (Z.abs wrap =? 2) && negb (gzh =? 0) then dwrap_hdr ex xl nm nbs cm cbs hc else dwrap_nohdr wrap sst.

Definition dbound_bad (n : Z) : Z :=
  ((if dbound_store n mod 2^64 <? dbound_fixed n mod 2^64 then dbound_fixed n else dbound_store n) + 18) mod 2^64.
