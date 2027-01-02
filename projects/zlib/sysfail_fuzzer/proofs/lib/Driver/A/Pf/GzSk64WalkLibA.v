(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzSkArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).

 
 
 
Local Lemma sk64_shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma sk64_zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.



Ltac sk64_vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (sk64_shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Ltac sk64_shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (sk64_zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
 
 
Local Lemma sk64_rwc_at : forall segs m A' A cs, A' = A -> rw_cells segs m A' cs -> rw_cells segs m A cs.
Proof. intros segs m A' A cs E H. subst A'. exact H. Qed.



Definition SK64_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 1; 1; 4; 1; 1; 1; 1; 1; 1; 4]%nat.

Ltac sk64_join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (sk64_rwc_at segs m A' A cs); [lia| exact K] end
            | idtac "JOINFAIL" A cs; fail 1 ]
  end.
Ltac sk64_split_groups H ns0 :=
  let ns := eval cbv delta [SK64_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => idtac
      | _ =>
          lazymatch type of H with
          | rw_cells ?segs ?m ?A ?cs =>
              let K := fresh "K" in let R := fresh "R" in
              change cs with (firstn n cs ++ skipn n cs) in H;
              destruct (proj1 (Startup_kit.rw_cells_app segs m A (firstn n cs) (skipn n cs)) H) as [K R]; clear H;
              cbn [firstn skipn] in K, R;
              cbn [cells_size csize Nat.add] in R;
              repeat match type of R with context [Z.of_nat ?k] =>
                let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in R end;
              repeat match type of R with context [Z.add (Z.add ?B ?x) ?y] =>
                is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y)%Z in
                replace (Z.add (Z.add B x) y) with (Z.add B v) in R by lia end;
              sk64_split_groups R r
          end
      end
  end.
Ltac sk64_join_groups ns0 :=
  let ns := eval cbv delta [SK64_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => sk64_join_one
      | _ =>
          lazymatch goal with
          | |- rw_cells ?segs ?m ?A ?cs =>
              change cs with (firstn n cs ++ skipn n cs);
              apply (proj2 (Startup_kit.rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
              [ sk64_join_one
              | cbn [cells_size csize Nat.add];
                repeat match goal with |- context [Z.of_nat ?k] =>
                  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end;
                sk64_join_groups r ]
          end
      end
  end.
Ltac sk64_split_goal_at n :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      change cs with (firstn n cs ++ skipn n cs);
      apply (proj2 (Startup_kit.rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
      [ | cbn [cells_size csize Nat.add];
          repeat match goal with |- context [Z.of_nat ?k] =>
            let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end ]
  end.

Local Lemma sk64_land7 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

 
 
 
Lemma sk64_s64_mod_eq : forall a b, a mod 2^64 = b mod 2^64 -> SysState.s64 a = SysState.s64 b.
Proof. intros a b H. unfold SysState.s64, SysState.m64. rewrite H. reflexivity. Qed.

Lemma sk64_s64_mod64 : forall z, SysState.s64 z mod 2^64 = z mod 2^64.
Proof.
  intros z. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (z mod 2^64 <? 2^63).
  - apply Z.mod_mod. lia.
  - replace (z mod 2^64 - 2^64) with (z mod 2^64 + (-1) * 2^64) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma sk64_s64_rng : forall x, -2^63 <= SysState.s64 x < 2^63.
Proof.
  intros x. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)). destruct (Z.ltb_spec (x mod 2^64) (2^63)); lia.
Qed.

Lemma sk64_s64_nonneg_mod : forall z, 0 <= SysState.s64 z -> SysState.s64 z = z mod 2^64.
Proof.
  intros z. unfold SysState.s64, SysState.m64. cbv zeta.
  pose proof (Z.mod_pos_bound z (2^64) ltac:(lia)) as B.
  destruct (Z.ltb_spec (z mod 2^64) (2^63)) as [E|E]; intros H; [reflexivity| lia].
Qed.

Lemma sk64_mod_opp_cong : forall a b, a mod 2^64 = b mod 2^64 -> (- a) mod 2^64 = (- b) mod 2^64.
Proof.
  intros a b H. replace (- a) with (0 - a) by ring. replace (- b) with (0 - b) by ring.
  rewrite Zminus_mod, H, <- Zminus_mod. reflexivity.
Qed.

Lemma sk64_mod_add_cong : forall a b c, a mod 2^64 = b mod 2^64 -> (a + c) mod 2^64 = (b + c) mod 2^64.
Proof. intros a b c H. rewrite Zplus_mod, H, <- Zplus_mod. reflexivity. Qed.

Lemma sk64_bv_signed_s64 : forall z, bv_signed (Z_to_bv 64 z) = SysState.s64 z.
Proof. intros z. rewrite zb_signed, unsigned_lit_wrap. unfold SysState.s64, SysState.m64. reflexivity. Qed.

Lemma sk64_bv_lts_s64 : forall a b, bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (SysState.s64 a <? SysState.s64 b).
Proof. intros a b. unfold bv_lts. rewrite !sk64_bv_signed_s64. reflexivity. Qed.

Lemma sk64_Z_to_bv_cong : forall a b, a mod 2^64 = b mod 2^64 -> Z_to_bv 64 a = Z_to_bv 64 b.
Proof. intros a b H. apply bv_eq. rewrite !unsigned_lit_wrap. exact H. Qed.

Lemma sk64_lts_mod : forall x y,
  (Z.lxor (x mod 18446744073709551616) 9223372036854775808 <? Z.lxor (y mod 18446744073709551616) 9223372036854775808)
  = (SysState.s64 x <? SysState.s64 y).
Proof.
  intros x y. change 18446744073709551616 with (2^64). change 9223372036854775808 with (2^63).
  rewrite GzSkArith.slt_s64 by (apply Z.mod_pos_bound; lia).
  rewrite (sk64_s64_mod_eq (x mod 2^64) x) by (apply Z.mod_mod; lia).
  rewrite (sk64_s64_mod_eq (y mod 2^64) y) by (apply Z.mod_mod; lia). reflexivity.
Qed.

Lemma sk64_lts0_mod : forall y,
  (9223372036854775808 <? Z.lxor (y mod 18446744073709551616) 9223372036854775808) = (0 <? SysState.s64 y).
Proof.
  intros y. pose proof (sk64_lts_mod 0 y) as H.
  change (Z.lxor (0 mod 18446744073709551616) 9223372036854775808) with 9223372036854775808 in H.
  change (SysState.s64 0) with 0 in H. exact H.
Qed.

Lemma sk64_lts0r_mod : forall x,
  (Z.lxor (x mod 18446744073709551616) 9223372036854775808 <? 9223372036854775808) = (SysState.s64 x <? 0).
Proof.
  intros x. pose proof (sk64_lts_mod x 0) as H.
  change (Z.lxor (0 mod 18446744073709551616) 9223372036854775808) with 9223372036854775808 in H.
  change (SysState.s64 0) with 0 in H. exact H.
Qed.

 
Lemma sk64_ovf2_eq : forall X offset, -2^63 <= offset < 2^63 ->
  bv_lts (Z_to_bv 64 offset) (Z_to_bv 64 (0 + - (X mod 18446744073709551616)))
  = (offset <? SysState.s64 (- SysState.s64 X)).
Proof.
  intros X offset Ho. rewrite sk64_bv_lts_s64, (GzSeekM.s64_id offset) by lia. f_equal. apply sk64_s64_mod_eq.
  rewrite Z.add_0_l. apply sk64_mod_opp_cong. change 18446744073709551616 with (2^64).
  rewrite Z.mod_mod by lia. symmetry. apply sk64_s64_mod64.
Qed.

 
Lemma sk64_sign_nonneg_eq : forall x, -2^63 <= x < 2^63 ->
  negb (bv_lts (Z_to_bv 64 x) (Z_to_bv 64 0)) = negb (x <? 0).
Proof. intros x Hx. rewrite sk64_bv_lts_s64, (GzSeekM.s64_id x) by lia. reflexivity. Qed.

 
Lemma sk64_ovf3_eq : forall X offset x, -2^63 <= x < 0 ->
  bv_lts (Z_to_bv 64 (x + 9223372036854775807)) (Z_to_bv 64 (X + offset))
  = (GzSeekM.GZ_OFF_MAX + x <? SysState.s64 (SysState.s64 X + offset)).
Proof.
  intros X offset x Hx. rewrite sk64_bv_lts_s64, (GzSeekM.s64_id (x + 9223372036854775807)) by lia.
  rewrite (sk64_s64_mod_eq (X + offset) (SysState.s64 X + offset)).
  - unfold GzSeekM.GZ_OFF_MAX. f_equal; lia.
  - apply sk64_mod_add_cong. symmetry. apply sk64_s64_mod64.
Qed.

 
Lemma sk64_sign_pos_eq : forall X, negb (bv_lts (Z_to_bv 64 0) (Z_to_bv 64 X)) = negb (0 <? SysState.s64 X).
Proof. intros X. rewrite sk64_bv_lts_s64. reflexivity. Qed.

 
Lemma sk64_lt1_eq : forall X offset, -2^63 <= offset < 2^63 -> 0 < SysState.s64 X ->
  bv_lts (Z_to_bv 64 (9223372036854775807 + - (X mod 18446744073709551616))) (Z_to_bv 64 offset)
  = (GzSeekM.GZ_OFF_MAX - SysState.s64 X <? offset).
Proof.
  intros X offset Ho HX. rewrite sk64_bv_lts_s64, (GzSeekM.s64_id offset) by lia.
  change 18446744073709551616 with (2^64). rewrite <- (sk64_s64_nonneg_mod X) by lia. pose proof (sk64_s64_rng X) as R.
  rewrite (GzSeekM.s64_id (9223372036854775807 + - SysState.s64 X)) by lia.
  unfold GzSeekM.GZ_OFF_MAX. f_equal; lia.
Qed.

Lemma sk64_bv_eqb_b2z_same : forall b, bv_eqb (Z_to_bv 64 (Z.b2z b)) (Z_to_bv 64 (Z.b2z b)) = true.
Proof. intros [|]; vm_compute; reflexivity. Qed.

 
Lemma sk64_trap1_ok : forall X, -2^63 < SysState.s64 X ->
  negb (bv_eqb (Z_to_bv 64 (Z.b2z (9223372036854775808 <? Z.lxor (X mod 18446744073709551616) 9223372036854775808)))
               (Z_to_bv 64 (Z.b2z (Z.lxor ((0 + - (X mod 18446744073709551616)) mod 18446744073709551616)
                                     9223372036854775808 <? 9223372036854775808)))) = false.
Proof.
  intros X HX. rewrite sk64_lts0_mod, sk64_lts0r_mod.
  assert (E : SysState.s64 (0 + - (X mod 18446744073709551616)) = - SysState.s64 X).
  { pose proof (sk64_s64_rng X) as R.
    rewrite (sk64_s64_mod_eq (0 + - (X mod 18446744073709551616)) (- SysState.s64 X)).
    - apply GzSeekM.s64_id. lia.
    - rewrite Z.add_0_l. apply sk64_mod_opp_cong. change 18446744073709551616 with (2^64).
      rewrite Z.mod_mod by lia. symmetry. apply sk64_s64_mod64. }
  rewrite E. replace (- SysState.s64 X <? 0) with (0 <? SysState.s64 X).
  - rewrite sk64_bv_eqb_b2z_same. reflexivity.
  - destruct (Z.ltb_spec 0 (SysState.s64 X)); destruct (Z.ltb_spec (- SysState.s64 X) 0); lia.
Qed.

 
Lemma sk64_sum_rng : forall X offset, -2^63 <= offset < 2^63 -> -2^63 < SysState.s64 X ->
  (0 < SysState.s64 X -> offset <= GzSeekM.GZ_OFF_MAX - SysState.s64 X) ->
  SysState.s64 (- SysState.s64 X) <= offset ->
  0 <= SysState.s64 X + offset < 2^63.
Proof.
  intros X offset Ho HX H1 H2. pose proof (sk64_s64_rng X) as R.
  rewrite (GzSeekM.s64_id (- SysState.s64 X)) in H2 by lia. unfold GzSeekM.GZ_OFF_MAX in H1.
  destruct (Z.ltb_spec 0 (SysState.s64 X)) as [P|P]; [specialize (H1 P)|]; lia.
Qed.

 
Lemma sk64_trap2_ok : forall X offset, -2^63 <= offset < 2^63 -> -2^63 < SysState.s64 X ->
  (0 < SysState.s64 X -> offset <= GzSeekM.GZ_OFF_MAX - SysState.s64 X) ->
  SysState.s64 (- SysState.s64 X) <= offset ->
  negb (bv_eqb (Z_to_bv 64 (Z.b2z (Z.lxor (offset mod 18446744073709551616) 9223372036854775808 <? 9223372036854775808)))
               (Z_to_bv 64 (Z.b2z (Z.lxor ((X + offset) mod 18446744073709551616) 9223372036854775808
                                     <? Z.lxor (X mod 18446744073709551616) 9223372036854775808)))) = false.
Proof.
  intros X offset Ho HX H1 H2. rewrite sk64_lts0r_mod, sk64_lts_mod, (GzSeekM.s64_id offset) by lia.
  pose proof (sk64_sum_rng X offset Ho HX H1 H2) as S.
  assert (E : SysState.s64 (X + offset) = SysState.s64 X + offset).
  { rewrite (sk64_s64_mod_eq (X + offset) (SysState.s64 X + offset)).
    - apply GzSeekM.s64_id. lia.
    - apply sk64_mod_add_cong. symmetry. apply sk64_s64_mod64. }
  rewrite E. replace (SysState.s64 X + offset <? SysState.s64 X) with (offset <? 0).
  - rewrite sk64_bv_eqb_b2z_same. reflexivity.
  - destruct (Z.ltb_spec offset 0); destruct (Z.ltb_spec (SysState.s64 X + offset) (SysState.s64 X)); lia.
Qed.

 
Definition sk64_ovf_refuse (pos0 offset xpos : Z) : bool :=
  ((0 <? pos0) && (GzSeekM.GZ_OFF_MAX - pos0 <? offset)) || (offset <? SysState.s64 (- pos0))
  || ((xpos <? 0) && (GzSeekM.GZ_OFF_MAX + xpos <? SysState.s64 (pos0 + offset))).

Lemma sk64_ovf1_false : forall x offset, (0 < x -> offset <= GzSeekM.GZ_OFF_MAX - x) ->
  ((0 <? x) && (GzSeekM.GZ_OFF_MAX - x <? offset)) = false.
Proof.
  intros x offset H. destruct (Z.ltb_spec 0 x) as [P|P]; [|reflexivity]. specialize (H P). cbn [andb].
  apply Z.ltb_ge. exact H.
Qed.

Lemma sk64_sum_s64 : forall X offset, Z_to_bv 64 (X + offset) = Z_to_bv 64 (SysState.s64 (SysState.s64 X + offset)).
Proof. intros X offset. apply sk64_Z_to_bv_cong. rewrite sk64_s64_mod64. apply sk64_mod_add_cong. symmetry. apply sk64_s64_mod64. Qed.

 
Lemma sk64_add_chk_ok : forall x n, -2^63 <= x < 2^63 -> 0 <= n < 2^63 -> x + n < 2^63 ->
  (Z.lxor ((x + n) mod 18446744073709551616) 9223372036854775808
     <? Z.lxor (x mod 18446744073709551616) 9223372036854775808) = false
  /\ (Z.lxor n 9223372036854775808 <? 9223372036854775808) = false.
Proof.
  intros x n Hx Hn Hs. split.
  - rewrite sk64_lts_mod. rewrite (GzSeekM.s64_id x), (GzSeekM.s64_id (x + n)) by lia. apply Z.ltb_ge. lia.
  - rewrite <- (Z.mod_small n 18446744073709551616) by lia. rewrite sk64_lts0r_mod.
    rewrite (GzSeekM.s64_id n) by lia. apply Z.ltb_ge. lia.
Qed.

 
Lemma sk64_zx32_small : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold zx32. rewrite unsigned_lit_wrap.
  rewrite (Z.mod_small e (2^64)) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma sk64_sub_mod_rl : forall a b,
  (a + - (b mod 18446744073709551616)) mod 18446744073709551616 = (a - b) mod 18446744073709551616.
Proof.
  intros a b. rewrite Z.add_opp_r.
  rewrite (Zminus_mod a b), (Zminus_mod a (b mod 18446744073709551616)), Z.mod_mod by lia. reflexivity.
Qed.

Lemma sk64_sub_mod_r : forall a b, (a - b) mod 2^64 = (a + - (b mod 18446744073709551616)) mod 2^64.
Proof.
  intros a b. change 18446744073709551616 with (2^64). rewrite Z.add_opp_r.
  rewrite (Zminus_mod a b), (Zminus_mod a (b mod 2^64)), Z.mod_mod by lia. reflexivity.
Qed.

Lemma sk64_le4_cong : forall a b, a mod 2^32 = b mod 2^32 -> le4 (Z_to_bv 64 a) = le4 (Z_to_bv 64 b).
Proof.
  intros a b H. unfold le4. rewrite !unsigned_lit_wrap.
  rewrite (Z_to_le_bytes_mod 4 a 64), (Z_to_le_bytes_mod 4 b 64) by lia.
  rewrite <- (Z_to_le_bytes_mod 4 a 32), <- (Z_to_le_bytes_mod 4 b 32) by lia. rewrite H. reflexivity.
Qed.

Lemma sk64_rw_cells_C4_head : forall m A x y cs, le4 x = le4 y ->
  rw_cells psegsAS m A (C4 x :: cs) -> rw_cells psegsAS m A (C4 y :: cs).
Proof.
  intros m A x y cs E [[Hwf Hb] Hw]. split; [split|].
  - exact Hwf.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite <- E. exact Hb.
  - exact Hw.
Qed.

Lemma sk64_swrap32_mod : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma sk64_lts0r_small : forall x, 0 <= x < 2^64 ->
  (Z.lxor x 9223372036854775808 <? 9223372036854775808) = (SysState.s64 x <? 0).
Proof.
  intros x Hx. rewrite <- (sk64_lts0r_mod x). rewrite (Z.mod_small x 18446744073709551616) by lia. reflexivity.
Qed.
Lemma sk64_lts0_small : forall x, 0 <= x < 2^64 ->
  (9223372036854775808 <? Z.lxor x 9223372036854775808) = (0 <? SysState.s64 x).
Proof.
  intros x Hx. rewrite <- (sk64_lts0_mod x). rewrite (Z.mod_small x 18446744073709551616) by lia. reflexivity.
Qed.
Lemma sk64_lts_mod_small : forall x y, 0 <= y < 2^64 ->
  (Z.lxor (x mod 18446744073709551616) 9223372036854775808 <? Z.lxor y 9223372036854775808)
  = (SysState.s64 x <? SysState.s64 y).
Proof.
  intros x y Hy. rewrite <- (sk64_lts_mod x y). rewrite (Z.mod_small y 18446744073709551616) by lia. reflexivity.
Qed.

Lemma sk64_negmod_cong : forall a b c,
  (a + - (b mod 18446744073709551616) + c) mod 18446744073709551616 = (a - b + c) mod 18446744073709551616.
Proof. intros a b c. Z.div_mod_to_equations. lia. Qed.

Lemma sk64_bv_negmod : forall a b c, Z_to_bv 64 (a + - (b mod 18446744073709551616) + c) = Z_to_bv 64 (a - b + c).
Proof. intros a b c. apply sk64_Z_to_bv_cong. change (2^64) with 18446744073709551616. apply sk64_negmod_cong. Qed.

 
Lemma sk64_trap3_ok : forall pos xpos, -2^63 <= pos < 2^63 -> -2^63 <= xpos < 2^63 -> xpos <= pos ->
  (xpos < 0 -> pos <= GzSeekM.GZ_OFF_MAX + xpos) ->
  negb (bv_eqb (Z_to_bv 64 (Z.b2z (9223372036854775808 <? Z.lxor (xpos mod 18446744073709551616) 9223372036854775808)))
               (Z_to_bv 64 (Z.b2z (Z.lxor ((pos + - (xpos mod 18446744073709551616)) mod 18446744073709551616)
                                     9223372036854775808 <? Z.lxor (pos mod 18446744073709551616) 9223372036854775808))))
  = false.
Proof.
  intros pos xpos Hp Hx Hle H3. rewrite sk64_lts0_mod, sk64_lts_mod.
  rewrite (GzSeekM.s64_id xpos), (GzSeekM.s64_id pos) by lia.
  assert (E : SysState.s64 (pos + - (xpos mod 18446744073709551616)) = pos - xpos).
  { rewrite (sk64_s64_mod_eq (pos + - (xpos mod 18446744073709551616)) (pos - xpos)).
    - apply GzSeekM.s64_id. unfold GzSeekM.GZ_OFF_MAX in H3. destruct (Z.ltb_spec xpos 0) as [L|L]; [specialize (H3 L)|]; lia.
    - symmetry. apply sk64_sub_mod_r. }
  rewrite E. replace (pos - xpos <? pos) with (0 <? xpos).
  - rewrite sk64_bv_eqb_b2z_same. reflexivity.
  - destruct (Z.ltb_spec 0 xpos); destruct (Z.ltb_spec (pos - xpos) pos); lia.
Qed.

Lemma sk64_gz_bufs_set_skip : forall v g, GzStateP.gz_bufs (gz_set_skip v g) = GzStateP.gz_bufs g.
Proof. intros v g. destruct g; reflexivity. Qed.

 
Lemma sk64_seek_tail_write_eq : forall g pos, gz_mode g = GZ_WRITE ->
  GzSeekM.gz_seek_tail g pos = (pos, gz_set_skip (SysState.s64 (pos - gz_pos g)) g).
Proof.
  intros g pos Hm. unfold GzSeekM.gz_seek_tail. rewrite Hm. cbv zeta. cbn [Z.eqb GZ_READ GZ_WRITE].
  unfold GzSeekM.gz_seek_skip. f_equal; try (destruct g; reflexivity).
Qed.

 
Ltac sk64_sub_ok pos xpos n :=
  first [rewrite sk64_lts0_mod | rewrite (sk64_lts0_small n) by lia];
  first [rewrite sk64_lts_mod | rewrite sk64_lts_mod_small by lia];
  rewrite (sk64_s64_mod_eq (pos + - (xpos mod 18446744073709551616) + - n) (pos - xpos - n))
    by (change (2^64) with 18446744073709551616; rewrite sk64_negmod_cong; f_equal; ring);
  rewrite (GzSeekM.s64_id n) by (unfold GzSeekM.GZ_OFF_MAX in *; lia);
  rewrite (GzSeekM.s64_id (pos - xpos - n)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia);
  try rewrite (GzSeekM.s64_id (pos - xpos)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia);
  replace (pos - xpos - n <? pos - xpos) with (0 <? n)
    by (destruct (Z.ltb_spec 0 n); destruct (Z.ltb_spec (pos - xpos - n) (pos - xpos)); lia);
  rewrite sk64_bv_eqb_b2z_same; reflexivity.
 
Ltac sk64_po_wrap_ok n v :=
  unfold bv_ltu; rewrite !unsigned_lit_wrap;
  try rewrite (Z.mod_small (n + v)) by lia; try rewrite (Z.mod_small v) by lia;
  apply Z.ltb_ge; lia.
 
Ltac sk64_po_null_ok n v :=
  try rewrite (Z.mod_small v) by lia;
  destruct (Z.ltb_spec 0 v); destruct (Z.ltb_spec (n + v) 1); try (exfalso; lia); vm_compute; reflexivity.
 
Ltac sk64_add_ok x n :=
  first [rewrite sk64_lts0r_mod | rewrite (sk64_lts0r_small n) by lia]; rewrite sk64_lts_mod;
  rewrite (GzSeekM.s64_id n) by lia; rewrite (GzSeekM.s64_id x) by lia;
  rewrite (GzSeekM.s64_id (x + n)) by lia;
  rewrite (proj2 (Z.ltb_ge n 0)) by lia; rewrite (proj2 (Z.ltb_ge (x + n) x)) by lia; reflexivity.

 
Lemma sk64_subtrap1_ok : forall pos xpos, 0 <= pos < 2^63 -> -2^63 <= xpos < 2^63 -> -2^63 <= pos - xpos < 2^63 ->
  negb (bv_eqb (Z_to_bv 64 (Z.b2z (9223372036854775808 <? Z.lxor (xpos mod 18446744073709551616) 9223372036854775808)))
               (Z_to_bv 64 (Z.b2z (Z.lxor ((pos + - (xpos mod 18446744073709551616)) mod 18446744073709551616)
                                     9223372036854775808 <? Z.lxor pos 9223372036854775808))))
  = false.
Proof.
  intros pos xpos Hp Hx Hd.
  replace (Z.lxor pos 9223372036854775808) with (Z.lxor (pos mod 18446744073709551616) 9223372036854775808)
    by (rewrite Z.mod_small by lia; reflexivity).
  rewrite sk64_lts0_mod, sk64_lts_mod.
  rewrite (GzSeekM.s64_id xpos), (GzSeekM.s64_id pos) by lia.
  assert (E : SysState.s64 (pos + - (xpos mod 18446744073709551616)) = pos - xpos).
  { rewrite (sk64_s64_mod_eq (pos + - (xpos mod 18446744073709551616)) (pos - xpos)).
    - apply GzSeekM.s64_id. lia.
    - symmetry. apply sk64_sub_mod_r. }
  rewrite E. replace (pos - xpos <? pos) with (0 <? xpos).
  - rewrite sk64_bv_eqb_b2z_same. reflexivity.
  - destruct (Z.ltb_spec 0 xpos); destruct (Z.ltb_spec (pos - xpos) pos); lia.
Qed.

 
Lemma sk64_subtrap2_ok : forall pos xpos have, -2^63 <= pos < 2^63 -> -2^63 <= xpos < 2^63 -> -2^63 <= pos - xpos < 2^63 ->
  0 <= have < 2^32 -> -2^63 <= pos - xpos - have ->
  negb (bv_eqb (Z_to_bv 64 (Z.b2z (9223372036854775808 <? Z.lxor have 9223372036854775808)))
               (Z_to_bv 64 (Z.b2z (Z.lxor ((pos + - (xpos mod 18446744073709551616) + - have) mod 18446744073709551616)
                                     9223372036854775808
                                   <? Z.lxor ((pos + - (xpos mod 18446744073709551616)) mod 18446744073709551616)
                                        9223372036854775808))))
  = false.
Proof.
  intros pos xpos have Hp Hx Hd Hh Hdh.
  replace (Z.lxor have 9223372036854775808) with (Z.lxor (have mod 18446744073709551616) 9223372036854775808)
    by (rewrite Z.mod_small by lia; reflexivity).
  rewrite sk64_lts0_mod, sk64_lts_mod.
  rewrite (GzSeekM.s64_id have) by lia.
  assert (E1 : SysState.s64 (pos + - (xpos mod 18446744073709551616)) = pos - xpos).
  { rewrite (sk64_s64_mod_eq (pos + - (xpos mod 18446744073709551616)) (pos - xpos)).
    - apply GzSeekM.s64_id. lia.
    - symmetry. apply sk64_sub_mod_r. }
  assert (E2 : SysState.s64 (pos + - (xpos mod 18446744073709551616) + - have) = pos - xpos - have).
  { rewrite (sk64_s64_mod_eq (pos + - (xpos mod 18446744073709551616) + - have) (pos - xpos - have)).
    - apply GzSeekM.s64_id. lia.
    - replace (pos - xpos - have) with ((pos - xpos) + - have) by lia.
      apply sk64_mod_add_cong. symmetry. apply sk64_sub_mod_r. }
  rewrite E1, E2. replace (pos - xpos - have <? pos - xpos) with (0 <? have).
  - rewrite sk64_bv_eqb_b2z_same. reflexivity.
  - destruct (Z.ltb_spec 0 have); destruct (Z.ltb_spec (pos - xpos - have) (pos - xpos)); lia.
Qed.



Definition sk64_c1_cells (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 pad1; C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (gz_pos g));
   C4 (Z_to_bv 64 (gz_mode g)); C4 (Z_to_bv 64 (gz_fd g)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g));
   C4 (Z_to_bv 64 (gz_want g)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g));
   C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk)); C4 (Z_to_bv 64 1); C4 (Z_to_bv 64 (gz_again g));
   C8 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st0)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (gz_level g)); C4 (Z_to_bv 64 (gz_strategy g));
   C4 (Z_to_bv 64 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs));
   C4 (Z_to_bv 64 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn));
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 (gz_err g)); CB 4 pad2; C8 (Z_to_bv 64 ma);
   C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)));
   C4 (Z_to_bv 64 (gz_avail_in g));
   CB 12 zr1; C8 (Z_to_bv 64 (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no));
   C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao)); CB 76 zr2].

 
Definition sk64_c2_cells (g : gzst) (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 pad1; C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (gz_pos g));
   C4 (Z_to_bv 64 (gz_mode g)); C4 (Z_to_bv 64 (gz_fd g)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g));
   C4 (Z_to_bv 64 (gz_want g)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g));
   C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_junk g) jk)); C4 (Z_to_bv 64 1); C4 (Z_to_bv 64 (gz_again g));
   C8 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_rd g) (gz_start g) st0)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (gz_level g)); C4 (Z_to_bv 64 (gz_strategy g));
   C4 (Z_to_bv 64 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_reset g) rs));
   C4 (Z_to_bv 64 (GzStateP.pick (negb (GzStateP.gz_rd g)) (gz_finish g) fn));
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 pad2; C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)));
   C4 (Z_to_bv 64 (gz_avail_in g));
   CB 12 zr1; C8 (Z_to_bv 64 (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no));
   C4 (Z_to_bv 64 (GzStateP.pick (GzStateP.gz_has_def g) (gz_avail_out g) ao)); CB 76 zr2].

 
Definition sk64_pos0 (g : gzst) (whence : Z) : Z :=
  if whence =? 0 then 0 else SysState.s64 (gz_pos g + (if gz_past g =? 0 then gz_skip g else 0)).

 
Ltac sk64_br_by b tac :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let CF := fresh "CF" in assert (CF : c = b) by tac; rewrite CF; cbv iota; clear CF
  end.
