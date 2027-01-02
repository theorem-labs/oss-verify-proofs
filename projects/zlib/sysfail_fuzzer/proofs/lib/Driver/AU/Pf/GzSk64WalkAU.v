(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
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



Local Ltac sk64_vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (sk64_shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac sk64_shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (sk64_zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
 
 
Local Lemma sk64_rwc_at : forall segs m A' A cs, A' = A -> rw_cells segs m A' cs -> rw_cells segs m A cs.
Proof. intros segs m A' A cs E H. subst A'. exact H. Qed.



Definition SK64_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 1; 1; 4; 1; 1; 1; 1; 1; 1; 4]%nat.

Local Ltac sk64_join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (sk64_rwc_at segs m A' A cs); [lia| exact K] end
            | idtac "JOINFAIL" A cs; fail 1 ]
  end.
Local Ltac sk64_split_groups H ns0 :=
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
Local Ltac sk64_join_groups ns0 :=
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
Local Ltac sk64_split_goal_at n :=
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
  rw_cells psegsAUS m A (C4 x :: cs) -> rw_cells psegsAUS m A (C4 y :: cs).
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

 
Local Ltac sk64_sub_ok pos xpos n :=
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
 
Local Ltac sk64_po_wrap_ok n v :=
  unfold bv_ltu; rewrite !unsigned_lit_wrap;
  try rewrite (Z.mod_small (n + v)) by lia; try rewrite (Z.mod_small v) by lia;
  apply Z.ltb_ge; lia.
 
Local Ltac sk64_po_null_ok n v :=
  try rewrite (Z.mod_small v) by lia;
  destruct (Z.ltb_spec 0 v); destruct (Z.ltb_spec (n + v) 1); try (exfalso; lia); vm_compute; reflexivity.
 
Local Ltac sk64_add_ok x n :=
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

 
Local Ltac sk64_br_by b tac :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let CF := fresh "CF" in assert (CF : c = b) by tac; rewrite CF; cbv iota; clear CF
  end.

Section GzSk64WalkAU.
  Context {rc : runConstT}.

   
  

   
  Lemma gzsk_refuse_checksAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p whence : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    a2 = Z_to_bv 64 whence -> - 2 ^ 31 <= whence < 2 ^ 31 ->
    - 2 ^ 31 <= gz_mode g < 2 ^ 31 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    ~ ((gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) /\ (gz_err g = 0 \/ gz_err g = -5)
       /\ (whence = 0 \/ whence = 1)) ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10
                  s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzseek64) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 Ha2 HwR HmR HeR Hbad Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0 a2. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (L7 : Z.land p 7 = 0) by (apply sk64_land7; lia).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
    unfold GZ_READ, GZ_WRITE in Hbad.
     
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    brF_f B0. clear B0.
     
    zstep. zstep. brF_f B0. clear B0.
    sk64_split_groups Hc SK64_GROUPS.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. sk64_vsh p 24 SV ESV. sk64_shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small (gz_mode g)) by lia || idtac.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall y4 y5 y6 : word,
          evtF psegsAUS RNG Q
            (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) a1
                     (Z_to_bv 64 whence) (Z_to_bv 64 (-1)) y4 y5 y6 a7 s2 (Z_to_bv 64 SHB) s4 (Z_to_bv 64 (Z.land p 7))
                     s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzseek64 + 944))) fc0 rv0 mf ro0))
    end.
    { intros y4 y5 y6.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST]. }
     
    zstep. zstep. zstep.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (E : forall y4 y6 : word,
          (gz_mode g = 7247 \/ gz_mode g = 31153) ->
          evtF psegsAUS RNG Q
            (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) a1
                     (Z_to_bv 64 whence) (Z_to_bv 64 (-1)) y4 (Z_to_bv 64 (gz_mode g)) y6 a7 s2 (Z_to_bv 64 SHB) s4
                     (Z_to_bv 64 (Z.land p 7)) s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzseek64 + 116))) fc0 rv0 mf ro0))
    end.
    { intros y4 y6 HM.
       
      zstep. zstep. zstep. sk64_vsh p 120 SV ESV. sk64_shz_rd SZ 15. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_err g)) by lia || idtac.
      zstep.
      destruct (Z.eq_dec (gz_err g) 0) as [E0|E0].
      -  
        brF_t B0. clear B0.
        assert (HW0 : whence <> 0)
          by (intro HWz; apply Hbad; split; [exact HM | split; [left; exact E0 | left; exact HWz]]).
        assert (HW1 : whence <> 1)
          by (intro HWz; apply Hbad; split; [exact HM | split; [left; exact E0 | right; exact HWz]]).
        zstep. brF_f_by B0 ltac:(clear - B0 HW0 HwR; Z.div_mod_to_equations; lia). clear B0.
        zstep. zstep. brF_t_by B0 ltac:(clear - B0 HW1 HwR; Z.div_mod_to_equations; lia). clear B0.
        apply J.
      - brF_f B0. clear B0.
         
        zstep. zstep.
        destruct (Z.eq_dec (gz_err g) (-5)) as [E5|E5].
        + brF_f B0. clear B0.
          assert (HW0 : whence <> 0)
            by (intro HWz; apply Hbad; split; [exact HM | split; [right; exact E5 | left; exact HWz]]).
          assert (HW1 : whence <> 1)
            by (intro HWz; apply Hbad; split; [exact HM | split; [right; exact E5 | right; exact HWz]]).
          zstep. brF_f_by B0 ltac:(clear - B0 HW0 HwR; Z.div_mod_to_equations; lia). clear B0.
          zstep. zstep. brF_t_by B0 ltac:(clear - B0 HW1 HwR; Z.div_mod_to_equations; lia). clear B0.
          apply J.
        + brF_t B0. clear B0. apply J. }
    destruct (Z.eq_dec (gz_mode g) 31153) as [MW|MW].
    -  
      brF_t B0. clear B0. apply E. right. exact MW.
    - brF_f B0. clear B0.
       
      zstep. zstep. zstep.
      destruct (Z.eq_dec (gz_mode g) 7247) as [MR|MR].
      + brF_f B0. clear B0. apply E. left. exact MR.
      + brF_t B0. clear B0. apply J.
  Qed.

   
   
   
  Lemma gzsk_epi_refAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (x1 x8 x9 x10 x11 x12 v x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t0 t1 t2 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (j : list byte),
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp + -80) ->
    rw_cells psegsAUS m (bv_unsigned sp + -80) [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    lo + 80 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v x11 x12 v x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 x8 x9 x10 x11 x12 v x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 944)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until j. intros MI ST FR LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K. exact ST.
  Qed.

   
  

   
  Lemma gzsk_checks_okAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> (gz_err g = 0 \/ gz_err g = -5) ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
    (forall (s1' a4' a5' a6' s3' s5' s7' : word) (m' : mem) (j : list byte),
       s1' = Z_to_bv 64 (p + 24) -> a5' = Z_to_bv 64 (gz_mode g) -> s3' = Z_to_bv 64 SHB ->
       s5' = Z_to_bv 64 (Z.land p 7) -> s7' = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
       munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp + -80) ->
       rw_cells psegsAUS m' (bv_unsigned sp + -80)
         [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m' p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1' (Z_to_bv 64 p) a1 a2 (Z_to_bv 64 (-1))
                  a4' a5' a6' a7 s2 s3' s4 s5' s6 s7' s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 152)) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzseek64) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HM HE Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (L7 : Z.land p 7 = 0) by (apply sk64_land7; lia).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
     
    zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    brF_f B0. clear B0.
     
    zstep. zstep. brF_f B0. clear B0.
    sk64_split_groups Hc SK64_GROUPS.
     
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. sk64_vsh p 24 SV ESV. sk64_shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small (gz_mode g)) by (destruct HM as [HM|HM]; rewrite HM; unfold GZ_READ, GZ_WRITE; lia).
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall y4 y6 : word,
          evtF psegsAUS RNG Q
            (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) a1
                     a2 (Z_to_bv 64 (-1)) y4 (Z_to_bv 64 (gz_mode g)) y6 a7 s2 (Z_to_bv 64 SHB) s4
                     (Z_to_bv 64 (Z.land p 7)) s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzseek64 + 152))) fc0 rv0 mf ro0))
    end.
    { intros y4 y6.
      unfold id in ESV. subst SV.
      eapply K; [reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                 | exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8.
      sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
      sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
      sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat. }
     
    zstep. zstep. zstep.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (E : forall y4 y6 : word,
          evtF psegsAUS RNG Q
            (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) a1
                     a2 (Z_to_bv 64 (-1)) y4 (Z_to_bv 64 (gz_mode g)) y6 a7 s2 (Z_to_bv 64 SHB) s4
                     (Z_to_bv 64 (Z.land p 7)) s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzseek64 + 116))) fc0 rv0 mf ro0))
    end.
    { intros y4 y6.
       
      zstep. zstep. zstep. sk64_vsh p 120 SV ESV. sk64_shz_rd SZ 15. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_err g)) by (destruct HE as [HE|HE]; rewrite HE; lia).
      zstep.
      destruct HE as [E0|E5].
      - brF_t B0. clear B0. apply J.
      - brF_f B0. clear B0.
         
        zstep. zstep. brF_f B0. clear B0. apply J. }
    destruct HM as [MR|MW]; unfold GZ_READ, GZ_WRITE in *.
    -  
      brF_f B0. clear B0. zstep. zstep. zstep. brF_f B0. clear B0. apply E.
    -  
      brF_t B0. clear B0. apply E.
  Qed.

   
  

   
  Lemma gzsk_planAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p offset whence : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s1 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> a1 = Z_to_bv 64 offset -> a2 = Z_to_bv 64 whence ->
    a3 = Z_to_bv 64 (-1) -> s3 = Z_to_bv 64 SHB -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> whence = 0 \/ whence = 1 -> - 2 ^ 63 <= offset < 2 ^ 63 ->
    - 2 ^ 31 <= gz_past g < 2 ^ 31 -> - 2 ^ 32 <= gz_pos g <= 2 ^ 62 -> 0 <= gz_skip g <= 2 ^ 62 ->
    gz_pos g + gz_skip g <= 2 ^ 62 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    (sk64_ovf_refuse (sk64_pos0 g whence) offset (gz_pos g) = true ->
       forall (x8 x11 x12 x14 x16 x20 x22 : word),
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 x8 s1 a0 x11 x12 (Z_to_bv 64 (-1)) x14 a5 x16 a7 s2 s3 x20 s5 x22 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 944)) fc None m (seg_rom psegsAUS))) ->
    (sk64_ovf_refuse (sk64_pos0 g whence) offset (gz_pos g) = false ->
       forall (a1' a4' a6' : word),
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 (p + 16)) s1 a0 a1' (Z_to_bv 64 (gz_pos g)) (Z_to_bv 64 (-1)) a4' a5
                  a6' a7 s2 s3 (Z_to_bv 64 (SysState.s64 (sk64_pos0 g whence + offset))) s5
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 380)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 152)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Es1 Ea0 Ea1 Ea2 Ea3 Es3 Es7 Hp Hp2 HW Ho HPa Hxp Hsk Hsum Hc MI AL SZ RV (FP & FPS) KR KG.
    subst s1 a0 a1 a2 a3 s3 s7.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
    sk64_split_groups Hc SK64_GROUPS.
    assert (Hxp' : - 2 ^ 63 <= gz_pos g < 2 ^ 63) by lia.
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J : forall (X : Z) (y3 y4 y6 : word),
          SysState.s64 X = sk64_pos0 g whence -> - 2 ^ 63 < SysState.s64 X ->
          (0 < SysState.s64 X -> offset <= GzSeekM.GZ_OFF_MAX - SysState.s64 X) ->
          evtF psegsAUS RNG Q
            (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 X)
                     y3 y4 a5 y6 a7 s2 (Z_to_bv 64 SHB) s4 s5 s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzseek64 + 296))) fc0 rv0 mf ro0))
    end.
    { intros X y3 y4 y6 EX HX H1.
      pose proof (sk64_ovf1_false (SysState.s64 X) offset H1) as F1.
       
      zstep. zstep. zstep. zstep. rewrite (sk64_trap1_ok X HX).
       
      zstep. zstep. rewrite (sk64_ovf2_eq X offset Ho).
      destruct (offset <? SysState.s64 (- SysState.s64 X)) eqn:O2.
      { unfold id in ESV. subst SV. apply KR. rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2. reflexivity. }
      pose proof O2 as O2'. apply Z.ltb_ge in O2'.
       
      zstep. zstep. zstep. zstep. rewrite (sk64_trap2_ok X offset Ho HX H1 O2').
       
      zstep. zstep. zstep. sk64_vsh p 16 SV ESV. sk64_shz_rd SZ 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. rewrite (sk64_sign_nonneg_eq (gz_pos g) Hxp').
      destruct (gz_pos g <? 0) eqn:O3; cbn [negb].
      -  
        pose proof O3 as O3'. apply Z.ltb_lt in O3'.
        zstep. zstep. zstep. rewrite (sk64_ovf3_eq X offset (gz_pos g) ltac:(lia)).
        destruct (GzSeekM.GZ_OFF_MAX + gz_pos g <? SysState.s64 (SysState.s64 X + offset)) eqn:O4.
        + unfold id in ESV. subst SV. apply KR. rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2, O3, O4.
          reflexivity.
        + rewrite (sk64_sum_s64 X offset). rewrite EX. unfold id in ESV. subst SV. apply KG.
          rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2, O3, O4. reflexivity.
      - rewrite (sk64_sum_s64 X offset). rewrite EX. unfold id in ESV. subst SV. apply KG.
        rewrite <- EX. unfold sk64_ovf_refuse. rewrite F1, O2, O3. reflexivity. }
     
    lazymatch goal with
    | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
        assert (J1 : forall (X : Z) (y3 y4 : word),
          SysState.s64 X = sk64_pos0 g whence -> - 2 ^ 63 < SysState.s64 X ->
          evtF psegsAUS RNG Q
            (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) (Z_to_bv 64 offset) (Z_to_bv 64 X)
                     y3 y4 a5 a6 a7 s2 (Z_to_bv 64 SHB) s4 s5 s6 (Z_to_bv 64 (SV + 3)) s8 s9 s10 s11 t3 t4 t5 t6)
                F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzseek64 + 276))) fc0 rv0 mf ro0))
    end.
    { intros X y3 y4 EX HX.
       
      zstep. rewrite (sk64_sign_pos_eq X). destruct (0 <? SysState.s64 X) eqn:O1; cbn [negb].
      -  
        pose proof O1 as O1'. apply Z.ltb_lt in O1'.
        zstep. zstep. zstep. zstep. rewrite (sk64_lt1_eq X offset Ho O1').
        destruct (GzSeekM.GZ_OFF_MAX - SysState.s64 X <? offset) eqn:O2.
        + unfold id in ESV. subst SV. apply KR. rewrite <- EX. unfold sk64_ovf_refuse. rewrite O1, O2. reflexivity.
        + apply Z.ltb_ge in O2. apply (J X); [exact EX | exact HX | intros _; exact O2].
      - apply Z.ltb_ge in O1. apply (J X); [exact EX | exact HX | intros H; lia]. }
    destruct HW as [W | W]; subst whence.
    -  
      zstep. brF_t B0. clear B0.
      apply (J 0); [reflexivity | vm_compute; reflexivity | intros H; vm_compute in H; discriminate].
    -  
      zstep. brF_f B0. clear B0. zstep. zstep. brF_f B0. clear B0.
       
      zstep. zstep. zstep. sk64_vsh p 16 SV ESV. sk64_shz_rd SZ 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. sk64_vsh p 92 SV ESV. sk64_shz_rd SZ 11. zstep. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_past g)) by lia.
      zstep.
      destruct (Z.eq_dec (gz_past g) 0) as [Ep | Ep].
      +  
        brF_t_by B0 ltac:(clear - B0 Ep HPa; Z.div_mod_to_equations; lia). clear B0.
        zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false.
         
        zstep. zstep. zstep. zstep. zstep.
        destruct (sk64_add_chk_ok (gz_pos g) (gz_skip g) ltac:(lia) ltac:(lia) ltac:(lia)) as [A1 A2].
        sk64_br_by false ltac:(rewrite A1, A2; vm_compute; reflexivity).
        eapply J1.
        * unfold sk64_pos0. rewrite Ep. reflexivity.
        * rewrite (GzSeekM.s64_id (gz_pos g + gz_skip g)) by lia. lia.
      +  
        brF_f_by B0 ltac:(clear - B0 Ep HPa; Z.div_mod_to_equations; lia). clear B0.
        zstep. zstep. zstep. zstep.
        destruct (sk64_add_chk_ok (gz_pos g) 0 ltac:(lia) ltac:(lia) ltac:(lia)) as [A1 A2].
        rewrite ?Z.add_0_r in A1.
        sk64_br_by true ltac:(rewrite ?Z.add_0_r, ?A1; vm_compute; reflexivity).
        eapply J1.
        * unfold sk64_pos0. rewrite (proj2 (Z.eqb_neq _ _) Ep). rewrite ?Z.add_0_r. reflexivity.
        * rewrite ?Z.add_0_r. rewrite (GzSeekM.s64_id (gz_pos g)) by lia. lia.
  Qed.

   
  

   
  Lemma gzsk_dispatchAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s1 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> a2 = Z_to_bv 64 (gz_pos g) ->
    a3 = Z_to_bv 64 (-1) -> a5 = Z_to_bv 64 (gz_mode g) -> s3 = Z_to_bv 64 SHB -> s4 = Z_to_bv 64 pos ->
    s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    0 <= pos < 2 ^ 63 -> - 2 ^ 63 <= gz_pos g < 2 ^ 63 -> - 2 ^ 31 <= gz_how g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
     
    (gz_mode g = GZ_WRITE -> pos < gz_pos g -> forall (x11 : word),
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 x11 a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 944)) fc None m (seg_rom psegsAUS))) ->
     
    ((gz_mode g = GZ_WRITE \/ (gz_mode g = GZ_READ /\ gz_how g <> COPY)) -> gz_pos g <= pos -> forall (a1' a3' : word),
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 700)) fc None m (seg_rom psegsAUS))) ->
     
    (gz_mode g = GZ_READ -> gz_how g <> COPY -> pos < gz_pos g -> forall (a1' a3' : word),
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzseek64 + 684)) sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3' a4 a5 a6 a7 a0 s3 s4 s5 s6
                  s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS))) ->
     
    (gz_mode g = GZ_READ -> gz_how g = COPY -> forall (a1' a3' : word),
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2 a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 424)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 380)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Es0 Es1 Ea0 Ea2 Ea3 Ea5 Es3 Es4 Es6 Es7 Hp Hp2 HM Hpos Hxp Hhr Hc MI AL SZ RV (FP & FPS)
      KW KT KB KC.
    subst s0 s1 a0 a2 a3 a5 s3 s4 s6 s7.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    assert (CMP : bv_lts (Z_to_bv 64 pos) (Z_to_bv 64 (gz_pos g)) = (pos <? gz_pos g)).
    { rewrite sk64_bv_lts_s64, (GzSeekM.s64_id pos), (GzSeekM.s64_id (gz_pos g)) by lia. reflexivity. }
    destruct HM as [MR | MW].
    -  
      assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite MR; apply Z.eqb_refl).
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc. rewrite HRd in Hc.
      cbv beta iota delta [GzStateP.pick] in Hc.
      sk64_split_groups Hc SK64_GROUPS.
      assert (MR' : gz_mode g = 7247) by (rewrite MR; reflexivity).
      zstep. zstep. zstep. brF_f B0. clear B0.
       
      zstep. zstep. zstep. sk64_vsh p 72 SV ESV. sk64_shz_rd SZ 9. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_how g)) by lia. zstep. zstep.
      destruct (Z.eq_dec (gz_how g) COPY) as [HC | HC]; unfold COPY in HC.
      + brF_f B0. clear B0. unfold id in ESV. subst SV. apply KC; [exact MR | unfold COPY; exact HC].
      + brF_t B0. clear B0.
         
        zstep.
        destruct (Z.ltb_spec pos (gz_pos g)) as [LT | GE].
        * sk64_br_by false ltac:(rewrite CMP; reflexivity).
           
          zstep. zstep.
          unfold id in ESV. subst SV. apply KB; [exact MR | unfold COPY; exact HC | exact LT].
        * sk64_br_by true ltac:(rewrite CMP; reflexivity).
          unfold id in ESV. subst SV. apply KT; [right; split; [exact MR | unfold COPY; exact HC] | exact GE].
    -  
      assert (MW' : gz_mode g = 31153) by (rewrite MW; reflexivity).
      zstep. zstep. zstep. brF_t B0. clear B0.
       
      zstep.
      destruct (Z.ltb_spec pos (gz_pos g)) as [LT | GE].
      + sk64_br_by false ltac:(rewrite CMP; reflexivity).
         
        zstep. unfold id in ESV. subst SV. apply KW; [exact MW | exact LT].
      + sk64_br_by true ltac:(rewrite CMP; reflexivity).
        unfold id in ESV. subst SV. apply KT; [left; exact MW | exact GE].
  Qed.

   
  

   
  Lemma gzsk_tail_writeAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (j : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s1 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 SHB ->
    s4 = Z_to_bv 64 pos -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_WRITE ->
    - 2 ^ 63 <= pos <= GzSeekM.GZ_OFF_MAX -> - 2 ^ 63 <= gz_pos g <= pos -> pos - gz_pos g <= GzSeekM.GZ_OFF_MAX ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAUS m (bv_unsigned spe + -80) [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAUS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m' : mem) (t0' a1' a2' a3' a4' a5' a6' a7' : word) (nx' : Z),
       munch [(p, p + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned spe) ->
       rw_cells psegsAUS m' p (GzStateP.gz_cells (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa nx' st0 jk hw ef rs fn ni
                                 no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR rao spe gp tp t0' t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4' a5' a6' a7' s2o s3o s4o s5o s6o s7o
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rao) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 700)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until j. intros Es0 Es1 Ea0 Es3 Es4 Es6 Es7 Hp Hp2 Hm Hpos Hxp Hoff Hc MI AL SZ RV (FP & FPS) FR ST LO LOA SPHI
      FSTK FIMG SEP K.
    subst s0 s1 a0 s3 s4 s6 s7. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (MW' : gz_mode g = 31153) by (rewrite Hm; reflexivity).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
     
    sk64_shz_rd SZ 2. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep.
    assert (TR1 : -2^63 <= pos < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (TR2 : -2^63 <= gz_pos g < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (TR3 : gz_pos g <= pos) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (TR4 : gz_pos g < 0 -> pos <= GzSeekM.GZ_OFF_MAX + gz_pos g) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    rewrite (sk64_trap3_ok pos (gz_pos g) TR1 TR2 TR3 TR4).
     
    sk64_shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small (gz_mode g)) by (rewrite MW'; lia). zstep. zstep. zstep. brF_t B0. clear B0.
     
    zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned spe). zstep. zstep.
    unfold id in ESV. subst SV.
    eapply (K _ _ _ _ _ _ _ _ _ nx); [exact MU | exact WM | exact MI | exact ST | | exact SZ].
    rewrite (sk64_seek_tail_write_eq g pos Hm). cbn [snd].
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_next_live, GzStateP.gz_rd,
      GzStateP.gz_has_def in *.
    cbn [gz_set_skip gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
         gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in
         gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk GzStateP.gz_bufs].
    rewrite sk64_gz_bufs_set_skip. rewrite Hm in Hc |- *. unfold GZ_WRITE in Hc |- *.
    rewrite (sk64_Z_to_bv_cong (SysState.s64 (pos - gz_pos g)) (pos + - (gz_pos g mod 18446744073709551616)))
      by (rewrite sk64_s64_mod64; apply sk64_sub_mod_r).
    exact Hc.
  Qed.

   
  

   
  Lemma gzsk_tail_readAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (j : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s1 = Z_to_bv 64 (p + 24) -> a0 = Z_to_bv 64 p -> s3 = Z_to_bv 64 SHB ->
    s4 = Z_to_bv 64 pos -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
    - 2 ^ 63 <= pos <= GzSeekM.GZ_OFF_MAX -> - 2 ^ 63 <= gz_pos g <= pos -> pos - gz_pos g <= GzSeekM.GZ_OFF_MAX ->
    0 <= gz_have g < 2 ^ 32 ->
    (0 < gz_have g -> 0 < (if GzStateP.gz_next_live g then oa + gz_next g else nx)
                      /\ (if GzStateP.gz_next_live g then oa + gz_next g else nx) + gz_have g < 2 ^ 64) ->
    0 <= (if GzStateP.gz_next_live g then oa + gz_next g else nx) < 2 ^ 64 ->
    gz_pos g + gz_have g < 2 ^ 63 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAUS m (bv_unsigned spe + -80) [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAUS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m' : mem) (t0' a1' a2' a3' a4' a5' a6' a7' : word) (nx' : Z),
       munch [(p, p + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned spe) ->
       rw_cells psegsAUS m' p (GzStateP.gz_cells (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa nx' st0 jk hw ef rs fn ni
                                 no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR rao spe gp tp t0' t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4' a5' a6' a7' s2o s3o s4o s5o s6o s7o
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rao) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 700)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until j. intros Es0 Es1 Ea0 Es3 Es4 Es6 Es7 Hp Hp2 Hm Hpos Hxp Hoff Hhv PNX PNR PXN Hc MI AL SZ RV (FP & FPS)
      FR ST LO LOA SPHI FSTK FIMG SEP K.
    subst s0 s1 a0 s3 s4 s6 s7. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (MR' : gz_mode g = 7247) by (rewrite Hm; reflexivity).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
    rewrite Hm in Hc. unfold GZ_READ in Hc.
     
    sk64_shz_rd SZ 2. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep.
    assert (TR1 : -2^63 <= pos < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (TR2 : -2^63 <= gz_pos g < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (TR3 : gz_pos g <= pos) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (TR4 : gz_pos g < 0 -> pos <= GzSeekM.GZ_OFF_MAX + gz_pos g) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    rewrite (sk64_trap3_ok pos (gz_pos g) TR1 TR2 TR3 TR4).
     
    sk64_shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small 7247) by lia. zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. replace (Z.shiftr p 3 + SHB) with (SV + 0) by (unfold id in ESV; lia).
    sk64_shz_rd SZ 0. zstep. zstep. if_false.
     
    zstep. rewrite (sk64_zx32_small (gz_have g) Hhv). zstep. zstep.
    rewrite sk64_bv_lts_s64, (GzSeekM.s64_id (gz_have g)) by lia.
    rewrite (sk64_s64_mod_eq (pos + - (gz_pos g mod 18446744073709551616)) (pos - gz_pos g))
      by (change (2^64) with 18446744073709551616; rewrite <- sk64_sub_mod_r; reflexivity).
    rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    assert (EOFF : (pos + - (gz_pos g mod 18446744073709551616)) mod 18446744073709551616 = pos - gz_pos g).
    { rewrite sk64_sub_mod_rl. apply Z.mod_small. unfold GzSeekM.GZ_OFF_MAX in *. lia. }
    set (v := if GzStateP.gz_next_live g then oa + gz_next g else nx) in *.
    destruct (pos - gz_pos g <? gz_have g) eqn:KN.
    -  
      apply Z.ltb_lt in KN.
      assert (E32 : (pos - gz_pos g) mod 4294967296 = pos - gz_pos g) by (apply Z.mod_small; lia).
      destruct (PNX ltac:(lia)) as [V0 VH].
       
      sk64_shz_rd SZ 0. zstep. zstep. if_false.
       
      zstep. zstep. zstep.
       
      zstep. zstep. sk64_vsh p 8 SV ESV. sk64_shz_rd SZ 1. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. rewrite ?EOFF, ?E32.
      sk64_br_by false ltac:(sk64_po_wrap_ok (pos - gz_pos g) v).
       
      zstep. zstep. zstep. zstep. rewrite ?EOFF, ?E32.
      sk64_br_by false ltac:(sk64_po_null_ok (pos - gz_pos g) v).
       
      sk64_shz_rd SZ 1. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. rewrite ?EOFF, ?E32.
      sk64_br_by false ltac:(sk64_add_ok (gz_pos g) (pos - gz_pos g)).
       
      sk64_shz_rd SZ 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. rewrite ?EOFF, ?E32.
      sk64_br_by false ltac:(sk64_sub_ok pos (gz_pos g) (pos - gz_pos g)).
       
      zstep. zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned spe). zstep. zstep.
      unfold id in ESV. subst SV.
      eapply (K _ _ _ _ _ _ _ _ _ (v + (pos - gz_pos g))); [exact MU | exact WM | exact MI | exact ST | | exact SZ].
       
      rewrite EOFF in Hc. rewrite sk64_bv_negmod in Hc.
      replace (gz_pos g + (pos - gz_pos g)) with pos in Hc by ring.
      replace (pos - gz_pos g + - (pos - gz_pos g)) with 0 in Hc by ring.
      replace (pos - gz_pos g + v) with (v + (pos - gz_pos g)) in Hc by ring.
       
      unfold GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip. rewrite Hm, Z.eqb_refl. cbv zeta.
      rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
      rewrite (proj2 (Z.gtb_lt (gz_have g) (pos - gz_pos g)) KN).
      replace (gz_pos g + (pos - gz_pos g)) with pos by ring.
      replace (pos - gz_pos g - (pos - gz_pos g)) with 0 by ring.
      rewrite (GzSeekM.s64_id pos) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
      change (SysState.s64 0) with 0. cbn [snd].
      subst v.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_next_live, GzStateP.gz_rd,
        GzStateP.gz_has_def in *.
      cbn [gz_set_skip gz_set_pos gz_set_next gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct
           gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk
           GzStateP.gz_bufs] in *.
      rewrite Hm in Hc |- *. unfold GZ_READ in Hc |- *. rewrite Z.eqb_refl in Hc |- *. cbn [negb] in Hc |- *.
      rewrite (proj2 (Z.ltb_lt 0 (gz_have g)) ltac:(lia)) in Hc |- *.
      rewrite (proj2 (Z.ltb_lt 0 (gz_have g - (pos - gz_pos g))) ltac:(lia)).
      replace (oa + (gz_next g + (pos - gz_pos g))) with (oa + gz_next g + (pos - gz_pos g)) by ring.
      eapply sk64_rw_cells_C4_head; [| exact Hc].
      apply sk64_le4_cong. apply sk64_swrap32_mod.
    -  
      apply Z.ltb_ge in KN.
      assert (H32 : gz_have g mod 4294967296 = gz_have g) by (apply Z.mod_small; lia).
      assert (VH : gz_have g = 0 \/ (0 < v /\ v + gz_have g < 2 ^ 64)).
      { destruct (Z.eq_dec (gz_have g) 0) as [H0|H0]; [left; exact H0| right; apply PNX; lia]. }
       
      zstep. sk64_shz_rd SZ 0. zstep. zstep. if_false.
       
      zstep. zstep. zstep.
       
      zstep. zstep. sk64_vsh p 8 SV ESV. sk64_shz_rd SZ 1. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. rewrite ?H32.
      sk64_br_by false ltac:(sk64_po_wrap_ok (gz_have g) v).
       
      zstep. zstep. zstep. zstep. rewrite ?H32.
      sk64_br_by false ltac:(sk64_po_null_ok (gz_have g) v).
       
      sk64_shz_rd SZ 1. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. rewrite ?H32.
      sk64_br_by false ltac:(sk64_add_ok (gz_pos g) (gz_have g)).
       
      sk64_shz_rd SZ 2. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep. rewrite ?EOFF, ?H32.
      sk64_br_by false ltac:(sk64_sub_ok pos (gz_pos g) (gz_have g)).
       
      zstep. zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned spe). zstep. zstep.
      unfold id in ESV. subst SV.
      eapply (K _ _ _ _ _ _ _ _ _ (v + gz_have g)); [exact MU | exact WM | exact MI | exact ST | | exact SZ].
      rewrite ?H32 in Hc. rewrite sk64_bv_negmod in Hc.
      replace (gz_have g + v) with (v + gz_have g) in Hc by ring.
      replace (pos - gz_pos g + - gz_have g) with (pos - gz_pos g - gz_have g) in Hc by ring.
      unfold GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip. rewrite Hm, Z.eqb_refl. cbv zeta.
      rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
      rewrite Z.gtb_ltb, (proj2 (Z.ltb_ge (pos - gz_pos g) (gz_have g)) KN).
      rewrite Z.sub_diag.
      rewrite (GzSeekM.s64_id (gz_pos g + gz_have g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
      rewrite (GzSeekM.s64_id (pos - gz_pos g - gz_have g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
      cbn [snd].
      subst v.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_next_live, GzStateP.gz_rd,
        GzStateP.gz_has_def in *.
      cbn [gz_set_skip gz_set_pos gz_set_next gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct
           gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk
           GzStateP.gz_bufs] in *.
      rewrite Hm in Hc |- *. unfold GZ_READ in Hc |- *. rewrite Z.eqb_refl in Hc |- *. cbn [negb] in Hc |- *.
      eapply sk64_rw_cells_C4_head; [| exact Hc].
      apply sk64_le4_cong. rewrite sk64_swrap32_mod, Z.sub_diag. reflexivity.
  Qed.

   
  

   
  Section W.
    Hypothesis LSEEK : TrampSysStmtSAU.tramp_sys_lseekSAU_stmt.

    Lemma gzsk_copy_callAU : forall (RNG : footprint) (Q : machine_state -> Prop)
        (ra spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
        (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
        (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (j : list byte)
        (s : SysState.sysS) (errv : word),
      s0 = Z_to_bv 64 (p + 16) -> a0 = Z_to_bv 64 p -> a2 = Z_to_bv 64 (gz_pos g) -> s3 = Z_to_bv 64 SHB ->
      s4 = Z_to_bv 64 pos -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) -> s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
      0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
      0 <= pos < 2 ^ 63 -> - 2 ^ 63 <= gz_pos g < 2 ^ 63 -> - 2 ^ 63 <= pos - gz_pos g < 2 ^ 63 ->
      0 <= gz_have g < 2 ^ 32 -> - 2 ^ 63 <= pos - gz_pos g - gz_have g -> - 2 ^ 31 <= gz_fd g < 2 ^ 31 ->
      rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      mem_inv psegsAUS m ->
      p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
      gz_fpA RNG p ->
      rw_cells psegsAUS m (bv_unsigned spe + -80)
        [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
      stk psegsAUS m lo (bv_unsigned spe + -80) -> lo <= bv_unsigned spe - 96 -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
      rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m s ->
      rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
      rng RNG (errno_addr tp) 4 -> amem_rng (errno_addr tp) 4 -> 164 <= bv_unsigned tp ->
      (errno_addr tp + 4 <= bv_unsigned spe - 96 \/ bv_unsigned spe <= errno_addr tp) ->
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent <= bv_unsigned spe - 96
       \/ bv_unsigned spe <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent <= errno_addr tp
       \/ errno_addr tp + 4 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
      (p + 248 <= bv_unsigned spe - 96 \/ bv_unsigned spe <= p) ->
      (p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p) ->
      (p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p) ->
      (forall (m2 : mem) (r e' : Z) (s' : SysState.sysS)
              (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         SysState.sys_lseek s (bv_unsigned errv) (gz_fd g) (pos - gz_pos g - gz_have g) SysState.SEEK_CUR = (r, e', s') ->
         munch [(bv_unsigned spe - 96, bv_unsigned spe - 80);
                (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                (errno_addr tp, errno_addr tp + 4)] m m2 ->
         wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned spe + -80) ->
         rw_cells psegsAUS m2 (bv_unsigned spe + -80)
           [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
         rw_cells psegsAUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
         u8ro psegsAUS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
         TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m2 s' ->
         rw_cells psegsAUS m2 (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
         evtF psegsAUS RNG Q
           (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzseek64 + 516)) (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp y5 y6 y7
                    (Z_to_bv 64 (p + 16)) (Z_to_bv 64 (Z.shiftr p 3 + SHB)) (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                    (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 pos) s5 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 2))
                    (Z_to_bv 64 (Z.shiftr p 3 + SHB + 3)) s8 s9 s10 s11 y28 y29 y30 y31)
               F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 516)) fc None m2 (seg_rom psegsAUS))) ->
      evtF psegsAUS RNG Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 424)) fc None m (seg_rom psegsAUS)).
    Proof.
      unfold TrampSysStmtSAU.tramp_sys_lseekSAU_stmt, TrampSysStmtF.tramp_sys_lseek_stmtF in LSEEK.
      intros until errv. intros Es0 Ea0 Ea2 Es3 Es4 Es6 Es7 Hp Hp2 Hm Hpos Hxp Hd Hhv Hdh HfR Hc MI AL SZ RV (FP & FPS)
        FR ST LO LOA SPHI FSTK FIMG SC ER FERR RERR TP S1 S2 S3 S4a S4b S4c K.
      subst s0 a0 a2 s3 s4 s6 s7. pose proof (@ATOP_lo rc) as ALO.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
        by (rewrite unsigned_lit by lia; lia).
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 96).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SVS : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= Z.shiftr p 3 + SHB).
      { unfold TrampSysStmt.SYS_END, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
      assert (SVE : Z.shiftr p 3 + SHB + 31 <= errno_addr tp \/ errno_addr tp + 4 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite Hm; apply Z.eqb_refl).
      pose proof Hc as Hc0.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc. rewrite HRd in Hc.
      cbv beta iota delta [GzStateP.pick] in Hc.
       
      zstep. zstep. zstep. sk64_vsh p 28 SV ESV. sk64_shz_rd SZ 3. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep.
      sk64_br_by false ltac:(apply sk64_subtrap1_ok; lia).
       
      zstep. zstep. replace (Z.shiftr p 3 + SHB) with (SV + 0) by (unfold id in ESV; lia).
      sk64_shz_rd SZ 0. zstep. zstep. rewrite (sx32_small (gz_fd g)) by lia. zstep. if_false.
       
      zstep. rewrite (sk64_zx32_small (gz_have g) Hhv). zstep. zstep. zstep. zstep.
      sk64_br_by false ltac:(apply sk64_subtrap2_ok; lia).
       
      zstep. zstep. zstep. zstep.
      replace (SV + 0) with SV by lia.
      destruct (SysState.sys_lseek s (bv_unsigned errv) (gz_fd g) (pos - gz_pos g - gz_have g) SysState.SEEK_CUR)
        as [[r e'] s'] eqn:LS.
       
      lazymatch goal with
      | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 _ ?mc _) =>
          epose proof (LSEEK RNG _ (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                         F0 fc0 mc s errv (gz_fd g) (pos - gz_pos g - gz_have g) SysState.SEEK_CUR lo) as L1
      end.
      rewrite LS in L1. cbv beta iota in L1.
      rewrite (unsigned_lit (bv_unsigned spe + -80)) in L1 by lia.
      unfold TrampSysStmt.LSEEK_DEPTH in L1.
      eapply evtF_cut.
      { apply L1.
        - exact SC.
        - exact ER.
        - exact ST.
        - lia.
        - reflexivity.
        - exact HfR.
        - apply sk64_Z_to_bv_cong. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
        - lia.
        - reflexivity.
        - unfold SysState.SEEK_CUR; lia.
        - exact MI.
        - lia.
        - lia.
        - lia.
        - exact TP.
        - exact FIMG.
        - eapply rng_sub; [exact FSTK | lia | lia].
        - exact FERR. }
      intros ms' POST. unfold TrampSysStmt.tramp_sys_lseek_post in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
                        & WM2 & MI2 & ST2 & SC' & ER').
      rewrite (unsigned_lit (bv_unsigned spe + -80)) in MU2, ST2 by lia.
      try (rewrite (ret_pc_even (addr! (AddrAUS.f_gzseek64 + 516))) by lia).
      replace (bv_unsigned spe + -80 - 16) with (bv_unsigned spe - 96) in MU2 by lia.
      replace (bv_unsigned spe + -80) with (bv_unsigned spe - 80) in MU2 by lia.
      assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned spe + -80)
                      [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao])
        by (eapply rw_cells_transport; [exact FR | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize]; lia).
      assert (Hc2 : rw_cells psegsAUS m2 p
                      (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
      { eapply rw_cells_transport; [exact Hc0 | exact MU2 | exact WM2 |].
        unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8.
        cbn [disjoint_from cells_size csize Nat.add]. lia. }
      assert (SZ2 : u8ro psegsAUS m2 SV (repeat (Z_to_bv 8 0) 31)).
      { eapply bytes_at_munch_out; [exact SZ | exact MU2 |].
        intros i Hi. rewrite repeat_length in Hi. cbn [outside]. lia. }
      unfold id in ESV. subst SV.
      eapply K; [reflexivity | exact MU2 | exact WM2 | exact MI2 | exact ST2 | exact FR2 | exact Hc2 | exact SZ2 | exact SC'
                 | exact ER'].
    Qed.
  End W.

   
  

   
  Lemma gzsk_copy_retAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos r : Z) (g : gzst)
      (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (j : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s1 = Z_to_bv 64 (Z.shiftr p 3 + SHB) -> a0 = Z_to_bv 64 r -> s2 = Z_to_bv 64 p ->
    s3 = Z_to_bv 64 SHB -> s4 = Z_to_bv 64 pos -> s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) ->
    s7 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 3) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ -> gz_how g = COPY -> - 2 ^ 63 <= r < 2 ^ 63 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAUS m (bv_unsigned spe + -80) [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAUS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (r = -1 ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 944)) fc None m (seg_rom psegsAUS))) ->
    (r <> -1 -> forall (m2 : mem) (a3' : word),
       munch [(p, p + 120)] m m2 -> wmono psegsAUS m m2 -> mem_inv psegsAUS m2 ->
       stk psegsAUS m2 lo (bv_unsigned spe + -80) ->
       rw_cells psegsAUS m2 (bv_unsigned spe + -80)
         [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
       rw_cells psegsAUS m2 p (sk64_c1_cells g pa ma ia oa (if GzStateP.gz_next_live g then oa + gz_next g else nx) st0 jk
                                 hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAUS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzseek64 + 624)) (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0
                  (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 516)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until j. intros Es0 Es1 Ea0 Es2 Es3 Es4 Es6 Es7 Hp Hp2 Hm Hhow Hr Hc MI AL SZ RV (FP & FPS) FR ST LO LOA SPHI
      FSTK FIMG SEP KF KO.
    subst a0. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
     
    zstep. zstep.
    destruct (Z.eq_dec r (-1)) as [R1 | R1].
    { brF_t_by B0 ltac:(clear - B0 R1 Hr; Z.div_mod_to_equations; lia). clear B0. apply KF. exact R1. }
    brF_f_by B0 ltac:(clear - B0 R1 Hr; Z.div_mod_to_equations; lia). clear B0.
    subst s0 s1 s2 s3 s4 s6 s7.
    pose proof (munch_refl [(p, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite Hm; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
    replace (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw) with 1 in Hc
      by (unfold GzStateP.pick; rewrite HRd, Hhow; reflexivity).
    sk64_split_groups Hc SK64_GROUPS.
     
    zstep. replace (Z_to_bv 64 SV) with (Z_to_bv 64 (SV + 0)) by (f_equal; lia).
    sk64_shz_rd SZ 0. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sk64_vsh p 88 SV ESV. sk64_shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sk64_vsh p 92 SV ESV. sk64_shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. sk64_vsh p 112 SV ESV. sk64_shz_rd SZ 14. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep.
    unfold id in ESV. subst SV.
    eapply KO; [exact R1 | exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
    unfold sk64_c1_cells.
    sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
    sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.

   
  

   
  Lemma gzsk_copy_endAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 spe gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (s0o s1o s2o s3o s4o s5o s6o s7o rao : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p pos : Z) (g : gzst)
      (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (j : list byte),
    s0 = Z_to_bv 64 (p + 16) -> s1 = Z_to_bv 64 p -> s3 = Z_to_bv 64 SHB -> s4 = Z_to_bv 64 pos ->
    s6 = Z_to_bv 64 (Z.shiftr p 3 + SHB + 2) ->
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ -> gz_how g = COPY ->
    rw_cells psegsAUS m p (sk64_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    rw_cells psegsAUS m (bv_unsigned spe + -80) [CB 8 j; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 rao] ->
    stk psegsAUS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> ATOP <= lo -> bv_unsigned spe <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned spe - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (p + 248 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= p) ->
    (forall (m' : mem) (a1' a2' a3' : word),
       munch [(p + 16, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned spe) ->
       rw_cells psegsAUS m' p (GzStateP.gz_cells (GzSeekM.gz_seek_copy g pos) pa 0 ia oa nx st0 jk hw ef rs fn
                                 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) no ao
                                 pad1 pad2 zr1 zr2) ->
       u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4 a5 a6 a7 s2o s3o s4o s5o s6o s7o
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc rao) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
               s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 624)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until j. intros Es0 Es1 Es3 Es4 Es6 Hp Hp2 Hm Hhow Hc MI AL SZ RV (FP & FPS) FR ST LO LOA SPHI FSTK FIMG SEP K.
    subst s0 s1 s3 s4 s6. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -80)) = bv_unsigned spe - 80)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 16, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned spe - 80 \/ bv_unsigned spe <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold sk64_c2_cells in Hc.
    sk64_split_groups Hc SK64_GROUPS.
     
    zstep. zstep. zstep. sk64_vsh p 144 SV ESV. sk64_shz_rd SZ 18. zstep. zstep. if_false. zstep.
     
    sk64_shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned spe). zstep. zstep.
    unfold id in ESV. subst SV.
    eapply K; [exact MU | exact WM | exact MI | exact ST | | exact SZ].
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite Hm; apply Z.eqb_refl).
    unfold GzSeekM.gz_seek_copy, GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_next_live,
      GzStateP.gz_rd, GzStateP.gz_has_def.
    unfold gz_set_errmsg.
    cbn [gz_set_pos gz_set_avail_in gz_set_msg gz_set_err gz_set_skip gz_set_past gz_set_eof gz_set_have gz_have gz_next
         gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level
         gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg
         gz_in gz_out gz_self gz_path gz_path_blk GzStateP.gz_bufs].
    unfold GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_has_def in *.
    rewrite ?Hm, ?Z.eqb_refl in *. cbn [negb Z.ltb Z.eqb Z.compare Pos.compare] in *.
    rewrite Hhow. unfold COPY.
    sk64_split_goal_at 12%nat; [ sk64_join_groups [1; 2; 1; 1; 7]%nat | ].
    sk64_split_goal_at 10%nat; [ sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    sk64_join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.

   
  

   
  Lemma gzsk_back_retAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (x1 sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (rr : Z),
    - 2 ^ 63 <= rr < 2 ^ 63 ->
    (rr = -1 ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 s2 (Z_to_bv 64 rr) a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 944)) fc None m (seg_rom psegsAUS))) ->
    (rr <> -1 ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 s2 (Z_to_bv 64 rr) a2 (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
                  s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 700)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzseek64 + 684)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until rr. intros Hr K1 K2.
     
    zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec rr (-1)) as [R | R].
    - brF_t_by B0 ltac:(clear - B0 R Hr; Z.div_mod_to_equations; lia). clear B0. apply K1. exact R.
    - brF_f_by B0 ltac:(clear - B0 R Hr; Z.div_mod_to_equations; lia). clear B0. apply K2. exact R.
  Qed.
End GzSk64WalkAU.
