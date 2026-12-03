(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ASegKitA to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/AsanW/F_rsrvshadow.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

 
 
 
 
 
Lemma snez_int_nzA : forall r, -2^63 <= r < 2^63 -> r <> 0 -> Z.b2z (0 <? r mod 18446744073709551616) = 1.
Proof.
  intros r Hr NZ. change 18446744073709551616 with (2 ^ 64).
  assert (POS : 0 < r mod 2 ^ 64).
  { destruct (Z.lt_ge_cases r 0).
    - rewrite <- (Z.mod_add r 1 (2^64)) by lia. rewrite Z.mod_small by lia. lia.
    - rewrite Z.mod_small by lia. lia. }
  rewrite (proj2 (Z.ltb_lt 0 _) POS). reflexivity.
Qed.

 
Lemma frameA_facts : forall B, amem_rng B 512 ->
  0 <= B /\ B + 512 <= 2 ^ 47 /\ 0 <= Z.shiftr B 3 /\ 8 * Z.shiftr B 3 <= B
  /\ (Z.shiftr B 3 + SHB + 64 <= B \/ B + 512 <= Z.shiftr B 3 + SHB).
Proof.
  intros B H. unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  change (2 ^ 47) with 140737488355328 in *. destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.

Lemma shr3_leA : forall x, 0 <= x -> 0 <= Z.shiftr x 3 /\ 8 * Z.shiftr x 3 <= x.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. split; [apply Z.div_pos; lia|].
  apply Z.mul_div_le. lia.
Qed.

 
Ltac brF_t0 K :=
  first [ brF_t K; try clear K
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr a x y z w)) end
        | idtac ].

 
Ltac sh1 H :=
  lazymatch type of H with u8ro ?segs ?m ?A [?b] =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m A [b] 0 b (wa A) H eq_refl ltac:(lia) ltac:(rewrite Z.add_0_r; reflexivity)) as RD
  end.

 
 
Fixpoint hset_findA (hs : list (Z * Z * Z)) (t : Z) (c : nat) (pv : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat t) with
            | Some (k, p, _) => if (k =? 3) && (p =? pv) then Some t else hset_findA hs (t + 1) c' pv
            | None => None
            end
  end.

Lemma hset_findA_some : forall hs t c pv slot, hset_findA hs t c pv = Some slot ->
  t <= slot /\ slot < t + Z.of_nat c /\ exists n, nth_error hs (Z.to_nat slot) = Some (3, pv, n).
Proof.
  intros hs t c pv. revert t. induction c as [|c IH]; intros t slot H; cbn [hset_findA] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat t)) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k 3) as [->|NK]; destruct (Z.eqb_spec p pv) as [->|NP]; cbn [andb] in H.
  - injection H as <-. split; [lia|]. split; [lia|]. exists n. exact E.
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
  - destruct (IH _ _ H) as (A & B & C). split; [lia|]. split; [lia| exact C].
Qed.



Lemma zeros_nthA : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.
Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthA n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
Lemma shr3_rngA : forall x c, 0 <= x -> 0 <= c <= 72 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 10.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

 
Lemma lbu_le8_0A : forall hn,
  bv_unsigned (zext 64 (bv_extract 0 8 (le_bytes_to_word (firstn 1 (skipn 0 (le8 (wz hn))))))) = hn mod 256.
Proof.
  intros hn. rewrite le8_Z_to_bv. cbn [Z_to_le_bytes skipn firstn]. rewrite zext_extract_byte. unfold zxb.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (Z.of_N 8) with 8. change (Z.of_N 64) with 64.
  rewrite (Z.mod_small (hn mod 2 ^ 8) (2 ^ 64)) by (pose proof (Z.mod_pos_bound hn (2 ^ 8) ltac:(lia)); lia).
  reflexivity.
Qed.

 
Ltac shk :=
  first [ if_false
        | lazymatch goal with |- evtF ?s ?r ?q (MS ?R ?Fr (if ?c then ?a else ?b) ?x ?y ?z ?w) =>
            change (evtF s r q (MS R Fr b x y z w)) end
        | idtac ].

Lemma set_nth_mid {A} : forall (pre post : list A) e v, set_nth (length pre) (pre ++ e :: post) v = pre ++ v :: post.
Proof. induction pre as [|x pre IH]; intros post e v; [reflexivity|]. cbn [length app set_nth]. rewrite IH. reflexivity. Qed.

Lemma land_m257A : forall a, 0 <= a < 2^64 -> Z.land a 18446744073709551359 = Z.land a (-257).
Proof.
  intros a Ha. replace a with (Z.land a (Z.ones 64)) at 2 by (rewrite Z.land_ones by lia; apply Z.mod_small; lia).
  rewrite <- Z.land_assoc. f_equal.
Qed.

 
 
Lemma land255A : forall x, 0 <= x < 256 -> Z.land x 255 = x.
Proof.
  intros x Hx. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 8) with 256. lia.
Qed.

 
Fixpoint chk_rangeA (f : Z -> bool) (k : nat) (x : Z) : bool :=
  match k with O => true | S k' => f x && chk_rangeA f k' (x + 1) end.
Lemma chk_rangeA_ok : forall f k x, chk_rangeA f k x = true -> forall y, x <= y < x + Z.of_nat k -> f y = true.
Proof.
  intros f k. induction k as [|k IH]; intros x H y Hy; [lia|].
  cbn [chk_rangeA] in H. apply andb_true_iff in H as [H1 H2].
  destruct (Z.eq_dec y x) as [->|NE]; [exact H1|]. apply (IH (x + 1) H2). lia.
Qed.

 
Definition mod259_exprA (x : Z) : Z :=
  Z.land ((x - (Z.shiftr ((Z.land x 65535 * 64777) mod 18446744073709551616) 24 * 259) mod 18446744073709551616)
            mod 18446744073709551616) 65535.


Lemma mod259_chk0S : chk_rangeA (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mod259_chk1S : chk_rangeA (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 32768 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mod259_exprA_eq : forall x, 0 <= x < 65536 -> mod259_exprA x = x mod 259.
Proof.
  intros x Hx. apply Z.eqb_eq.
  pose proof mod259_chk0S as C0. pose proof mod259_chk1S as C1.
  destruct (Z.lt_ge_cases x 32768).
  - apply (chk_rangeA_ok (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 0 C0).
    rewrite Z2Nat.id by lia. lia.
  - apply (chk_rangeA_ok (fun y => mod259_exprA y =? y mod 259) (Z.to_nat 32768) 32768 C1).
    rewrite Z2Nat.id by lia. lia.
Qed.

 
Definition chain_exprA (b : Z) : Z :=
  ((b + Z.land ((Z.b2z (b <? 128) + -1) mod 18446744073709551616) 18446744073709551488) mod 18446744073709551616)
    mod 65536 + 1.
Lemma chain_exprA_eq : forall b, 0 <= b < 256 -> chain_exprA b = b mod 128 + 1.
Proof.
  intros b Hb. apply Z.eqb_eq. apply (byte_cases (fun x => chain_exprA x =? x mod 128 + 1)); [vm_compute; reflexivity| exact Hb].
Qed.

 
 
Lemma lts_land7 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8)) = x mod 8)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

 
 
Lemma c8_split1A : forall segs m A (w : word),
  rw_cells segs m A [C8 w] -> rw_cells segs m A [CB 1 [Z_to_bv 8 (bv_unsigned w)]; CB 7 (Z_to_le_bytes 7 (Z.shiftr (bv_unsigned w) 8))].
Proof.
  intros segs m A w H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - cbn. repeat split; try reflexivity; try apply length_Z_to_le_bytes.
  - cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. cbn [Z_to_le_bytes]. rewrite app_nil_r. reflexivity.
  - reflexivity.
Qed.

 
Lemma wb_of_byteA : forall n, 0 <= n < 2^64 -> bv_unsigned (Z_to_bv 8 (bv_wrap 64 n)) + -64 = DslZlib.WB_OF n.
Proof.
  intros n Hn. unfold DslZlib.WB_OF, DslZlib.WB_BIAS. rewrite Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 64) with (2^64). change (bv_modulus 8) with (2^8). rewrite (Z.mod_small n (2^64)) by lia.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. lia.
Qed.

 
Lemma sext_smallA : forall x, 0 <= x < 2^31 -> bv_swrap 32 (x + 0) = x.
Proof.
  intros x Hx. rewrite Z.add_0_r. unfold bv_swrap, bv_wrap. change (bv_half_modulus 32) with (2^31).
  change (bv_modulus 32) with (2^32). rewrite Z.mod_small by lia. lia.
Qed.

 
 
Definition inf_flushA (fl : Z) : Z := match fl with 0 => 0 | 1 => 2 | 2 => 4 | 3 => 5 | _ => 6 end.

 
Lemma shr3_rng14_20 : forall x c, 0 <= x -> 0 <= c <= 104 -> Z.shiftr x 3 <= Z.shiftr (x + c) 3 < Z.shiftr x 3 + 14.
Proof.
  intros x c Hx Hc. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Lemma u16_cases20 : forall (f : Z -> bool), zforallb (Z.to_nat 65536) 0 f = true -> forall c0, 0 <= c0 < 65536 -> f c0 = true.
Proof. intros f H c0 Hc. apply (zforallb_spec (Z.to_nat 65536) 0 f H). rewrite Z2Nat.id by lia. lia. Qed.
 
Ltac u16_eq20 vv Hv :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?G = true =>
    let H := eval pattern vv in G in
    lazymatch H with ?f vv => exact (u16_cases20 f ltac:(vm_compute; reflexivity) vv Hv) end
  end.

 
Lemma lts_land7p3_20 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 + 3 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7 + 3)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8 + 3)) = x mod 8 + 3)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Ltac byte_eq20 bb Hb :=
  apply Z.eqb_eq;
  lazymatch goal with |- ?G = true =>
    let H := eval pattern bb in G in
    lazymatch H with ?f bb => exact (byte_cases f ltac:(vm_compute; reflexivity) bb Hb) end
  end.
 
Ltac modk_fix20 b BR k :=
  lazymatch goal with |- context [wz (Z.land ?e 255)] =>
    replace (Z.land e 255) with (bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; byte_eq20 bb Hb) end.

 
 
Definition push_res20 (rcv : Z) : Z := if (0 <=? rcv) && (rcv <? 2) then 0 else 1.

Lemma push_res20_eq : forall rcv, -2^31 <= rcv < 2^31 ->
  Z.lxor (Z.b2z (rcv mod 18446744073709551616 <? 2)) 1 = push_res20 rcv.
Proof.
  intros rcv R. unfold push_res20.
  destruct (Z.leb_spec 0 rcv) as [P|N].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec rcv 2); reflexivity.
  - replace (rcv mod 18446744073709551616) with (rcv + 18446744073709551616)
      by (rewrite <- (Z.mod_small (rcv + 18446744073709551616) 18446744073709551616) by lia;
          rewrite <- Zplus_mod_idemp_r, Z_mod_same_full, Z.add_0_r; reflexivity).
    replace (rcv + 18446744073709551616 <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

 
Fixpoint hdrop_scanA (hs : list (Z * Z * Z)) (t : Z) (c : nat) (kind : Z) : option Z :=
  match c with
  | O => None
  | S c' => match nth_error hs (Z.to_nat (t mod 16)) with
            | Some (k, _, _) => if k =? kind then Some (t mod 16) else hdrop_scanA hs (t + 1) c' kind
            | None => None
            end
  end.

Lemma hdrop_scanA_some : forall hs t c kind slot, hdrop_scanA hs t c kind = Some slot ->
  0 <= slot < 16 /\ exists p n, nth_error hs (Z.to_nat slot) = Some (kind, p, n).
Proof.
  intros hs t c kind. revert t. induction c as [|c IH]; intros t slot H; cbn [hdrop_scanA] in H; [discriminate|].
  destruct (nth_error hs (Z.to_nat (t mod 16))) as [[[k p] n]|] eqn:E; [| discriminate].
  destruct (Z.eqb_spec k kind) as [->|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia|]. exists p, n. exact E.
  - exact (IH _ _ H).
Qed.

Lemma land15_mod16A : forall t, 0 <= t -> Z.land t 15 = t mod 16.
Proof. intros t Ht. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

 
 
Definition n_kindA (flag : Z) : Z := Z.b2z (flag =? 0) + 3.
Definition n_v1A (v : vmc) (P : list byte) : vmc := flag_vmc v P.
Definition n_v2A (v : vmc) (P : list byte) : vmc := set_pc (n_v1A v P) (u8_pc (n_v1A v P)).
Definition n_WA (sp vA : Z) : list (Z * Z) := [(vA + 16, vA + 24); (vA + 576, vA + 584); (sp - 16, sp)].

Lemma set_pc_idA : forall v, set_pc v (mv_pc v) = v.
Proof. intros []. reflexivity. Qed.

 
 
Fixpoint r2_scanA (hs : list (Z * Z * Z)) (d : Z) (i c : nat) : option nat :=
  match c with
  | O => None
  | S c' => match nth_error hs i with
            | Some (k, p, _) => if (k =? 4) && (p =? d) then Some i else r2_scanA hs d (S i) c'
            | None => None
            end
  end.

 
Lemma bv_lts_smallA : forall a b, 0 <= a < 2^63 -> 0 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit by lia.
  destruct (Z.ltb_spec0 a (2^63)); destruct (Z.ltb_spec0 b (2^63)); lia.
Qed.

 
Lemma land7_mod8A : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

 


Lemma check16A : forall f, USpTac.zforallb (Z.to_nat 65536) 0 f = true -> forall x, 0 <= x < 65536 -> f x = true.
Proof. intros f H x Hx. apply (USpTac.zforallb_spec _ 0 f H). rewrite Z2Nat.id by lia. lia. Qed.



Ltac reg16 n u T :=
  let w := getreg n in
  lazymatch w with
  | Z_to_bv 64 ?e =>
      let f := eval pattern u in e in
      lazymatch f with ?g _ =>
        let MD := fresh "MD" in
        assert (MD : Z_to_bv 64 e = Z_to_bv 64 (T u))
          by (apply Z_to_bv_eqm; apply Z.eqb_eq;
              apply (check16A (fun x => g x mod 2^64 =? T x mod 2^64)); [vm_compute; reflexivity| lia]);
        cbv beta in MD; rewrite MD; clear MD
      end
  end.
Ltac md_reg16 n u k := reg16 n u (fun x : Z => x mod k).
 
 
Definition cap_ifA (p cap : Z) : Z := if p =? 0 then 0 else cap.

 
Lemma cap_exprA : forall p c, 0 <= p < 2^64 -> 0 <= c < 2^64 ->
  Z.land ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) c = cap_ifA p c.
Proof.
  intros p c Hp Hc. unfold cap_ifA.
  destruct (Z.eqb_spec p 0) as [->|NE]; [reflexivity|].
  replace ((Z.b2z (p <? 1) + -1) mod 18446744073709551616) with (Z.ones 64)
    by (replace (p <? 1) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.
 
 
Lemma sx32_hiA : forall e, 2^31 <= e < 2^32 -> sx32 (Z_to_bv 64 e) = Z_to_bv 64 (e + (2^64 - 2^32)).
Proof.
  intros e He. unfold sx32. apply Z_to_bv_eqm. rewrite unsigned_lit_wrap.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  change (2^64)%Z with 18446744073709551616%Z. change (2^32)%Z with 4294967296%Z in *. change (2^31)%Z with 2147483648%Z in *.
  Z.div_mod_to_equations. nia.
Qed.
 
   
  Definition lw32A (p : Z) : Z := if p <? 2^31 then p else p + (2^64 - 2^32).

  Lemma sx32_lwA : forall p, 0 <= p < 2^32 -> sx32 (Z_to_bv 64 p) = Z_to_bv 64 (lw32A p).
  Proof.
    intros p R. unfold lw32A. destruct (Z.ltb_spec p (2^31)) as [L|L].
    - apply sx32_small. lia.
    - apply sx32_hiA. lia.
  Qed.

  Lemma lw32A_range : forall p, 0 <= p < 2^32 -> 0 <= lw32A p < 2^64 /\ lw32A p mod 2^32 = p.
  Proof.
    intros p R. unfold lw32A. destruct (Z.ltb_spec p (2^31)) as [L|L]; split; Z.div_mod_to_equations; lia.
  Qed.
 
 
Lemma snez_u64A : forall r, 0 <= r -> Z.b2z (0 <? r) = if r =? 0 then 0 else 1.
Proof.
  intros r Hr. destruct (Z.eqb_spec r 0) as [->|NZ]; [reflexivity|]. rewrite (proj2 (Z.ltb_lt 0 r)) by lia. reflexivity.
Qed.

 
 
 
 
Lemma lor_shl8S : forall hi lo, 0 <= hi -> 0 <= lo < 256 -> Z.lor (hi * 256) lo = hi * 256 + lo.
Proof.
  intros hi lo Hh Hl. symmetry. change 256 with (2 ^ 8). rewrite <- Z.shiftl_mul_pow2 by lia.
  apply Z.add_nocarry_lor. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.bits_0.
  destruct (Z.ltb_spec n 8) as [L|G].
  - rewrite (Z.shiftl_spec_low hi 8 n) by lia. reflexivity.
  - assert (T : Z.testbit lo n = false)
      by (rewrite <- (Z.mod_small lo (2 ^ 8)) by lia; apply Z.mod_pow2_bits_high; lia).
    rewrite T. apply andb_false_r.
Qed.



Definition zsblkS (S1 pv : Z) : Prop :=
  ((AddrA.img_hi <= pv /\ pv + 112 <= 0x7fff7000) \/ (0x10007fff8000 <= pv /\ pv + 112 <= 2 ^ 47))
  /\ (Z.shiftr pv 3 + SHB + 14 <= pv \/ pv + 112 <= Z.shiftr pv 3 + SHB)
  /\ (pv + 112 <= S1 \/ S1 + 704 <= pv)
  /\ (Z.shiftr pv 3 + SHB + 14 <= S1 \/ S1 + 704 <= Z.shiftr pv 3 + SHB).



Ltac modk_fixS b BR k :=
  lazymatch goal with |- context [Z.land ?e 255] =>
    let EQ := fresh "EQK" in let bb := fresh "bb" in let Hb := fresh "Hb" in
    assert (EQ : Z.land e 255 = bv_unsigned b mod k)
      by (clear - BR; generalize dependent (bv_unsigned b); intros bb Hb; symmetry; byte_eq20 bb Hb);
    rewrite EQ; clear EQ end.



 
Ltac rd_preS vA v :=
  lazymatch goal with
  | PRE : u8_pre vA v _, SZP : shz psegs _ (mv_prog v) (mv_prog_len v), RV : amem_rng vA VSIZE,
    RP : amem_rng (mv_prog v) (mv_prog_len v),
    FPS : rng _ (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) |- _ =>
    let WF := fresh "WF" in let AL := fresh "AL" in let VP := fresh "VP" in let VB := fresh "VB" in
    let PL := fresh "PL" in let PCFE := fresh "PCFE" in let FEPL := fresh "FEPL" in let PP := fresh "PP" in
    let SEP := fresh "SEP" in
    let Rpc := fresh "Rpc" in let Rpl := fresh "Rpl" in let Rpg := fresh "Rpg" in let Rfe := fresh "Rfe" in
    let VB47 := fresh "VB47" in let PB47 := fresh "PB47" in
    let r := fresh "r" in let LAST := fresh "LAST" in let SZU := fresh "SZU" in
    let NBv := fresh "NBv" in let HNS := fresh "HNS" in let SP0 := fresh "SP0" in let SVR := fresh "SVR" in
    let NB := fresh "NB" in let HNB := fresh "HNB" in let NBR := fresh "NBR" in
    let SPB := fresh "SPB" in let EPB := fresh "EPB" in
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP); unfold VSIZE in *;
    pose proof (wf_pc v WF) as Rpc; pose proof (wf_prog_len v WF) as Rpl;
    pose proof (wf_prog v WF) as Rpg; pose proof (wf_frame_end v WF) as Rfe; unfold zu64 in Rpc, Rpl, Rpg, Rfe;
    assert (VB47 : vA + 648 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia);
    assert (PB47 : mv_prog v + mv_prog_len v <= 2 ^ 47) by (unfold amem_rng, SHB in RP; lia);
    destruct SZP as (r & LAST & SZU); unfold shadow_of in SZU;
    assert (NBv : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))
                  = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
      by (unfold shz_bytes, nshz; rewrite length_app, repeat_length; cbn [length];
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia);
    assert (HNS : Z.of_nat (nshz (mv_prog v) (mv_prog_len v)) = Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)))
      by (rewrite NBv; unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          rewrite Z2Nat.id; [reflexivity|]; Z.div_mod_to_equations; lia);
    

    rewrite HNS in FPS;
    repeat match goal with
           | H : context [Z.of_nat (nshz (mv_prog v) (mv_prog_len v))] |- _ =>
               lazymatch type of H with
               | _ = _ => fail
               | _ => rewrite HNS in H
               end
           end;
    clear HNS; unfold shadow_of in FPS;
    assert (SP0 : 0 <= Z.shiftr (mv_prog v) 3 + SHB)
      by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia);
    assert (SVR : Z.shiftr (mv_prog v) 3 + SHB + Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) <= vA
                  \/ vA + 648 <= Z.shiftr (mv_prog v) 3 + SHB)
      by (rewrite NBv; unfold amem_rng, SHB, HIGHMEM_LO in *; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          Z.div_mod_to_equations; lia);
    set (NB := Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r))) in *;
    assert (HNB : Z.of_nat (length (shz_bytes (mv_prog v) (mv_prog_len v) r)) = NB) by reflexivity;
    clearbody NB;
    assert (NBR : id (NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)) by exact NBv; clear NBv;
    set (SPB := Z.shiftr (mv_prog v) 3 + SHB) in *;
    assert (EPB : id (SPB = Z.shiftr (mv_prog v) 3 + SHB)) by reflexivity;
    clearbody SPB
  end.

 
Ltac rd_shzS :=
  lazymatch goal with
  | LAST : shz_last_ok ?p ?l ?r, SZU : u8ro psegs _ ?SPB (shz_bytes ?p ?l ?r),
    EPB : id (?SPB = Z.shiftr ?p 3 + SHB) |- shz psegs _ ?p ?l =>
      exists r; split; [exact LAST| unfold shadow_of; unfold id in EPB; rewrite <- EPB; exact SZU]
  end.



Ltac rd_hitS v P :=
  let EPC1 := fresh "EPC1" in let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
  let QS := fresh "QS" in let RDQ := fresh "RDQ" in let QSin := fresh "QSin" in let SZPc := fresh "SZPc" in
  let EU := fresh "EU" in let b := fresh "b" in let NB1 := fresh "NB1" in let ZB := fresh "ZB" in
  let RB := fresh "RB" in let BR := fresh "BR" in
  assert (EPC1 : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  zstep; zstep; zstep; zstep; zstep; zstep;
  lazymatch goal with
  | LAST : shz_last_ok (mv_prog v) (mv_prog_len v) ?r,
    SZU : u8ro psegs _ ?SPB (shz_bytes (mv_prog v) (mv_prog_len v) ?r),
    EPB : id (?SPB = Z.shiftr (mv_prog v) 3 + SHB),
    NBR : id (?NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
    |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
        by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]);
      destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                  SZPc ltac:(lia)) as (ks & RDP & AOK);
      unfold shadow_of in RDP; clear SZPc;
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *;
      lazymatch type of RDP with mrd ?s ?mm (wa ?a) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa a) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end;
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB)
        by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia);
            assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia);
            lia)
  end;
  zstep;
  assert (EU : u8_val v P = zbyte_at P (mv_pc v))
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB);
  lazymatch goal with
  | PB : u8ro psegs _ (mv_prog v) P |- _ =>
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB
  end;
  pose proof (bv_unsigned_in_range 8 b) as BR; unfold bv_modulus in BR; change (2 ^ Z.of_N 8) with 256 in BR.

 
Ltac rd_slowS v ks :=
  lazymatch goal with
  | AOK : addr_ok _ ks |- _ =>
      let KR := fresh "KR" in
      assert (KR : 1 <= ks <= 7) by (destruct AOK as [?|(? & ?)]; lia);
      rewrite (sxb_small ks) by lia;
      zstep; (let G := fresh "G" in (brF_f G; clear G));
      zstep; zstep; zstep;
      rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [?|(? & ?)]); lia);
      cbn [negb]; zstep
  end.

 
Ltac rd_missS v P :=
  let EU := fresh "EU" in let EPC := fresh "EPC" in
  assert (EU : u8_val v P = 0)
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity);
  assert (EPC : set_pc v (u8_pc v) = v)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with false by (symmetry; apply Z.ltb_ge; lia);
        destruct v; reflexivity).

 
Ltac rd_rwS v P K :=
  repeat match goal with
         | E : u8_val v P = _ |- _ => rewrite E in K
         | E : u8_pc v = _ |- _ => rewrite E in K
         | E : zbyte_at P (mv_pc v) = _ |- _ => rewrite E in K
         | E : set_pc v (u8_pc v) = v |- _ => rewrite E in K
         end.



Lemma flag_vmc_nb0S : forall v P, mv_nbits v = 0 ->
  flag_vmc v P = set_bits (set_pc v (u8_pc v)) (Z.shiftr (u8_val v P) 1) 7.
Proof.
  intros v P E. unfold flag_vmc, flag_pc, flag_bits, flag_nbits. rewrite E. cbn [Z.eqb].
  rewrite <- (u8_pc_obyte v P), <- (u8_val_obyte v P). reflexivity.
Qed.
Lemma flag_val_nb0S : forall v P, mv_nbits v = 0 -> flag_val v P = Z.land (u8_val v P) 1.
Proof.
  intros v P E. unfold flag_val, flag_bits. rewrite E. cbn [Z.eqb]. rewrite <- (u8_val_obyte v P). reflexivity.
Qed.



Definition iwb5S (bs m5 : Z) : Z :=
  match m5 with 0 => bs + 8 | 1 => -8 - bs | 2 => bs + 24 | 3 => bs + 40 | _ => 0 end.

Ltac rd_hit0S v P :=
  let EPC1 := fresh "EPC1" in
  assert (EPC1 : u8_pc v = mv_pc v + 1)
    by (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).

Ltac rd_hit1S v P :=
  let ks := fresh "ks" in let RDP := fresh "RDP" in let AOK := fresh "AOK" in
  let QS := fresh "QS" in let RDQ := fresh "RDQ" in let QSin := fresh "QSin" in let SZPc := fresh "SZPc" in
  let EU := fresh "EU" in let b := fresh "b" in let NB1 := fresh "NB1" in let ZB := fresh "ZB" in
  let RB := fresh "RB" in let BR := fresh "BR" in
  lazymatch goal with
  | LAST : shz_last_ok (mv_prog v) (mv_prog_len v) ?r,
    SZU : u8ro psegs _ ?SPB (shz_bytes (mv_prog v) (mv_prog_len v) ?r),
    EPB : id (?SPB = Z.shiftr (mv_prog v) 3 + SHB),
    NBR : id (?NB = (mv_prog v + mv_prog_len v - 1) / 8 - mv_prog v / 8 + 1)
    |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZPc : shz psegs mc (mv_prog v) (mv_prog_len v))
        by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]);
      destruct (shz_read psegs mc (mv_prog v) (mv_prog_len v) (mv_prog v + mv_pc v) ltac:(lia) ltac:(lia) ltac:(lia)
                  SZPc ltac:(lia)) as (ks & RDP & AOK);
      unfold shadow_of in RDP; clear SZPc;
      set (QS := Z.shiftr (mv_prog v + mv_pc v) 3 + SHB) in *;
      lazymatch type of RDP with mrd ?s ?mm (wa ?a) = _ =>
        assert (RDQ : ov_read_bytes s mm (wa a) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end;
      assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB)
        by (unfold QS; unfold id in EPB, NBR; rewrite EPB, NBR; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
            assert (mv_prog v / 8 <= (mv_prog v + mv_pc v) / 8) by (apply Z.div_le_mono; lia);
            assert ((mv_prog v + mv_pc v) / 8 <= (mv_prog v + mv_prog_len v - 1) / 8) by (apply Z.div_le_mono; lia);
            lia)
  end;
  zstep;
  assert (EU : u8_val v P = zbyte_at P (mv_pc v))
    by (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity);
  destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & NB1 & ZB);
  lazymatch goal with
  | PB : u8ro psegs _ (mv_prog v) P |- _ =>
      pose proof (u8ro_read psegs _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB NB1 ltac:(lia) eq_refl) as RB
  end;
  pose proof (bv_unsigned_in_range 8 b) as BR; unfold bv_modulus in BR; change (2 ^ Z.of_N 8) with 256 in BR.



Lemma blk_factsS : forall B n, 0 < n -> amem_rng B n ->
  0 <= B /\ B + n <= 2 ^ 47
  /\ (forall x, B <= x < B + n ->
        0 <= Z.shiftr x 3 /\ (Z.shiftr x 3 + SHB + 1 <= B \/ B + n <= Z.shiftr x 3 + SHB)).
Proof.
  intros B n Hn H. unfold amem_rng, SHB, HIGHMEM_LO in *. change (2 ^ 47) with 140737488355328 in *.
  split; [destruct H as [H|H]; lia|]. split; [destruct H as [H|H]; lia|].
  intros x Hx. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  destruct H as [H|H]; Z.div_mod_to_equations; lia.
Qed.



Lemma c8_cb8S : forall segs m A (w : word), rw_cells segs m A [C8 w] -> rw_cells segs m A [CB 8 (le8 w)].
Proof.
  intros segs m A w H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - cbn. repeat split; try reflexivity; try (unfold le8, word_to_le_bytes; apply length_Z_to_le_bytes).
  - cbn [cells_bytes cbytes app]. reflexivity.
  - reflexivity.
Qed.

Lemma wz_modS : forall x, Z_to_bv 64 (x mod 2 ^ 64) = Z_to_bv 64 x.
Proof. intros x. apply Z_to_bv_eqm. apply Z.mod_mod. lia. Qed.



Section MalJmpS.
  Context {rc : runConstT}.
  Lemma aef_malloc_jmpS : forall (F : bvmap 5 word) (fc : bv 32)
      (Q : machine_state -> Prop) (RNG : footprint) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
       x31 : word),
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f___interceptor_trampoline_malloc) fc None m (seg_rom psegs)) ->
    evtF psegs RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz AddrA.f_tramp_alloc_raw_malloc) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros K.
     
    zstep. exact K.
  Qed.
End MalJmpS.



Ltac le_bytes_eqS := vm_compute; repeat (apply f_equal2; [apply bv_eq; reflexivity|]); reflexivity.

Lemma vat_bits_joinS : forall segs (m : mem) vA v, vmc_wf v -> VAT segs m vA v ->
  rw_cells segs m vA (vcells_lo v ++ [CB 384 (hbytes (mv_h v));
                                      CB 8 (le4 (Z_to_bv 64 (mv_bits v)) ++ le4 (Z_to_bv 64 (mv_nbits v)));
                                      CB 64 (mv_scratch v)]).
Proof.
  intros segs m vA v WF H. unfold VAT in H.
  eapply InitMem.rw_cells_recast; [exact H| | | reflexivity].
  - apply cells_wf_app. split; [cbn; tauto|]. cbn [cells_wf cell_wf].
    split; [rewrite hbytes_length, (wf_h_len v WF); reflexivity|].
    split; [rewrite length_app;
            first [rewrite !length_le4 | (unfold le4, word_to_le_bytes; rewrite !length_Z_to_le_bytes)]; reflexivity|].
    split; [exact (wf_scratch v WF)| exact I].
  - unfold vcells, vcells_hi. rewrite !cells_bytes_app.
    apply (f_equal (fun t => cells_bytes (vcells_lo v) ++ t)).
    first [reflexivity | (cbn [cells_bytes cbytes]; rewrite <- ?app_assoc; reflexivity)].
Qed.

Lemma vat_bits_splitS : forall segs (m : mem) vA v (w : word) b n, vmc_wf v ->
  le8 w = le4 (Z_to_bv 64 b) ++ le4 (Z_to_bv 64 n) ->
  rw_cells segs m vA (vcells_lo v ++ [CB 384 (hbytes (mv_h v)); C8 w; CB 64 (mv_scratch v)]) ->
  VAT segs m vA (set_bits v b n).
Proof.
  intros segs m vA v w b n WF E H. unfold VAT.
  eapply InitMem.rw_cells_recast; [exact H| apply vcells_wf; [exact (wf_h_len v WF)| exact (wf_scratch v WF)]| | reflexivity].
  change (vcells (set_bits v b n))
    with (vcells_lo v ++ [CB 384 (hbytes (mv_h v)); C4 (Z_to_bv 64 b); C4 (Z_to_bv 64 n); CB 64 (mv_scratch v)]).
  rewrite !cells_bytes_app. apply (f_equal (fun t => cells_bytes (vcells_lo v) ++ t)).
  cbn [cells_bytes cbytes]. rewrite E, <- ?app_assoc. reflexivity.
Qed.



 
 
Lemma remu_litS : forall x y, 0 <= x < 2^64 -> 0 < y < 2^64 ->
  mul_div M_REMU (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold mul_div. rewrite (unsigned_lit y) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)) as B.
  apply bv_eq. rewrite bv_modu_unsigned, !unsigned_lit by lia. reflexivity.
Qed.

 
 
Lemma a6_eqS : forall mode s5v, 0 <= mode <= 2 -> 0 <= s5v < 2^64 ->
  Z.land ((Z.b2z (0 <? (mode + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) s5v
  = (if mode =? 2 then s5v else 0).
Proof.
  intros mode s5v M S. assert (MC : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  destruct MC as [-> | [-> | ->]].
  - replace ((Z.b2z (0 <? (0 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with 0 by reflexivity.
    rewrite Z.land_0_l. reflexivity.
  - replace ((Z.b2z (0 <? (1 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with 0 by reflexivity.
    rewrite Z.land_0_l. reflexivity.
  - replace ((Z.b2z (0 <? (2 + -2) mod 18446744073709551616) + -1) mod 18446744073709551616) with (Z.ones 64)
      by reflexivity.
    rewrite Z.land_comm, Z.land_ones by lia. exact (Z.mod_small s5v (2 ^ 64) S).
Qed.



Fixpoint checkNA (k : nat) (f : Z -> bool) : bool := match k with O => true | S k' => f (Z.of_nat k') && checkNA k' f end.
Lemma checkNA_sound : forall k f, checkNA k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [checkNA] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply (IH f H2). lia.
Qed.

Definition i1_vA (v : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.vmc := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.U_u8.u8_pc v).

Lemma set_pc_idIA : forall v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.set_pc v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.mv_pc v) = v.
Proof. intros []. reflexivity. Qed.
