(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BigLinkZA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From stdpp.bitvector Require Import definitions.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.SeqExec S8.StoreOk S8.Hoare S8.ShapeAlg S8.SpinAlg S8.HeapIface
     S8.AxSymExec3 S8.AxSymExec3B S8.AxSymExec3Sound S8.AxSymRun3 S8.SegRun S8.SegPlan S9.Eb0PlanKit S8.AsanPlanCore
     S8.BigLinkBase S8.BigLinkGlue S8.L5Defs S8.L5Kn S8.L5KnA.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.S9.seg Require BndP_Eb_054S9.
Import ListNotations. Import AX2. Import AX2B. Import AX2S.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Require OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib.L5FastLia. Local Ltac lia := L5FastLia.plia.

Module PMBSRP2.
Abbreviation RSEGS := AsanUbsan.M.loaded_segments.
Notation reg i := (Z_to_bv 5 (Z.of_nat i)) (only parsing).
Notation st fx R pc M := (@mkst fx R (Z_to_bv 64 pc) M (seg_rom AsanUbsan.M.loaded_segments)) (only parsing).

Lemma word_of_zpoly E Vz e z : L5K.zagree E Vz e -> L5KA.zpolyA Vz e = Some z -> edenot E e = Z_to_bv 64 z.
Proof.
  intros A Pz. rewrite (BG.word_of_unsigned (edenot E e) (z mod BL.MM) (L5KA.zpolyA_sound E Vz e z A Pz)).
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, BL.MM. change (bv_modulus 64) with (2 ^ 64). apply Z.mod_mod. lia.
Qed.

Lemma u64_of_KWord8a E M b off e a v a' : kentry_ok RSEGS E M (KWord (SA b off) 8 e) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E e) = v -> a' = a + off -> L5.u64_at RSEGS M a' v.
Proof. intros K Ha Hv ->. eapply L5K.u64_of_KWord8; eauto. Qed.
Lemma u32_of_KWord4a E M b off e a v a' : kentry_ok RSEGS E M (KWord (SA b off) 4 e) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E e) = v -> a' = a + off -> L5.u32_at RSEGS M a' v.
Proof. intros K Ha Hv ->. eapply L5K.u32_of_KWord4; eauto. Qed.
Lemma u8_of_KWord1a E M b off e a v a' : kentry_ok RSEGS E M (KWord (SA b off) 1 e) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E e) = v -> 0 <= v < 256 -> a' = a + off -> L5.u8_at RSEGS M a' v.
Proof. intros K Ha Hv Hr ->. eapply L5K.u8_of_KWord1; eauto. Qed.

Lemma u8x2_of_KWord2a E M b off e a v a' v0 v1 : kentry_ok RSEGS E M (KWord (SA b off) 2 e) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E e) = v -> a' = a + off -> v0 = v mod 256 -> v1 = (v / 256) mod 256 ->
  L5.u8_at RSEGS M a' v0 /\ L5.u8_at RSEGS M (a' + 1) v1.
Proof.
  intros K Ha Hv -> -> ->. cbn [kentry_ok] in K. destruct K as (_ & _ & Rd).
  rewrite L5K.adenot_e, Ha in Rd. rewrite (BG.word_of_unsigned _ _ Hv) in Rd.
  pose proof (bv_unsigned_in_range 64 (edenot E e)) as Rg. rewrite Hv in Rg. change (bv_modulus 64) with (2 ^ 64) in Rg.
  unfold word_to_le_bytes in Rd. rewrite Z_to_bv_unsigned in Rd. unfold bv_wrap in Rd. change (bv_modulus 64) with (2 ^ 64) in Rd.
  rewrite (Z.mod_small v (2 ^ 64)) in Rd by (clear - Rg; lia). cbn [Z_to_le_bytes rdn] in Rd. unfold L5.u8_at.
  assert (E1 : (Z_to_bv 64 (a + off) + 1 = Z_to_bv 64 (a + off + 1))%bv).
  { apply bv_eq. rewrite bv_add_unsigned, !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2 ^ 64).
    change (bv_unsigned (1 : bv 64)) with 1. apply Z.add_mod_idemp_l. clear; lia. }
  rewrite E1 in Rd.
  destruct (match M (Z_to_bv 64 (a + off)) with Some b0 => Some b0 | None => seg_rom RSEGS (Z_to_bv 64 (a + off)) end) as [x|] eqn:X; [|discriminate].
  destruct (match M (Z_to_bv 64 (a + off + 1)) with Some b0 => Some b0 | None => seg_rom RSEGS (Z_to_bv 64 (a + off + 1)) end) as [y|] eqn:Y; [|discriminate].
  injection Rd as Ex Ey. split.
  - cbn [rdn]. rewrite X. subst x. f_equal. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite Z.mod_mod by (clear; lia). reflexivity.
  - cbn [rdn]. rewrite Y. subst y. f_equal. f_equal. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
    rewrite Z.shiftr_div_pow2 by (clear; lia). change (2 ^ 8) with 256. rewrite Z.mod_mod by (clear; lia). reflexivity.
Qed.
Lemma defined_of_KUnka E M b off ne a n a' : kentry_ok RSEGS E M (KUnk (SA b off) ne) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E ne) = n -> a' = a + off -> L5.defined M a' n.
Proof. intros K Ha Hn ->. eapply L5K.defined_of_KUnk; eauto. Qed.
Lemma u8_of_KWord1ma E M b off e a v a' v' : kentry_ok RSEGS E M (KWord (SA b off) 1 e) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E e) = v -> a' = a + off -> v' = v mod 256 -> L5.u8_at RSEGS M a' v'.
Proof. intros K Ha Hv -> ->. eapply L5KA.u8_of_KWord1_mod; eauto. Qed.
Lemma zeros_of_KZeroa E M b off ne a n a' : kentry_ok RSEGS E M (KZero (SA b off) ne) -> bv_unsigned (edenot E b) = a ->
  bv_unsigned (edenot E ne) = n -> a' = a + off -> L5KA.zeros_at M a' n.
Proof. intros K Ha Hn ->. eapply L5KA.zeros_of_KZero; eauto. Qed.
Lemma land_byte a m : 0 <= a -> 0 <= m <= 255 -> 0 <= Z.land a m < 256.
Proof. intros Ha Hm. pose proof (L5K.land_le_r a m Ha ltac:(lia)). lia. Qed.
Lemma lor_byte a b : 0 <= a < 256 -> 0 <= b < 256 -> 0 <= Z.lor a b < 256.
Proof.
  intros Ha Hb. split. apply Z.lor_nonneg; lia.
  destruct (Z.eq_dec a 0) as [->|Na]. rewrite Z.lor_0_l. lia. destruct (Z.eq_dec b 0) as [->|Nb]. rewrite Z.lor_0_r. lia.
  apply (Z.log2_lt_cancel). rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt; apply Z.log2_lt_pow2; try lia; change (2 ^ Z.log2 256) with 256; lia.
Qed.

Lemma land_le_l a m : 0 <= a -> 0 <= m -> Z.land a m <= a.
Proof. intros Ha Hm. rewrite Z.land_comm. exact (proj2 (L5K.land_le_r m a Hm Ha)). Qed.
Local Ltac zfacts :=
  repeat (match goal with |- context [Z.land ?a ?m] =>
    lazymatch goal with _ : 0 <= Z.land a m <= m |- _ => fail | _ => pose proof (L5K.land_le_r a m ltac:(lia) ltac:(lia)); pose proof (land_le_l a m ltac:(lia) ltac:(lia)) end end);
  repeat (match goal with |- context [?a / ?c] =>
    lazymatch goal with _ : 0 <= a / c |- _ => fail | _ => pose proof (Z.div_pos a c ltac:(lia) ltac:(lia)); pose proof (Z.mul_div_le a c ltac:(lia)) end end).
Local Ltac nonneg_tac := first [lia | match goal with |- 0 <= ?x mod ?m => exact (proj1 (Z.mod_pos_bound x m ltac:(clear; lia))) end | (zfacts; lia)].
Lemma setbit1_byte a : 0 <= a < 256 -> 0 <= (Z.land a 18446744073709551613 + 2) mod 2 ^ 64 < 256.
Proof.
  intros Ha. assert (E : forallb (fun i => let x := Z.of_nat i in (0 <=? (Z.land x 18446744073709551613 + 2) mod 2 ^ 64) && ((Z.land x 18446744073709551613 + 2) mod 2 ^ 64 <? 256)) (seq 0 256) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in E. specialize (E (Z.to_nat a) ltac:(apply in_seq; lia)). cbn zeta in E. rewrite Z2Nat.id in E by lia. apply andb_prop in E as [E1 E2]. lia.
Qed.
Local Ltac byte_go :=
  lazymatch goal with
  | |- 0 <= (Z.land _ 18446744073709551613 + 2) mod _ < 256 => apply setbit1_byte; lia
  | |- 0 <= Z.lor _ _ < 256 => apply lor_byte; byte_go
  | |- 0 <= Z.land _ _ < 256 => apply land_byte; [nonneg_tac | lia]
  | _ => zfacts; first [lia | rewrite !Z.mod_small by (rewrite ?Z.mod_small by lia; lia); lia]
  end.
Local Ltac byte_tac0 k := k; byte_go.
Tactic Notation "byte_tac" tactic(k) := byte_tac0 k.

Local Ltac solve_modk k :=
  repeat match goal with |- context [(?x mod 18446744073709551616) / _] => rewrite (Z.mod_small x 18446744073709551616) by (k; zfacts; lia) end;
  first [ rewrite Z.mod_small; [ first [reflexivity | k; lia] | k; L5K.zrange_tac ]
        | symmetry; eapply (Z.mod_unique_pos _ _ (-1)); k; unfold BL.MM; lia
        | symmetry; eapply (Z.mod_unique_pos _ _ 1); k; unfold BL.MM; lia ].

Local Ltac pvz_hg tac := lazymatch goal with |- ?G0 => let PG := fresh "PGoal" in set (PG := G0); tac; subst PG end.
Local Ltac pvz_fold B k := lazymatch B with | ?A2 /\ ?B2 => pvz_fold B2 ltac:(fun T2 => let T := fresh "pvzT" in pose (T := A2 /\ T2); k T) | _ => k B end.
Local Ltac pvz_linconj := lazymatch goal with |- ?A /\ ?B => pvz_fold B ltac:(fun T => change_no_check (A /\ T)) | _ => idtac end.
Local Ltac pvz_unfold ZA := lazymatch type of ZA with forall j, _ = ?f j => tryif is_var f then unfold f else idtac | _ => idtac end.
Tactic Notation "evalEk" constr(ZA) tactic(k) :=
  L5K.norm_expr; eapply L5KA.zpolyA_val; [ apply (L5K.zagree_all _ _ _ ZA) | cbn [L5KA.zpolyA]; pvz_unfold ZA; reflexivity | solve_modk k ].
Tactic Notation "evalEk'" constr(ZA) constr(AG) tactic(k) :=
  L5K.norm_expr; eapply L5KA.zpolyA_val;
  [ eapply (L5K.zagree_lt _ _ _ _ _ AG); [apply (L5K.zagree_all _ _ _ ZA) | vm_compute; reflexivity] | cbn [L5KA.zpolyA]; pvz_unfold ZA; reflexivity | solve_modk k ].

Definition aligned (a m : Z) : Prop := a mod m = 0.
Definition srl_range (a c lo hi : Z) : Prop := lo <= a / c <= hi.

Local Ltac exactA H :=
  first [ exact H
        | lazymatch goal with
          | |- L5.u64_at _ _ ?a _ => lazymatch type of H with L5.u64_at _ _ ?b _ => replace a with b by (clear; lia) end
          | |- L5.u8_at _ _ ?a _ => lazymatch type of H with L5.u8_at _ _ ?b _ => replace a with b by (clear; lia) end
          | |- L5.u32_at _ _ ?a _ => lazymatch type of H with L5.u32_at _ _ ?b _ => replace a with b by (clear; lia) end
          | |- L5.writable _ _ ?a _ => lazymatch type of H with L5.writable _ _ ?b _ => replace a with b by (clear; lia) end
          | |- L5.defined _ ?a _ => lazymatch type of H with L5.defined _ ?b _ => replace a with b by (clear; lia) end
          | |- L5KA.zeros_at _ ?a _ => lazymatch type of H with L5KA.zeros_at _ ?b _ => replace a with b by (clear; lia) end
          end; exact H ].

Local Ltac den_tac := first [reflexivity | lia | idtac].

Local Ltac apc_norm :=
  repeat match goal with
  | |- context [APC.eadd ?a ?b] => let t := eval vm_compute in (APC.eadd a b) in change (APC.eadd a b) with t
  | |- context [APC.esub ?a ?b] => let t := eval vm_compute in (APC.esub a b) in change (APC.esub a b) with t
  | |- context [APC.escale ?c ?e] => let t := eval vm_compute in (APC.escale c e) in change (APC.escale c e) with t
  | |- context [APC.eaddz ?a ?z] => let t := eval vm_compute in (APC.eaddz a z) in change (APC.eaddz a z) with t
  end.

Local Ltac zp_norm := repeat (match goal with |- context [(?a <=? ?b) && (?c <? ?d)] => let r := eval vm_compute in ((a <=? b) && (c <? d)) in change ((a <=? b) && (c <? d)) with r end);
  repeat (match goal with |- context [2 ^ ?s] => let r := eval vm_compute in (2 ^ s) in change (2 ^ s) with r end); lazy beta iota zeta.
Local Ltac zp_mods := repeat match goal with |- context [(?x mod 18446744073709551616) / _] => rewrite (Z.mod_small x 18446744073709551616) by (zfacts; lia) end.
Local Ltac slotP ZA :=
  first [ assumption | reflexivity
        | (etransitivity; [eassumption|]; symmetry; eapply word_of_zpoly; [apply (L5K.zagree_all _ _ _ ZA) | cbn [L5KA.zpolyA]; pvz_unfold ZA; zp_norm; f_equal; zp_mods; first [reflexivity | clear; zfacts; lia | zfacts; lia]]) ].

Local Ltac wordP' ZA AG :=
  eapply word_of_zpoly; [ eapply (L5K.zagree_lt _ _ _ _ _ AG); [apply (L5K.zagree_all _ _ _ ZA) | vm_compute; reflexivity]
                        | cbn [L5KA.zpolyA]; pvz_unfold ZA; zp_norm; f_equal; zp_mods; first [reflexivity | clear; zfacts; lia | zfacts; lia] ].

Module PbsrM1eq := BndP_Eb_054S9.LibSegEb_bsrM1eq.
Definition KS_bsrM1eq : list nat := Eval vm_compute in (BG.kept_list 80 PbsrM1eq.regs0 PbsrM1eq.regs_out0).
Lemma KS_bsrM1eq_ok : BG.kept_ok 80 PbsrM1eq.regs0 PbsrM1eq.regs_out0 KS_bsrM1eq = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrM1eq_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 33%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 35%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 38%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 38%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 (V 38%nat) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 24) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 35%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) (V 33%nat) -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> L5.u64_at RSEGS M ((V 47%nat) + 32) (V 38%nat) ->
  L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450884) 0 -> L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450888) 248 -> 1 <= (V 33%nat) <= 16384 -> 1 <= (V 38%nat) <= 16384 ->
  0 <= ((V 33%nat) - (V 38%nat)) <= 16383 -> 4096 <= (V 35%nat) <= 140737488338944 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb92d0 M) (st fx' R' 0xb9628 M')
        /\ (forall x, In x KS_bsrM1eq -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 10) = Z_to_bv 64 ((V 36%nat) + 256)
        /\ getr R' (reg 12) = Z_to_bv 64 0
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) ((V 33%nat) - (V 38%nat))
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) ((V 35%nat) + (V 38%nat))
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 pvzI10 G2 G8 G9 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 K0 K1 K2 pvzI11 K4 K5 K6 pvzI12 K8 K9 K10 pvzI13 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI14 K23 K24 K25 K26 K27 K28 pvzI15 K30 K31 K32 K33 K34 K35 K36 K37 K38 K39 K40 K41 pvzI16 pvzI17 pvzI18 pvzI19.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV33l; move HV33l before pvzI2; pose proof (proj2 pvzI2) as HV33r; move HV33r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV34l; move HV34l before pvzI3; pose proof (proj2 pvzI3) as HV34r; move HV34r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV35l; move HV35l before pvzI4; pose proof (proj2 pvzI4) as HV35r; move HV35r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV36l; move HV36l before pvzI5; pose proof (proj2 pvzI5) as HV36r; move HV36r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV37l; move HV37l before pvzI6; pose proof (proj2 pvzI6) as HV37r; move HV37r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV38l; move HV38l before pvzI7; pose proof (proj2 pvzI7) as HV38r; move HV38r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV47l; move HV47l before pvzI8; pose proof (proj2 pvzI8) as HV47r; move HV47r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV48l; move HV48l before pvzI9; pose proof (proj2 pvzI9) as HV48r; move HV48r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as HV50l; move HV50l before pvzI10; pose proof (proj2 pvzI10) as HV50r; move HV50r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K3l; move K3l before pvzI11; pose proof (proj2 pvzI11) as K3r; move K3r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K7l; move K7l before pvzI12; pose proof (proj2 pvzI12) as K7r; move K7r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K11l; move K11l before pvzI13; pose proof (proj2 pvzI13) as K11r; move K11r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K22l; move K22l before pvzI14; pose proof (proj2 pvzI14) as K22r; move K22r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K29l; move K29l before pvzI15; pose proof (proj2 pvzI15) as K29r; move K29r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K42l; move K42l before pvzI16; pose proof (proj2 pvzI16) as K42r; move K42r before pvzI16; clear pvzI16. pose proof (proj1 pvzI17) as K43l; move K43l before pvzI17; pose proof (proj2 pvzI17) as K43r; move K43r before pvzI17; clear pvzI17. pose proof (proj1 pvzI18) as K44l; move K44l before pvzI18; pose proof (proj2 pvzI18) as K44r; move K44r before pvzI18; clear pvzI18. pose proof (proj1 pvzI19) as K45l; move K45l before pvzI19; pose proof (proj2 pvzI19) as K45r; move K45r before pvzI19; clear pvzI19.
  set (vz_2 := V 2%nat) in *. set (vz_33 := V 33%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_35 := V 35%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_38 := V 38%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 33%nat => Z_to_bv 64 vz_33 | 34%nat => Z_to_bv 64 vz_34 | 35%nat => Z_to_bv 64 vz_35 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 38%nat => Z_to_bv 64 vz_38 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 33%nat => vz_33 | 34%nat => vz_34 | 35%nat => vz_35 | 36%nat => vz_36 | 37%nat => vz_37 | 38%nat => vz_38 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrM1eq.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrM1eq.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrM1eq.kn0).
  { unfold know_ok, PbsrM1eq.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV35l HV35r K45l K45r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K44l K44r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV38l HV38r K43l K43r K44l K44r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K39]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K40]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K41]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K44l K44r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV38l HV38r K43l K43r K44l K44r) | exact (conj K43l K43r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K44l K44r HV38l HV38r K43l K43r) | exact (conj K44l K44r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV35l HV35r K45l K45r) | exact (conj K45l K45r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrM1eq.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrM1eq.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0. apply Hfr. unfold PbsrM1eq.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn0; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrM1eq.ps0) with 0xb9628 in Hms. change (SR.ps_regs PbsrM1eq.ps0) with (map (fun i => (i, nth i PbsrM1eq.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrM1eq.ps0) with PbsrM1eq.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrM1eq.regs0 PbsrM1eq.regs_out0 80 KS_bsrM1eq KS_bsrM1eq_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrM1eq.regs_out0 E' R' 10 Hregs) by (clear; lia). cbn [nth PbsrM1eq.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM1eq.regs_out0 E' R' 12 Hregs) by (clear; lia). cbn [nth PbsrM1eq.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 1); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV33l HV33r K42l K42r K44l K44r HV38l HV38r K43l K43r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV35l HV35r K45l K45r HV38l HV38r K43l K43r K44l K44r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia]. }
  eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia].
Qed.

Module PbsrM1ne := BndP_Eb_054S9.LibSegEb_bsrM1ne.
Definition KS_bsrM1ne : list nat := Eval vm_compute in (BG.kept_list 80 PbsrM1ne.regs0 PbsrM1ne.regs_out0).
Lemma KS_bsrM1ne_ok : BG.kept_ok 80 PbsrM1ne.regs0 PbsrM1ne.regs_out0 KS_bsrM1ne = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrM1ne_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 33%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 35%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 38%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 33%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 (V 38%nat) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 24) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 35%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) (V 33%nat) -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> L5.u64_at RSEGS M ((V 47%nat) + 32) (V 38%nat) ->
  L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450884) 0 -> L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450888) 248 -> 1 <= (V 33%nat) <= 16383 -> 2 <= (V 38%nat) <= 16384 ->
  1 <= (((-1) * (V 33%nat)) + (V 38%nat)) <= 16383 -> 4096 <= (V 35%nat) <= 140737488338944 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb92d0 M) (st fx' R' 0xb9944 M')
        /\ (forall x, In x KS_bsrM1ne -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 1) = Z_to_bv 64 758680
        /\ getr R' (reg 10) = Z_to_bv 64 (V 36%nat)
        /\ getr R' (reg 11) = Z_to_bv 64 (V 34%nat)
        /\ getr R' (reg 12) = Z_to_bv 64 16384
        /\ getr R' (reg 13) = Z_to_bv 64 16384
        /\ getr R' (reg 22) = Z_to_bv 64 ((V 36%nat) + 280)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) 0
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 pvzI10 G2 G8 G9 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 K0 K1 K2 pvzI11 K4 K5 K6 pvzI12 K8 K9 K10 pvzI13 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI14 K23 K24 K25 K26 K27 K28 pvzI15 K30 K31 K32 K33 K34 K35 K36 K37 K38 K39 K40 K41 pvzI16 pvzI17 pvzI18 pvzI19.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV33l; move HV33l before pvzI2; pose proof (proj2 pvzI2) as HV33r; move HV33r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV34l; move HV34l before pvzI3; pose proof (proj2 pvzI3) as HV34r; move HV34r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV35l; move HV35l before pvzI4; pose proof (proj2 pvzI4) as HV35r; move HV35r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV36l; move HV36l before pvzI5; pose proof (proj2 pvzI5) as HV36r; move HV36r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV37l; move HV37l before pvzI6; pose proof (proj2 pvzI6) as HV37r; move HV37r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV38l; move HV38l before pvzI7; pose proof (proj2 pvzI7) as HV38r; move HV38r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV47l; move HV47l before pvzI8; pose proof (proj2 pvzI8) as HV47r; move HV47r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV48l; move HV48l before pvzI9; pose proof (proj2 pvzI9) as HV48r; move HV48r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as HV50l; move HV50l before pvzI10; pose proof (proj2 pvzI10) as HV50r; move HV50r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K3l; move K3l before pvzI11; pose proof (proj2 pvzI11) as K3r; move K3r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K7l; move K7l before pvzI12; pose proof (proj2 pvzI12) as K7r; move K7r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K11l; move K11l before pvzI13; pose proof (proj2 pvzI13) as K11r; move K11r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K22l; move K22l before pvzI14; pose proof (proj2 pvzI14) as K22r; move K22r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K29l; move K29l before pvzI15; pose proof (proj2 pvzI15) as K29r; move K29r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K42l; move K42l before pvzI16; pose proof (proj2 pvzI16) as K42r; move K42r before pvzI16; clear pvzI16. pose proof (proj1 pvzI17) as K43l; move K43l before pvzI17; pose proof (proj2 pvzI17) as K43r; move K43r before pvzI17; clear pvzI17. pose proof (proj1 pvzI18) as K44l; move K44l before pvzI18; pose proof (proj2 pvzI18) as K44r; move K44r before pvzI18; clear pvzI18. pose proof (proj1 pvzI19) as K45l; move K45l before pvzI19; pose proof (proj2 pvzI19) as K45r; move K45r before pvzI19; clear pvzI19.
  set (vz_2 := V 2%nat) in *. set (vz_33 := V 33%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_35 := V 35%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_38 := V 38%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 33%nat => Z_to_bv 64 vz_33 | 34%nat => Z_to_bv 64 vz_34 | 35%nat => Z_to_bv 64 vz_35 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 38%nat => Z_to_bv 64 vz_38 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 33%nat => vz_33 | 34%nat => vz_34 | 35%nat => vz_35 | 36%nat => vz_36 | 37%nat => vz_37 | 38%nat => vz_38 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrM1ne.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrM1ne.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrM1ne.kn0).
  { unfold know_ok, PbsrM1ne.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV35l HV35r K45l K45r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K44l K44r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV38l HV38r K43l K43r K44l K44r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K39]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K40]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K41]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K44l K44r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV38l HV38r K43l K43r K44l K44r) | exact (conj K43l K43r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K44l K44r HV38l HV38r K43l K43r) | exact (conj K44l K44r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV35l HV35r K45l K45r) | exact (conj K45l K45r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrM1ne.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrM1ne.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0. apply Hfr. unfold PbsrM1ne.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn0; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrM1ne.ps0) with 0xb9944 in Hms. change (SR.ps_regs PbsrM1ne.ps0) with (map (fun i => (i, nth i PbsrM1ne.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrM1ne.ps0) with PbsrM1ne.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrM1ne.regs0 PbsrM1ne.regs_out0 80 KS_bsrM1ne KS_bsrM1ne_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrM1ne.regs_out0 E' R' 1 Hregs) by (clear; lia). cbn [nth PbsrM1ne.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM1ne.regs_out0 E' R' 10 Hregs) by (clear; lia). cbn [nth PbsrM1ne.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM1ne.regs_out0 E' R' 11 Hregs) by (clear; lia). cbn [nth PbsrM1ne.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM1ne.regs_out0 E' R' 12 Hregs) by (clear; lia). cbn [nth PbsrM1ne.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM1ne.regs_out0 E' R' 13 Hregs) by (clear; lia). cbn [nth PbsrM1ne.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM1ne.regs_out0 E' R' 22 Hregs) by (clear; lia). cbn [nth PbsrM1ne.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 0); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia]. }
  eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia].
Qed.

Module PbsrF0 := BndP_Eb_054S9.LibSegEb_bsrF0.
Definition KS_bsrF0 : list nat := Eval vm_compute in (BG.kept_list 80 PbsrF0.regs0 PbsrF0.regs_out0).
Lemma KS_bsrF0_ok : BG.kept_ok 80 PbsrF0.regs0 PbsrF0.regs_out0 KS_bsrF0 = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrF0_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 39%nat) < 2 ^ 64 -> 0 <= (V 40%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 10) = Z_to_bv 64 0 -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 39%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) 0 -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> L5.u64_at RSEGS M ((V 47%nat) + 32) ((V 40%nat) + (V 39%nat)) ->
  L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450884) 0 -> L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450888) 248 -> 0 <= (V 39%nat) <= 16383 -> 1 <= (V 40%nat) <= 16384 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb9398 M) (st fx' R' 0xb9628 M')
        /\ (forall x, In x KS_bsrF0 -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 11) = Z_to_bv 64 0
        /\ getr R' (reg 22) = Z_to_bv 64 (V 39%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) 0
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384
        /\ L5.defined M' ((V 36%nat) + 256) 8
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) (V 34%nat)).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 G2 G8 G9 G10 G18 G19 G20 G21 G22 G23 G25 G26 G27 K0 K1 K2 pvzI10 K4 K5 K6 pvzI11 K8 K9 K10 pvzI12 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI13 K23 K24 K25 K26 K27 K28 pvzI14 K30 K31 K32 K33 K34 K35 K36 K37 K38 K39 K40 K41 pvzI15 pvzI16.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV34l; move HV34l before pvzI2; pose proof (proj2 pvzI2) as HV34r; move HV34r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV36l; move HV36l before pvzI3; pose proof (proj2 pvzI3) as HV36r; move HV36r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV37l; move HV37l before pvzI4; pose proof (proj2 pvzI4) as HV37r; move HV37r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV39l; move HV39l before pvzI5; pose proof (proj2 pvzI5) as HV39r; move HV39r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV40l; move HV40l before pvzI6; pose proof (proj2 pvzI6) as HV40r; move HV40r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV47l; move HV47l before pvzI7; pose proof (proj2 pvzI7) as HV47r; move HV47r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV48l; move HV48l before pvzI8; pose proof (proj2 pvzI8) as HV48r; move HV48r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV50l; move HV50l before pvzI9; pose proof (proj2 pvzI9) as HV50r; move HV50r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as K3l; move K3l before pvzI10; pose proof (proj2 pvzI10) as K3r; move K3r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K7l; move K7l before pvzI11; pose proof (proj2 pvzI11) as K7r; move K7r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K11l; move K11l before pvzI12; pose proof (proj2 pvzI12) as K11r; move K11r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K22l; move K22l before pvzI13; pose proof (proj2 pvzI13) as K22r; move K22r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K29l; move K29l before pvzI14; pose proof (proj2 pvzI14) as K29r; move K29r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K42l; move K42l before pvzI15; pose proof (proj2 pvzI15) as K42r; move K42r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K43l; move K43l before pvzI16; pose proof (proj2 pvzI16) as K43r; move K43r before pvzI16; clear pvzI16.
  set (vz_2 := V 2%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_39 := V 39%nat) in *. set (vz_40 := V 40%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 34%nat => Z_to_bv 64 vz_34 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 39%nat => Z_to_bv 64 vz_39 | 40%nat => Z_to_bv 64 vz_40 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 34%nat => vz_34 | 36%nat => vz_36 | 37%nat => vz_37 | 39%nat => vz_39 | 40%nat => vz_40 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrF0.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrF0.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrF0.kn0).
  { unfold know_ok, PbsrF0.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV39l HV39r K42l K42r HV40l HV40r K43l K43r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K39]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K40]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K41]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV39l HV39r K42l K42r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV40l HV40r K43l K43r) | exact (conj K43l K43r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrF0.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrF0.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0. apply Hfr. unfold PbsrF0.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn0; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrF0.ps0) with 0xb9628 in Hms. change (SR.ps_regs PbsrF0.ps0) with (map (fun i => (i, nth i PbsrF0.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrF0.ps0) with PbsrF0.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrF0.regs0 PbsrF0.regs_out0 80 KS_bsrF0 KS_bsrF0_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrF0.regs_out0 E' R' 11 Hregs) by (clear; lia). cbn [nth PbsrF0.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrF0.regs_out0 E' R' 22 Hregs) by (clear; lia). cbn [nth PbsrF0.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 0); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 1); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia].
Qed.

Module PbsrFge := BndP_Eb_054S9.LibSegEb_bsrFge.
Definition KS_bsrFge : list nat := Eval vm_compute in (BG.kept_list 80 PbsrFge.regs0 PbsrFge.regs_out0).
Lemma KS_bsrFge_ok : BG.kept_ok 80 PbsrFge.regs0 PbsrFge.regs_out0 KS_bsrFge = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrFge_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 33%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 39%nat) < 2 ^ 64 -> 0 <= (V 40%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 10) = Z_to_bv 64 (V 33%nat) -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 39%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) 0 -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> L5.u64_at RSEGS M ((V 47%nat) + 32) ((V 40%nat) + (V 39%nat)) ->
  L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450884) 0 -> L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450888) 248 -> 1 <= (V 33%nat) <= 16384 -> 0 <= (V 39%nat) <= 16383 ->
  1 <= (V 40%nat) <= 16384 -> 0 <= (((-1) * (V 33%nat)) + (V 40%nat)) <= 16383 -> 4096 <= (V 34%nat) <= 140737488338944 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 47%nat) + 64) <= bv_unsigned a < ((V 47%nat) + 64) + 8) -> ~ (((((V 47%nat) / 8) + 2147450880) + 8) <= bv_unsigned a < ((((V 47%nat) / 8) + 2147450880) + 8) + 1) -> ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 47%nat) + 64) <= i < ((V 47%nat) + 64) + 8) -> ~ (((((V 47%nat) / 8) + 2147450880) + 8) <= i < ((((V 47%nat) / 8) + 2147450880) + 8) + 1) -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb9398 M) (st fx' R' 0x78e40 M')
        /\ (forall x, In x KS_bsrFge -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 1) = Z_to_bv 64 758808
        /\ getr R' (reg 10) = Z_to_bv 64 ((V 37%nat) + (V 39%nat))
        /\ getr R' (reg 11) = Z_to_bv 64 (V 34%nat)
        /\ getr R' (reg 12) = Z_to_bv 64 (V 33%nat)
        /\ getr R' (reg 24) = Z_to_bv 64 (V 33%nat)
        /\ L5.u8_at RSEGS M' (((V 47%nat) / 8) + 2147450888) 248
        /\ L5.u64_at RSEGS M' ((V 47%nat) + 64) (V 40%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) (V 33%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384
        /\ L5.defined M' ((V 36%nat) + 256) 8
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) (V 34%nat)
        /\ L5.defined M' (V 47%nat) 64
        /\ L5.defined M' ((V 47%nat) + 72) 56).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 pvzI10 G2 G8 G9 G10 G18 G19 G20 G21 G22 G23 G25 G26 G27 K0 K1 K2 pvzI11 K4 K5 K6 pvzI12 K8 K9 K10 pvzI13 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI14 K23 K24 K25 K26 K27 K28 pvzI15 K30 K31 K32 K33 K34 K35 K36 K37 K38 K39 K40 K41 pvzI16 pvzI17 pvzI18 pvzI19 pvzI20.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV33l; move HV33l before pvzI2; pose proof (proj2 pvzI2) as HV33r; move HV33r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV34l; move HV34l before pvzI3; pose proof (proj2 pvzI3) as HV34r; move HV34r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV36l; move HV36l before pvzI4; pose proof (proj2 pvzI4) as HV36r; move HV36r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV37l; move HV37l before pvzI5; pose proof (proj2 pvzI5) as HV37r; move HV37r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV39l; move HV39l before pvzI6; pose proof (proj2 pvzI6) as HV39r; move HV39r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV40l; move HV40l before pvzI7; pose proof (proj2 pvzI7) as HV40r; move HV40r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV47l; move HV47l before pvzI8; pose proof (proj2 pvzI8) as HV47r; move HV47r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV48l; move HV48l before pvzI9; pose proof (proj2 pvzI9) as HV48r; move HV48r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as HV50l; move HV50l before pvzI10; pose proof (proj2 pvzI10) as HV50r; move HV50r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K3l; move K3l before pvzI11; pose proof (proj2 pvzI11) as K3r; move K3r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K7l; move K7l before pvzI12; pose proof (proj2 pvzI12) as K7r; move K7r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K11l; move K11l before pvzI13; pose proof (proj2 pvzI13) as K11r; move K11r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K22l; move K22l before pvzI14; pose proof (proj2 pvzI14) as K22r; move K22r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K29l; move K29l before pvzI15; pose proof (proj2 pvzI15) as K29r; move K29r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K42l; move K42l before pvzI16; pose proof (proj2 pvzI16) as K42r; move K42r before pvzI16; clear pvzI16. pose proof (proj1 pvzI17) as K43l; move K43l before pvzI17; pose proof (proj2 pvzI17) as K43r; move K43r before pvzI17; clear pvzI17. pose proof (proj1 pvzI18) as K44l; move K44l before pvzI18; pose proof (proj2 pvzI18) as K44r; move K44r before pvzI18; clear pvzI18. pose proof (proj1 pvzI19) as K45l; move K45l before pvzI19; pose proof (proj2 pvzI19) as K45r; move K45r before pvzI19; clear pvzI19. pose proof (proj1 pvzI20) as K46l; move K46l before pvzI20; pose proof (proj2 pvzI20) as K46r; move K46r before pvzI20; clear pvzI20.
  set (vz_2 := V 2%nat) in *. set (vz_33 := V 33%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_39 := V 39%nat) in *. set (vz_40 := V 40%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 33%nat => Z_to_bv 64 vz_33 | 34%nat => Z_to_bv 64 vz_34 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 39%nat => Z_to_bv 64 vz_39 | 40%nat => Z_to_bv 64 vz_40 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 33%nat => vz_33 | 34%nat => vz_34 | 36%nat => vz_36 | 37%nat => vz_37 | 39%nat => vz_39 | 40%nat => vz_40 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrFge.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrFge.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrFge.kn0).
  { unfold know_ok, PbsrFge.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r K46l K46r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r K46l K46r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV39l HV39r K43l K43r HV40l HV40r K44l K44r K45l K45r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K39]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K40]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K41]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV39l HV39r K43l K43r) | exact (conj K43l K43r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | exact (conj K44l K44r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r HV40l HV40r K44l K44r) | exact (conj K45l K45r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV34l HV34r K46l K46r) | exact (conj K46l K46r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrFge.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrFge.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_47 + 64) <= bv_unsigned a < (vz_47 + 64) + 8) -> ~ ((((vz_47 / 8) + 2147450880) + 8) <= bv_unsigned a < (((vz_47 / 8) + 2147450880) + 8) + 1) -> ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0 Hn1 Hn2. apply Hfr. unfold PbsrFge.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38 Hn0; lia |].
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38 Hn1; lia |].
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn2; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0 Hn1 Hn2. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrFge.ps0) with 0x78e40 in Hms. change (SR.ps_regs PbsrFge.ps0) with (map (fun i => (i, nth i PbsrFge.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrFge.ps0) with PbsrFge.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrFge.regs0 PbsrFge.regs_out0 80 KS_bsrFge KS_bsrFge_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrFge.regs_out0 E' R' 1 Hregs) by (clear; lia). cbn [nth PbsrFge.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFge.regs_out0 E' R' 10 Hregs) by (clear; lia). cbn [nth PbsrFge.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFge.regs_out0 E' R' 11 Hregs) by (clear; lia). cbn [nth PbsrFge.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFge.regs_out0 E' R' 12 Hregs) by (clear; lia). cbn [nth PbsrFge.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFge.regs_out0 E' R' 24 Hregs) by (clear; lia). cbn [nth PbsrFge.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u8_of_KWord1ma; [apply Hcells; apply (nth_error_In _ 0); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear; lia | vm_compute; reflexivity]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 1); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r K46l K46r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 5); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 6); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r K46l K46r) | clear; lia]. }
  split. { eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 7); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 8); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear; lia].
Qed.

Module PbsrFlt := BndP_Eb_054S9.LibSegEb_bsrFlt.
Definition KS_bsrFlt : list nat := Eval vm_compute in (BG.kept_list 80 PbsrFlt.regs0 PbsrFlt.regs_out0).
Lemma KS_bsrFlt_ok : BG.kept_ok 80 PbsrFlt.regs0 PbsrFlt.regs_out0 KS_bsrFlt = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrFlt_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 33%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 39%nat) < 2 ^ 64 -> 0 <= (V 40%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 10) = Z_to_bv 64 (V 33%nat) -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 39%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) 0 -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> L5.u64_at RSEGS M ((V 47%nat) + 32) ((V 40%nat) + (V 39%nat)) ->
  L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450884) 0 -> L5.u8_at RSEGS M (((V 47%nat) / 8) + 2147450888) 248 -> 2 <= (V 33%nat) <= 16384 -> 0 <= (V 39%nat) <= 16383 ->
  1 <= (V 40%nat) <= 16383 -> 1 <= ((V 33%nat) - (V 40%nat)) <= 16383 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 47%nat) + 64) <= bv_unsigned a < ((V 47%nat) + 64) + 8) -> ~ (((((V 47%nat) / 8) + 2147450880) + 8) <= bv_unsigned a < ((((V 47%nat) / 8) + 2147450880) + 8) + 1) -> ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 47%nat) + 64) <= i < ((V 47%nat) + 64) + 8) -> ~ (((((V 47%nat) / 8) + 2147450880) + 8) <= i < ((((V 47%nat) / 8) + 2147450880) + 8) + 1) -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb9398 M) (st fx' R' 0xb93c8 M')
        /\ (forall x, In x KS_bsrFlt -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 11) = Z_to_bv 64 ((V 47%nat) + 64)
        /\ getr R' (reg 12) = Z_to_bv 64 (V 40%nat)
        /\ L5.u64_at RSEGS M' ((V 47%nat) + 64) (V 40%nat)
        /\ L5.u8_at RSEGS M' (((V 47%nat) / 8) + 2147450888) 0
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) (V 33%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384
        /\ L5.defined M' ((V 36%nat) + 256) 8
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) (V 34%nat)
        /\ L5.defined M' (V 47%nat) 64
        /\ L5.defined M' ((V 47%nat) + 72) 56).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 pvzI10 G2 G8 G9 G10 G18 G19 G20 G21 G22 G23 G25 G26 G27 K0 K1 K2 pvzI11 K4 K5 K6 pvzI12 K8 K9 K10 pvzI13 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI14 K23 K24 K25 K26 K27 K28 pvzI15 K30 K31 K32 K33 K34 K35 K36 K37 K38 K39 K40 K41 pvzI16 pvzI17 pvzI18 pvzI19.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV33l; move HV33l before pvzI2; pose proof (proj2 pvzI2) as HV33r; move HV33r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV34l; move HV34l before pvzI3; pose proof (proj2 pvzI3) as HV34r; move HV34r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV36l; move HV36l before pvzI4; pose proof (proj2 pvzI4) as HV36r; move HV36r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV37l; move HV37l before pvzI5; pose proof (proj2 pvzI5) as HV37r; move HV37r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV39l; move HV39l before pvzI6; pose proof (proj2 pvzI6) as HV39r; move HV39r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV40l; move HV40l before pvzI7; pose proof (proj2 pvzI7) as HV40r; move HV40r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV47l; move HV47l before pvzI8; pose proof (proj2 pvzI8) as HV47r; move HV47r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV48l; move HV48l before pvzI9; pose proof (proj2 pvzI9) as HV48r; move HV48r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as HV50l; move HV50l before pvzI10; pose proof (proj2 pvzI10) as HV50r; move HV50r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K3l; move K3l before pvzI11; pose proof (proj2 pvzI11) as K3r; move K3r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K7l; move K7l before pvzI12; pose proof (proj2 pvzI12) as K7r; move K7r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K11l; move K11l before pvzI13; pose proof (proj2 pvzI13) as K11r; move K11r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K22l; move K22l before pvzI14; pose proof (proj2 pvzI14) as K22r; move K22r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K29l; move K29l before pvzI15; pose proof (proj2 pvzI15) as K29r; move K29r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K42l; move K42l before pvzI16; pose proof (proj2 pvzI16) as K42r; move K42r before pvzI16; clear pvzI16. pose proof (proj1 pvzI17) as K43l; move K43l before pvzI17; pose proof (proj2 pvzI17) as K43r; move K43r before pvzI17; clear pvzI17. pose proof (proj1 pvzI18) as K44l; move K44l before pvzI18; pose proof (proj2 pvzI18) as K44r; move K44r before pvzI18; clear pvzI18. pose proof (proj1 pvzI19) as K45l; move K45l before pvzI19; pose proof (proj2 pvzI19) as K45r; move K45r before pvzI19; clear pvzI19.
  set (vz_2 := V 2%nat) in *. set (vz_33 := V 33%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_39 := V 39%nat) in *. set (vz_40 := V 40%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 33%nat => Z_to_bv 64 vz_33 | 34%nat => Z_to_bv 64 vz_34 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 39%nat => Z_to_bv 64 vz_39 | 40%nat => Z_to_bv 64 vz_40 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 33%nat => vz_33 | 34%nat => vz_34 | 36%nat => vz_36 | 37%nat => vz_37 | 39%nat => vz_39 | 40%nat => vz_40 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrFlt.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrFlt.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrFlt.kn0).
  { unfold know_ok, PbsrFlt.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV39l HV39r K43l K43r HV40l HV40r K44l K44r K45l K45r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K39]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K40]. }
    apply Forall_cons. { eapply L5K.kentry_KWord1; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | byte_tac ltac:(clear) | exactA K41]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV39l HV39r K43l K43r) | exact (conj K43l K43r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | exact (conj K44l K44r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r HV40l HV40r K44l K44r) | exact (conj K45l K45r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrFlt.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrFlt.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_47 + 64) <= bv_unsigned a < (vz_47 + 64) + 8) -> ~ ((((vz_47 / 8) + 2147450880) + 8) <= bv_unsigned a < (((vz_47 / 8) + 2147450880) + 8) + 1) -> ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0 Hn1 Hn2. apply Hfr. unfold PbsrFlt.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38 Hn0; lia |].
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38 Hn1; lia |].
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn2; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0 Hn1 Hn2. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrFlt.ps0) with 0xb93c8 in Hms. change (SR.ps_regs PbsrFlt.ps0) with (map (fun i => (i, nth i PbsrFlt.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrFlt.ps0) with PbsrFlt.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrFlt.regs0 PbsrFlt.regs_out0 80 KS_bsrFlt KS_bsrFlt_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrFlt.regs_out0 E' R' 11 Hregs) by (clear; lia). cbn [nth PbsrFlt.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFlt.regs_out0 E' R' 12 Hregs) by (clear; lia). cbn [nth PbsrFlt.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 0); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | clear; lia]. }
  split. { eapply u8_of_KWord1a; [apply Hcells; apply (nth_error_In _ 1); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | byte_tac ltac:(clear) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 5); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 6); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r) | clear; lia]. }
  split. { eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 7); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 8); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear; lia].
Qed.

Module PbsrFlt2 := BndP_Eb_054S9.LibSegEb_bsrFlt2.
Definition KS_bsrFlt2 : list nat := Eval vm_compute in (BG.kept_list 80 PbsrFlt2.regs0 PbsrFlt2.regs_out0).
Lemma KS_bsrFlt2_ok : BG.kept_ok 80 PbsrFlt2.regs0 PbsrFlt2.regs_out0 KS_bsrFlt2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrFlt2_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 33%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 39%nat) < 2 ^ 64 -> 0 <= (V 40%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 10) = Z_to_bv 64 (V 33%nat) -> getr R (reg 11) = Z_to_bv 64 ((V 47%nat) + 64) -> getr R (reg 12) = Z_to_bv 64 (V 40%nat) -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 39%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) (V 33%nat) -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> L5.u64_at RSEGS M ((V 47%nat) + 32) ((V 40%nat) + (V 39%nat)) ->
  L5.u64_at RSEGS M ((V 47%nat) + 64) (V 40%nat) -> L5KA.zeros_at M ((((V 47%nat) + 64) / 8) + 2147450880) 1 -> 2 <= (V 33%nat) <= 16384 -> 0 <= (V 39%nat) <= 16383 ->
  1 <= (V 40%nat) <= 16383 -> 1 <= ((V 33%nat) - (V 40%nat)) <= 16383 -> 4096 <= (V 34%nat) <= 140737488338944 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 47%nat) + 64) <= bv_unsigned a < ((V 47%nat) + 64) + 8) -> ~ (((((V 47%nat) / 8) + 2147450880) + 8) <= bv_unsigned a < ((((V 47%nat) / 8) + 2147450880) + 8) + 1) -> ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 47%nat) + 64) <= i < ((V 47%nat) + 64) + 8) -> ~ (((((V 47%nat) / 8) + 2147450880) + 8) <= i < ((((V 47%nat) / 8) + 2147450880) + 8) + 1) -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb93c8 M) (st fx' R' 0x78e40 M')
        /\ (forall x, In x KS_bsrFlt2 -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 1) = Z_to_bv 64 758808
        /\ getr R' (reg 10) = Z_to_bv 64 ((V 37%nat) + (V 39%nat))
        /\ getr R' (reg 11) = Z_to_bv 64 (V 34%nat)
        /\ getr R' (reg 24) = Z_to_bv 64 (V 40%nat)
        /\ L5.u8_at RSEGS M' (((V 47%nat) / 8) + 2147450888) 248
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384
        /\ L5.defined M' ((V 36%nat) + 256) 8
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) (V 33%nat)
        /\ L5.u64_at RSEGS M' ((V 47%nat) + 64) (V 40%nat)
        /\ L5KA.zeros_at M' (((V 47%nat) / 8) + 2147450889) ((((-1) * ((V 47%nat) / 8)) + (((V 47%nat) + 64) / 8)) - 8)).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 pvzI10 G2 G8 G9 G10 G11 G12 G18 G19 G20 G21 G22 G23 G25 G26 G27 K0 K1 K2 pvzI11 K4 K5 K6 pvzI12 K8 K9 K10 pvzI13 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI14 K23 K24 K25 K26 K27 K28 pvzI15 K30 K31 K32 K33 K34 K35 K36 K37 K38 K39 K40 K41 pvzI16 pvzI17 pvzI18 pvzI19 pvzI20.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV33l; move HV33l before pvzI2; pose proof (proj2 pvzI2) as HV33r; move HV33r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV34l; move HV34l before pvzI3; pose proof (proj2 pvzI3) as HV34r; move HV34r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV36l; move HV36l before pvzI4; pose proof (proj2 pvzI4) as HV36r; move HV36r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV37l; move HV37l before pvzI5; pose proof (proj2 pvzI5) as HV37r; move HV37r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV39l; move HV39l before pvzI6; pose proof (proj2 pvzI6) as HV39r; move HV39r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV40l; move HV40l before pvzI7; pose proof (proj2 pvzI7) as HV40r; move HV40r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV47l; move HV47l before pvzI8; pose proof (proj2 pvzI8) as HV47r; move HV47r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV48l; move HV48l before pvzI9; pose proof (proj2 pvzI9) as HV48r; move HV48r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as HV50l; move HV50l before pvzI10; pose proof (proj2 pvzI10) as HV50r; move HV50r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K3l; move K3l before pvzI11; pose proof (proj2 pvzI11) as K3r; move K3r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K7l; move K7l before pvzI12; pose proof (proj2 pvzI12) as K7r; move K7r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K11l; move K11l before pvzI13; pose proof (proj2 pvzI13) as K11r; move K11r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K22l; move K22l before pvzI14; pose proof (proj2 pvzI14) as K22r; move K22r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K29l; move K29l before pvzI15; pose proof (proj2 pvzI15) as K29r; move K29r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K42l; move K42l before pvzI16; pose proof (proj2 pvzI16) as K42r; move K42r before pvzI16; clear pvzI16. pose proof (proj1 pvzI17) as K43l; move K43l before pvzI17; pose proof (proj2 pvzI17) as K43r; move K43r before pvzI17; clear pvzI17. pose proof (proj1 pvzI18) as K44l; move K44l before pvzI18; pose proof (proj2 pvzI18) as K44r; move K44r before pvzI18; clear pvzI18. pose proof (proj1 pvzI19) as K45l; move K45l before pvzI19; pose proof (proj2 pvzI19) as K45r; move K45r before pvzI19; clear pvzI19. pose proof (proj1 pvzI20) as K46l; move K46l before pvzI20; pose proof (proj2 pvzI20) as K46r; move K46r before pvzI20; clear pvzI20.
  set (vz_2 := V 2%nat) in *. set (vz_33 := V 33%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_39 := V 39%nat) in *. set (vz_40 := V 40%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 33%nat => Z_to_bv 64 vz_33 | 34%nat => Z_to_bv 64 vz_34 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 39%nat => Z_to_bv 64 vz_39 | 40%nat => Z_to_bv 64 vz_40 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 33%nat => vz_33 | 34%nat => vz_34 | 36%nat => vz_36 | 37%nat => vz_37 | 39%nat => vz_39 | 40%nat => vz_40 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrFlt2.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrFlt2.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrFlt2.kn0).
  { unfold know_ok, PbsrFlt2.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r K46l K46r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r K46l K46r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV39l HV39r K43l K43r HV40l HV40r K44l K44r K45l K45r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K39]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K40]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K41]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV39l HV39r K43l K43r) | exact (conj K43l K43r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | exact (conj K44l K44r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K42l K42r K45l K45r HV40l HV40r K44l K44r) | exact (conj K45l K45r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV34l HV34r K46l K46r) | exact (conj K46l K46r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrFlt2.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrFlt2.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_47 + 64) <= bv_unsigned a < (vz_47 + 64) + 8) -> ~ ((((vz_47 / 8) + 2147450880) + 8) <= bv_unsigned a < (((vz_47 / 8) + 2147450880) + 8) + 1) -> ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0 Hn1 Hn2. apply Hfr. unfold PbsrFlt2.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38 Hn0; lia |].
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38 Hn1; lia |].
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn2; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0 Hn1 Hn2. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrFlt2.ps0) with 0x78e40 in Hms. change (SR.ps_regs PbsrFlt2.ps0) with (map (fun i => (i, nth i PbsrFlt2.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrFlt2.ps0) with PbsrFlt2.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrFlt2.regs0 PbsrFlt2.regs_out0 80 KS_bsrFlt2 KS_bsrFlt2_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrFlt2.regs_out0 E' R' 1 Hregs) by (clear; lia). cbn [nth PbsrFlt2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFlt2.regs_out0 E' R' 10 Hregs) by (clear; lia). cbn [nth PbsrFlt2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFlt2.regs_out0 E' R' 11 Hregs) by (clear; lia). cbn [nth PbsrFlt2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrFlt2.regs_out0 E' R' 24 Hregs) by (clear; lia). cbn [nth PbsrFlt2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u8_of_KWord1ma; [apply Hcells; apply (nth_error_In _ 0); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear) | clear; lia | vm_compute; reflexivity]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 1); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r K46l K46r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply defined_of_KUnka; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r K46l K46r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 5); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV33l HV33r K42l K42r K45l K45r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 6); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear - HV40l HV40r K44l K44r K45l K45r) | clear; lia]. }
  eapply zeros_of_KZeroa; [apply Hcells; apply (nth_error_In _ 7); reflexivity | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk' ZA Hag ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia].
Qed.

Module PbsrM2 := BndP_Eb_054S9.LibSegEb_bsrM2.
Definition KS_bsrM2 : list nat := Eval vm_compute in (BG.kept_list 80 PbsrM2.regs0 PbsrM2.regs_out0).
Lemma KS_bsrM2_ok : BG.kept_ok 80 PbsrM2.regs0 PbsrM2.regs_out0 KS_bsrM2 = true. Proof. vm_compute. reflexivity. Qed.
Lemma bsrM2_conc fx R M (V : nat -> Z) :
  0 <= (V 2%nat) < 2 ^ 64 -> 0 <= (V 33%nat) < 2 ^ 64 -> 0 <= (V 34%nat) < 2 ^ 64 -> 0 <= (V 36%nat) < 2 ^ 64 -> 0 <= (V 37%nat) < 2 ^ 64 -> 0 <= (V 39%nat) < 2 ^ 64 -> 0 <= (V 40%nat) < 2 ^ 64 -> 0 <= (V 47%nat) < 2 ^ 64 -> 0 <= (V 48%nat) < 2 ^ 64 -> 0 <= (V 50%nat) < 2 ^ 64 ->
  getr R (reg 2) = Z_to_bv 64 (V 50%nat) -> getr R (reg 8) = Z_to_bv 64 (V 2%nat) -> getr R (reg 9) = Z_to_bv 64 (V 50%nat) -> getr R (reg 18) = Z_to_bv 64 ((((V 36%nat) + 288) / 8) + 2147450880) -> getr R (reg 19) = Z_to_bv 64 (V 36%nat) -> getr R (reg 20) = Z_to_bv 64 (V 39%nat) -> getr R (reg 21) = Z_to_bv 64 ((((V 36%nat) + 280) / 8) + 2147450880) -> getr R (reg 22) = Z_to_bv 64 ((V 36%nat) + 280) -> getr R (reg 23) = Z_to_bv 64 ((V 36%nat) + 288) -> getr R (reg 24) = Z_to_bv 64 (V 40%nat) -> getr R (reg 25) = Z_to_bv 64 (((V 47%nat) / 8) + 2147450880) -> getr R (reg 26) = Z_to_bv 64 (V 47%nat) -> getr R (reg 27) = Z_to_bv 64 2147450880 ->
  L5.img_clear M 65536 1306624 -> L5.u64_at RSEGS M 1335544 2147450880 -> L5.u32_at RSEGS M 1335552 1 -> 140735332487168 <= (V 50%nat) <= 140737488355168 ->
  aligned (V 50%nat) 32 -> L5.writable RSEGS M (V 50%nat) 56 -> L5.u64_at RSEGS M ((V 50%nat) + 24) (V 37%nat) -> 4096 <= (V 37%nat) <= 140737488338944 ->
  L5.u64_at RSEGS M ((V 50%nat) + 8) ((V 47%nat) + 32) -> L5.u64_at RSEGS M ((V 50%nat) + 16) (V 47%nat) -> L5.u64_at RSEGS M ((V 50%nat) + 48) (V 47%nat) -> 6930432 <= (V 36%nat) <= 140737488355032 ->
  aligned (V 36%nat) 8 -> (2147446784 + 17592186048512 <= (V 36%nat) \/ (V 36%nat) + 296 <= 2147446784) -> L5KA.zeros_at M ((((V 36%nat) + 8) / 8) + 2147450880) 36 -> L5.writable RSEGS M (V 36%nat) 296 ->
  ((V 50%nat) + 56 <= (V 36%nat) \/ (V 36%nat) + 296 <= (V 50%nat)) -> L5.u64_at RSEGS M ((V 36%nat) + 264) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 272) 16384 -> L5.defined M ((V 36%nat) + 256) 8 ->
  L5.u64_at RSEGS M ((V 36%nat) + 280) (V 34%nat) -> L5.u64_at RSEGS M ((V 36%nat) + 288) (V 33%nat) -> 6930432 <= (V 47%nat) <= 140737488355200 -> aligned (V 47%nat) 32 ->
  L5.defined M (V 47%nat) 128 -> L5.writable RSEGS M (V 47%nat) 128 -> (2147446784 + 17592186048512 <= (V 47%nat) \/ (V 47%nat) + 128 <= 2147446784) -> L5.writable RSEGS M (((V 47%nat) / 8) + 2147450880) 16 ->
  L5.u64_at RSEGS M ((V 47%nat) + 120) (V 48%nat) -> 4096 <= (V 48%nat) <= 140737488355327 -> L5.writable RSEGS M (V 48%nat) 1 -> (2147446784 + 17592186048512 <= (V 48%nat) \/ (V 48%nat) + 1 <= 2147446784) ->
  ((V 47%nat) + 128 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 47%nat)) -> ((V 36%nat) + 296 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 36%nat)) -> ((V 36%nat) + 296 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 36%nat)) -> ((((V 36%nat) / 8) + 2147450880) + 37 <= (((V 47%nat) / 8) + 2147450880) \/ (((V 47%nat) / 8) + 2147450880) + 16 <= (((V 36%nat) / 8) + 2147450880)) ->
  ((V 50%nat) + 56 <= (V 47%nat) \/ (V 47%nat) + 128 <= (V 50%nat)) -> ((V 50%nat) + 56 <= (V 48%nat) \/ (V 48%nat) + 1 <= (V 50%nat)) -> ((V 47%nat) + 128 <= 65536 \/ 65536 + 1200196 <= (V 47%nat)) -> 1 <= (V 33%nat) <= 16384 ->
  0 <= (V 39%nat) <= 16383 -> 1 <= (V 40%nat) <= 16384 -> 0 <= ((V 33%nat) - (V 40%nat)) <= 16383 -> 4096 <= (V 34%nat) <= 140737488338944 ->
  exists fx' R' M', mem_grows M M'
    /\ (forall a : word, ~ (((V 36%nat) + 256) <= bv_unsigned a < ((V 36%nat) + 256) + 40) -> M' a = M a)
    /\ (forall i : Z, 0 <= i < 2 ^ 64 -> ~ (((V 36%nat) + 256) <= i < ((V 36%nat) + 256) + 40) -> M' (Z_to_bv 64 i) = M (Z_to_bv 64 i))
    /\ (msteps RSEGS (st fx R 0xb9418 M) (st fx' R' 0xb9628 M')
        /\ (forall x, In x KS_bsrM2 -> getr R' (reg x) = getr R (reg x))
        /\ getr R' (reg 10) = Z_to_bv 64 ((V 36%nat) + 256)
        /\ getr R' (reg 12) = Z_to_bv 64 0
        /\ getr R' (reg 22) = Z_to_bv 64 ((V 39%nat) + (V 40%nat))
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 288) ((V 33%nat) - (V 40%nat))
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 280) ((V 34%nat) + (V 40%nat))
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 264) (V 34%nat)
        /\ L5.u64_at RSEGS M' ((V 36%nat) + 272) 16384).
Proof.
  intros pvzI1 pvzI2 pvzI3 pvzI4 pvzI5 pvzI6 pvzI7 pvzI8 pvzI9 pvzI10 G2 G8 G9 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 K0 K1 K2 pvzI11 K4 K5 K6 pvzI12 K8 K9 K10 pvzI13 K12 K13 K14 K15 K16 K17 K18 K19 K20 K21 pvzI14 K23 K24 K25 K26 K27 K28 pvzI15 K30 K31 K32 K33 K34 K35 K36 K37 K38 pvzI16 pvzI17 pvzI18 pvzI19 pvzI20.
  pose proof (proj1 pvzI1) as HV2l; move HV2l before pvzI1; pose proof (proj2 pvzI1) as HV2r; move HV2r before pvzI1; clear pvzI1. pose proof (proj1 pvzI2) as HV33l; move HV33l before pvzI2; pose proof (proj2 pvzI2) as HV33r; move HV33r before pvzI2; clear pvzI2. pose proof (proj1 pvzI3) as HV34l; move HV34l before pvzI3; pose proof (proj2 pvzI3) as HV34r; move HV34r before pvzI3; clear pvzI3. pose proof (proj1 pvzI4) as HV36l; move HV36l before pvzI4; pose proof (proj2 pvzI4) as HV36r; move HV36r before pvzI4; clear pvzI4. pose proof (proj1 pvzI5) as HV37l; move HV37l before pvzI5; pose proof (proj2 pvzI5) as HV37r; move HV37r before pvzI5; clear pvzI5. pose proof (proj1 pvzI6) as HV39l; move HV39l before pvzI6; pose proof (proj2 pvzI6) as HV39r; move HV39r before pvzI6; clear pvzI6. pose proof (proj1 pvzI7) as HV40l; move HV40l before pvzI7; pose proof (proj2 pvzI7) as HV40r; move HV40r before pvzI7; clear pvzI7. pose proof (proj1 pvzI8) as HV47l; move HV47l before pvzI8; pose proof (proj2 pvzI8) as HV47r; move HV47r before pvzI8; clear pvzI8. pose proof (proj1 pvzI9) as HV48l; move HV48l before pvzI9; pose proof (proj2 pvzI9) as HV48r; move HV48r before pvzI9; clear pvzI9. pose proof (proj1 pvzI10) as HV50l; move HV50l before pvzI10; pose proof (proj2 pvzI10) as HV50r; move HV50r before pvzI10; clear pvzI10. pose proof (proj1 pvzI11) as K3l; move K3l before pvzI11; pose proof (proj2 pvzI11) as K3r; move K3r before pvzI11; clear pvzI11. pose proof (proj1 pvzI12) as K7l; move K7l before pvzI12; pose proof (proj2 pvzI12) as K7r; move K7r before pvzI12; clear pvzI12. pose proof (proj1 pvzI13) as K11l; move K11l before pvzI13; pose proof (proj2 pvzI13) as K11r; move K11r before pvzI13; clear pvzI13. pose proof (proj1 pvzI14) as K22l; move K22l before pvzI14; pose proof (proj2 pvzI14) as K22r; move K22r before pvzI14; clear pvzI14. pose proof (proj1 pvzI15) as K29l; move K29l before pvzI15; pose proof (proj2 pvzI15) as K29r; move K29r before pvzI15; clear pvzI15. pose proof (proj1 pvzI16) as K39l; move K39l before pvzI16; pose proof (proj2 pvzI16) as K39r; move K39r before pvzI16; clear pvzI16. pose proof (proj1 pvzI17) as K40l; move K40l before pvzI17; pose proof (proj2 pvzI17) as K40r; move K40r before pvzI17; clear pvzI17. pose proof (proj1 pvzI18) as K41l; move K41l before pvzI18; pose proof (proj2 pvzI18) as K41r; move K41r before pvzI18; clear pvzI18. pose proof (proj1 pvzI19) as K42l; move K42l before pvzI19; pose proof (proj2 pvzI19) as K42r; move K42r before pvzI19; clear pvzI19. pose proof (proj1 pvzI20) as K43l; move K43l before pvzI20; pose proof (proj2 pvzI20) as K43r; move K43r before pvzI20; clear pvzI20.
  set (vz_2 := V 2%nat) in *. set (vz_33 := V 33%nat) in *. set (vz_34 := V 34%nat) in *. set (vz_36 := V 36%nat) in *. set (vz_37 := V 37%nat) in *. set (vz_39 := V 39%nat) in *. set (vz_40 := V 40%nat) in *. set (vz_47 := V 47%nat) in *. set (vz_48 := V 48%nat) in *. set (vz_50 := V 50%nat) in *.
  set (E := Env (fun j : nat => match j with 2%nat => Z_to_bv 64 vz_2 | 33%nat => Z_to_bv 64 vz_33 | 34%nat => Z_to_bv 64 vz_34 | 36%nat => Z_to_bv 64 vz_36 | 37%nat => Z_to_bv 64 vz_37 | 39%nat => Z_to_bv 64 vz_39 | 40%nat => Z_to_bv 64 vz_40 | 47%nat => Z_to_bv 64 vz_47 | 48%nat => Z_to_bv 64 vz_48 | 50%nat => Z_to_bv 64 vz_50 | _ => getr R (reg j) end) (fun _ => [])).
  set (VzN := (fun j : nat => match j with 2%nat => vz_2 | 33%nat => vz_33 | 34%nat => vz_34 | 36%nat => vz_36 | 37%nat => vz_37 | 39%nat => vz_39 | 40%nat => vz_40 | 47%nat => vz_47 | 48%nat => vz_48 | 50%nat => vz_50 | _ => bv_unsigned (getr R (reg j)) end)).
  assert (ZA : forall j, bv_unsigned (ev E j) = VzN j).
  { unfold VzN. BigLinkZA.za_tac0 51%nat. }
  assert (HR: regs_ok E PbsrM2.regs0 R). { apply BG.regs_ok_of_slots. reflexivity. cbn [BG.slots tl PbsrM2.regs0 nth]. apc_norm. repeat split; slotP ZA. }
  assert (HK: know_ok RSEGS E M PbsrM2.kn0).
  { unfold know_ok, PbsrM2.kn0.
    apply Forall_cons. { eapply L5K.kentry_KImg; [clear; lia | clear; lia | exact K0]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K1]. }
    apply Forall_cons. { eapply L5K.kentry_KWord4; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | clear; lia | clear; lia | exactA K2]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | exact (conj K3l K3r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | clear; lia | exact K4]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K5]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K6]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV37l HV37r K7l K7r) | exact (conj K7l K7r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K8]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K9]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | clear - HV50l HV50r K3l K3r K16 K36 K37; lia | exactA K10]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | exact (conj K11l K11r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | clear; lia | exact K12]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K13; clear; intro; lia]. }
    apply Forall_cons. { eapply L5KA.kentry_KZero; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K14]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K15]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | generalize K16; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r K43l K43r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K17]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K18]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K19]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV34l HV34r K43l K43r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K20]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear - HV33l HV33r K39l K39r K42l K42r) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35; lia | exactA K21]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | exact (conj K22l K22r)]. }
    apply Forall_cons. { eapply L5K.kentry_KAlign; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | clear; lia | exact K23]. }
    apply Forall_cons. { eapply L5K.kentry_KUnk; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K24]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K25]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K26; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K27]. }
    apply Forall_cons. { eapply L5K.kentry_KWord8; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38; lia | exactA K28]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | exact (conj K29l K29r)]. }
    apply Forall_cons. { eapply L5K.kentry_KWr; [evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | clear - HV48l HV48r K29l K29r K31 K32 K34 K37; lia | exactA K30]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K31; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K32; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K33; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K34; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K35; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | generalize K36; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV50l HV50r K3l K3r K16 K36 K37) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear - HV48l HV48r K29l K29r K31 K32 K34 K37) | evalEk ZA ltac:(clear) | generalize K37; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KDisj; [evalEk ZA ltac:(clear - HV47l HV47r K22l K22r K26 K32 K33 K35 K36 K38) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | evalEk ZA ltac:(clear) | generalize K38; clear; intro; lia]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K39l K39r K42l K42r) | exact (conj K39l K39r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV39l HV39r K40l K40r) | exact (conj K40l K40r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV40l HV40r K41l K41r K42l K42r) | exact (conj K41l K41r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV33l HV33r K39l K39r K42l K42r HV40l HV40r K41l K41r) | exact (conj K42l K42r)]. }
    apply Forall_cons. { eapply L5K.kentry_KRange; [evalEk ZA ltac:(clear - HV34l HV34r K43l K43r) | exact (conj K43l K43r)]. }
    apply Forall_nil. }
  pvz_hg ltac:(idtac; destruct (PbsrM2.seg_sound_ax fx E R M HR HK ltac:(constructor)) as (fx' & E' & R' & M' & kk & ps & Hnth & Hag & Hms & Hregs & Hx0 & Hrok & Hfr & Hcells & Hgr)).
  change PbsrM2.NX0 with 80%nat in Hag.
  exists fx', R', M'. pvz_linconj. split. exact Hgr.
  assert (FRW: forall a : word, ~ ((vz_36 + 256) <= bv_unsigned a < (vz_36 + 256) + 40) -> M' a = M a).
  { intros a Hn0. apply Hfr. unfold PbsrM2.F0.
    eapply L5K.outside_cons_e; [evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35 Hn0; lia |].
    apply L5K.outside_nil_e. }
  split. exact FRW.
  split. { intros i Hi Hn0. apply FRW; rewrite ?BG.unsigned_lit by exact Hi; assumption. }
  apply L5K.nth_error_single in Hnth. subst ps.
  change (SR.ps_pc PbsrM2.ps0) with 0xb9628 in Hms. change (SR.ps_regs PbsrM2.ps0) with (map (fun i => (i, nth i PbsrM2.regs_out0 (ELit 0))) (seq 1 31)) in Hregs.
  change (SR.ps_cells PbsrM2.ps0) with PbsrM2.cells0 in Hcells.
  split. { exact Hms. }
  split. { intros j Hj. apply (BG.kept_regs E E' R R' PbsrM2.regs0 PbsrM2.regs_out0 80 KS_bsrM2 KS_bsrM2_ok HR Hag Hregs j Hj). }
  split. { rewrite (BG.out_reg PbsrM2.regs_out0 E' R' 10 Hregs) by (clear; lia). cbn [nth PbsrM2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM2.regs_out0 E' R' 12 Hregs) by (clear; lia). cbn [nth PbsrM2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { rewrite (BG.out_reg PbsrM2.regs_out0 E' R' 22 Hregs) by (clear; lia). cbn [nth PbsrM2.regs_out0]. first [reflexivity | wordP' ZA Hag]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 1); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV33l HV33r K39l K39r K42l K42r HV40l HV40r K41l K41r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 2); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r K43l K43r HV40l HV40r K41l K41r K42l K42r) | clear; lia]. }
  split. { eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 3); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear - HV34l HV34r K43l K43r) | clear; lia]. }
  eapply u64_of_KWord8a; [apply Hcells; apply (nth_error_In _ 4); reflexivity | evalEk' ZA Hag ltac:(clear - HV36l HV36r K11l K11r K13 K16 K33 K34 K35) | evalEk' ZA Hag ltac:(clear) | clear; lia].
Qed.

End PMBSRP2.
