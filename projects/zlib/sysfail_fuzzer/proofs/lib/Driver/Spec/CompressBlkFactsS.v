(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate CompressBlkFactsS to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/CompressBlk6u_1.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma pb_read4m : forall segs mem P n (t : arr) i a,
  cells segs mem P 4 2 n (arr_get t) -> 0 <= i < n -> a = P + 4 * i ->
  exists bs, rdn segs mem (zw a) 2 = Some bs /\ bytes_le_to_Z bs = pb t i.
Proof using .
  intros segs mem P n t i a Hc Hi ->. unfold pb.
  apply (cell_read_at segs mem (P + 4 * i) 2 (arr_get t i)); [exact (Hc i Hi) | reflexivity].
Qed.
Lemma wb_read1m : forall segs mem P n (d : arr) i a,
  cells segs mem P 1 1 n (arr_get d) -> 0 <= i < n -> a = P + i ->
  exists bs, rdn segs mem (zw a) 1 = Some bs /\ bytes_le_to_Z bs = wb d i.
Proof using .
  intros segs mem P n d i a Hc Hi ->. unfold wb.
  pose proof (Hc i Hi) as H. replace (P + 1 * i) with (P + i) in H by lia.
  apply (cell_read_at segs mem (P + i) 1 (arr_get d i)); [exact H | reflexivity].
Qed.
Lemma srl_eq : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (szwrap 32 (16 - bv))) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using .
  intros v value bv Hv -> Hbv. unfold zaluw. rewrite zw_srlw, u_zw. unfold Buf_size.
  rewrite (szwrap_small 32 (16 - bv)) by (change (2 ^ (32 - 1)) with 2147483648; lia).
  rewrite (Z.mod_small (16 - bv) 32) by lia.
  rewrite (Z.mod_small (wrap16 value) (2 ^ 32)) by (change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536 in Hv; lia).
  pose proof (Z.pow_pos_nonneg 2 (16 - bv) ltac:(lia) ltac:(lia)) as Hp.
  assert (Hq : 0 <= wrap16 value / 2 ^ (16 - bv) < 2 ^ 16).
  { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. nia. }
  rewrite (szwrap_small 32) by (change (2 ^ (32 - 1)) with 2147483648; change (2 ^ 16) with 65536 in Hq; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  rewrite (Z.mod_small _ (2 ^ 64)) by (change (2 ^ 64) with 18446744073709551616; change (2 ^ 16) with 65536 in Hq; lia).
  apply Z.mod_small. exact Hq.
Qed.
Lemma byte1_eq2 : forall e nb, e mod 2 ^ 16 = nb -> wrap8 ((e / 2 ^ 8) mod 2 ^ 8) = wrap8 (Z.shiftr (wrap16 nb) 8).
Proof using .
  intros e nb E. rewrite <- (byte1_eq e nb E). f_equal.
  rewrite <- (Z.mod_small ((e mod 2 ^ 16) / 2 ^ 8) (2 ^ 8)).
  2:{ pose proof (Z.mod_pos_bound e (2 ^ 16) ltac:(lia)) as B.
      split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 8 * 2 ^ 8) with (2 ^ 16). lia. }
  rewrite <- !Z.shiftr_div_pow2 by lia. rewrite <- !Z.land_ones by lia.
  rewrite !Z.shiftr_land, <- !Z.land_assoc. f_equal.
Qed.
Lemma szwrap16_mod : forall x, 0 <= x < 2 ^ 16 -> (szwrap 16 x) mod 2 ^ 16 = x.
Proof using . intros x Hx. rewrite (szwrap_eqm 16 x) by lia. apply Z.mod_small. exact Hx. Qed.
Lemma pb_mod16 : forall t i, (pb t i) mod 2 ^ 16 = (arr_get t i) mod 2 ^ 16.
Proof using . intros. unfold pb. apply Z.mod_mod. lia. Qed.
Lemma pb_wrap16 : forall t i, pb t i = wrap16 (arr_get t i).
Proof using . intros. unfold pb. rewrite wrap16_mod'. reflexivity. Qed.
Lemma pb_small : forall t i, 0 <= arr_get t i < 65536 -> pb t i = arr_get t i.
Proof using . intros t i H. unfold pb. apply Z.mod_small. exact H. Qed.
End FXG.
Ltac keep_mod_facts :=
  repeat match goal with H := _ : _ |- _ => clearbody H end;
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with
                          | Prop => lazymatch T with _ mod _ = 0 => fail | _ => clear H end
                          end
         end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Lemma srlw_not_zero : forall v bv, 0 <= v < 2 ^ 15 -> 0 <= bv <= 16 ->
  zaluw ALU_SRL v (Z.lxor bv (-1)) = 0.
Proof using .
  intros v bv Hv Hbv. unfold zaluw. rewrite zw_srlw, u_zw.
  rewrite Z.lxor_m1_r. unfold Z.lnot.
  replace (Z.pred (- bv) mod 32) with (31 - bv).
  2:{ replace (Z.pred (- bv)) with ((31 - bv) + (-1) * 32) by lia. rewrite Z.mod_add by lia. rewrite Z.mod_small; lia. }
  rewrite (Z.mod_small v (2 ^ 32)) by (change (2 ^ 32) with 4294967296; change (2 ^ 15) with 32768 in Hv; lia).
  rewrite Z.div_small; [reflexivity|].
  split; [lia|]. apply (Z.lt_le_trans _ (2 ^ 15)); [lia|]. apply Z.pow_le_mono_r; lia.
Qed.
Lemma srlw_not_zero_mod : forall v bv, 0 <= v mod 2 ^ 16 < 2 ^ 15 -> 0 <= bv <= 16 ->
  zaluw ALU_SRL (v mod 2 ^ 16) (Z.lxor bv (-1)) = 0.
Proof using . intros. apply srlw_not_zero; assumption. Qed.
Lemma srl_eq64 : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (16 - bv)) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using .
  intros v value bv Hv Ev Hbv. rewrite <- (srl_eq v value bv Hv Ev Hbv). unfold zaluw. rewrite !zw_srlw.
  rewrite (szwrap_small 32 (16 - bv)) by (change (2 ^ (32 - 1)) with 2147483648; lia). reflexivity.
Qed.
Lemma srl_eq64' : forall v value bv, 0 <= v < 2 ^ 16 -> v = wrap16 value -> 1 <= bv <= 16 ->
  (zaluw ALU_SRL v (0 - bv + 16)) mod 2 ^ 16 = Z.shiftr (wrap16 value) (Buf_size - bv).
Proof using . intros v value bv Hv Ev Hbv. replace (0 - bv + 16) with (16 - bv) by lia. apply srl_eq64; assumption. Qed.
End FXG.
Ltac tab_range :=
  lazymatch goal with
  | |- 0 <= wb _ _ < _ => apply wb_range
  | |- 0 <= pb _ _ < _ => apply pb_range
  | |- 0 <= arr_get length_code_a _ < _ => apply length_code_bound
  | |- 0 <= arr_get dist_code_a _ < _ => apply dist_code_bound
  | |- 0 <= arr_get extra_lbits_a _ < _ => apply extra_lbits_bound
  | |- 0 <= arr_get base_length_a _ < _ => apply base_length_bound
  | |- 0 <= arr_get extra_dbits_a _ < _ => apply extra_dbits_bound
  | |- 0 <= arr_get base_dist_a _ < _ => apply base_dist_bound
  end.
Ltac tab_bound :=
  lazymatch goal with
  | |- 0 <= arr_get ?tt ?i < _ =>
      first [ pose proof (length_code_bound i) | pose proof (dist_code_bound i)
            | pose proof (extra_lbits_bound i) | pose proof (base_length_bound i)
            | pose proof (extra_dbits_bound i) | pose proof (base_dist_bound i) ];
      lazymatch goal with H : 0 <= arr_get tt i < _ |- _ => lia end
  end.
Ltac cb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | wb ?d ?i =>
          match goal with H : cells sg m ?P 1 1%nat ?len (arr_get d) |- _ =>
            eapply (wb_read1m sg m P len d i a H); [lia | lia] end
      | arr_get length_code_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get length_code_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get length_code_a) i a _ H); [lia | tab_bound | lia | reflexivity] end
      | arr_get dist_code_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get dist_code_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get dist_code_a) i a _ H); [lia | tab_bound | lia | reflexivity] end
      | arr_get ?tt ?i =>
          match goal with H : cells sg m ?P 4 4%nat _ (arr_get tt) |- _ =>
            eapply (u32_read_at sg m P _ (arr_get tt) i a _ H); [lia | tab_bound | lia | reflexivity] end
      end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section Walk.
Variables (lfc ldl dfc ddl : arr).
Definition cbF (A : arr) (f : nat) (x : Z) : Z :=
  match f with
  | 0%nat => wb A x
  | 1%nat => pb lfc x | 2%nat => pb ldl x | 3%nat => pb dfc x | 4%nat => pb ddl x
  | 5%nat => arr_get length_code_a x | 6%nat => arr_get dist_code_a x
  | 7%nat => arr_get extra_lbits_a x | 8%nat => arr_get base_length_a x
  | 9%nat => arr_get extra_dbits_a x | _ => arr_get base_dist_a x
  end.
Definition FBc : list (nat * Z) :=
  [(0%nat, 256); (1%nat, 65536); (2%nat, 65536); (3%nat, 65536); (4%nat, 65536);
   (5%nat, 29); (6%nat, 30); (7%nat, 6); (8%nat, 259); (9%nat, 14); (10%nat, 24577)].
Definition VB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 2 ^ 32); (36%nat, 17);
   (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 256); (40%nat, 32768); (41%nat, 2 ^ 31 - 3);
   (42%nat, 2 ^ 31); (43%nat, 30); (44%nat, 2 ^ 63); (45%nat, 2 ^ 64); (46%nat, 512); (47%nat, 65536);
   (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 64); (52%nat, 2 ^ 64); (53%nat, 2 ^ 64);
   (54%nat, 2 ^ 64); (55%nat, 2 ^ 64); (56%nat, 2 ^ 64); (57%nat, 2 ^ 64); (58%nat, 2 ^ 64)].
End Walk.
End FXG.
