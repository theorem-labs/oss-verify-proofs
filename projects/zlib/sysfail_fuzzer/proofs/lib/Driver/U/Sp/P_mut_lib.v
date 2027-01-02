(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
Definition chb (v : vmc) (payload : list byte) : Z := if mv_pc v <? mv_frame_end v then zbyte_at payload (mv_pc v) else 0.
Definition chpc (v : vmc) : Z := if mv_pc v <? mv_frame_end v then mv_pc v + 1 else mv_pc v.
Lemma chb_range : forall v payload, 0 <= chb v payload < 256.
Proof. intros v payload. unfold chb. destruct (mv_pc v <? mv_frame_end v); [apply zbyte_at_range| lia]. Qed.

 
 
 
Definition hkd (e : Z * Z * Z) : Z := fst (fst e).
Definition hpp (e : Z * Z * Z) : Z := snd (fst e).
Definition hnn (e : Z * Z * Z) : Z := snd e.

Fixpoint mscan (k : nat) (i start kind : Z) (hs : list (Z * Z * Z)) : option Z :=
  match k with
  | O => None
  | S k' => let slot := (start + i) mod 16 in
            if hkd (nth (Z.to_nat slot) hs hzero) =? kind then Some slot else mscan k' (i + 1) start kind hs
  end.

Lemma mscan_range : forall k i start kind hs slot, mscan k i start kind hs = Some slot -> 0 <= slot < 16 /\ hkd (nth (Z.to_nat slot) hs hzero) = kind.
Proof.
  induction k as [|k IH]; intros i start kind hs slot H; cbn [mscan] in H; [discriminate|].
  destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((start + i) mod 16)) hs hzero)) kind) as [E|NE].
  - injection H as <-. split; [apply Z.mod_pos_bound; lia| exact E].
  - eapply IH. exact H.
Qed.

Lemma nth_error_nth' {A} : forall (l : list A) i d, (i < length l)%nat -> nth_error l i = Some (nth i l d).
Proof. intros l i d H. rewrite (nth_error_nth' l d H). reflexivity. Qed.

Lemma land_ones64' : forall x, Z.land x 18446744073709551615 = x mod 2^64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

Lemma land15_mod : forall x, 0 <= x -> Z.land x 15 = x mod 16.
Proof. intros x Hx. change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. Qed.

 
 
 
Lemma unsigned_lit8' : forall b, 0 <= b < 256 -> bv_unsigned (Z_to_bv 8 b) = b.
Proof. intros b H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8)%Z with 256. apply Z.mod_small. exact H. Qed.
Lemma fnv_step_mul' : forall h b, (Z_to_bv 64 (Z.lxor h b * 1099511628211) : word) = Z_to_bv 64 (DslBytes.fnv_step h b).
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. unfold DslBytes.fnv_prime. rewrite Z.mul_comm. symmetry. apply Z_to_bv_mod64. Qed.
Lemma fnv_step_range'' : forall h b, 0 <= DslBytes.fnv_step h b < 2^64.
Proof. intros h b. unfold DslBytes.fnv_step, DslBytes.m64. change DslBytes.ones64 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

 
Definition hput_frame (x20 x19 x18 x9 x8 x1 : word) : list cell := [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Lemma set_nth_split' {A} : forall (l : list A) i v, (i < length l)%nat -> set_nth i l v = firstn i l ++ v :: skipn (S i) l.
Proof.
  intros l. induction l as [|a l IH]; intros i v H; cbn in H; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. rewrite IH by lia. reflexivity.
Qed.
