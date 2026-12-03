(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.      
Import ListNotations.
Open Scope Z_scope.

 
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
