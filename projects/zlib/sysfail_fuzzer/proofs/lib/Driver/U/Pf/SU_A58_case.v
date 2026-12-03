(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Definition d1_58U (d : DS) : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1).
Definition b0_58U (d : DS) : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d).
Definition b1_58U (d : DS) : Z :=
  if d_fe (d1_58U d) <=? d_pc (d1_58U d) then 0 else znth (d_prog (d1_58U d)) (d_pc (d1_58U d)).

Definition hn58U (d : DS) : Z :=
  match hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 (Z.to_N (b0_58U d) mod 16)%N K_GZ (d_h (d1_58U d)) with
  | None => 0
  | Some slot => h_n (nthN slot (d_h (d1_58U d)) h_empty)
  end.

Definition case58U_k0 (d : DS) : Prop := b1_58U d mod 3 = 0.
Definition case58U_k1 (d : DS) : Prop := b1_58U d mod 3 = 1 /\ hn58U d = 1.
Definition case58U_k3r (d : DS) : Prop := b1_58U d mod 3 = 1 /\ hn58U d <> 1.
Definition case58U_k3c (d : DS) : Prop := b1_58U d mod 3 = 2 /\ hn58U d = 2.
Definition case58U_k3w (d : DS) : Prop := b1_58U d mod 3 = 2 /\ hn58U d <> 2.

Lemma case58U_cover : forall d, case58U_k0 d \/ case58U_k1 d \/ case58U_k3r d \/ case58U_k3c d \/ case58U_k3w d.
Proof.
  intros d. unfold case58U_k0, case58U_k1, case58U_k3r, case58U_k3c, case58U_k3w.
  pose proof (Z.mod_pos_bound (b1_58U d) 3 ltac:(lia)) as B.
  destruct (Z.eq_dec (b1_58U d mod 3) 0) as [E0|E0]; [left; exact E0| right].
  destruct (Z.eq_dec (b1_58U d mod 3) 1) as [E1|E1].
  - destruct (Z.eq_dec (hn58U d) 1) as [H1|H1]; [left; split; assumption| right; left; split; assumption].
  - assert (E2 : b1_58U d mod 3 = 2) by lia. right; right.
    destruct (Z.eq_dec (hn58U d) 2) as [H2|H2]; [left; split; assumption| right; split; assumption].
Qed.
