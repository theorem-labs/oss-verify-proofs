(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Strings.String.
From Stdlib Require Strings.Ascii.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Pf Require P_A13_line.
Import ListNotations.
Module PL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Unset Lia Cache.
Lemma hex_aux_lenV : forall k v acc, Datatypes.length (hex_aux k v acc) = (k + Datatypes.length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [Datatypes.length]. lia. Qed.
Lemma hex16_lenV : forall v, Datatypes.length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_lenV. reflexivity. Qed.
Lemma snap_line_lenA : forall (i : N) kd (nN : N) h (trb : bool),
  1 <= zlength (s "snap slot=" ++ udecN i ++ s " kind=" ++ sdecZ kd ++ s " ser=" ++ udecN nN ++ s "/" ++ hex16 h
                ++ (if trb then s " trunc" else []) ++ [10]) <= 239.
Proof.
  intros. pose proof (P_A13_line.udecZ_length (Z.of_N i)); pose proof (P_A13_line.sdecZ_length kd); pose proof (P_A13_line.udecZ_length (Z.of_N nN));
  pose proof (hex16_lenV h). unfold udecN.
  destruct trb; unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma snap_line_bytesA : forall (i : N) kd (nN : N) h (trb : bool),
  Forall (fun c => 0 <= c < 256) (s "snap slot=" ++ udecN i ++ s " kind=" ++ sdecZ kd ++ s " ser=" ++ udecN nN ++ s "/"
                                  ++ hex16 h ++ (if trb then s " trunc" else []) ++ [10]).
Proof.
  intros. destruct trb;
  repeat first [apply KitFacts.bytes_ok_app| apply bytes_ok_s| apply bytes_ok_udecZ
               | apply bytes_ok_sdecZ| apply bytes_ok_udecN| apply bytes_ok_hex16| apply bytes_ok_cons; [lia|]| apply bytes_ok_nil].
Qed.
Lemma snap_noser_lenA : forall (i : N) kd,
  1 <= zlength (s "snap slot=" ++ udecN i ++ s " kind=" ++ sdecZ kd ++ s " ser=-" ++ [10]) <= 239.
Proof.
  intros. pose proof (P_A13_line.udecZ_length (Z.of_N i)); pose proof (P_A13_line.sdecZ_length kd). unfold udecN.
  unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma snap_dg_lenA : forall dg st ok err skip last (live : N),
  1 <= zlength (s "snap digest=" ++ hex16 dg ++ s " steps=" ++ udecZ st ++ s " ok=" ++ udecZ ok ++ s " err=" ++ udecZ err
                ++ s " skip=" ++ udecZ skip ++ s " last=" ++ sdecZ last ++ s " live=" ++ udecN live ++ [10]) <= 239.
Proof.
  intros. pose proof (hex16_lenV dg); pose proof (P_A13_line.udecZ_length st); pose proof (P_A13_line.udecZ_length ok); pose proof (P_A13_line.udecZ_length err);
  pose proof (P_A13_line.udecZ_length skip); pose proof (P_A13_line.sdecZ_length last); pose proof (P_A13_line.udecZ_length (Z.of_N live)). unfold udecN.
  unfold zlength; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add];
    repeat (rewrite length_app; cbn [app DslBytes.s Datatypes.length String.length Ascii.N_of_ascii Nat.add]); lia.
Qed.
Lemma fpc_snapV : forall a b c e sx,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_slot)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_slot
    [PL.PA_i a; PL.PA_i b; PL.PA_lu c; PL.PA_lu e; PL.PA_s sx] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_snap_noserV : forall a b,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_slot_noser [PL.PA_i a; PL.PA_i b] = [].
Proof. intros. vm_compute. reflexivity. Qed.
Lemma fpc_snap_dgV : forall a b c e f g h,
  PL.fp_calls (Datatypes.length OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_digest)
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_fmts.FMT_snap_digest
    [PL.PA_lu a; PL.PA_lu b; PL.PA_lu c; PL.PA_lu e; PL.PA_lu f; PL.PA_i g; PL.PA_u h] = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma close : forall L (stream : list Z), DSL_SER_MAX L = 4194304%N ->
  let acc := firstn (Z.to_nat 4194304) stream in
  let t := (if zlength stream <=? 4194304 then 0 else 1) in
  sr_n (ser_close L stream) = N.of_nat (List.length acc)
  /\ sr_h (ser_close L stream) = ((Z.lxor (DslBytes.fnv64 acc) t * 1099511628211) mod 2^64)
  /\ sr_trunc (ser_close L stream) = negb (zlength stream <=? 4194304).
Proof.
  intros L stream EL. cbv zeta. unfold ser_close. rewrite EL.
  rewrite lsplitN_firstn_skipn. change 4194304%N with (Z.to_N 4194304). rewrite (Z_N_nat 4194304).
  assert (LS : List.length (@skipn DslBytes.byte (Z.to_nat 4194304) stream) = (List.length stream - Z.to_nat 4194304)%nat) by apply length_skipn.
  unfold zlength. cbv zeta.
  destruct (@skipn DslBytes.byte (Z.to_nat 4194304) stream) as [|b rest'] eqn:SK; cbn [List.length] in LS.
  - replace (Z.of_nat (List.length stream) <=? 4194304) with true by (symmetry; apply Z.leb_le; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold DslBytes.fnv_step. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
  - replace (Z.of_nat (List.length stream) <=? 4194304) with false by (symmetry; apply Z.leb_gt; lia). cbn [negb].
    split; [apply KitFacts.lengthN_length|]. split; [| reflexivity].
    unfold DslBytes.fnv_step. rewrite DslBytes.m64_mod. unfold DslBytes.fnv_prime, DslBytes.two64. rewrite Z.mul_comm. reflexivity.
Qed.
