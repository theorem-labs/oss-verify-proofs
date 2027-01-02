(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From Stdlib Require Import Strings.String.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_V2_SUB0_walk SA_V6_SUB6_walk SnapshotModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SnapshotReport.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Pf Require P_A13_line.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_fmts Printf_lines.
Module PL := A_nsiteS.PL.
Module LN := Printf_lines.
Module FM := Printf_fmts.
Module D := SnapshotModelA.
Module W := SA_V2_SUB0_walk.
Module O := SA_V6_SUB6_walk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Definition prefix i := s "expect obj slot="%string ++ udecZ i.
Definition short := s "expect obj short FAIL"%string ++ [10].
Definition range i := prefix i ++ s " range FAIL"%string ++ [10].
Definition dead i := prefix i ++ s " dead FAIL"%string ++ [10].
Definition kind i kw kd := prefix i ++ s " want kind="%string ++ udecZ kw ++ s " got kind="%string ++ sdecZ kd ++ s " FAIL"%string ++ [10].
Definition unsupported i kw := prefix i ++ s " kind="%string ++ udecZ kw ++ s " unsupported FAIL"%string ++ [10].
Definition full i kw wn wh (n:N) h (trunc ok:bool) := prefix i ++ s " kind="%string ++ udecZ kw ++ s " want="%string ++ udecZ wn ++ s "/"%string ++ hex16 wh ++ s " got="%string ++ udecN n ++ s "/"%string ++ hex16 h ++ (if trunc then s " trunc"%string else []) ++ s " "%string ++ (if ok then s "pass"%string else s "FAIL"%string) ++ [10].
Definition cert addr fmt args slots line :=
  A_nsiteS.fmt_staticA addr fmt=true /\ A_nsiteS.args_staticA slots args /\ LN.renders fmt args line /\
  PL.fp_calls (List.length fmt) fmt args=[] /\ 1<=zlength line<=239 /\ Forall (fun b=>0<=b<256) line.
Ltac text_length :=
  unfold zlength; try unfold udecN; rewrite ?length_app; rewrite ?SnapshotReport.hex16_lenV;
  cbn [Datatypes.length DslBytes.s String.length Ascii.N_of_ascii Nat.add]; lia.
Ltac text_bytes :=
  repeat first [apply bytes_ok_app|apply bytes_ok_s|apply bytes_ok_udecZ|apply bytes_ok_sdecZ|apply bytes_ok_udecN|
  apply bytes_ok_hex16|apply bytes_ok_cons;[lia|]|apply bytes_ok_nil].
Ltac integer_args :=
  cbn [A_nsiteS.args_staticA A_nsiteS.arg_staticA];repeat split;try assumption;rewrite ?unsigned_lit,?Z.mod_small by lia;lia.
Lemma short_cert  a b c d e f : cert AddrAS.d___str__21 FM.FMT_expect_obj_short
  [] [a;b;c;d;e;f] (short).
Proof.
  intros. unfold cert. split;[vm_compute;reflexivity|]. split;[integer_args|].
  unfold short. repeat rewrite <- app_assoc. split;[apply LN.line_expect_obj_short;lia|].
  split;[vm_compute;reflexivity|]. split;[vm_compute;split;discriminate|text_bytes].
Qed.
Lemma range_cert i b c d e f : 0<=i<256 -> cert AddrAS.d___str__22 FM.FMT_expect_obj_range
  [PL.PA_u i] [wz i;b;c;d;e;f] (range i).
Proof.
  intros. unfold cert. split;[vm_compute;reflexivity|]. split;[integer_args|].
  unfold range,prefix. repeat rewrite <- app_assoc. split;[apply LN.line_expect_obj_range;lia|].
  split;[vm_compute;reflexivity|]. split.
  - pose proof (P_A13_line.udecZ_length i). text_length.
  - text_bytes.
Qed.
Lemma dead_cert i b c d e f : 0<=i<256 -> cert AddrAS.d___str__23 FM.FMT_expect_obj_dead
  [PL.PA_u i] [wz i;b;c;d;e;f] (dead i).
Proof.
  intros. unfold cert. split;[vm_compute;reflexivity|]. split;[integer_args|].
  unfold dead,prefix. repeat rewrite <- app_assoc. split;[apply LN.line_expect_obj_dead;lia|].
  split;[vm_compute;reflexivity|]. split.
  - pose proof (P_A13_line.udecZ_length i). text_length.
  - text_bytes.
Qed.
Lemma kind_cert i kw kd d e f : 0<=i<256 -> 0<=kw<256 -> 0<=kd<=64 -> cert AddrAS.d___str__24 FM.FMT_expect_obj_kind
  [PL.PA_u i;PL.PA_u kw;PL.PA_i kd] [wz i;wz kw;wz kd;d;e;f] (kind i kw kd).
Proof.
  intros. unfold cert. split;[vm_compute;reflexivity|]. split;[integer_args|].
  unfold kind,prefix. repeat rewrite <- app_assoc. split;[apply LN.line_expect_obj_kind;lia|].
  split;[vm_compute;reflexivity|]. split.
  - pose proof (P_A13_line.udecZ_length i). pose proof (P_A13_line.udecZ_length kw). pose proof (P_A13_line.sdecZ_length kd). text_length.
  - text_bytes.
Qed.
Lemma unsupported_cert i kw c d e f : 0<=i<256 -> 0<=kw<256 -> cert AddrAS.d___str__25 FM.FMT_expect_obj_unsupported
  [PL.PA_u i;PL.PA_u kw] [wz i;wz kw;c;d;e;f] (unsupported i kw).
Proof.
  intros. unfold cert. split;[vm_compute;reflexivity|]. split;[integer_args|].
  unfold unsupported,prefix. repeat rewrite <- app_assoc. split;[apply LN.line_expect_obj_unsupported;lia|].
  split;[vm_compute;reflexivity|]. split.
  - pose proof (P_A13_line.udecZ_length i). pose proof (P_A13_line.udecZ_length kw). text_length.
  - text_bytes.
Qed.
Lemma full_cert i kw wn wh n h (trunc ok:bool) : 0<=i<256 -> 0<=kw<256 -> 0<=wn<2^32 -> 0<=wh<2^64 ->
  0<=Z.of_N n<2^64 -> 0<=h<2^64 ->
  let suffix := if trunc then s " trunc"%string else [] in let result := if ok then s "pass"%string else s "FAIL"%string in
  cert AddrAS.d___str__26 FM.FMT_expect_obj
    [PL.PA_u i;PL.PA_u kw;PL.PA_lu wn;PL.PA_lu wh;PL.PA_lu (Z.of_N n);PL.PA_lu h;PL.PA_s suffix;PL.PA_s result]
    [wz i;wz kw;wz wn;wz wh;wz (Z.of_N n);wz h;wz (W.sfx_strSA trunc);wz (O.pf_strSA ok)] (full i kw wn wh n h trunc ok).
Proof.
  intros I K N H L B suffix result. unfold cert.
  assert (S : A_nsiteS.strs_hasA (bv_unsigned (wz (W.sfx_strSA trunc))) suffix=true) by (unfold suffix;destruct trunc;vm_compute;reflexivity).
  assert (P : A_nsiteS.strs_hasA (bv_unsigned (wz (O.pf_strSA ok))) result=true) by (unfold result;destruct ok;vm_compute;reflexivity).
  assert (SL : zlength suffix<=16) by (unfold suffix;destruct trunc;vm_compute;discriminate).
  split;[vm_compute;reflexivity|]. split;[integer_args|].
  unfold full,prefix. fold suffix result. repeat rewrite <- app_assoc.
  split;[apply LN.line_expect_obj;lia|]. split;[vm_compute;reflexivity|].
  pose proof (P_A13_line.udecZ_length i). pose proof (P_A13_line.udecZ_length kw).
  pose proof (P_A13_line.udecZ_length wn). pose proof (P_A13_line.udecZ_length (Z.of_N n)).
  unfold suffix,result. destruct trunc,ok. all:split;[text_length|text_bytes].
Qed.
