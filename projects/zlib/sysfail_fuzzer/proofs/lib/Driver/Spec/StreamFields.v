(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
Open Scope Z_scope.

Inductive field := TotalIn | TotalOut | Adler | DataType.
Definition offset fld : Z := match fld with TotalIn => 16 | TotalOut => 40 | Adler => 96 | DataType => 88 end.
Definition value fld z := match fld with TotalIn => zs_total_in z | TotalOut => zs_total_out z | Adler => zs_adler z | DataType => zs_data_type z end.
Definition range fld v := match fld with DataType => -2^31<=v<2^31 | _ => 0<=v<2^64 end.
Definition bytes fld := match fld with DataType => DslState.ser_i64 | _ => DslState.ser_u64 end.

From Stdlib Require Import Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serstr H_serkit.
Definition shift fld : Z := match fld with DataType => 31 | _ => 32 end.
Lemma words fld v : range fld v ->
  DslState.ser_u32 (bv_swrap 32 (v+0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 v)) (shift fld)) = bytes fld v.
Proof.
  intro H. destruct fld;cbn [shift bytes range] in *;rewrite Z.add_0_r,H_serstr.ser_u32_swrap.
  1-3: rewrite (H_serkit.ld_hi v H),H_serkit.ser_u64_split;reflexivity.
  pose proof (H_serkit.lw_hi v H) as HI. rewrite USpTac.sx32_small in HI by exact H.
  rewrite HI, (H_serkit.ser_i64_split v H);reflexivity.
Qed.
