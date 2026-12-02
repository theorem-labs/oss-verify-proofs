(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: separate the native image values and relocate the CkTables proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/cks/CkTables.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require CkTablesImageData.
From Stdlib Require Import ZArith List.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition crc_table : list Z := CkTablesImageData.crc_table_table_0%Z.

Definition crc_braid_table_0 : list Z := CkTablesImageData.crc_braid_table_0_table_1%Z.

Definition crc_braid_table_1 : list Z := CkTablesImageData.crc_braid_table_1_table_2%Z.

Definition crc_braid_table_2 : list Z := CkTablesImageData.crc_braid_table_2_table_3%Z.

Definition crc_braid_table_3 : list Z := CkTablesImageData.crc_braid_table_3_table_4%Z.

Definition crc_braid_table : list (list Z) :=
  [crc_braid_table_0; crc_braid_table_1; crc_braid_table_2; crc_braid_table_3].

Definition x2n_table : list Z := CkTablesImageData.x2n_table_table_5%Z.

 
Definition AMAGIC : Z := 4223091239536077.   

 
Definition ctab (i : Z) : Z := nth (Z.to_nat i) crc_table 0.
Definition btab (k i : Z) : Z := nth (Z.to_nat i) (nth (Z.to_nat k) crc_braid_table []) 0.
Definition x2n (i : Z) : Z := nth (Z.to_nat i) x2n_table 0.

Lemma crc_table_length : length crc_table = 256%nat. Proof. reflexivity. Qed.
Lemma crc_braid_table_length : map (@length Z) crc_braid_table = [256;256;256;256]%nat. Proof. reflexivity. Qed.
Lemma x2n_table_length : length x2n_table = 32%nat. Proof. reflexivity. Qed.
