(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA SerializerLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SerializerBodyA SerializerWritesA SerializerRegionA SerializerRangesA SerializerOutputA SerializerPreparedA SerializerLocalsA SerializerWordA SerializerDigestA StructuredStateA StructuredLayoutA DescriptorQueryA DescriptorStepsA DescriptorInlineA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require EntryKitA A_serU32A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DescriptorStream ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque Z.to_nat.
Module B:=SerializerBodyA.
Module G:=SerializerRegionA.
Module W:=SerializerWritesA.
Module D:=SerializerRangesA.
Module L:=StructuredLayoutA.
Definition locals f rsp info m :=
 rw_cells psegsAS m (rsp+16) [C8(wz(f+144))] /\ rw_cells psegsAS m (rsp+8) [C8(wz(f+160))] /\ DescriptorQueryA.info_cells f info m.
Lemma carry ef m m' f rsp info : locals f rsp info m -> munch ef m m' -> disjoint_from ef (rsp+8) 16 -> disjoint_from ef (f+112) 52 -> locals f rsp info m'.
Proof.
 intros (P1 & P2 & I) MU DP DL. split;[eapply ASpPresSA.rw_cells_munchD;[exact P1|exact MU|eapply disjoint_from_sub;[exact DP|lia|change(rsp+16+8<=rsp+8+16);lia]]|].
 split;[eapply ASpPresSA.rw_cells_munchD;[exact P2|exact MU|eapply disjoint_from_sub;[exact DP|lia|change(rsp+8+8<=rsp+8+16);lia]]|].
 destruct info as [[[off flags] cx]|];[|exact I]. destruct I as (O & A & C). split;[|split]. all: eapply ASpPresSA.rw_cells_munchD;[first [exact O|exact A|exact C]|exact MU|eapply disjoint_from_sub;[exact DL|lia|cbn;lia]].
Qed.
Lemma low_byte m a n : rw_cells psegsAS m a [C4 (wz n)] -> rw_cells psegsAS m a [C1 (Z_to_bv 8 n)].
Proof.
  intro C. pose proof C as [[_ B] W]. split.
  - split;[exact (conj I I)|]. destruct B as (A & E & R). split;[exact A|]. split;[change (a+1<=2^64);change (a+4<=2^64) in E;lia|].
    intros [|i] K;[|cbn in K;lia]. specialize (R 0%nat ltac:(change (0<4)%nat;lia)).
    change (mrd psegsAS m (wa (a+0)) = Some (Z_to_bv 8 (bv_unsigned (wz n)))) in R.
    change (mrd psegsAS m (wa (a+0)) = Some (Z_to_bv 8 n)). rewrite R. f_equal. apply bv_eq.
    rewrite !Z_to_bv_unsigned. unfold bv_wrap,bv_modulus. change ((n mod 18446744073709551616) mod 256 = n mod 256). Z.div_mod_to_equations; lia.
  - destruct W as (A & E & R). split;[exact A|]. split;[change (a+1<=2^64);change (a+4<=2^64) in E;lia|]. intros i K; apply R. change (0<=i<4);change (0<=i<1) in K;lia.
Qed.
