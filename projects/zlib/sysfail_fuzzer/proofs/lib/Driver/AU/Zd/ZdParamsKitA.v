(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateInvHash.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_drStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Zd Require ZdEnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel FillWinMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require DS6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdParamsModelU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRdiBsU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition dp_rowA (X : deflate_state) (nl : Z) : deflate_state :=
  set_max_chain_length
    (set_nice_match (set_good_match (set_max_lazy_match (set_level X nl) (A_drStmtS.cfgA_lazy nl)) (A_drStmtS.cfgA_good nl))
                    (A_drStmtS.cfgA_nice nl)) (A_drStmtS.cfgA_chain nl).
Lemma slide_loop_getA : forall a n ws i, n = arr_len a -> 0 <= ws ->
  (forall j, 0 <= j < arr_len a -> 0 <= arr_get a j < 65536) -> 0 <= i < n ->
  arr_get (slide_hash_loop (Z.to_nat n) a n ws) i = (if ws <=? arr_get a i then arr_get a i - ws else 0).
Proof.
  intros a n ws i En Hws R Hi. rewrite (DeflateInvHash.slide_hash_loop_get (Z.to_nat n) a n ws i) by first [lia | exact R].
  replace ((0 <=? i) && (i <? n)) with true by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
  reflexivity.
Qed.
#[local] Abbreviation mem := (word -> option byte).
Lemma kitp_cell_eqmodA : forall (m : mem) a (w : nat) v v',
  MemRel.cell Segs6a.s6a_segs m a w v -> v mod 2 ^ (8 * Z.of_nat w) = v' mod 2 ^ (8 * Z.of_nat w) ->
  MemRel.cell Segs6a.s6a_segs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *. rewrite (FillWinMem.Z_to_le_bytes_eqm w v' v) by (symmetry; exact E). exact C.
Qed.
Lemma kitp_srep_twin16A : forall za zf hdr (m : mem) L HA pv z X S p gh,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z X S p gh ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16 X) S p gh.
Proof.
  intros za zf hdr m L HA pv z X S p gh SA.
  destruct SA as (ZS & PS & S0 & S8 & S13 & GZ & SC & AR & TL & RG & DZ & BY & WA & PA & HD & PB & BL & WR & AP & DI & SH).
  refine (conj ZS (conj PS (conj S0 (conj S8 (conj S13 (conj GZ (conj SC (conj AR (conj TL (conj RG (conj DZ
           (conj BY (conj WA (conj _ (conj HD (conj PB (conj BL (conj WR (conj AP (conj DI SH)))))))))))))))))))).
  unfold DS6a.ds6a_prevA, MemRel.cells in *. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.twin16, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdParamsModelU.norm16. cbn [ds_prev set_prev].
  rewrite arr_len_init. intros i Hi. rewrite arr_get_init.
  apply (kitp_cell_eqmodA m _ 2 (arr_get (ds_prev X) i)); [exact (PA i Hi)|].
  change (2 ^ (8 * Z.of_nat 2)) with 65536. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Lemma kitp_bsroomA : forall (m : word -> option byte) L HA pv z ds, ZdRepA.srep_defA m L HA pv z ds ->
  ds_strstart ds - ds_block_start ds <= 2^61.
Proof.
  intros m L HA pv z ds (ds2 & _ & _ & _ & _ & _ & RD).
  exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd.ZdRdiBsU.bsroom_rdi ds z RD).
Qed.
