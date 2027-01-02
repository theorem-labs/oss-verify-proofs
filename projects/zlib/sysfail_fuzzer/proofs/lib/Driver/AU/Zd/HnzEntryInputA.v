(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require FillWinMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdDeflRepA HnzCursorA HnzInputBytesA.
Local Open Scope Z_scope.
Lemma hnz_entry_input : forall za zf hdr m BL HA pv z ds S p gh inb inp outp cap,
  ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p gh ->
  ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp cap ->
  Mem.bytes_at psegsAUS m inp (Stdio.to_bytes inb) ->
  (inb <> nil -> (inp = 0 /\ zlength inb = 0) \/ 0 < inp) ->
  let ni := inp mod 2^64 in
  0 <= ni < 2^64 /\ (zlength inb <> 0 -> ni <> 0) /\
  exists resv ma, ZdRepA.zmsg_defA (zs_msg z) ma /\
    FillWinMem.zst Segs6a.s6a_segs AddrAUS.d_static_l_desc AddrAUS.d_static_d_desc AddrAUS.d_static_bl_desc
      m S p (ZdDeflRepA.zp_ofA ni outp resv za zf ma)
      (set_strm (set_gzhead ds gh) (cstrm_of_call (mkZCall inb cap z))).
Proof.
  intros za zf hdr m BL HA pv z ds S p gh inb inp outp cap REP CUR BYTES POSS. cbv zeta.
  assert (NZ : Stdio.to_bytes inb <> nil -> inp <> 0).
  { destruct inb as [|b bs].
    - intros H. exfalso. exact (H eq_refl).
    - intros _. destruct (POSS ltac:(discriminate)) as [[_ ZERO]|POS].
      + rewrite zlength_cons in ZERO. pose proof (zlength_nonneg bs). lia.
      + lia. }
  destruct (HnzInputBytesA.hnz_input_bytes _ _ _ _ BYTES NZ) as (BIN & WORD & NZW & _).
  split; [exact WORD|]. split.
  - intros NE. apply NZW. unfold Stdio.to_bytes. rewrite map_length.
    unfold zlength in NE. intros ZL. rewrite ZL in NE. exact (NE eq_refl).
  - apply (ZdDeflRepA.zst_of_srepA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ REP); [|exact BIN].
    pose proof (HnzCursorA.hnz_input_cursor_add m pv inp 0 (zlength inb) outp cap) as C.
    rewrite !Z.add_0_r in C. exact (proj2 C CUR).
Qed.
