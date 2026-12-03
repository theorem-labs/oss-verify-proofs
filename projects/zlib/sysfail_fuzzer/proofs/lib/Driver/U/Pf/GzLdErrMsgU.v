(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require StrError GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_STR_OUT_RO_lawSU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Lemma ro_bytes_skipn : forall k bs a, Mem.ro_bytes psegsUS a bs -> Mem.ro_bytes psegsUS (a + Z.of_nat k) (skipn k bs).
Proof.
  induction k as [|k IH]; intros bs a H.
  - cbn [skipn]. rewrite Z.add_0_r. exact H.
  - destruct bs as [|b bs]; [exact I|]. cbn [skipn]. destruct H as [_ H].
    replace (a + Z.of_nat (S k)) with (a + 1 + Z.of_nat k) by lia. exact (IH bs (a + 1) H).
Qed.

Lemma ro_bytes_firstn : forall n bs a, Mem.ro_bytes psegsUS a bs -> Mem.ro_bytes psegsUS a (firstn n bs).
Proof.
  induction n as [|n IH]; intros bs a H; [exact I|].
  destruct bs as [|b bs]; [exact I|]. cbn [firstn Mem.ro_bytes]. cbn [Mem.ro_bytes] in H. destruct H as [H1 H2].
  split; [exact H1 | exact (IH bs (a + 1) H2)].
Qed.

 
Definition TBL_N : nat := 1967.
Lemma tbl_ro : exists T, length T = TBL_N /\ Mem.ro_bytes psegsUS AddrUS.d_errmsgstr T.
Proof.
  assert (H : match image_bytes psegsUS AddrUS.d_errmsgstr TBL_N with
              | Some T => ro_bytes_b psegsUS AddrUS.d_errmsgstr T | None => false end = true) by (vm_compute; reflexivity).
  destruct (image_bytes psegsUS AddrUS.d_errmsgstr TBL_N) as [T|] eqn:IB; [| discriminate H].
  exists T. split; [exact (image_bytes_length psegsUS TBL_N _ _ IB) |]. apply ro_bytes_b_sound. exact H.
Qed.

Section Msg.
  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_SOR : GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO str_out.
  Variable sched_fp : Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.

  Lemma strerror_msgD : forall (LBs : list block) (sp tp : word) (L : N -> option block) (p : Z) (g : gzst) (m : mem)
      (e a : Z),
    Mem.mem_inv psegsUS m ->
    AddrUS.d_errmsgstr <= a ->
    a + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
    Mem.bytes_at psegsUS m a (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
    (forall x, GzOpenS.gz_error_x L p g x -> Mem.ro_addr psegsUS (Z_to_bv 64 x) = false) ->
    GzOpenS.cstr psegsUS str_out m a (StrError.strerror_m e) /\ 0 < a
    /\ Z.of_nat (length (StrError.strerror_m e)) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m a (StrError.strerror_m e) slack
         /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS LBs sp tp a
              (Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x L p g a (Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack))
         /\ a + Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_SOR.
    intros LBs sp tp L p g m e a MI LO HI BY NX.
    pose proof (GzReadRunPf.strerror_short e) as SL.
    assert (RO : forall x, AddrUS.d_errmsgstr <= x < AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr + 7 ->
                 Mem.ro_addr psegsUS (Z_to_bv 64 x) = true) by exact RoLitU.errmsgstr_ro.
    split.
    { unfold GzOpenS.cstr, GzCallP.cstr_at. split; [exact BY|]. split; [exact (RoLitU.strerror_m_bytes e)|].
      apply GZ_SOR; [lia|]. intros x Hx. apply RO. lia. }
    split; [lia|]. split; [lia|].
    destruct tbl_ro as (T & TL & TR).
    set (A := a + Z.of_nat (length (StrError.strerror_m e)) + 1).
    set (slack := firstn 7 (skipn (Z.to_nat (A - AddrUS.d_errmsgstr)) T)).
    assert (SLL : length slack = 7%nat).
    { unfold slack. rewrite length_firstn, length_skipn, TL. unfold TBL_N. lia. }
    assert (SR : Mem.ro_bytes psegsUS A slack).
    { unfold slack. apply ro_bytes_firstn.
      pose proof (ro_bytes_skipn (Z.to_nat (A - AddrUS.d_errmsgstr)) T AddrUS.d_errmsgstr TR) as S1.
      replace (AddrUS.d_errmsgstr + Z.of_nat (Z.to_nat (A - AddrUS.d_errmsgstr))) with A in S1 by lia.
      exact S1. }
    exists slack. rewrite SLL.
    split.
    { unfold GzOpenS.msg_slack. rewrite SLL. split.
      - apply (Mem.ro_bytes_at psegsUS m A slack MI); [lia | rewrite SLL; lia | exact SR].
      - pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length (StrError.strerror_m e)) + 1)) 8 ltac:(lia)). lia. }
    split.
    { unfold GzOpenS.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply RO. lia. }
    split.
    { unfold GzOpenS.msg_avoids_x. intros x Hx GX. pose proof (NX x GX) as F. rewrite RO in F by lia.
      discriminate F. }
    lia.
  Qed.
End Msg.
