(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadFuel GzReadCP0 GzReadTurnKeep.
Import ListNotations.
Open Scope Z_scope.

Section FetchPos.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_fetch_loop_pos : forall c fuel g gh r gh',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros c. induction fuel as [|f IH]; intros g gh r gh' H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      pose proof (GzReadTurnKeep.look_pos StrError.strerror_m garb g gh (rc, g1) gh1 E1) as K. cbn [snd] in K.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (GzReadTurnKeep.load_pos StrError.strerror_m garb _ _ _ _ _ E1) as K. cbn in K.
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
          pose proof (GzReadTurnKeep.decomp_pos StrError.strerror_m garb c g GzToOut (2 * gz_size g) gh
                        ((rc, bytes), g1) gh1 E1) as K. cbn [snd] in K.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
        * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn [snd]. exact (GzReadTurnKeep.error_h_pos garb _ _ _ _ _ _ E1).
  Qed.

  Lemma gz_fetch_m_pos : forall c fuel g gh r gh',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_pos (snd r) = gz_pos g.
  Proof.
    intros c fuel g gh r gh' H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    exact (gz_fetch_loop_pos c fuel g gh r gh' H).
  Qed.
End FetchPos.
