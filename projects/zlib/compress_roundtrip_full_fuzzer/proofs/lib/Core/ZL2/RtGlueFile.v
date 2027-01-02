(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtGlueFile — G6, part 1: streaming-file mode's pieces (          ,           ).
    - [expect_file_ok] / [HEXPf]: the second descriptor's buffered comparison, against a regular file whose reads
      are deterministic (lps), any of them may fail (a STOP);
    - [dfmem] / [dfcont_total]: the deflate-only run of stream_file's steps over the file, from DH. *)

From Stdlib Require Import ZArith List Lia Bool Arith Wf_nat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.J1Frame Core.ZL2.J1FrameE1
  Core.ZL2.RtLoop Core.ZL2.RtGlueIface Core.ZL2.RtGlueFuel Core.ZL2.RtGlueDefl Core.ZL2.RtGlueIrun Core.ZL2.RtGlueJ1
  Core.ZL2.RtGlueFeed Core.ZL2.RtGluePlan Core.ZL2.RtGlueSettings Core.ZL2.RtGlueMem.
Import ListNotations.
Local Open Scope Z_scope.

(** streaming-file mode's check: the second descriptor stands at the bytes compared so far, its buffer empty *)
Definition EXPf (es : esrc) (k : nat) (outs : list Z) : Prop := es = ESFile (rlen outs) [].

Section FileExp.
Variables (zo : zops) (fs : rt_fs) (d : list Z).
Hypothesis Hfile : fs_file fs = RFReg d.

Lemma expect_file_ok : forall n q r outs buf,
  r_es zo r = ESFile (rlen outs + rlen buf) buf ->
  (exists y, outs ++ q ++ y = d) ->
  firstn (length buf) q = buf -> (length buf <= length q)%nat ->
  (2 * length q + (if is_nil buf then 2 else 1) <= n)%nat ->
  exists go r', expect_file zo fs n r q = ROk (go, r') /\ (go = true -> r_es zo r' = ESFile (rlen (outs ++ q)) []).
Proof.
  induction n as [|n IH]; intros q r outs buf Hes [y Hy] Hbq Hle Hn.
  { destruct (is_nil buf); lia. }
  cbn [expect_file]. destruct q as [|b q'] eqn:Eq.
  - exists true, r. split; [reflexivity|]. intros _.
    destruct buf as [|? ?]; [|cbn in Hle; lia]. rewrite Hes, app_nil_r. f_equal. unfold rlen; cbn; lia.
  - rewrite Hes. destruct buf as [|c buf'] eqn:Eb.
    + (* the buffer is empty: read the next bytes *)
      set (want := Z.min (rlen (b :: q')) RT_PIECE_MAX).
      unfold fs_read. rewrite Hfile. destruct (fs_fail fs (r_k zo r)).
      * exists false, (add_ev zo r (EvRead 2 want (-1))). split; [reflexivity | intros C; discriminate C].
      * match goal with |- context [2 ^ 63 - 1 <? ?x] => destruct (2 ^ 63 - 1 <? x) end.
        { (* lps's -EINVAL (the offset plus the count past 2^63 - 1): the read fails *)
          exists false, (add_ev zo r (EvRead 2 want (-1))). split; [reflexivity | intros C; discriminate C]. }
        set (bs := firstn (Z.to_nat want) (skipn (Z.to_nat (rlen outs + rlen [])) d)).
        assert (Hsk : skipn (Z.to_nat (rlen outs + rlen [])) d = (b :: q') ++ y).
        { rewrite <- Hy. unfold rlen. cbn [length]. rewrite Z.add_0_r, Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag.
          reflexivity. }
        assert (Hwant : 1 <= want <= rlen (b :: q')) by (unfold want, rlen, RT_PIECE_MAX; cbn [length]; lia).
        assert (Hbs : bs = firstn (Z.to_nat want) (b :: q')).
        { unfold bs. rewrite Hsk, firstn_app.
          replace (Z.to_nat want - length (b :: q'))%nat with 0%nat by (unfold rlen in Hwant; lia).
          cbn [firstn]. rewrite app_nil_r. reflexivity. }
        assert (Hlbs : length bs = Z.to_nat want).
        { rewrite Hbs, length_firstn. unfold rlen in Hwant. lia. }
        assert (Hne : (rlen bs =? 0) = false) by (apply Z.eqb_neq; unfold rlen; rewrite Hlbs; lia).
        rewrite Hne.
        set (r1 := set_es zo (add_ev zo r (EvRead 2 want (rlen bs))) (ESFile (rlen outs + rlen [] + rlen bs) bs)).
        destruct (IH (b :: q') r1 outs bs ltac:(unfold r1; cbn [r_es set_es]; f_equal; unfold rlen at 2; cbn; lia)
                    (ex_intro _ y Hy)
                    ltac:(rewrite Hlbs, Hbs; reflexivity)
                    ltac:(rewrite Hlbs; unfold rlen in Hwant; cbn [length] in *; lia)
                    ltac:(assert (Hnb : is_nil bs = false)
                            by (destruct bs; [cbn in Hlbs; unfold rlen in Hwant; lia | reflexivity]);
                          rewrite Hnb; cbn [is_nil] in Hn; lia))
          as [go [r' [He Hgo]]].
        exists go, r'. split; [exact He | exact Hgo].
    + (* compare the buffered bytes *)
      set (m := Nat.min (length (c :: buf')) (length (b :: q'))).
      assert (Hm : m = length (c :: buf')) by (unfold m; lia).
      assert (Heq : leqb (firstn m (b :: q')) (firstn m (c :: buf')) = true).
      { rewrite Hm, Hbq, firstn_all. unfold leqb. destruct (list_eq_dec Z.eq_dec (c :: buf') (c :: buf')) as [_|C];
          [reflexivity | contradiction C; reflexivity]. }
      rewrite Heq.
      set (r1 := set_es zo r (ESFile (rlen outs + rlen (c :: buf')) (skipn m (c :: buf')))).
      assert (Hsk0 : skipn m (c :: buf') = []) by (rewrite Hm; apply skipn_all).
      assert (Hq : b :: q' = (c :: buf') ++ skipn m (b :: q')).
      { rewrite <- Hbq. rewrite Hm. symmetry. apply firstn_skipn. }
      destruct (IH (skipn m (b :: q')) r1 (outs ++ c :: buf') []
                  ltac:(unfold r1; cbn [r_es set_es]; rewrite Hsk0, rlen_app; f_equal;
                        change (rlen (@nil Z)) with 0; lia)
                  ltac:(exists y; rewrite <- Hy, <- app_assoc; f_equal; rewrite app_assoc, <- Hq; reflexivity)
                  ltac:(reflexivity) ltac:(cbn; lia)
                  ltac:(cbn [is_nil]; rewrite length_skipn; cbn [is_nil] in Hn; rewrite Hm; cbn [length] in *; lia))
        as [go [r' [He Hgo]]].
      exists go, r'. split; [exact He|]. intros Hg. rewrite (Hgo Hg), <- app_assoc, <- Hq. reflexivity.
Qed.

Lemma HEXPf : forall (r : rrun zo) outs q, EXPf (r_es zo r) (r_k zo r) outs -> (exists y, outs ++ q ++ y = d) ->
  exists n go r', expect zo fs n r q = ROk (go, r') /\ (go = true -> EXPf (r_es zo r') (r_k zo r') (outs ++ q))
    /\ (go = false -> True).
Proof using zo fs d Hfile.
  intros r outs q He Hy. unfold EXPf in He.
  destruct (expect_file_ok (2 * length q + 2) q r outs [] ltac:(rewrite He; f_equal; unfold rlen; cbn; lia) Hy
              ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia)) as [go [r' [Hx Hg]]].
  exists (2 * length q + 2)%nat, go, r'. split; [unfold expect; rewrite He; exact Hx|].
  split; [exact Hg | intros _; exact I].
Qed.

End FileExp.
