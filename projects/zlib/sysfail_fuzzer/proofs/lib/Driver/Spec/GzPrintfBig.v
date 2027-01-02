(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzWriteRun GzWrite_m GzPrintf_m SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunBig.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzRunBigPf.
Import ListNotations.
Open Scope Z_scope.

 
Definition gzprintf_big_stmt : Prop :=
  forall g (fmt : N) (a : Z) (str : list Z) (wc : Z),
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) -> GzWrite_m.byte_list str ->
    GzRunBig.gz_big_run g (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str wc)).

 
Lemma stall_len : Z.of_nat (length GzPrintf_m.STALL_MSG) <= MSG_LEN_MAX.
Proof. unfold GzPrintf_m.STALL_MSG, MSG_LEN_MAX. cbn. lia. Qed.

Lemma gsame_set_inb : forall s g, gsame g (GzPrintf_m.gzv_set_inb s g).
Proof. intros s g. unfold GzPrintf_m.gzv_set_inb. destruct (gz_in g) as [[b x]|]; gsr. Qed.

Lemma big_vacate : forall g, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => GzPrintf_m.vacate_x hk g) (fun r => gsame g (snd r)).
Proof.
  intros g W2 PB N. unfold GzPrintf_m.vacate_x.
  destruct (gz_next_in g) as [q|x]; [|apply bigL_ret; gsr].
  destruct (q + gz_avail_in g <=? gz_size g); [apply bigL_ret; gsr|].
  apply (bigL_bind0 _ _ (fun r => gsame g (snd (fst r)))); [apply big_comp_x0; assumption|].
  intros [[c g1] e] S1. cbn [fst snd] in S1.
  destruct (gz_avail_in g1 =? 0); apply bigL_ret; cbn [snd].
  - exact (gsame_trans _ _ _ S1 ltac:(gsr)).
  - exact (gsame_trans _ _ _ S1 (gsame_trans _ _ _ (gsame_set_inb _ g1) ltac:(gsr))).
Qed.

Lemma big_stall : forall g, pbound g ->
  gz_bigL 0 (fun hk => GzPrintf_m.gzv_stall hk g) (fun _ => True).
Proof.
  intros g PB. unfold GzPrintf_m.gzv_stall.
  apply (bigL_bind0 _ _ (fun _ => True)).
  - apply bigL_gzerr; [exact PB| |intros; exact I].
    intros s E. inversion E; subst. exact stall_len.
  - intros g1 _. apply bigL_ret. exact I.
Qed.

Lemma big_tail : forall g r, 2 <= gz_want g -> pbound g -> gz_size g <> 0 ->
  gz_bigL 0 (fun hk => GzPrintf_m.gzv_tail hk g r) (fun _ => True).
Proof.
  intros g r W2 PB N. unfold GzPrintf_m.gzv_tail.
  set (g1 := gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)).
  assert (S1 : gsame g g1) by (subst g1; gsr).
  destruct (wpg g g1 S1 W2 PB N) as (W21 & PB1 & N1).
  apply (bigL_bind0 _ _ (fun vg => gsame g1 (snd vg))); [apply big_vacate; assumption|].
  intros [v g2] S2. cbn [snd] in S2.
  destruct (wpg g1 g2 S2 W21 PB1 N1) as (W22 & PB2 & N2).
  destruct (v =? 1).
  - set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)).
    assert (S3 : gsame g2 g3) by (subst g3; gsr).
    destruct (negb (gz_again g3 =? 0)).
    + apply big_stall. exact (pbound_same _ _ S3 PB2).
    + apply bigL_ret. exact I.
  - destruct (negb (gz_err g2 =? Z_OK) && (gz_again g2 =? 0)); apply bigL_ret; exact I.
Qed.

Lemma big_gzvprintf : forall g0 out r, (gz_mode g0 = GZ_WRITE -> GzWriteRun.gz_wokw g0) ->
  gz_bigL (kb g0) (fun hk => GzPrintf_m.gzvprintf_x hk g0 out r) (fun _ => True).
Proof.
  intros g0 out r WK. unfold GzPrintf_m.gzvprintf_x.
  destruct (_ || _) eqn:EG; [apply bigL_ret; exact I|].
  assert (MW : gz_mode g0 = GZ_WRITE)
    by (destruct (gz_mode g0 =? GZ_WRITE) eqn:E; [apply Z.eqb_eq; exact E| cbn in EG; discriminate]).
  destruct (wokw_facts g0 (WK MW)) as [W2 PB].
  rewrite <- (Nat.add_0_l (kb g0)).
  apply (bigL_bind 0 (kb g0) _ _ (fun g1 => gsame g0 g1)); [apply gzerr_ok_none; exact PB|].
  intros g1 S1.
  assert (KB : kb g1 = kb g0) by (unfold kb; destruct S1 as (_ & B & _); rewrite B; reflexivity).
  assert (W21 : 2 <= gz_want g1) by (destruct S1 as (_ & _ & C); rewrite C; exact W2).
  pose proof (pbound_same _ _ S1 PB) as PB1.
  rewrite <- KB, <- (Nat.add_0_r (kb g1)).
  apply (bigL_bind (kb g1) 0 _ _ (fun rg => comp_post g1 (snd rg) (fst rg))); [apply init_if_big; assumption|].
  intros [ri g2] CP. cbn [fst snd] in CP.
  destruct (ri =? -1) eqn:ERI; [apply bigL_ret; exact I|].
  apply Z.eqb_neq in ERI.
  destruct (comp_post_ok g1 g2 ri CP ERI) as [CP0 N2].
  assert (W22 : 2 <= gz_want g2) by (destruct CP0 as (_ & C & _); rewrite C; exact W21).
  assert (PB2 : pbound g2) by (unfold pbound in *; destruct CP0 as (A & _); rewrite A; exact PB1).
  apply (bigL_bind0 _ _ (fun rz => comp_post g2 (snd rz) (fst rz))).
  { destruct (negb (gz_skip g2 =? 0)).
    - rewrite <- (kb_nz g2 N2). apply big_zero; assumption.
    - apply bigL_ret. cbn [fst snd]. unfold comp_post.
      split; [reflexivity| split; [reflexivity| split; [intros; reflexivity| intros E; exfalso; exact (N2 E)]]]. }
  intros [rz g3] CP3. cbn [fst snd] in CP3.
  destruct (rz =? -1) eqn:ERZ; [apply bigL_ret; exact I|].
  apply Z.eqb_neq in ERZ.
  destruct (comp_post_ok g2 g3 rz CP3 ERZ) as [CP30 N3].
  pose proof (comp_post_same g2 g3 0 N2 CP30) as S23.
  destruct (wpg g2 g3 S23 W22 PB2 N2) as (W23 & PB3 & _).
  apply (bigL_bind0 _ _ (fun vg => gsame g3 (snd vg))); [apply big_vacate; assumption|].
  intros [v g4] S34. cbn [snd] in S34.
  destruct (wpg g3 g4 S34 W23 PB3 N3) as (W24 & PB4 & N4).
  destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)); [apply bigL_ret; exact I|].
  destruct (negb (gz_err g4 =? Z_OK) && (v =? 1)); [apply big_stall; exact PB4|].
  set (g5 := if gz_avail_in g4 =? 0 then gz_set_next_in (GpBuf 0) g4 else g4).
  assert (S45 : gsame g4 g5) by (subst g5; destruct (gz_avail_in g4 =? 0); gsr).
  destruct (wpg g4 g5 S45 W24 PB4 N4) as (W25 & PB5 & N5).
  match goal with |- gz_bigL _ (fun hk => if ?c then _ else GzPrintf_m.gzv_tail hk (GzPrintf_m.gzv_set_inb ?s g5) r) _ =>
    destruct c; [apply bigL_ret; exact I|];
    destruct (wpg g5 _ (gsame_set_inb s g5) W25 PB5 N5) as (W26 & PB6 & N6);
    apply big_tail; assumption end.
Qed.

 
Lemma gzprintf_big_any : forall g fmt args,
    (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g) ->
    GzRunBig.gz_big_run g (fun hk => GzPrintf_m.gzprintf_x hk g fmt args).
Proof.
  intros g fmt args WK.
  apply (big_run_of_bigL g _ (kb g) (fun _ => True)); [unfold kb; destruct (gz_size g =? 0); lia|].
  unfold GzPrintf_m.gzprintf_x.
  destruct (Printf_model2.printf_pieces2 fmt args) as [[ps r]|]; apply big_gzvprintf; exact WK.
Qed.

Theorem gzprintf_big : gzprintf_big_stmt.
Proof.
  intros g fmt a str wc WK _.
  exact (gzprintf_big_any g (GzPrintfArmS.pf_fmt fmt) (GzPrintfArmS.pf_args fmt a str wc) WK).
Qed.
