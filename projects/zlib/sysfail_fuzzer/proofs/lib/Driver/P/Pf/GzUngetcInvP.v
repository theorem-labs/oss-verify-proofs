(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody GzPathS GzReadM GzReadRun GzRdOpsM
  GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition INV (g : gzst) : Prop :=
  GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
  /\ (gz_how g = COPY -> gz_avail_in g = 0)
  /\ (gz_how g <> COPY -> gz_eof g <> 0 -> gz_again g = 0 \/ gz_avail_in g = 0)
  /\ (gz_size g = 0 -> gz_how g = LOOK /\ gz_again g = 0)
  /\ gz_ranges g.

 
 
 
Definition same_rest (g g' : gzst) : Prop :=
  gz_mode g' = gz_mode g /\ gz_fd g' = gz_fd g /\ gz_path g' = gz_path g /\ gz_size g' = gz_size g
  /\ gz_want g' = gz_want g /\ gz_in g' = gz_in g /\ gz_direct g' = gz_direct g /\ gz_junk g' = gz_junk g
  /\ gz_how g' = gz_how g /\ gz_again g' = gz_again g /\ gz_start g' = gz_start g /\ gz_eof g' = gz_eof g
  /\ gz_level g' = gz_level g /\ gz_strategy g' = gz_strategy g /\ gz_reset g' = gz_reset g
  /\ gz_finish g' = gz_finish g /\ gz_skip g' = gz_skip g /\ gz_err g' = gz_err g /\ gz_msg g' = gz_msg g
  /\ gz_next_in g' = gz_next_in g /\ gz_avail_in g' = gz_avail_in g /\ gz_avail_out g' = gz_avail_out g
  /\ gz_strm g' = gz_strm g.

Definition byte_rng (s : list Z) : Prop := Forall (fun c => 0 <= c < 256) s.

Lemma inv_transfer : forall g g', INV g -> same_rest g g' ->
  0 <= gz_have g' ->
  (0 < gz_have g' -> 0 <= gz_next g' /\ gz_next g' + gz_have g' <= 2 * gz_size g) ->
  (gz_past g' = 0 \/ gz_past g' = 1) ->
  (gz_size g = 0 -> gz_out g' = None) ->
  (0 < gz_size g -> forall bo oo, gz_out g = Some (bo, oo) -> Z.of_nat (length oo) = 2 * gz_size g -> byte_rng oo ->
     exists oo', gz_out g' = Some (bo, oo') /\ Z.of_nat (length oo') = 2 * gz_size g /\ byte_rng oo') ->
  gz_have g' < 2 ^ 32 -> - 2 ^ 63 <= gz_pos g' < 2 ^ 63 ->
  0 <= gz_pos g' + gz_have g' -> gz_pos g' + gz_skip g + gz_have g' <= GZ_OFF_MAX ->
  INV g'.
Proof.
  intros g g' (RH & RW & MO & CP & EA & SZ & RG) SR H0 Hx Pst Bn Bs U S P1 P2.
  destruct SR as (Emo & Efd & Epa & Esz & Ewa & Ein & Edi & Eju & Eho & Eag & Est & Eeo & Ele & Estr & Ere
                  & Efi & Esk & Eer & Ems & Eni & Eai & Eao & Etr).
  destruct RH as (Md & Hw & Bf & Hh & Hxx & Ai & An & Sk & Ag & Ef & Ps & Gs & Ss & Wt & Szb & Ns & Cr & Er & Pa).
  destruct RG as (Rh & Rp & Rmo & Rfd & Rsz & Rwa & Rdi & Rju & Rho & Rag & Rst & Reo & Rpa & Rle & Rstr & Rre & Rfi
                  & Rsk & Rer & Rai & Rao & Rby & Rpb).
  destruct Rby as (Bpa & Bms & Bin & Bout).
   
  assert (OB : (gz_size g = 0 /\ gz_in g = None /\ gz_out g' = None)
               \/ (0 < gz_size g /\ exists bi ii bo oo, gz_in g = Some (bi, ii) /\ Z.of_nat (length ii) = gz_size g
                                       /\ gz_out g' = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * gz_size g)).
  { destruct Bf as [(Z0 & I0 & O0) | (Hp & bi & ii & bo & oo & Hi & Li & Ho & Lo)].
    - left. split; [exact Z0|]. split; [exact I0 | exact (Bn Z0)].
    - right. split; [exact Hp|].
      assert (Bo : byte_rng oo) by (unfold byte_rng; rewrite Ho in Bout; exact Bout).
      destruct (Bs Hp bo oo Ho Lo Bo) as (oo' & Ho' & Lo' & _).
      exists bi, ii, bo, oo'. split; [exact Hi|]. split; [exact Li|]. split; [exact Ho' | exact Lo']. }
  assert (OBy : match gz_out g' with Some (_, s) => Forall (fun c => 0 <= c < 256) s | None => True end).
  { destruct Bf as [(Z0 & _ & _) | (Hp & _ & _ & bo & oo & _ & _ & Ho & Lo)].
    - rewrite (Bn Z0). exact I.
    - assert (Bo : byte_rng oo) by (unfold byte_rng; rewrite Ho in Bout; exact Bout).
      destruct (Bs Hp bo oo Ho Lo Bo) as (oo' & Ho' & _ & Bo'). rewrite Ho'. exact Bo'. }
  assert (RW' : GzReadRun.gz_rdW g').
  { unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in RW |- *.
    rewrite Ein, Etr. exact RW. }
  assert (MO' : GzReadRun.gz_msgok g') by (unfold GzReadRun.gz_msgok in MO |- *; rewrite Eer, Ems; exact MO).
  unfold INV, GzReadM.gz_rhinv, gz_ranges, gz_bytes_ok, gz_posbound, GzPathS.gz_path_ok.
  rewrite Emo, Efd, Epa, Esz, Ewa, Ein, Edi, Eju, Eho, Eag, Est, Eeo, Ele, Estr, Ere, Efi, Esk, Eer, Ems, Eni, Eai,
          Eao, Etr.
  assert (Rh' : gz_u32 (gz_have g')) by exact (conj H0 U).
  assert (Rp' : gz_s64 (gz_pos g')) by exact S.
  assert (Rpa' : gz_s32 (gz_past g')).
  { unfold gz_s32. clear - Pst. destruct Pst as [-> | ->]; lia. }
  destruct Rsk as (Rsk1 & Rsk2). destruct Rpb as ((Rpb1 & _) & _).
  refine (conj (conj Md (conj Hw (conj OB (conj H0 (conj Hx (conj Ai (conj An (conj Sk (conj Ag (conj Ef (conj Pst
           (conj Gs (conj Ss (conj Wt (conj Szb (conj Ns (conj Cr (conj Er Pa))))))))))))))))))
         (conj RW' (conj MO' (conj CP (conj EA (conj SZ _)))))).
  refine (conj Rh' (conj Rp' (conj Rmo (conj Rfd (conj Rsz (conj Rwa (conj Rdi (conj Rju (conj Rho (conj Rag
           (conj Rst (conj Reo (conj Rpa' (conj Rle (conj Rstr (conj Rre (conj Rfi (conj (conj Rsk1 Rsk2) (conj Rer
           (conj Rai (conj Rao (conj (conj Bpa (conj Bms (conj Bin OBy))) _)))))))))))))))))))))).
  split; [split; [exact Rpb1 | exact P1] | exact P2].
Qed.

 
 
 
Lemma s64_id : forall x, - 2 ^ 63 <= x < 2 ^ 63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. cbv zeta.
  destruct (Z_le_gt_dec 0 x) as [Hp|Hn].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2 ^ 63)); lia.
  - replace (x mod 2 ^ 64) with (x + 2 ^ 64).
    + destruct (Z.ltb_spec (x + 2 ^ 64) (2 ^ 63)); lia.
    + rewrite <- (Z_mod_plus_full x 1 (2 ^ 64)). rewrite Z.mod_small by lia. ring.
Qed.

Lemma rng_firstn : forall n s, byte_rng s -> byte_rng (firstn n s).
Proof. intros n s H. exact (GzReadRunPf.Forall_firstn_z _ n s H). Qed.
Lemma rng_skipn : forall n s, byte_rng s -> byte_rng (skipn n s).
Proof. intros n s H. exact (GzReadRunPf.Forall_skipn_z _ n s H). Qed.

 
Definition put_list (i c : Z) (o : list Z) : list Z := firstn (Z.to_nat i) o ++ [c mod 256] ++ skipn (S (Z.to_nat i)) o.

Lemma put_list_len : forall i c o, 0 <= i < Z.of_nat (length o) ->
  Z.of_nat (length (put_list i c o)) = Z.of_nat (length o).
Proof.
  intros i c o H. unfold put_list. rewrite !length_app, firstn_length, skipn_length. cbn [length].
  rewrite Nat.min_l by lia. lia.
Qed.

Lemma put_list_rng : forall i c o, byte_rng o -> byte_rng (put_list i c o).
Proof.
  intros i c o H. unfold put_list, byte_rng. apply Forall_app. split; [exact (rng_firstn _ _ H)|].
  apply Forall_app. split; [| exact (rng_skipn _ _ H)].
  constructor; [apply Z.mod_pos_bound; lia | constructor].
Qed.

 
Definition slide_list (w n : Z) (o : list Z) : list Z := firstn (Z.to_nat (w - n)) o ++ firstn (Z.to_nat n) o.

Lemma slide_list_len : forall w n o, 0 <= n <= w -> Z.of_nat (length o) = w ->
  Z.of_nat (length (slide_list w n o)) = w.
Proof.
  intros w n o H L. unfold slide_list. rewrite length_app, !firstn_length.
  rewrite !Nat.min_l by lia. lia.
Qed.

Lemma slide_list_rng : forall w n o, byte_rng o -> byte_rng (slide_list w n o).
Proof.
  intros w n o H. unfold slide_list, byte_rng. apply Forall_app.
  split; [exact (rng_firstn _ _ H) | exact (rng_firstn _ _ H)].
Qed.

 
Lemma inv_facts : forall g, INV g ->
  0 <= gz_have g /\ (0 < gz_have g -> 0 <= gz_next g /\ gz_next g + gz_have g <= 2 * gz_size g)
  /\ gz_size g <= 65536
  /\ ((gz_size g = 0 /\ gz_out g = None)
      \/ (0 < gz_size g /\ exists bo oo, gz_out g = Some (bo, oo) /\ Z.of_nat (length oo) = 2 * gz_size g))
  /\ (0 <= gz_skip g /\ 0 <= gz_pos g + gz_have g) /\ gz_pos g + gz_skip g + gz_have g <= GZ_OFF_MAX.
Proof.
  intros g (RH & _ & _ & _ & _ & _ & RG).
  destruct RH as (_ & _ & Bf & Hh & Hxx & _ & _ & _ & _ & _ & _ & _ & _ & _ & Szb & _).
  destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pb).
  split; [exact Hh|]. split; [exact Hxx|]. split; [exact Szb|]. split; [| exact Pb].
  destruct Bf as [(Z0 & _ & O0) | (Hp & _ & _ & bo & oo & _ & _ & Ho & Lo)].
  - left. exact (conj Z0 O0).
  - right. split; [exact Hp|]. exists bo, oo. exact (conj Ho Lo).
Qed.

 
 
 
Lemma push_same : forall c g, same_rest g (GzRdOpsM.gz_push c g).
Proof. intros c g. unfold same_rest. repeat split. Qed.
Lemma push_empty_same : forall c g, same_rest g (GzRdOpsM.gz_push_empty c g).
Proof. intros c g. unfold same_rest. repeat split. Qed.
Lemma slide_same : forall g, same_rest g (GzRdOpsM.gz_slide g).
Proof. intros g. unfold same_rest. repeat split. Qed.

Lemma push_out : forall c g, gz_out (GzRdOpsM.gz_push c g)
  = match gz_out g with Some (b, o) => Some (b, put_list (gz_next g - 1) c o) | None => None end.
Proof. intros c g. reflexivity. Qed.
Lemma push_empty_out : forall c g, gz_out (GzRdOpsM.gz_push_empty c g)
  = match gz_out g with Some (b, o) => Some (b, put_list (2 * gz_size g - 1) c o) | None => None end.
Proof. intros c g. reflexivity. Qed.
Lemma slide_out : forall g, gz_out (GzRdOpsM.gz_slide g)
  = match gz_out g with Some (b, o) => Some (b, slide_list (2 * gz_size g) (gz_have g) o) | None => None end.
Proof. intros g. reflexivity. Qed.

 
 
 
Lemma ungetc_inv_push : forall c g, 0 <= c < 2147483648 -> INV g -> 0 < gz_have g < 2 * gz_size g ->
  0 < gz_next g -> INV (GzRdOpsM.gz_push c g).
Proof.
  intros c g Hc I Hh Hn.
  destruct (inv_facts g I) as (H0 & Hx & Szb & Bf & (Sk & Pb1) & Pb2).
  destruct (Hx ltac:(lia)) as (Nx1 & Nx2).
  assert (Pe : SysState.s64 (gz_pos g - 1) = gz_pos g - 1) by (apply s64_id; unfold GZ_OFF_MAX in Pb2; lia).
  apply (inv_transfer g); [exact I | apply push_same | ..].
  - cbn [GzRdOpsM.gz_push gz_have gz_set_past gz_set_x gz_set_pos gz_set_next gz_set_have]. lia.
  - intros _. change (gz_next (GzRdOpsM.gz_push c g)) with (gz_next g - 1).
    change (gz_have (GzRdOpsM.gz_push c g)) with (gz_have g + 1). lia.
  - left. reflexivity.
  - intros Z0. lia.
  - intros Hp bo oo Ho Lo Bo. rewrite push_out, Ho.
    exists (put_list (gz_next g - 1) c oo). split; [reflexivity|].
    split; [rewrite put_list_len by lia; exact Lo | exact (put_list_rng _ _ _ Bo)].
  - change (gz_have (GzRdOpsM.gz_push c g)) with (gz_have g + 1). lia.
  - change (gz_pos (GzRdOpsM.gz_push c g)) with (SysState.s64 (gz_pos g - 1)).
    exact (SysStateBody.s64_range _).
  - change (gz_pos (GzRdOpsM.gz_push c g)) with (SysState.s64 (gz_pos g - 1)).
    change (gz_have (GzRdOpsM.gz_push c g)) with (gz_have g + 1). rewrite Pe. lia.
  - change (gz_pos (GzRdOpsM.gz_push c g)) with (SysState.s64 (gz_pos g - 1)).
    change (gz_have (GzRdOpsM.gz_push c g)) with (gz_have g + 1). rewrite Pe. lia.
Qed.

Lemma ungetc_inv_push_empty : forall c g, 0 <= c < 2147483648 -> INV g -> 0 < gz_size g -> gz_have g = 0 ->
  INV (GzRdOpsM.gz_push_empty c g).
Proof.
  intros c g Hc I Hs Hh.
  destruct (inv_facts g I) as (H0 & _ & Szb & Bf & (Sk & Pb1) & Pb2).
  assert (Pe : SysState.s64 (gz_pos g - 1) = gz_pos g - 1) by (apply s64_id; unfold GZ_OFF_MAX in Pb2; lia).
  apply (inv_transfer g); [exact I | apply push_empty_same | ..].
  - change (gz_have (GzRdOpsM.gz_push_empty c g)) with 1. lia.
  - intros _. change (gz_next (GzRdOpsM.gz_push_empty c g)) with (2 * gz_size g - 1).
    change (gz_have (GzRdOpsM.gz_push_empty c g)) with 1. lia.
  - left. reflexivity.
  - intros Z0. lia.
  - intros Hp bo oo Ho Lo Bo. rewrite push_empty_out, Ho.
    exists (put_list (2 * gz_size g - 1) c oo). split; [reflexivity|].
    split; [rewrite put_list_len by lia; exact Lo | exact (put_list_rng _ _ _ Bo)].
  - change (gz_have (GzRdOpsM.gz_push_empty c g)) with 1. lia.
  - change (gz_pos (GzRdOpsM.gz_push_empty c g)) with (SysState.s64 (gz_pos g - 1)).
    exact (SysStateBody.s64_range _).
  - change (gz_pos (GzRdOpsM.gz_push_empty c g)) with (SysState.s64 (gz_pos g - 1)).
    change (gz_have (GzRdOpsM.gz_push_empty c g)) with 1. rewrite Pe. lia.
  - change (gz_pos (GzRdOpsM.gz_push_empty c g)) with (SysState.s64 (gz_pos g - 1)).
    change (gz_have (GzRdOpsM.gz_push_empty c g)) with 1. rewrite Pe. lia.
Qed.

 
Lemma ungetc_inv_slide : forall g, INV g -> 0 < gz_have g < 2 * gz_size g -> INV (GzRdOpsM.gz_slide g).
Proof.
  intros g I Hh.
  destruct (inv_facts g I) as (H0 & _ & Szb & Bf & (Sk & Pb1) & Pb2).
  destruct I as (RH & RW & MO & CP & EA & SZ & RG).
  assert (Pst : gz_past g = 0 \/ gz_past g = 1).
  { destruct RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ps & _). exact Ps. }
  apply (inv_transfer g); [exact (conj RH (conj RW (conj MO (conj CP (conj EA (conj SZ RG)))))) | apply slide_same | ..].
  - change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g). lia.
  - intros _. change (gz_next (GzRdOpsM.gz_slide g)) with (2 * gz_size g - gz_have g).
    change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g). lia.
  - exact Pst.
  - intros Z0. lia.
  - intros Hp bo oo Ho Lo Bo. rewrite slide_out, Ho.
    exists (slide_list (2 * gz_size g) (gz_have g) oo). split; [reflexivity|].
    split; [apply slide_list_len; [lia | exact Lo] | exact (slide_list_rng _ _ _ Bo)].
  - change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g). lia.
  - change (gz_pos (GzRdOpsM.gz_slide g)) with (gz_pos g). unfold GZ_OFF_MAX in Pb2. lia.
  - change (gz_pos (GzRdOpsM.gz_slide g)) with (gz_pos g).
    change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g). lia.
  - change (gz_pos (GzRdOpsM.gz_slide g)) with (gz_pos g).
    change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g). lia.
Qed.

Lemma ungetc_slide_next : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g < 2 * gz_size g -> gz_next g = 0 ->
  0 < gz_next (GzRdOpsM.gz_slide g).
Proof.
  intros g _ Hh _. change (gz_next (GzRdOpsM.gz_slide g)) with (2 * gz_size g - gz_have g). lia.
Qed.

Lemma ungetc_inv_slide_push : forall c g, 0 <= c < 2147483648 -> INV g -> 0 < gz_have g < 2 * gz_size g ->
  gz_next g = 0 -> INV (GzRdOpsM.gz_push c (GzRdOpsM.gz_slide g)).
Proof.
  intros c g Hc I Hh Hn.
  apply ungetc_inv_push; [exact Hc | exact (ungetc_inv_slide g I Hh) | |].
  - change (gz_have (GzRdOpsM.gz_slide g)) with (gz_have g).
    change (gz_size (GzRdOpsM.gz_slide g)) with (gz_size g). exact Hh.
  - apply (ungetc_slide_next g); [destruct I as (RH & _); exact RH | exact Hh | exact Hn].
Qed.

 
Lemma ungetc_blks_push : forall c g, gz_blks (GzRdOpsM.gz_push c g) = gz_blks g.
Proof.
  intros c g. unfold gz_blks. rewrite push_out. destruct (gz_out g) as [[b o]|]; reflexivity.
Qed.
Lemma ungetc_blks_push_empty : forall c g, gz_blks (GzRdOpsM.gz_push_empty c g) = gz_blks g.
Proof.
  intros c g. unfold gz_blks. rewrite push_empty_out. destruct (gz_out g) as [[b o]|]; reflexivity.
Qed.
Lemma ungetc_blks_slide : forall g, gz_blks (GzRdOpsM.gz_slide g) = gz_blks g.
Proof.
  intros g. unfold gz_blks. rewrite slide_out. destruct (gz_out g) as [[b o]|]; reflexivity.
Qed.
