(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody ZHooksS GzErrorS GzReadM.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation SM := ZIface.SM.
#[local] Abbreviation gzhooks := ZHooksS.gzhooks.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).

 
Definition upd_at_length_stmt : Prop :=
  forall (l : list Z) (i : nat) (v : Z), length (GzReadM.upd_at l i v) = length l.
Definition write_at_length_stmt : Prop :=
  forall (l : list Z) (i : nat) (bs : list Z), length (GzReadM.write_at l i bs) = length l.
Definition fwd_copy_length_stmt : Prop :=
  forall (l : list Z) (src dst n : nat), length (GzReadM.fwd_copy l src dst n) = length l.
 
Definition fwd_copy_nth0_stmt : Prop :=
  forall (l : list Z) (q n j : nat), (q + n <= length l)%nat ->
    nth j (GzReadM.fwd_copy l q 0 n) 0 = if (j <? n)%nat then nth (q + j) l 0 else nth j l 0.
Definition fwd_copy_firstn0_stmt : Prop :=
  forall (l : list Z) (q n : nat), (q + n <= length l)%nat ->
    firstn n (GzReadM.fwd_copy l q 0 n) = firstn n (skipn q l).
Definition write_at_eq_stmt : Prop :=
  forall (l : list Z) (i : nat) (bs : list Z), (i + length bs <= length l)%nat ->
    GzReadM.write_at l i bs = firstn i l ++ bs ++ skipn (i + length bs) l.
 
Definition write_at_slice0_stmt : Prop :=
  forall (l : list Z) (i : nat) (bs : list Z), (i + length bs <= length l)%nat ->
    gz_slice (GzReadM.write_at l i bs) 0 (Z.of_nat (i + length bs)) = firstn i l ++ bs.

 
 
Definition sys_read_len_stmt : Prop :=
  forall (s : SysState.sysS) (e fd n : Z) (bn : bool), 0 <= n ->
    Z.of_nat (length (snd (fst (SysState.sys_read s e fd n bn)))) <= n.
 
Definition gz_load_loop_prefix_stmt : Prop :=
  forall (G : Type) (hk : gzhooks G) (fuel : nat) (fd len : Z) (acc : list Z) (gh : G) (ret : Z) (bytes : list Z)
         (gh' : G),
    GzReadM.gz_load_loop hk fuel fd len acc gh = Prog.MRet ((ret, bytes), gh') -> exists more, bytes = acc ++ more.
 
Definition gz_load_loop_len_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (fuel : nat) (fd len : Z) (acc : list Z) (gh : ZHooksS.zgS) (ret : Z) (bytes : list Z)
         (gh' : ZHooksS.zgS),
    0 <= len -> Z.of_nat (length acc) <= len ->
    GzReadM.gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc gh = Prog.MRet ((ret, bytes), gh') ->
    Z.of_nat (length bytes) <= len.
Definition gz_load_m_len_stmt : Prop :=
  forall (strerror_m : Z -> list Z) (garb : Z -> Z -> Z) (g : gzst) (len : Z) (gh : ZHooksS.zgS) (rc : Z)
         (bytes : list Z) (g1 : gzst) (gh' : ZHooksS.zgS),
    0 <= len ->
    GzReadM.gz_load_m strerror_m gzerr (ZHooksS.hooksS garb) g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
    Z.of_nat (length bytes) <= len.


Definition sys_read_ret_len_stmt : Prop :=
  forall (s : SysState.sysS) (e fd n : Z) (bn : bool), SysState.sys_wf s ->
    let '(ret, _, bytes, _) := SysState.sys_read s e fd n bn in 0 < ret -> Z.of_nat (length bytes) = ret.


Definition gz_load_loop_fuel_stmt : Prop :=
  forall (garb : Z -> Z -> Z) (f f' : nat) (fd len : Z) (acc : list Z) (gh : ZHooksS.zgS),
    SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= len ->
    (Z.to_nat (len - Z.of_nat (length acc)) < f)%nat -> (Z.to_nat (len - Z.of_nat (length acc)) < f')%nat ->
    GzReadM.gz_load_loop (ZHooksS.hooksS garb) f fd len acc gh = GzReadM.gz_load_loop (ZHooksS.hooksS garb) f' fd len acc gh.

 
 
Definition gz_error_h_shape_stmt : Prop :=
  forall (G : Type) (hk : gzhooks G) (g : gzst) (err : Z) (msg : option (list Z)) (gh : G) (g' : gzst) (gh' : G),
    GzErrorS.gz_error_h hk g err msg gh = Prog.MRet (g', gh') -> exists alloc, g' = gz_error_m g err msg alloc.
 
Definition gz_load_m_keeps_stmt : Prop :=
  forall (strerror_m : Z -> list Z) (G : Type) (hk : gzhooks G) (g : gzst) (len : Z) (gh : G) (rc : Z)
         (bytes : list Z) (g1 : gzst) (gh' : G),
    GzReadM.gz_load_m strerror_m gzerr hk g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
    (rc = 0 \/ rc = -1) /\ gz_in g1 = gz_in g /\ gz_out g1 = gz_out g /\ gz_size g1 = gz_size g
    /\ gz_avail_in g1 = gz_avail_in g /\ gz_next_in g1 = gz_next_in g
    /\ (GzReadM.gz_rhinv g -> GzReadM.gz_rhinv g1).
 
Definition gz_avail_m_rhinv_stmt : Prop :=
  forall (strerror_m : Z -> list Z) (garb : Z -> Z -> Z) (g : gzst) (gh : ZHooksS.zgS) (rc : Z) (g' : gzst)
         (gh' : ZHooksS.zgS),
    GzReadM.gz_rhinv g -> 0 < gz_size g ->
    GzReadM.gz_avail_m strerror_m gzerr (ZHooksS.hooksS garb) g gh = Prog.MRet ((rc, g'), gh') ->
    (rc = 0 \/ rc = -1) /\ GzReadM.gz_rhinv g'.

 
Definition gz_avail_ii (g : gzst) (ii : list Z) : list Z :=
  if gz_avail_in g =? 0 then ii
  else match gz_next_in g with
       | GpBuf q => if q =? 0 then ii else GzReadM.fwd_copy ii (Z.to_nat q) 0 (Z.to_nat (gz_avail_in g))
       | GpAt _ => ii
       end.
Definition gz_avail_tail (g : gzst) (bi : N) (ii1 : list Z) (r : Z * list Z * gzst) : Z * gzst :=
  let '(rc, bytes, g1) := r in
  let g2 := gz_set_in (Some (bi, GzReadM.write_at ii1 (Z.to_nat (gz_avail_in g)) bytes)) g1 in
  if rc =? -1 then (-1, g2)
  else (0, gz_set_next_in (GpBuf 0) (gz_set_avail_in (gz_avail_in g + Z.of_nat (length bytes)) g2)).
 
Definition gz_avail_m_err_stmt : Prop :=
  forall (strerror_m : Z -> list Z) (G : Type) (hk : gzhooks G) (g : gzst) (gh : G),
    gz_err g <> ZIface.Z_OK -> gz_err g <> ZIface.Z_BUF_ERROR ->
    GzReadM.gz_avail_m strerror_m gzerr hk g gh = Prog.MRet ((-1, g), gh).
 
Definition gz_avail_m_eof_stmt : Prop :=
  forall (strerror_m : Z -> list Z) (G : Type) (hk : gzhooks G) (g : gzst) (gh : G),
    (gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR) -> gz_eof g <> 0 ->
    GzReadM.gz_avail_m strerror_m gzerr hk g gh = Prog.MRet ((0, g), gh).


Definition gz_avail_m_load_stmt : Prop :=
  forall (strerror_m : Z -> list Z) (G : Type) (hk : gzhooks G) (g : gzst) (bi : N) (ii : list Z) (gh : G),
    (gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR) -> gz_eof g = 0 -> gz_in g = Some (bi, ii) ->
    exists k : (Z * list Z * gzst) * G -> Prog.M ((Z * gzst) * G),
      GzReadM.gz_avail_m strerror_m gzerr hk g gh
      = Prog.mbind (GzReadM.gz_load_m strerror_m gzerr hk (gz_set_in (Some (bi, gz_avail_ii g ii)) g)
                      (gz_size g - gz_avail_in g) gh) k
      /\ forall r gh1, k (r, gh1) = Prog.MRet (gz_avail_tail g bi (gz_avail_ii g ii) r, gh1).

 
 
Lemma upd_at_length : upd_at_length_stmt.
Proof.
  intros l. induction l as [|h t IH]; intros [|i] v; cbn; try reflexivity. f_equal. apply IH.
Qed.

Lemma write_at_length : write_at_length_stmt.
Proof.
  intros l i bs. revert l i. induction bs as [|b r IH]; intros l i; cbn; [reflexivity|].
  rewrite IH. exact (upd_at_length _ _ _).
Qed.

Lemma fwd_copy_length : fwd_copy_length_stmt.
Proof.
  intros l src dst n. revert l src dst. induction n as [|n IH]; intros l src dst; cbn; [reflexivity|].
  rewrite IH. exact (upd_at_length _ _ _).
Qed.

Lemma upd_at_nth : forall (l : list Z) (i : nat) (v : Z) (j : nat), (i < length l)%nat ->
  nth j (GzReadM.upd_at l i v) 0 = if (j =? i)%nat then v else nth j l 0.
Proof.
  intros l. induction l as [|h t IH]; intros i v j Hi; cbn in Hi; [lia|].
  destruct i as [|i], j as [|j]; cbn; try reflexivity. apply IH. lia.
Qed.

Lemma fwd_copy_nth_gen : forall (n : nat) (l : list Z) (d q : nat), (d + q + n <= length l)%nat -> forall j : nat,
  nth j (GzReadM.fwd_copy l (d + q) d n) 0
  = if ((d <=? j) && (j <? d + n))%nat then nth (q + j) l 0 else nth j l 0.
Proof.
  induction n as [|n IH]; intros l d q H j.
  - cbn [GzReadM.fwd_copy].
    destruct (Nat.leb_spec d j), (Nat.ltb_spec j (d + 0)); cbn [andb]; try reflexivity. lia.
  - cbn [GzReadM.fwd_copy].
    replace (S (d + q)) with (S d + q)%nat by lia.
    rewrite (IH _ (S d) q) by (rewrite (upd_at_length _ _ _); lia).
    rewrite !upd_at_nth by lia.
    destruct (Nat.leb_spec (S d) j), (Nat.ltb_spec j (S d + n)), (Nat.leb_spec d j), (Nat.ltb_spec j (d + S n));
      cbn [andb]; destruct (Nat.eqb_spec (q + j) d), (Nat.eqb_spec j d); try lia; try reflexivity;
      subst; f_equal; lia.
Qed.

Lemma fwd_copy_nth0 : fwd_copy_nth0_stmt.
Proof.
  intros l q n j H. exact (fwd_copy_nth_gen n l 0 q ltac:(lia) j).
Qed.

Lemma nth_firstn_lt : forall (l : list Z) (n k : nat), (k < n)%nat -> nth k (firstn n l) 0 = nth k l 0.
Proof.
  intros l. induction l as [|h t IH]; intros n k Hk; destruct n as [|n]; try lia; cbn; [destruct k; reflexivity|].
  destruct k as [|k]; [reflexivity|]. apply IH. lia.
Qed.

Lemma nth_skipn0 : forall (l : list Z) (q k : nat), nth k (skipn q l) 0 = nth (q + k) l 0.
Proof.
  intros l q. revert l. induction q as [|q IH]; intros l k; [reflexivity|].
  destruct l as [|h t]; cbn; [destruct k; reflexivity| apply IH].
Qed.

Lemma fwd_copy_firstn0 : fwd_copy_firstn0_stmt.
Proof.
  intros l q n H. apply nth_ext with (d := 0) (d' := 0).
  - rewrite !length_firstn, (fwd_copy_length _ _ _ _), length_skipn. lia.
  - intros k Hk. rewrite length_firstn, (fwd_copy_length _ _ _ _) in Hk.
    rewrite !nth_firstn_lt by lia. rewrite (fwd_copy_nth0 l q n k H). rewrite nth_skipn0.
    destruct (Nat.ltb_spec k n); [reflexivity| lia].
Qed.

Lemma firstn_upd_at : forall (l : list Z) (i : nat) (v : Z), (i < length l)%nat ->
  firstn (S i) (GzReadM.upd_at l i v) = firstn i l ++ [v].
Proof.
  intros l. induction l as [|h t IH]; intros i v Hi; cbn in Hi; [lia|].
  destruct i as [|i]; cbn; [reflexivity|]. f_equal. apply IH. lia.
Qed.

Lemma skipn_upd_at : forall (l : list Z) (i : nat) (v : Z) (k : nat), (i < k)%nat ->
  skipn k (GzReadM.upd_at l i v) = skipn k l.
Proof.
  intros l. induction l as [|h t IH]; intros i v k Hk; [destruct i; reflexivity|].
  destruct k as [|k]; [lia|]. destruct i as [|i]; cbn; [reflexivity|]. apply IH. lia.
Qed.

Lemma write_at_eq : write_at_eq_stmt.
Proof.
  intros l i bs. revert l i. induction bs as [|b r IH]; intros l i H.
  - cbn. rewrite Nat.add_0_r, firstn_skipn. reflexivity.
  - cbn [GzReadM.write_at length] in H |- *.
    rewrite IH by (rewrite (upd_at_length _ _ _); lia).
    rewrite firstn_upd_at by lia. rewrite skipn_upd_at by lia.
    replace (S i + length r)%nat with (i + S (length r))%nat by lia.
    rewrite <- app_assoc. reflexivity.
Qed.

Lemma write_at_slice0 : write_at_slice0_stmt.
Proof.
  intros l i bs H. unfold gz_slice.
  assert (S0 : forall X : list Z, skipn 0 X = X) by (intros; reflexivity).
  rewrite Z.sub_0_r, Nat2Z.id. replace (Z.to_nat 0) with 0%nat by reflexivity. rewrite S0.
  rewrite (write_at_eq l i bs H). rewrite app_assoc.
  rewrite firstn_app.
  assert (L : length (firstn i l ++ bs) = (i + length bs)%nat) by (rewrite length_app, length_firstn; lia).
  rewrite L, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
  apply firstn_all2. rewrite L. lia.
Qed.

 
#[local] Ltac run_step E :=
  revert E;
  match goal with
  | |- Prog.mbind ?X _ = _ -> _ =>
      let ER := fresh "ER" in
      destruct X as [[?v ?st]|? ?|?|?] eqn:ER; cbn [Prog.mbind fst snd]; intros E; [|discriminate E..]
  end.
#[local] Ltac sret_in E := unfold ZIface.sret in E; cbv beta in E.

 
Lemma slice_len : forall (l : list Z) (lo n : Z), (length (SysState.slice l lo n) <= Z.to_nat n)%nat.
Proof. intros l lo n. unfold SysState.slice. rewrite length_firstn. lia. Qed.

Lemma file_copy_out_len : forall (s : SysState.sysS) (pos k : Z),
  Z.of_nat (length (SysState.file_copy_out s pos k)) <= Z.max 0 k.
Proof.
  intros s pos k. unfold SysState.file_copy_out, SysState.zmin.
  rewrite length_app, repeat_length.
  destruct (pos <? SysState.FILE_MAX) eqn:EP.
  - destruct (SysState.FILE_MAX - pos <? k) eqn:EK.
    + pose proof (slice_len (SysState.s_bytes s) pos (SysState.FILE_MAX - pos)) as L.
      rewrite Z.ltb_lt in EP, EK. lia.
    + pose proof (slice_len (SysState.s_bytes s) pos k) as L. lia.
  - pose proof (slice_len (SysState.s_bytes s) pos 0) as L. lia.
Qed.

Lemma short_count_le : forall m arg, SysState.short_count m arg <= m - 1.
Proof.
  intros m arg. unfold SysState.short_count. cbv zeta.
  match goal with |- (if ?b then _ else _) <= _ => destruct b eqn:E end; [lia|].
  rewrite Z.gtb_ltb, Z.ltb_ge in E. exact E.
Qed.

Lemma sys_read_len : sys_read_len_stmt.
Proof.
  intros s e fd n bn Hn. unfold SysState.sys_read.
  destruct (SysState.tick s SysState.K_READ) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; [|cbn; lia].
  cbv zeta.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b eqn:?
         end;
    cbn [fst snd length]; try lia;
    (eapply Z.le_trans; [apply file_copy_out_len|]);
    try (match goal with |- context [SysState.short_count ?M ?A] => pose proof (short_count_le M A) end);
    repeat match goal with
           | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
           end;
    rewrite ?Z.gtb_ltb, ?Z.geb_leb in *; rewrite ?Z.ltb_lt, ?Z.ltb_ge in *; lia.
Qed.

Lemma gz_load_loop_prefix : gz_load_loop_prefix_stmt.
Proof.
  intros G hk fuel. induction fuel as [|f IH]; intros fd len acc gh ret bytes gh' E; cbn [GzReadM.gz_load_loop] in E.
  - sret_in E. injection E as _ <- _. exists []. rewrite app_nil_r. reflexivity.
  - unfold ZIface.sbind in E. run_step E. destruct v as [r bs].
    destruct (r <=? 0).
    + sret_in E. injection E as _ <- _. exists []. rewrite app_nil_r. reflexivity.
    + destruct (Z.of_nat (length acc) + r <? len).
      * destruct (IH _ _ _ _ _ _ _ E) as [more ->]. exists (bs ++ more). rewrite app_assoc. reflexivity.
      * sret_in E. injection E as _ <- _. exists bs. reflexivity.
Qed.

Lemma gz_load_loop_len : gz_load_loop_len_stmt.
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros fd len acc gh ret bytes gh' H0 Hacc E;
    cbn [GzReadM.gz_load_loop] in E.
  - sret_in E. injection E as _ <- _. exact Hacc.
  - unfold ZIface.sbind in E. cbn [ZHooksS.gh_read ZHooksS.hooksS] in E. unfold ZHooksS.sys_read_step in E.
    revert E.
    match goal with |- context [SysState.sys_read ?S ?EE fd ?Gt false] =>
      pose proof (sys_read_len S EE fd Gt false ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as L;
      destruct (SysState.sys_read S EE fd Gt false) as [[[r e'] bs] s'] eqn:ER
    end.
    cbn [fst snd] in L. cbn [Prog.mbind fst snd]. intros E.
    destruct (r <=? 0).
    + sret_in E. injection E as _ <- _. exact Hacc.
    + destruct (Z.of_nat (length acc) + r <? len) eqn:EL.
      * eapply IH; [exact H0| |exact E]. rewrite length_app, Nat2Z.inj_add. unfold GzReadM.GZ_LOAD_MAX in L. lia.
      * sret_in E. injection E as _ <- _. rewrite length_app, Nat2Z.inj_add. unfold GzReadM.GZ_LOAD_MAX in L. lia.
Qed.

 
Lemma gz_load_m_bytes : forall (strerror_m : Z -> list Z) (G : Type) (hk : gzhooks G) (g : gzst) (len : Z) (gh : G)
    (rc : Z) (bytes : list Z) (g1 : gzst) (gh' : G),
  GzReadM.gz_load_m strerror_m gzerr hk g len gh = Prog.MRet ((rc, bytes, g1), gh') ->
  exists gh0 ret gh2, ZHooksS.gh_set_errno hk 0 gh = Prog.MRet (tt, gh0)
    /\ GzReadM.gz_load_loop hk (S (Z.to_nat len)) (gz_fd g) len [] gh0 = Prog.MRet ((ret, bytes), gh2).
Proof.
  intros strerror_m G hk g len gh rc bytes g1 gh' E. unfold GzReadM.gz_load_m, ZIface.sbind in E.
  run_step E. destruct v. rename ER into ER1. run_step E. destruct v as [ret bs]. rename ER into ER2.
  enough (Hb : bs = bytes) by (subst bs; exists st, ret, st0; split; [reflexivity| exact ER2]).
  destruct (ret <? 0); cbv beta in E.
  - run_step E. destruct (v =? SysState.EAGAIN); cbv beta in E.
    + destruct (negb (length bs =? 0)%nat); cbv beta in E.
      * sret_in E. injection E as _ <- _ _. reflexivity.
      * run_step E. sret_in E. injection E as _ <- _ _. reflexivity.
    + run_step E. sret_in E. injection E as _ <- _ _. reflexivity.
  - destruct (ret =? 0); sret_in E; injection E as _ <- _ _; reflexivity.
Qed.

Lemma gz_load_m_len : gz_load_m_len_stmt.
Proof.
  intros strerror_m garb g len gh rc bytes g1 gh' H0 E.
  destruct (gz_load_m_bytes _ _ _ _ _ _ _ _ _ _ E) as (gh0 & ret & gh2 & _ & EL).
  refine (gz_load_loop_len garb (S (Z.to_nat len)) (gz_fd g) len [] gh0 ret bytes gh2 H0 _ EL). cbn. lia.
Qed.

 
Lemma tick_bytes : forall s k, SysState.s_bytes (snd (SysState.tick s k)) = SysState.s_bytes s.
Proof. intros s k. reflexivity. Qed.

Lemma file_copy_out_len_eq : forall (s : SysState.sysS) (pos k : Z),
  length (SysState.s_bytes s) = Z.to_nat SysState.FILE_MAX -> 0 <= pos -> 0 <= k ->
  Z.of_nat (length (SysState.file_copy_out s pos k)) = k.
Proof.
  intros s pos k HL Hp Hk. unfold SysState.file_copy_out, SysState.zmin, SysState.slice.
  rewrite length_app, repeat_length, length_firstn, length_skipn, HL.
  destruct (pos <? SysState.FILE_MAX) eqn:EP.
  - rewrite Z.ltb_lt in EP. destruct (SysState.FILE_MAX - pos <? k) eqn:EK.
    + rewrite Z.ltb_lt in EK. lia.
    + rewrite Z.ltb_ge in EK. lia.
  - rewrite Z.ltb_ge in EP. lia.
Qed.

Lemma sys_read_ret_len : sys_read_ret_len_stmt.
Proof.
  intros s e fd n bn WF. destruct WF as (HL & _). unfold SysState.sys_read.
  pose proof (tick_bytes s SysState.K_READ) as TB.
  destruct (SysState.tick s SysState.K_READ) as [en s1]. cbn [snd] in TB. rewrite <- TB in HL.
  destruct (SysState.desc_of s1 fd) as [d|]; [|cbn; lia].
  cbv zeta.
  repeat match goal with
         | |- context [if ?b then _ else _] => destruct b eqn:?
         end;
    cbn [fst snd]; intros Hpos; try lia;
    try (match goal with |- context [SysState.short_count ?M ?A] => pose proof (short_count_le M A) end);
    repeat match goal with
           | H : context [if ?b then _ else _] |- _ => destruct b eqn:?
           end;
    rewrite ?Bool.andb_true_iff, ?Bool.andb_false_iff in *;
    rewrite ?Z.gtb_ltb, ?Z.geb_leb in *; rewrite ?Z.ltb_lt, ?Z.ltb_ge, ?Z.leb_le, ?Z.leb_gt in *;
    (apply file_copy_out_len_eq; [exact HL| | lia]); lia.
Qed.

Lemma gz_load_loop_fuel : gz_load_loop_fuel_stmt.
Proof.
  intros garb f. induction f as [|f IH]; intros f' fd len acc gh WF Hacc Hf Hf'; [lia|].
  destruct f' as [|f']; [lia|].
  cbn [GzReadM.gz_load_loop]. unfold ZIface.sbind. cbn [ZHooksS.gh_read ZHooksS.hooksS]. unfold ZHooksS.sys_read_step.
  match goal with |- context [SysState.sys_read ?S ?EE fd ?Gt false] =>
    pose proof (SysStateBody.sys_read_wf S EE fd Gt false WF ltac:(unfold GzReadM.GZ_LOAD_MAX; lia)) as WF1;
    pose proof (sys_read_ret_len S EE fd Gt false WF) as RL;
    destruct (SysState.sys_read S EE fd Gt false) as [[[r e'] bs] s'] eqn:ER
  end.
  cbn [snd] in WF1. cbn [Prog.mbind fst snd].
  destruct (r <=? 0) eqn:Er; [reflexivity|].
  rewrite Z.leb_gt in Er. cbn beta iota in RL. specialize (RL Er).
  destruct (Z.of_nat (length acc) + r <? len) eqn:EL; [|reflexivity].
  rewrite Z.ltb_lt in EL.
  apply IH; cbn [ZHooksS.gs_sys ZHooksS.gs_with]; [exact WF1| | |]; rewrite length_app, Nat2Z.inj_add; lia.
Qed.

 
Lemma gz_error_h_shape : gz_error_h_shape_stmt.
Proof.
  intros G hk g err msg gh g' gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, ZIface.sbind in E.
  destruct (gz_msg_freed g) as [b|]; [run_step E| unfold ZIface.sret in E; cbn [Prog.mbind fst snd] in E].
  all: destruct msg as [s|]; [destruct (err =? ZIface.Z_MEM_ERROR)|]; cbv beta in E;
       [ sret_in E; injection E as <- _; exists None; reflexivity
       | run_step E; sret_in E; injection E as <- _; eexists; reflexivity
       | sret_in E; injection E as <- _; exists None; reflexivity ].
Qed.

#[local] Ltac rh_split H :=
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).

Lemma rhinv_set_again : forall g v, GzReadM.gz_rhinv g -> (v = 0 \/ v = 1) -> GzReadM.gz_rhinv (gz_set_again v g).
Proof.
  intros g v H Hv. rh_split H.
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj Hv (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_set_eof1 : forall g, GzReadM.gz_rhinv g -> GzReadM.gz_rhinv (gz_set_eof 1 g).
Proof.
  intros g H. rh_split H.
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj (or_intror eq_refl)
          (conj R11 (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_errmsg : forall g e m, GzReadM.gz_rhinv g ->
  In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  GzReadM.gz_rhinv (gz_set_errmsg e m g).
Proof.
  intros g e m H He. rh_split H.
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj He R19)))))))))))))))))).
Qed.

Lemma rhinv_error_m : forall g err msg alloc, GzReadM.gz_rhinv g ->
  In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  GzReadM.gz_rhinv (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc H He. unfold gz_error_m.
  assert (HM : In ZIface.Z_MEM_ERROR
     [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR])
    by (right; right; right; right; right; left; reflexivity).
  destruct msg as [s|]; [destruct (err =? ZIface.Z_MEM_ERROR); [|destruct alloc]|];
    apply rhinv_errmsg; assumption.
Qed.

Lemma rhinv_set_in : forall g bi ii ii', GzReadM.gz_rhinv g -> gz_in g = Some (bi, ii) -> length ii' = length ii ->
  GzReadM.gz_rhinv (gz_set_in (Some (bi, ii')) g).
Proof.
  intros g bi ii ii' H Hin Hl. rh_split H.
  assert (N3 : (gz_size (gz_set_in (Some (bi, ii')) g) = 0 /\ gz_in (gz_set_in (Some (bi, ii')) g) = None
                /\ gz_out (gz_set_in (Some (bi, ii')) g) = None)
            \/ (0 < gz_size (gz_set_in (Some (bi, ii')) g)
                /\ exists bi0 ii0 bo oo, gz_in (gz_set_in (Some (bi, ii')) g) = Some (bi0, ii0)
                     /\ Z.of_nat (length ii0) = gz_size (gz_set_in (Some (bi, ii')) g)
                     /\ gz_out (gz_set_in (Some (bi, ii')) g) = Some (bo, oo)
                     /\ Z.of_nat (length oo) = 2 * gz_size (gz_set_in (Some (bi, ii')) g))).
  { destruct R3 as [(_ & Hn & _)|(Hs & bi0 & ii0 & bo & oo & Hi & Hli & Ho & Hlo)];
      [rewrite Hin in Hn; discriminate Hn|].
    right. split; [exact Hs|]. exists bi, ii', bo, oo.
    rewrite Hin in Hi. injection Hi as <- <-. cbn [gz_set_in gz_in gz_size gz_out].
    split; [reflexivity|]. split; [rewrite Hl; exact Hli|]. split; [exact Ho| exact Hlo]. }
  exact (conj R1 (conj R2 (conj N3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

Lemma rhinv_avail_next0 : forall g a, GzReadM.gz_rhinv g -> 0 <= a <= gz_size g ->
  GzReadM.gz_rhinv (gz_set_next_in (GpBuf 0) (gz_set_avail_in a g)).
Proof.
  intros g a H Ha. rh_split H.
  assert (N7 : 0 < a -> exists q, GpBuf 0 = GpBuf q /\ 0 <= q /\ q + a <= gz_size g)
    by (intros _; exists 0; split; [reflexivity| lia]).
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj Ha (conj N7 (conj R8 (conj R9 (conj R10 (conj R11
          (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 R19)))))))))))))))))).
Qed.

#[local] Lemma in_errno : In ZIface.Z_ERRNO
  [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR].
Proof. right; right; left; reflexivity. Qed.

Lemma gz_load_m_keeps : gz_load_m_keeps_stmt.
Proof.
  intros strerror_m G hk g len gh rc bytes g1 gh' E. unfold GzReadM.gz_load_m, ZIface.sbind in E.
  run_step E. destruct v. run_step E. destruct v as [ret bs].
  destruct (ret <? 0); cbv beta in E.
  - run_step E. destruct (v =? SysState.EAGAIN); cbv beta in E.
    + destruct (negb (length bs =? 0)%nat); cbv beta in E.
      * sret_in E. injection E as <- _ <- _.
        split; [left; reflexivity|].
        refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _))))).
        intros Hr. apply rhinv_set_again; [apply rhinv_set_again; [exact Hr| left; reflexivity]| right; reflexivity].
      * run_step E. sret_in E. injection E as <- _ <- _.
        match goal with ER : @GzErrorS.gz_error_h _ _ _ _ _ _ = Prog.MRet (?w, _) |- _ =>
          destruct (gz_error_h_shape _ _ _ _ _ _ _ _ ER) as [alloc ->] end.
        split; [right; reflexivity|].
        refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try (destruct alloc; reflexivity).
        intros Hr. apply (rhinv_error_m _ _ _ alloc); [|exact in_errno].
        apply rhinv_set_again; [apply rhinv_set_again; [exact Hr| left; reflexivity]| right; reflexivity].
    + run_step E. sret_in E. injection E as <- _ <- _.
      match goal with ER : @GzErrorS.gz_error_h _ _ _ _ _ _ = Prog.MRet (?w, _) |- _ =>
        destruct (gz_error_h_shape _ _ _ _ _ _ _ _ ER) as [alloc ->] end.
      split; [right; reflexivity|].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); try (destruct alloc; reflexivity).
      intros Hr. apply (rhinv_error_m _ _ _ alloc); [|exact in_errno].
      apply rhinv_set_again; [exact Hr| left; reflexivity].
  - destruct (ret =? 0); sret_in E; injection E as <- _ <- _;
      (split; [left; reflexivity|]);
      refine (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl _))))); intros Hr.
    + apply rhinv_set_eof1. apply rhinv_set_again; [exact Hr| left; reflexivity].
    + apply rhinv_set_again; [exact Hr| left; reflexivity].
Qed.

 
Lemma gz_avail_m_err : gz_avail_m_err_stmt.
Proof.
  intros strerror_m G hk g gh E1 E2. unfold GzReadM.gz_avail_m.
  replace (gz_err g =? ZIface.Z_OK) with false by (symmetry; apply Z.eqb_neq; exact E1).
  replace (gz_err g =? ZIface.Z_BUF_ERROR) with false by (symmetry; apply Z.eqb_neq; exact E2).
  reflexivity.
Qed.

Lemma gz_avail_m_eof : gz_avail_m_eof_stmt.
Proof.
  intros strerror_m G hk g gh E1 E2. unfold GzReadM.gz_avail_m.
  replace ((gz_err g =? ZIface.Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR))%bool with true
    by (destruct E1 as [E1|E1]; rewrite E1; [rewrite Z.eqb_refl; reflexivity|];
        rewrite Z.eqb_refl, Bool.orb_true_r; reflexivity).
  replace (gz_eof g =? 0) with false by (symmetry; apply Z.eqb_neq; exact E2).
  reflexivity.
Qed.

Lemma gz_avail_m_load : gz_avail_m_load_stmt.
Proof.
  intros strerror_m G hk g bi ii gh E1 E2 E3.
  eexists. split.
  - unfold GzReadM.gz_avail_m.
    replace ((gz_err g =? ZIface.Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR))%bool with true
      by (destruct E1 as [E1|E1]; rewrite E1; [rewrite Z.eqb_refl; reflexivity|];
          rewrite Z.eqb_refl, Bool.orb_true_r; reflexivity).
    rewrite E2, E3. cbn [negb Z.eqb]. unfold ZIface.sbind. reflexivity.
  - intros [[rc bytes] g1] gh1. cbn [fst snd]. unfold gz_avail_tail, gz_avail_ii.
    destruct (rc =? -1); reflexivity.
Qed.

Lemma gz_avail_ii_length : forall g ii, length (gz_avail_ii g ii) = length ii.
Proof.
  intros g ii. unfold gz_avail_ii.
  destruct (gz_avail_in g =? 0); [reflexivity|].
  destruct (gz_next_in g) as [q|a]; [|reflexivity].
  destruct (q =? 0); [reflexivity| exact (fwd_copy_length _ _ _ _)].
Qed.

Lemma gz_avail_m_rhinv : gz_avail_m_rhinv_stmt.
Proof.
  intros strerror_m garb g gh rc g' gh' Hr Hs E.
  assert (Hc : (gz_err g = ZIface.Z_OK \/ gz_err g = ZIface.Z_BUF_ERROR)
               \/ (gz_err g <> ZIface.Z_OK /\ gz_err g <> ZIface.Z_BUF_ERROR)) by lia.
  destruct Hc as [HOK|[N1 N2]].
  2: { rewrite (gz_avail_m_err strerror_m _ _ g gh N1 N2) in E. injection E as <- <- _.
       split; [right; reflexivity| exact Hr]. }
  destruct (Z.eq_dec (gz_eof g) 0) as [He|He].
  2: { rewrite (gz_avail_m_eof strerror_m _ _ g gh HOK He) in E. injection E as <- <- _.
       split; [left; reflexivity| exact Hr]. }
  pose proof Hr as Hr0. rh_split Hr0.
  destruct R3 as [(Z0 & _ & _)|(_ & bi & ii & bo & oo & Hin & Hli & Ho & Hlo)]; [lia|].
  destruct (gz_avail_m_load strerror_m _ (ZHooksS.hooksS garb) g bi ii gh HOK He Hin) as (k & Ek & Kk).
  rewrite Ek in E. revert E.
  destruct (GzReadM.gz_load_m strerror_m gzerr (ZHooksS.hooksS garb) (gz_set_in (Some (bi, gz_avail_ii g ii)) g)
              (gz_size g - gz_avail_in g) gh) as [[[[rc0 bytes] g1] gh1]| | |] eqn:EL;
    cbn [Prog.mbind]; intros E; try discriminate E.
  rewrite Kk in E. injection E as ET _.
  pose proof (gz_load_m_keeps _ _ _ _ _ _ _ _ _ _ EL) as (Hrc & Ki & _ & Ks & Ka & Kn & KR).
  pose proof (fun H0 => gz_load_m_len _ _ _ _ _ _ _ _ _ H0 EL) as LB. specialize (LB ltac:(lia)).
  assert (Rin : GzReadM.gz_rhinv (gz_set_in (Some (bi, gz_avail_ii g ii)) g))
    by (apply (rhinv_set_in g bi ii); [exact Hr| exact Hin| apply gz_avail_ii_length]).
  specialize (KR Rin).
  cbn [gz_set_in gz_in gz_size gz_avail_in gz_next_in] in Ki, Ks, Ka, Kn.
  assert (R2' : GzReadM.gz_rhinv
                  (gz_set_in (Some (bi, GzReadM.write_at (gz_avail_ii g ii) (Z.to_nat (gz_avail_in g)) bytes)) g1))
    by (apply (rhinv_set_in g1 bi (gz_avail_ii g ii)); [exact KR| exact Ki| apply write_at_length]).
  unfold gz_avail_tail in ET. destruct (rc0 =? -1); injection ET as <- <-.
  - split; [right; reflexivity| exact R2'].
  - split; [left; reflexivity|]. apply rhinv_avail_next0; [exact R2'|].
    cbn [gz_set_in gz_size]. rewrite Ks. lia.
Qed.
