(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS SysState StrError GzErrorS GzRdOpsM GzReadFuel GzReadRun
  GzRunFacts GzRunS GzReadCP0 GzReadRunPf GzReadRunPd GzReadCarS GzReadCarPf GzReadUiPf GzReadSysPf
  GzReadTurnPf GzReadEndPf GzReadFacts GzRdSFuel GzErrorRun GzPathS GzGetsM GzReadFuelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
From Stdlib Require Import Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHead InflateState GzHeader.
Module RP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadRunPf.
Import ListNotations.
Open Scope Z_scope.

 
Lemma sbind_ret : forall {St A B} (m : ZIface.SM St A) (k : A -> ZIface.SM St B) s a s1,
  m s = MRet (a, s1) -> ZIface.sbind m k s = k a s1.
Proof. intros St A B m k s a s1 H. unfold ZIface.sbind. rewrite H. reflexivity. Qed.

 
Lemma GzRunFacts_short : forall m arg, 2 <= m -> 1 <= SysState.short_count m arg <= m - 1.
Proof. exact GzRunFacts.short_count_range. Qed.
Definition fl (s : SysState.sysS) (fd : Z) : Z :=
  match SysState.desc_of s fd with
  | Some d => if (0 <=? SysState.d_off d) && (SysState.d_off d <? SysState.s_size s)
              then SysState.s_size s - SysState.d_off d else 0
  | None => 0
  end.

Lemma fl_nonneg : forall s fd, 0 <= fl s fd.
Proof.
  intros s fd. unfold fl. destruct (SysState.desc_of s fd) as [d|]; [|lia].
  destruct ((0 <=? SysState.d_off d) && (SysState.d_off d <? SysState.s_size s)) eqn:E; [|lia].
  apply andb_prop in E as (_ & E). apply Z.ltb_lt in E. lia.
Qed.

Lemma fl_le_size : forall s fd, 0 <= SysState.s_size s -> fl s fd <= SysState.s_size s.
Proof.
  intros s fd S0. unfold fl. destruct (SysState.desc_of s fd) as [d|]; [|lia].
  destruct ((0 <=? SysState.d_off d) && (SysState.d_off d <? SysState.s_size s)) eqn:E; [|lia].
  apply andb_prop in E as (E & _). apply Z.leb_le in E. lia.
Qed.

 
Lemma fl_le_max : forall s fd, 0 <= SysState.s_size s ->
  (SysState.desc_of s fd <> None -> SysState.s_size s <= GZ_RD_FILE_MAX) -> fl s fd <= GZ_RD_FILE_MAX.
Proof.
  intros s fd S0 B. destruct (SysState.desc_of s fd) eqn:E.
  - pose proof (fl_le_size s fd S0). assert (Some d <> None) by discriminate. specialize (B H0). lia.
  - unfold fl. rewrite E. unfold GZ_RD_FILE_MAX. lia.
Qed.

 
Lemma tick_fds : forall s k en s1, SysState.tick s k = (en, s1) ->
  SysState.s_fds s1 = SysState.s_fds s /\ SysState.s_size s1 = SysState.s_size s.
Proof. intros s k en s1 H. unfold SysState.tick in H. injection H as _ <-. split; reflexivity. Qed.

Lemma desc_of_fds : forall s1 s fd, SysState.s_fds s1 = SysState.s_fds s ->
  SysState.desc_of s1 fd = SysState.desc_of s fd.
Proof. intros s1 s fd E. unfold SysState.desc_of, SysState.fd_slot. rewrite E. reflexivity. Qed.

Lemma fl_fds : forall s1 s fd, SysState.s_fds s1 = SysState.s_fds s -> SysState.s_size s1 = SysState.s_size s ->
  fl s1 fd = fl s fd.
Proof. intros s1 s fd E1 E2. unfold fl. rewrite (desc_of_fds s1 s fd E1), E2. reflexivity. Qed.

Lemma nth_set_middle : forall {A} (l : list A) (i : nat) (x d : A), (i < length l)%nat ->
  nth i (firstn i l ++ x :: skipn (S i) l) d = x.
Proof.
  intros A l i x d H. rewrite app_nth2; rewrite firstn_length_le by lia; [|lia].
  rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma length_set_middle : forall {A} (l : list A) (i : nat) (x : A), (i < length l)%nat ->
  length (firstn i l ++ x :: skipn (S i) l) = length l.
Proof.
  intros A l i x H. rewrite app_length, firstn_length_le by lia. cbn. rewrite skipn_length. lia.
Qed.



 
Lemma file_copy_out_length : forall s off k,
  length (SysState.s_bytes s) = Z.to_nat SysState.FILE_MAX -> 0 <= k -> (0 < k -> 0 <= off) ->
  Z.of_nat (length (SysState.file_copy_out s off k)) = k.
Proof.
  intros s off k L K0 O. unfold SysState.file_copy_out, SysState.slice, SysState.zmin.
  rewrite app_length, repeat_length, firstn_length, skipn_length, L.
  unfold SysState.FILE_MAX in *.
  destruct (off <? 1048576) eqn:E1.
  - apply Z.ltb_lt in E1. destruct (1048576 - off <? k) eqn:E2.
    + apply Z.ltb_lt in E2. assert (0 <= off) by lia. lia.
    + apply Z.ltb_ge in E2. destruct (Z.eq_dec k 0) as [->|NZ].
      * cbn. lia.
      * assert (0 <= off) by lia. lia.
  - cbn. lia.
Qed.



Lemma sys_read_fl : forall s e fd n r e' bs s',
  length (SysState.s_fds s) = Z.to_nat SysState.NFD ->
  length (SysState.s_bytes s) = Z.to_nat SysState.FILE_MAX -> 0 <= n ->
  SysState.sys_read s e fd n false = (r, e', bs, s') ->
  SysState.s_size s' = SysState.s_size s /\ length (SysState.s_fds s') = length (SysState.s_fds s) /\
  SysState.s_bytes s' = SysState.s_bytes s /\
  ((r = -1 /\ bs = [] /\ fl s' fd = fl s fd)
   \/ (0 <= r <= n /\ r <= fl s fd /\ Z.of_nat (length bs) = r /\ fl s' fd = fl s fd - r)).
Proof.
  intros s e fd n r e' bs s' LF LB N0 H. unfold SysState.sys_read in H.
  destruct (SysState.tick s SysState.K_READ) as [en s1] eqn:T.
  pose proof (tick_fds _ _ _ _ T) as (F1 & Z1).
  assert (B1 : SysState.s_bytes s1 = SysState.s_bytes s) by (unfold SysState.tick in T; injection T as _ <-; reflexivity).
  assert (FL1 : fl s1 fd = fl s fd) by exact (fl_fds s1 s fd F1 Z1).
  assert (KEEP : forall r0 e0, (r0, e0, @nil Z, s1) = (r, e', bs, s') -> r0 = -1 \/ r0 = 0 ->
            SysState.s_size s' = SysState.s_size s /\ length (SysState.s_fds s') = length (SysState.s_fds s) /\
            SysState.s_bytes s' = SysState.s_bytes s /\
            ((r = -1 /\ bs = [] /\ fl s' fd = fl s fd)
             \/ (0 <= r <= n /\ r <= fl s fd /\ Z.of_nat (length bs) = r /\ fl s' fd = fl s fd - r))).
  { intros r0 e0 E R0. injection E as <- _ <- <-. rewrite Z1, F1, B1, FL1.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct R0 as [->| ->]; [left; auto | right; pose proof (fl_nonneg s fd); cbn; lia]. }
  destruct (SysState.desc_of s1 fd) as [d|] eqn:D.
  2: { exact (KEEP _ _ H (or_introl eq_refl)). }
  destruct (SysState.d_acc d =? SysState.O_WRONLY); [exact (KEEP _ _ H (or_introl eq_refl))|].
  destruct (n >? SysState.SSIZE_MAX); [exact (KEEP _ _ H (or_introl eq_refl))|].
  destruct (SysState.rw_overflows (SysState.d_off d) n); [exact (KEEP _ _ H (or_introl eq_refl))|].
  cbn [andb negb] in H.
   
  set (m0 := if (0 <=? SysState.d_off d) && (SysState.d_off d <? SysState.s_size s1)
             then SysState.s_size s1 - SysState.d_off d else 0) in H.
  assert (M0 : 0 <= m0 /\ m0 = fl s1 fd /\ (0 < m0 -> 0 <= SysState.d_off d /\ SysState.d_off d + m0 = SysState.s_size s1)).
  { unfold m0, fl. rewrite D.
    destruct ((0 <=? SysState.d_off d) && (SysState.d_off d <? SysState.s_size s1)) eqn:E.
    - apply andb_prop in E as (E1 & E2). apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
    - lia. }
  set (m1 := if m0 >? n then n else m0) in H.
  set (m := if m1 >? SysState.MAX_RW_COUNT then SysState.MAX_RW_COUNT else m1) in H.
  assert (MB : 0 <= m <= n /\ m <= m0).
  { unfold m, m1. destruct (m0 >? n) eqn:E1; rewrite Z.gtb_ltb in E1; [apply Z.ltb_lt in E1|apply Z.ltb_ge in E1];
      (destruct (_ >? SysState.MAX_RW_COUNT) eqn:E2; rewrite Z.gtb_ltb in E2;
       [apply Z.ltb_lt in E2|apply Z.ltb_ge in E2]);
      unfold SysState.MAX_RW_COUNT in *; lia. }
   
  assert (FIN : forall k, 0 <= k <= m ->
            (k, e, SysState.file_copy_out s1 (SysState.d_off d) k,
             SysState.set_slot s1 (fd - SysState.FD_BASE) (SysState.set_off d (SysState.d_off d + k))) = (r, e', bs, s') ->
            SysState.s_size s' = SysState.s_size s /\ length (SysState.s_fds s') = length (SysState.s_fds s) /\
            SysState.s_bytes s' = SysState.s_bytes s /\
            ((r = -1 /\ bs = [] /\ fl s' fd = fl s fd)
             \/ (0 <= r <= n /\ r <= fl s fd /\ Z.of_nat (length bs) = r /\ fl s' fd = fl s fd - r))).
  { intros k K E. injection E as <- _ <- <-.
     
    assert (IX : 0 <= fd - SysState.FD_BASE < SysState.NFD /\ SysState.fd_slot s1 (fd - SysState.FD_BASE) = d).
    { unfold SysState.desc_of in D.
      destruct ((fd <? SysState.FD_BASE) || (fd >=? SysState.FD_BASE + SysState.NFD)) eqn:R; [discriminate|].
      apply orb_false_iff in R as (R1 & R2). apply Z.ltb_ge in R1. rewrite Z.geb_leb in R2. apply Z.leb_gt in R2.
      destruct (SysState.d_used (SysState.fd_slot s1 (fd - SysState.FD_BASE)) =? 0); [discriminate|].
      injection D as D. split; [lia | exact D]. }
    destruct IX as (IX & SL).
    assert (LT : (Z.to_nat (fd - SysState.FD_BASE) < length (SysState.s_fds s1))%nat).
    { rewrite F1, LF. unfold SysState.NFD in *. lia. }
    assert (DU : SysState.d_used d <> 0).
    { unfold SysState.desc_of in D.
      destruct ((fd <? SysState.FD_BASE) || (fd >=? SysState.FD_BASE + SysState.NFD)); [discriminate|].
      destruct (SysState.d_used (SysState.fd_slot s1 (fd - SysState.FD_BASE)) =? 0) eqn:U; [discriminate|].
      injection D as D. rewrite D in U. apply Z.eqb_neq in U. exact U. }
    assert (D' : SysState.desc_of (SysState.set_slot s1 (fd - SysState.FD_BASE) (SysState.set_off d (SysState.d_off d + k))) fd
                 = Some (SysState.set_off d (SysState.d_off d + k))).
    { unfold SysState.desc_of.
      assert (R : ((fd <? SysState.FD_BASE) || (fd >=? SysState.FD_BASE + SysState.NFD)) = false).
      { apply orb_false_iff. split; [apply Z.ltb_ge | rewrite Z.geb_leb; apply Z.leb_gt];
          unfold SysState.NFD, SysState.FD_BASE in *; lia. }
      rewrite R. unfold SysState.fd_slot, SysState.set_slot, SysState.with_fds. cbn [SysState.s_fds].
      rewrite (nth_set_middle _ _ _ _ LT). cbn [SysState.d_used SysState.set_off].
      apply Z.eqb_neq in DU. rewrite DU. reflexivity. }
    assert (SZ : SysState.s_size (SysState.set_slot s1 (fd - SysState.FD_BASE)
                   (SysState.set_off d (SysState.d_off d + k))) = SysState.s_size s1) by reflexivity.
    split; [rewrite SZ, Z1; reflexivity|].
    split; [unfold SysState.set_slot, SysState.with_fds; cbn [SysState.s_fds]; rewrite length_set_middle by exact LT;
            rewrite F1; reflexivity|].
    split; [unfold SysState.set_slot, SysState.with_fds; cbn [SysState.s_bytes]; exact B1|].
    right. destruct M0 as (M0a & M0b & M0c).
    split; [lia|]. split; [rewrite <- FL1; lia|].
    split.
    { apply file_copy_out_length; [rewrite B1; exact LB | lia | intros KP; apply M0c; lia]. }
    unfold fl at 1. rewrite D', SZ. cbn [SysState.d_off SysState.set_off]. rewrite <- FL1, <- M0b.
    destruct (Z.eq_dec k 0) as [->|NZ].
    - rewrite Z.add_0_r, Z.sub_0_r. unfold m0. reflexivity.
    - destruct (M0c ltac:(lia)) as (O1 & O2).
      destruct ((0 <=? SysState.d_off d + k) && (SysState.d_off d + k <? SysState.s_size s1)) eqn:E.
      + lia.
      + apply andb_false_iff in E as [E|E]; [apply Z.leb_gt in E | apply Z.ltb_ge in E]; lia. }
  destruct (SysState.entry_class SysState.K_READ en =? 1).
  { refine (FIN _ _ H). destruct (m >=? 2) eqn:E2.
    - apply Z.geb_le in E2. pose proof (GzRunFacts_short m (SysState.entry_arg SysState.K_READ en) E2). lia.
    - lia. }
  destruct (SysState.entry_class SysState.K_READ en =? 2); [exact (KEEP _ _ H (or_intror eq_refl))|].
  destruct (SysState.entry_class SysState.K_READ en =? 3); [exact (KEEP _ _ H (or_introl eq_refl))|].
  destruct (SysState.entry_class SysState.K_READ en =? 4); [exact (KEEP _ _ H (or_introl eq_refl))|].
  destruct ((SysState.entry_class SysState.K_READ en =? 5) && SysState.nonblock d); [exact (KEEP _ _ H (or_introl eq_refl))|].
  refine (FIN _ _ H). lia.
Qed.

 
Definition sysok (s : SysState.sysS) : Prop :=
  length (SysState.s_fds s) = Z.to_nat SysState.NFD /\ length (SysState.s_bytes s) = Z.to_nat SysState.FILE_MAX.

Lemma sysok_of_wf : forall s, SysState.sys_wf s -> sysok s.
Proof. intros s (B & _ & F & _). split; [exact F | exact B]. Qed.

 
Lemma read_hook_fl : forall garb fd n gh r gh',
  sysok (ZHooksS.gs_sys gh) -> 0 <= n ->
  ZHooksS.gh_read (ZHooksS.hooksS garb) fd n gh = MRet (r, gh') ->
  sysok (ZHooksS.gs_sys gh') /\ SysState.s_size (ZHooksS.gs_sys gh') = SysState.s_size (ZHooksS.gs_sys gh) /\
  ((fst r = -1 /\ snd r = [] /\ fl (ZHooksS.gs_sys gh') fd = fl (ZHooksS.gs_sys gh) fd)
   \/ (0 <= fst r <= n /\ fst r <= fl (ZHooksS.gs_sys gh) fd /\ Z.of_nat (length (snd r)) = fst r
       /\ fl (ZHooksS.gs_sys gh') fd = fl (ZHooksS.gs_sys gh) fd - fst r)).
Proof.
  intros garb fd n gh r gh' (LF & LB) N0 H. cbn [ZHooksS.gh_read ZHooksS.hooksS] in H.
  unfold ZHooksS.sys_read_step in H.
  destruct (SysState.sys_read (ZHooksS.gs_sys gh) (ZHooksS.gs_errno gh) fd n false) as [[[rr e'] bs] s'] eqn:E.
  injection H as <- <-. cbn [ZHooksS.gs_sys ZHooksS.gs_with fst snd].
  destruct (sys_read_fl _ _ _ _ _ _ _ _ LF LB N0 E) as (Z1 & F1 & B1 & R).
  split; [split; [rewrite F1; exact LF | rewrite B1; exact LB]|]. split; [exact Z1|]. exact R.
Qed.

 
Lemma gz_error_h_sys : forall garb g e m gh g' gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g e m gh = MRet (g', gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g e m gh g' gh' H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & gh1 & E1 & H).
  assert (S1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh).
  { unfold GzErrorS.gz_msg_free_h in E1. destruct (gz_msg_freed g).
    - cbn [ZHooksS.gh_free ZHooksS.hooksS] in E1. unfold ZHooksS.tramp_free in E1. injection E1 as _ <-. reflexivity.
    - apply GzReadCP0.sret_mret in E1 as (_ & ->). reflexivity. }
  destruct m as [s|].
  - destruct (e =? Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (_ & ->). exact S1.
    + apply GzReadCP0.sbind_mret in H as (ra & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (_ & ->).
      cbn [ZHooksS.gh_malloc ZHooksS.hooksS] in E2. unfold ZHooksS.tramp_alloc in E2.
      match type of E2 with context [if ?c then _ else _] => destruct c end;
        injection E2 as _ <-; exact S1.
  - apply GzReadCP0.sret_mret in H as (_ & ->). exact S1.
Qed.

 
Lemma gz_error_h_shape : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> exists a, g' = gz_error_m g e m a.
Proof.
  intros G hk g e m s g' s' H. unfold GzErrorS.gz_error_h in H.
  apply GzReadCP0.sbind_mret in H as (u & s1 & _ & H).
  destruct m as [str|].
  - destruct (e =? Z_MEM_ERROR).
    + apply GzReadCP0.sret_mret in H as (-> & _). exists None. reflexivity.
    + apply GzReadCP0.sbind_mret in H as (ra & s2 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      exists (option_map fst ra). reflexivity.
  - apply GzReadCP0.sret_mret in H as (-> & _). exists None. reflexivity.
Qed.

Lemma gz_error_m_fd : forall g e m a, gz_fd (gz_error_m g e m a) = gz_fd g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Lemma gz_error_h_fd : forall {G} (hk : ZHooksS.gzhooks G) g e m s g' s',
  GzErrorS.gz_error_h hk g e m s = MRet (g', s') -> gz_fd g' = gz_fd g.
Proof. intros G hk g e m s g' s' H. destruct (gz_error_h_shape hk g e m s g' s' H) as (a & ->). apply gz_error_m_fd. Qed.

 
Lemma gz_load_loop_fl : forall garb fuel fd len acc gh r gh',
  sysok (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= len ->
  gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc gh = MRet (r, gh') ->
  sysok (ZHooksS.gs_sys gh') /\ SysState.s_size (ZHooksS.gs_sys gh') = SysState.s_size (ZHooksS.gs_sys gh) /\
  fl (ZHooksS.gs_sys gh') fd + Z.of_nat (length (snd r)) = fl (ZHooksS.gs_sys gh) fd + Z.of_nat (length acc) /\
  Z.of_nat (length (snd r)) <= len.
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros fd len acc gh r gh' OK AL H; cbn [gz_load_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & ->). cbn. split; [exact OK|]. split; [reflexivity|]. split; [reflexivity|].
    exact AL. }
  apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh1 & E1 & H).
  assert (G0 : 0 <= Z.min (len - Z.of_nat (length acc)) GZ_LOAD_MAX) by (unfold GZ_LOAD_MAX; lia).
  destruct (read_hook_fl garb fd _ gh (ret, bytes) gh1 OK G0 E1) as (OK1 & Z1 & R). cbn [fst snd] in R.
  destruct R as [(-> & -> & F1) | (R0 & R1 & R2 & F1)].
  - cbn in H. apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
    split; [exact OK1|]. split; [exact Z1|]. split; [lia | exact AL].
  - destruct (ret <=? 0) eqn:E0.
    + apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. apply Z.leb_le in E0.
      split; [exact OK1|]. split; [exact Z1|]. split; [lia | exact AL].
    + destruct (Z.of_nat (length acc) + ret <? len) eqn:E2.
      * apply Z.ltb_lt in E2.
        assert (AL2 : Z.of_nat (length (acc ++ bytes)) <= len) by (rewrite app_length, Nat2Z.inj_add; lia).
        destruct (IH fd len (acc ++ bytes) gh1 r gh' OK1 AL2 H) as (OK2 & Z2 & F2 & L2).
        split; [exact OK2|]. split; [rewrite Z2; exact Z1|].
        split; [rewrite F2, app_length, Nat2Z.inj_add; lia | exact L2].
      * apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
        split; [exact OK1|]. split; [exact Z1|].
        rewrite app_length, Nat2Z.inj_add. split; [lia|]. lia.
Qed.

 
Lemma gz_load_fl : forall garb strerror_m g len gh r gh',
  sysok (ZHooksS.gs_sys gh) -> 0 <= len ->
  gz_load_m strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g len gh = MRet (r, gh') ->
  sysok (ZHooksS.gs_sys gh') /\ SysState.s_size (ZHooksS.gs_sys gh') = SysState.s_size (ZHooksS.gs_sys gh) /\
  fl (ZHooksS.gs_sys gh') (gz_fd g) + Z.of_nat (length (snd (fst r))) = fl (ZHooksS.gs_sys gh) (gz_fd g) /\
  Z.of_nat (length (snd (fst r))) <= len /\ gz_fd (snd r) = gz_fd g.
Proof.
  intros garb strerror_m g len gh r gh' OK L0 H. unfold gz_load_m in H.
  apply GzReadCP0.sbind_mret in H as (u & gh1 & E1 & H).
  assert (S1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh).
  { cbn [ZHooksS.gh_set_errno ZHooksS.hooksS] in E1. injection E1 as _ <-. reflexivity. }
  rewrite <- S1 in OK.
  apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & E2 & H).
  destruct (gz_load_loop_fl garb _ (gz_fd g) len [] gh1 (ret, bytes) gh2 OK ltac:(cbn; lia) E2) as (OK2 & Z2 & F2 & L2).
  cbn [snd length Z.of_nat] in F2, L2. rewrite S1 in Z2, F2. rewrite Z.add_0_r in F2.
   
  assert (FIN : forall g' gh3, ZHooksS.gs_sys gh3 = ZHooksS.gs_sys gh2 -> gz_fd g' = gz_fd g -> forall rc,
            ZIface.sret (rc, bytes, g') gh3 = MRet (r, gh') ->
            sysok (ZHooksS.gs_sys gh') /\ SysState.s_size (ZHooksS.gs_sys gh') = SysState.s_size (ZHooksS.gs_sys gh) /\
            fl (ZHooksS.gs_sys gh') (gz_fd g) + Z.of_nat (length (snd (fst r))) = fl (ZHooksS.gs_sys gh) (gz_fd g) /\
            Z.of_nat (length (snd (fst r))) <= len /\ gz_fd (snd r) = gz_fd g).
  { intros g' gh3 S3 FD rc E. apply GzReadCP0.sret_mret in E as (-> & ->). cbn [fst snd]. rewrite S3.
    split; [exact OK2|]. split; [exact Z2|]. split; [exact F2|]. split; [exact L2 | exact FD]. }
  destruct (ret <? 0).
  - apply GzReadCP0.sbind_mret in H as (e & gh3 & E3 & H).
    assert (S3 : ZHooksS.gs_sys gh3 = ZHooksS.gs_sys gh2).
    { cbn [ZHooksS.gh_errno ZHooksS.hooksS] in E3. injection E3 as _ <-. reflexivity. }
    destruct (e =? EAGAIN).
    + destruct (negb (length bytes =? 0)%nat).
      * refine (FIN _ gh3 S3 _ _ H). reflexivity.
      * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H).
        pose proof (gz_error_h_sys garb _ _ _ gh3 g2 gh4 E4) as S4.
        refine (FIN g2 gh4 _ _ _ H); [rewrite S4; exact S3|].
        rewrite (gz_error_h_fd _ _ _ _ _ _ _ E4). reflexivity.
    + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H).
      pose proof (gz_error_h_sys garb _ _ _ gh3 g2 gh4 E4) as S4.
      refine (FIN g2 gh4 _ _ _ H); [rewrite S4; exact S3|].
      rewrite (gz_error_h_fd _ _ _ _ _ _ _ E4). reflexivity.
  - destruct (ret =? 0); refine (FIN _ gh2 eq_refl _ _ H); reflexivity.
Qed.

 
Definition qm (g : gzst) (gh : ZHooksS.zgS) : Z := 2 * fl (ZHooksS.gs_sys gh) (gz_fd g) + gz_avail_in g.

Lemma gz_avail_fl : forall garb strerror_m g gh r gh',
  sysok (ZHooksS.gs_sys gh) -> 0 <= gz_avail_in g <= gz_size g ->
  gz_avail_m strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g gh = MRet (r, gh') ->
  sysok (ZHooksS.gs_sys gh') /\ SysState.s_size (ZHooksS.gs_sys gh') = SysState.s_size (ZHooksS.gs_sys gh) /\
  gz_fd (snd r) = gz_fd g /\ qm (snd r) gh' <= qm g gh.
Proof.
  intros garb strerror_m g gh r gh' OK AV H. unfold gz_avail_m in H.
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
  { apply GzReadCP0.sret_mret in H as (-> & ->). split; [exact OK|]. split; [reflexivity|]. split; [reflexivity | apply Z.le_refl]. }
  destruct (negb (gz_eof g =? 0)).
  { apply GzReadCP0.sret_mret in H as (-> & ->). split; [exact OK|]. split; [reflexivity|]. split; [reflexivity | apply Z.le_refl]. }
  destruct (gz_in g) as [[bi ii]|].
  2: { apply GzReadCP0.sret_mret in H as (-> & ->). split; [exact OK|]. split; [reflexivity|]. split; [reflexivity | apply Z.le_refl]. }
  apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
  pose proof (GzReadCP0.gz_load_frame strerror_m (ZHooksS.hooksS garb) _ _ gh ((rc, bytes), g1) gh1 E1) as (_ & AV1).
  assert (LL : 0 <= gz_size g - gz_avail_in g) by lia.
  destruct (gz_load_fl garb strerror_m _ _ gh ((rc, bytes), g1) gh1 OK LL E1) as (OK1 & Z1 & F1 & L1 & FD1).
  cbn [fst snd] in AV1, F1, L1, FD1.
  unfold qm. destruct (rc =? -1).
  - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. cbn [gz_fd gz_avail_in gz_set_in] in *.
    split; [exact OK1|]. split; [exact Z1|]. split; [exact FD1|]. rewrite FD1, AV1. lia.
  - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd]. cbn [gz_fd gz_avail_in gz_set_in gz_set_avail_in gz_set_next_in] in *.
    split; [exact OK1|]. split; [exact Z1|]. split; [exact FD1|]. rewrite FD1. lia.
Qed.

 
 
Lemma runLd_ex : forall {A} (n : A -> Z) j garb (m : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) own R gh,
  GzRunFacts.gz_runLd n j garb m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') /\ SysState.sys_wf (ZHooksS.gs_sys gh') /\
    exists kept, R a kept.
Proof.
  intros A n j garb m own R gh H W.
  destruct (H gh W) as (a & gh' & es & E & _ & _ & _ & _ & _ & _ & _ & _ & W' & R0).
  exists a, gh'. split; [exact E|]. split; [exact W'|]. exists (GzRunS.gz_kept own es). exact R0.
Qed.

Lemma dinv_avail : forall g, RP.dinv g -> 0 <= gz_avail_in g <= gz_size g.
Proof. intros g ((RH & _) & _ & _). destruct RH as (_ & _ & _ & _ & _ & AV & _). exact AV. Qed.

Lemma dinv_fuel_wbits : forall g z st, RP.dinv g -> gz_strm g = GzInf z st -> 8 <= InflateState.is_wbits st <= 15.
Proof.
  intros g z st ((RH & _) & _ & (_ & WQ & _)) HS.
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & R17 & _).
  exact (RP.wbits_range st (R17 z st HS) (WQ z st HS)).
Qed.

Section DecompStable.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

   
  Definition dm (g : gzst) (gh : ZHooksS.zgS) (had : Z) (acc : list Z) : Z :=
    qm g gh + (had - Z.of_nat (length acc)).

  Lemma dl_stable : forall n f g gh had ret acc,
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
    dm g gh had acc < Z.of_nat n -> (n <= f)%nat ->
    gz_decomp_loop StrError.strerror_m err hk f had ret acc g gh
    = gz_decomp_loop StrError.strerror_m err hk n had ret acc g gh.
  Proof.
    induction n as [|n IH]; intros f g gh had ret acc D W HA HH M NF.
    { exfalso. unfold dm, qm in M. pose proof (fl_nonneg (ZHooksS.gs_sys gh) (gz_fd g)). pose proof (dinv_avail g D). lia. }
    destruct f as [|f]; [lia|]. apply le_S_n in NF.
    cbn [gz_decomp_loop].
    destruct (runLd_ex _ _ _ _ _ _ gh (RP.refill_run garb g (gz_blks g) D (Permutation_refl _)) W)
      as ([rc g1] & gh1 & E1 & W1 & K1 & RF).
    rewrite (sbind_ret _ _ gh _ _ E1), (sbind_ret _ _ gh _ _ E1). cbv beta iota.
    destruct RF as (D1 & _ & _ & _ & S1 & _ & _ & _ & _). cbn [fst snd] in D1, S1.
     
    assert (Q1 : qm g1 gh1 <= qm g gh /\ gz_fd g1 = gz_fd g).
    { destruct (gz_avail_in g =? 0).
      - destruct (gz_avail_fl garb StrError.strerror_m g gh (rc, g1) gh1 (sysok_of_wf _ W) (dinv_avail g D) E1)
          as (_ & _ & FD & Q). exact (conj Q FD).
      - apply GzReadCP0.sret_mret in E1 as (E1 & ->). injection E1 as _ ->. split; [lia | reflexivity]. }
    destruct (rc =? -1) eqn:RC; [reflexivity|].
    destruct (gz_avail_in g1 =? 0) eqn:A1; [reflexivity|].
    destruct (gz_strm g1) as [| |z st] eqn:HS; [reflexivity | reflexivity|].
    set (zc := ZIface.mkZCall (gz_in_bytes g1) (had - Z.of_nat (length acc)) z).
    destruct (runLd_ex _ _ _ _ _ _ gh1
                (RP.gz_runLd_hm garb st zc ZIface.Z_NO_FLUSH GzHeader.gz_header_zero K1 (dinv_fuel_wbits g1 z st D1 HS)) W1)
      as ([[st' zr] hd'] & gh2 & E2 & W2 & _).
    rewrite (sbind_ret _ _ gh1 _ _ E2), (sbind_ret _ _ gh1 _ _ E2). cbv beta iota zeta.
    destruct ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) eqn:C1;
      [reflexivity|].
    destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:C2; [reflexivity|].
    destruct (ZIface.zr_rc zr =? ZIface.Z_DATA_ERROR) eqn:C3; [reflexivity|].
    destruct ((had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) =? 0) || (ZIface.zr_rc zr =? ZIface.Z_STREAM_END)) eqn:C4;
      [reflexivity|].
    apply orb_false_iff in C1 as (C1a & C1b). apply orb_false_iff in C4 as (C4a & C4b).
    apply Z.eqb_neq in C1a, C1b, C2, C3, C4a, C4b, RC, A1.
    pose proof (GzReadTurnPf.decomp_turn garb g (gz_blks g) gh had acc rc g1 gh1 z st st' zr hd' gh2
                  D (Permutation_refl _) W HA HH E1 RC A1 HS E2 C1a C1b C2 C3 C4b C4a) as T.
    cbv zeta in T. destruct T as (PR & D2 & HA2 & W2').
     
    assert (KZ : 0 <= ZIface.zr_consumed zr).
    { pose proof D1 as ((RH1 & _) & _ & ((WB1 & IB1) & WQ1 & UI1)).
      pose proof RH1 as (_ & _ & R3 & _ & _ & R6 & R7 & _ & _ & _ & _ & _ & R13 & _ & R15 & _ & R17 & R18 & R19).
      destruct (R7 ltac:(lia)) as (q0 & EQ & Q0 & QA).
      destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
      pose proof (R17 z st HS) as C4.
      destruct (WB1 z st HS) as (WBst & ZRz).
      assert (LEN : ZIface.zlength (gz_in_bytes g1) = gz_avail_in g1)
        by (apply (RP.in_bytes_len g1 bi ii q0 EI EQ Q0); lia).
      assert (LEN' : Z.of_nat (length (gz_in_bytes g1)) <= 65536) by (unfold ZIface.zlength in LEN; lia).
      assert (ZC : InflateInvCall.zcall_ok zc).
      { unfold zc, InflateInvCall.zcall_ok. cbn [ZIface.zc_input ZIface.zc_avail_out ZIface.zc_strm].
        unfold GzReadCarS.zrng in ZRz. destruct ZRz as (Z1' & Z2' & Z3' & Z4').
        split; [apply RP.in_bytes_ok; exact IB1|]. split; [rewrite LEN; lia|]. split; [lia|].
        exact (conj Z1' (conj Z2' (conj Z3' Z4'))). }
      destruct (GzReadUiPf.gz_inflate_hm_ui _ _ _ _ _ _ _ _ _ _ _ C4 (UI1 z st HS) LEN' ZC E2) as (_ & K0).
      exact K0. }
    apply IH; [exact D2 | exact W2' | exact HA2 | exact HH | | exact NF].
     
    assert (SY : ZHooksS.gs_sys gh2 = ZHooksS.gs_sys gh1)
      by exact (GzReadSysPf.gz_inflate_hm_sys garb st _ _ z gh1 _ gh2 E2).
    unfold dm, qm in *. destruct Q1 as (Q1 & FD1). unfold qm in Q1.
    rewrite SY. rewrite FD1 in Q1.
    destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr)));
      cbn [gz_fd gz_avail_in gz_set_junk gz_set_strm gz_set_avail_in gz_set_next_in GzReadTurnPf.GS.gz_avail_in
           GzReadTurnPf.GS.gz_set_junk GzReadTurnPf.GS.gz_set_strm GzReadTurnPf.GS.gz_set_avail_in
           GzReadTurnPf.GS.gz_set_next_in] in PR |- *;
      rewrite FD1; rewrite length_app, Nat2Z.inj_add in *; lia.
  Qed.
End DecompStable.

 
 
Lemma gz_load_loop_nil : forall garb f fd len gh r gh',
  sysok (ZHooksS.gs_sys gh) -> 0 <= len ->
  gz_load_loop (ZHooksS.hooksS garb) (S f) fd len [] gh = MRet (r, gh') -> snd r = [] -> fst r <= 0.
Proof.
  intros garb f fd len gh r gh' OK L0 H N. cbn [gz_load_loop] in H.
  apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh1 & E1 & H).
  assert (G0 : 0 <= Z.min (len - Z.of_nat (length (@nil Z))) GZ_LOAD_MAX) by (cbn; unfold GZ_LOAD_MAX; lia).
  destruct (read_hook_fl garb fd _ gh (ret, bytes) gh1 OK G0 E1) as (OK1 & _ & R). cbn [fst snd] in R.
  destruct (ret <=? 0) eqn:E0.
  { apply GzReadCP0.sret_mret in H as (-> & _). apply Z.leb_le in E0. exact E0. }
  apply Z.leb_gt in E0.
  destruct R as [(-> & _) | (_ & _ & LB & _)]; [lia|].
  destruct (Z.of_nat (length (@nil Z)) + ret <? len) eqn:E2.
  -  
    destruct (gz_load_loop_fl garb f fd len ([] ++ bytes) gh1 r gh' OK1 ltac:(cbn; rewrite LB; apply Z.ltb_lt in E2; cbn in E2; lia) H)
      as (_ & _ & _ & _).
    exfalso. clear -H N LB E0.
    assert (PRE : forall fuel acc gh0 r0 gh0', gz_load_loop (ZHooksS.hooksS garb) fuel fd len acc gh0 = MRet (r0, gh0') ->
                  (length acc <= length (snd r0))%nat).
    { induction fuel as [|k IH]; intros acc gh0 r0 gh0' E; cbn [gz_load_loop] in E.
      - apply GzReadCP0.sret_mret in E as (-> & _). cbn. lia.
      - apply GzReadCP0.sbind_mret in E as ([rt bs] & gh2 & _ & E).
        destruct (rt <=? 0); [apply GzReadCP0.sret_mret in E as (-> & _); cbn; lia|].
        destruct (Z.of_nat (length acc) + rt <? len).
        + pose proof (IH _ _ _ _ E). rewrite app_length in H0. lia.
        + apply GzReadCP0.sret_mret in E as (-> & _). cbn. rewrite app_length. lia. }
    pose proof (PRE _ _ _ _ _ H) as P. rewrite N in P. cbn in P. destruct bytes; [cbn in LB; lia | cbn in P; lia].
  - apply GzReadCP0.sret_mret in H as (-> & _). cbn in N. destruct bytes; [cbn in LB; lia | discriminate].
Qed.

Lemma gz_load_eof : forall garb strerror_m g len gh r gh',
  sysok (ZHooksS.gs_sys gh) -> 0 <= len ->
  gz_load_m strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g len gh = MRet (r, gh') ->
  fst (fst r) <> -1 -> snd (fst r) = [] -> gz_eof (snd r) <> 0.
Proof.
  intros garb strerror_m g len gh r gh' OK L0 H RC N. unfold gz_load_m in H.
  apply GzReadCP0.sbind_mret in H as (u & gh1 & E1 & H).
  assert (S1 : ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh)
    by (cbn [ZHooksS.gh_set_errno ZHooksS.hooksS] in E1; injection E1 as _ <-; reflexivity).
  rewrite <- S1 in OK.
  apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & E2 & H).
  destruct (ret <? 0) eqn:EN.
  - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H).
    destruct (e =? EAGAIN).
    + destruct (negb (length bytes =? 0)%nat) eqn:NB.
      * apply GzReadCP0.sret_mret in H as (-> & _). cbn in N. subst bytes. cbn in NB. discriminate.
      * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn in RC. exfalso. exact (RC eq_refl).
    + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
      cbn in RC. exfalso. exact (RC eq_refl).
  - destruct (ret =? 0) eqn:E0.
    + apply GzReadCP0.sret_mret in H as (-> & _). cbn. discriminate.
    + apply GzReadCP0.sret_mret in H as (-> & _). cbn in N. subst bytes.
      pose proof (gz_load_loop_nil garb _ (gz_fd g) len gh1 (ret, []) gh2 OK L0 E2 eq_refl) as LE. cbn in LE.
      apply Z.ltb_ge in EN. apply Z.eqb_neq in E0. lia.
Qed.

 
Lemma gz_avail_eof : forall garb strerror_m g gh rc g2 gh2,
  sysok (ZHooksS.gs_sys gh) -> 0 <= gz_avail_in g <= gz_size g -> gz_in g <> None ->
  gz_avail_m strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS garb) g gh = MRet ((rc, g2), gh2) ->
  rc <> -1 -> gz_avail_in g2 = 0 -> gz_eof g2 <> 0.
Proof.
  intros garb strerror_m g gh rc g2 gh2 OK AV IN H RC A0. unfold gz_avail_m in H.
  destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
  { apply GzReadCP0.sret_mret in H as (E & _). injection E as E0 _. exfalso. lia. }
  destruct (negb (gz_eof g =? 0)) eqn:EF.
  { apply GzReadCP0.sret_mret in H as (E & _). injection E as _ <-. apply negb_true_iff in EF.
    apply Z.eqb_neq in EF. exact EF. }
  destruct (gz_in g) as [[bi ii]|]; [|exfalso; exact (IN eq_refl)].
  apply GzReadCP0.sbind_mret in H as ([[rcl bytes] g1] & gh1 & E1 & H).
  assert (LL : 0 <= gz_size g - gz_avail_in g) by lia.
  destruct (rcl =? -1) eqn:RL.
  { apply GzReadCP0.sret_mret in H as (E & _). injection E as E0 _. exfalso. lia. }
  apply GzReadCP0.sret_mret in H as (E & _). injection E as _ EG. subst g2.
  cbn [gz_avail_in gz_set_next_in gz_set_avail_in gz_set_in gz_eof] in A0 |- *.
  assert (BN : bytes = []) by (destruct bytes; [reflexivity | cbn in A0; lia]).
  apply Z.eqb_neq in RL.
  exact (gz_load_eof garb strerror_m _ _ gh ((rcl, bytes), g1) gh1 OK LL E1 RL BN).
Qed.

 
Lemma turn_zc : forall g1 z st left, RP.dinv g1 -> gz_strm g1 = GzInf z st -> gz_avail_in g1 <> 0 ->
  0 <= left < 2 ^ 32 ->
  InflateInvCall.zcall_ok (ZIface.mkZCall (gz_in_bytes g1) left z)
  /\ Z.of_nat (length (gz_in_bytes g1)) <= 65536 /\ ZIface.zlength (gz_in_bytes g1) = gz_avail_in g1
  /\ GzReadCarS.car4 st /\ InflateInvCall.UI st.
Proof.
  intros g1 z st left D1 HS A1 LR.
  pose proof D1 as ((RH1 & _) & _ & ((WB1 & IB1) & WQ1 & UI1)).
  pose proof RH1 as (_ & _ & R3 & _ & _ & R6 & R7 & _ & _ & _ & _ & _ & R13 & _ & R15 & _ & R17 & R18 & R19).
  destruct (R7 ltac:(lia)) as (q0 & EQ & Q0 & QA).
  destruct R3 as [(Z0 & _) | (_ & bi & ii & bo & oo & EI & LI & EO & LO)]; [lia|].
  pose proof (R17 z st HS) as C4.
  destruct (WB1 z st HS) as (WBst & ZRz).
  assert (LEN : ZIface.zlength (gz_in_bytes g1) = gz_avail_in g1)
    by (apply (RP.in_bytes_len g1 bi ii q0 EI EQ Q0); lia).
  assert (LEN' : Z.of_nat (length (gz_in_bytes g1)) <= 65536) by (unfold ZIface.zlength in LEN; lia).
  split.
  { unfold InflateInvCall.zcall_ok. cbn [ZIface.zc_input ZIface.zc_avail_out ZIface.zc_strm].
    unfold GzReadCarS.zrng in ZRz. destruct ZRz as (Z1' & Z2' & Z3' & Z4').
    split; [apply RP.in_bytes_ok; exact IB1|]. split; [rewrite LEN; lia|]. split; [lia|].
    exact (conj Z1' (conj Z2' (conj Z3' Z4'))). }
  split; [exact LEN'|]. split; [exact LEN|]. split; [exact C4 | exact (UI1 z st HS)].
Qed.

 
Definition fresh (g : gzst) : bool :=
  match gz_strm g with
  | GzInf _ st => (InflateState.is_mode st =? InflateState.HEAD) && (InflateState.is_last st =? 0)
                  && (InflateState.is_bits st =? 0)
  | _ => false
  end.

Section DecompExit.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_h_qm : forall g e m gh g' gh',
    GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') ->
    qm g' gh' = qm g gh /\ gz_fd g' = gz_fd g /\ gz_eof g' = gz_eof g /\ gz_how g' = gz_how g.
  Proof.
    intros g e m gh g' gh' H.
    pose proof (gz_error_h_sys garb g e m gh g' gh' H) as S.
    destruct (gz_error_h_shape hk g e m gh g' gh' H) as (a & ->).
    unfold qm. rewrite S, gz_error_m_fd, GzReadCP0.gz_error_m_avail, GzReadCP0.gz_error_m_how.
    split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
    unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity.
  Qed.

  

  Lemma dl_exit : forall n g gh had ret acc r gh',
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
    ret <> ZIface.Z_STREAM_END -> dm g gh had acc < Z.of_nat n ->
    gz_decomp_loop StrError.strerror_m err hk n had ret acc g gh = MRet (r, gh') ->
    qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g /\ (length acc <= length (snd (fst r)))%nat
    /\ (fst (fst r) = ZIface.Z_STREAM_END \/ Z.of_nat (length (snd (fst r))) = had
        \/ (gz_avail_in (snd r) = 0 /\ gz_eof (snd r) <> 0)
        \/ (fst (fst r) <> Z_OK /\ fst (fst r) <> ZIface.Z_STREAM_END))
    /\ (fresh g = true -> fst (fst r) = ZIface.Z_STREAM_END -> length (snd (fst r)) = length acc ->
        qm (snd r) gh' < qm g gh).
  Proof.
    induction n as [|n IH]; intros g gh had ret acc r gh' D W HA HH RE M H.
    { exfalso. unfold dm, qm in M. pose proof (fl_nonneg (ZHooksS.gs_sys gh) (gz_fd g)). pose proof (dinv_avail g D). lia. }
    cbn [gz_decomp_loop] in H.
    destruct (runLd_ex _ _ _ _ _ _ gh (RP.refill_run garb g (gz_blks g) D (Permutation_refl _)) W)
      as ([rc g1] & gh1 & E1 & W1 & K1 & RF).
    rewrite (sbind_ret _ _ gh _ _ E1) in H. cbv beta iota in H.
    destruct RF as (D1 & _ & _ & _ & S1 & _ & SR & _ & _). cbn [fst snd] in D1, S1, SR.
    assert (Q1 : qm g1 gh1 <= qm g gh /\ gz_fd g1 = gz_fd g).
    { destruct (gz_avail_in g =? 0).
      - destruct (gz_avail_fl garb StrError.strerror_m g gh (rc, g1) gh1 (sysok_of_wf _ W) (dinv_avail g D) E1)
          as (_ & _ & FD & Q). exact (conj Q FD).
      - apply GzReadCP0.sret_mret in E1 as (E1 & ->). injection E1 as _ ->. split; [lia | reflexivity]. }
    destruct Q1 as (Q1 & FD1).
    assert (FR1 : fresh g1 = fresh g) by (unfold fresh; rewrite S1; reflexivity).
    destruct (rc =? -1) eqn:RC.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      apply Z.eqb_eq in RC. specialize (SR RC).
      pose proof D1 as ((RH1 & _) & _ & _). pose proof RH1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER & _).
      assert (NE : gz_err g1 <> ZIface.Z_STREAM_END).
      { cbn in ER. unfold ZIface.Z_STREAM_END. intros X. rewrite X in ER.
        unfold Z_OK, Z_BUF_ERROR, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR in ER.
        repeat (destruct ER as [ER|ER]; [cbv in ER; discriminate|]); exact ER. }
      split; [exact Q1|]. split; [exact FD1|]. split; [lia|].
      split.
      { right; right; right. split; [|exact NE]. unfold GzReadM.gz_serious in SR. intros X. rewrite X in SR. discriminate. }
      intros _ X. exfalso. exact (NE X). }
    apply Z.eqb_neq in RC.
    destruct (gz_avail_in g1 =? 0) eqn:A1.
    { apply Z.eqb_eq in A1.
      apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      assert (EOF1 : gz_eof g1 <> 0).
      { destruct (gz_avail_in g =? 0) eqn:A0.
        - pose proof D as ((RH & _) & SZ & _). pose proof RH as (_ & _ & R3 & _).
          assert (IN : gz_in g <> None) by (destruct R3 as [(Z0 & _) | (_ & bi & ii & _ & _ & EI & _)]; [lia | rewrite EI; discriminate]).
          exact (gz_avail_eof garb StrError.strerror_m g gh rc g1 gh1 (sysok_of_wf _ W) (dinv_avail g D) IN E1 RC A1).
        - apply GzReadCP0.sret_mret in E1 as (E1 & _). injection E1 as _ <-. apply Z.eqb_neq in A0. contradiction. }
      assert (F2 : qm g2 gh2 = qm g1 gh1 /\ gz_fd g2 = gz_fd g1 /\ gz_eof g2 = gz_eof g1 /\ gz_avail_in g2 = gz_avail_in g1).
      { destruct (gz_again g1 =? 0).
        - destruct (gz_error_h_qm _ _ _ _ _ _ E2) as (Qa & Fa & Ea & _). split; [exact Qa|]. split; [exact Fa|].
          split; [exact Ea|]. exact (proj2 (GzReadCP0.gz_error_h_frame _ _ _ _ _ _ _ E2)).
        - apply GzReadCP0.sret_mret in E2 as (-> & ->). repeat split. }
      destruct F2 as (Qa & Fa & Ea & Aa).
      split; [lia|]. split; [rewrite Fa; exact FD1|]. split; [lia|].
      split; [right; right; left; split; [rewrite Aa; exact A1 | rewrite Ea; exact EOF1]|].
      intros _ X. exfalso. exact (RE X). }
    apply Z.eqb_neq in A1.
    destruct (gz_strm g1) as [| |z st] eqn:HS.
    1, 2: (apply GzReadCP0.sret_mret in H as (-> & ->); cbn [fst snd];
           split; [exact Q1|]; split; [exact FD1|]; split; [lia|];
           split; [right; right; right; unfold Z_OK, ZIface.Z_STREAM_ERROR, ZIface.Z_STREAM_END; split; discriminate|];
           intros _ X; discriminate X).
    set (zc := ZIface.mkZCall (gz_in_bytes g1) (had - Z.of_nat (length acc)) z) in H.
    destruct (turn_zc g1 z st (had - Z.of_nat (length acc)) D1 HS A1 ltac:(lia)) as (ZC & LEN' & LEN & C4 & UI).
    destruct (runLd_ex _ _ _ _ _ _ gh1
                (RP.gz_runLd_hm garb st zc ZIface.Z_NO_FLUSH GzHeader.gz_header_zero K1 (dinv_fuel_wbits g1 z st D1 HS)) W1)
      as ([[st' zr] hd'] & gh2 & E2 & W2 & _).
    rewrite (sbind_ret _ _ gh1 _ _ E2) in H. cbv beta iota zeta in H.
    assert (SY : ZHooksS.gs_sys gh2 = ZHooksS.gs_sys gh1)
      by exact (GzReadSysPf.gz_inflate_hm_sys garb st _ _ z gh1 _ gh2 E2).
    destruct (GzReadUiPf.gz_inflate_hm_ui _ _ _ _ _ _ _ _ _ _ _ C4 UI LEN' ZC E2) as (_ & K0).
    pose proof (GzReadCarPf.hm_res _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E2) as RES.
    destruct RES as (_ & _ & _ & _ & _ & (_ & Kp) & _). cbn [fst snd] in Kp. rewrite LEN in Kp.
     
    set (q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end) in H.
    set (g2c := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                  (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr) (gz_set_next_in (GpBuf (q + ZIface.zr_consumed zr)) g1))) in H.
    assert (QC : qm g2c gh2 = qm g1 gh1 - ZIface.zr_consumed zr /\ gz_fd g2c = gz_fd g1).
    { unfold qm, g2c. cbn [gz_fd gz_avail_in gz_set_strm gz_set_avail_in gz_set_next_in]. rewrite SY. split; [lia | reflexivity]. }
    assert (QJ : forall b : bool, qm (if b then gz_set_junk 0 g2c else g2c) gh2 = qm g2c gh2
                           /\ gz_fd (if b then gz_set_junk 0 g2c else g2c) = gz_fd g2c
                           /\ gz_avail_in (if b then gz_set_junk 0 g2c else g2c) = gz_avail_in g2c)
      by (intros []; repeat split).
    set (b0 := 0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))) in H.
    set (g2 := if b0 then gz_set_junk 0 g2c else g2c) in H.
    destruct (QJ b0) as (QJ1 & QJ2 & QJ3). fold g2 in QJ1, QJ2, QJ3.
    assert (LA : (length acc <= length (acc ++ ZIface.zr_output zr))%nat) by (rewrite app_length; lia).
     
    assert (ERR : forall e m rr, rr <> Z_OK -> rr <> ZIface.Z_STREAM_END ->
              ZIface.sbind (GzErrorS.gz_error_h hk g2 e m) (fun g3 => ZIface.sret (rr, acc ++ ZIface.zr_output zr, g3)) gh2
              = MRet (r, gh') ->
              qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g /\ (length acc <= length (snd (fst r)))%nat
              /\ (fst (fst r) = ZIface.Z_STREAM_END \/ Z.of_nat (length (snd (fst r))) = had
                  \/ (gz_avail_in (snd r) = 0 /\ gz_eof (snd r) <> 0)
                  \/ (fst (fst r) <> Z_OK /\ fst (fst r) <> ZIface.Z_STREAM_END))
              /\ (fresh g = true -> fst (fst r) = ZIface.Z_STREAM_END -> length (snd (fst r)) = length acc ->
                  qm (snd r) gh' < qm g gh)).
    { intros e m rr N1 N2 E3. apply GzReadCP0.sbind_mret in E3 as (g3 & gh3 & E3 & E4).
      apply GzReadCP0.sret_mret in E4 as (-> & ->). cbn [fst snd].
      destruct (gz_error_h_qm _ _ _ _ _ _ E3) as (Q3 & F3 & _ & _).
      split; [rewrite Q3, QJ1; destruct QC as (QC & _); lia|].
      split; [rewrite F3, QJ2; destruct QC as (_ & QF); rewrite QF; exact FD1|].
      split; [exact LA|]. split; [right; right; right; exact (conj N1 N2)|]. intros _ X. exfalso. exact (N2 X). }
    destruct ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) eqn:C1.
    { apply orb_true_iff in C1. refine (ERR _ _ _ _ _ H);
        destruct C1 as [C1|C1]; apply Z.eqb_eq in C1; rewrite C1; unfold Z_OK, ZIface.Z_STREAM_ERROR, ZIface.Z_NEED_DICT,
        ZIface.Z_STREAM_END; discriminate. }
    destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:C2.
    { apply Z.eqb_eq in C2. refine (ERR _ _ _ _ _ H); rewrite C2; unfold Z_OK, ZIface.Z_MEM_ERROR, ZIface.Z_STREAM_END;
        discriminate. }
    destruct (ZIface.zr_rc zr =? ZIface.Z_DATA_ERROR) eqn:C3.
    { apply Z.eqb_eq in C3. destruct (gz_junk g2 =? 1).
      - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
        split.
        { unfold qm. cbn [gz_fd gz_avail_in gz_set_how gz_set_eof gz_set_avail_in]. rewrite QJ2.
          unfold g2c. cbn [gz_fd gz_set_strm gz_set_avail_in gz_set_next_in]. rewrite SY.
          unfold qm in Q1. pose proof (dinv_avail g1 D1). lia. }
        split; [cbn; rewrite QJ2; destruct QC as (_ & QF); rewrite QF; exact FD1|].
        split; [exact LA|].
        split; [right; right; left; cbn; split; [reflexivity | discriminate]|].
        intros _ X. unfold Z_OK, ZIface.Z_STREAM_END in X. discriminate X.
      - refine (ERR _ _ _ _ _ H); rewrite C3; unfold Z_OK, ZIface.Z_DATA_ERROR, ZIface.Z_STREAM_END; discriminate. }
    destruct ((had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) =? 0) || (ZIface.zr_rc zr =? ZIface.Z_STREAM_END)) eqn:C4'.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      split; [rewrite QJ1; destruct QC as (QC & _); lia|].
      split; [rewrite QJ2; destruct QC as (_ & QF); rewrite QF; exact FD1|].
      split; [exact LA|].
      split.
      { apply orb_true_iff in C4' as [C|C]; [right; left; apply Z.eqb_eq in C; lia | left; apply Z.eqb_eq in C; exact C]. }
      intros FRg EN LE.
       
      rewrite <- FR1 in FRg. unfold fresh in FRg. rewrite HS in FRg.
      apply andb_prop in FRg as (FRg & B3). apply andb_prop in FRg as (B1 & B2).
      apply Z.eqb_eq in B1, B2, B3.
      assert (N4 : ZIface.zlength (ZIface.zc_input zc) + 4 < 2 ^ 32) by (cbn; unfold ZIface.zlength; lia).
      pose proof (GzReadEndPf.hm_end_consumed (ZHooksS.gh_z hk) st zc GzHeader.gz_header_zero gh1 _ gh2
                    ZC N4 (proj1 C4) B1 B2 B3 E2 EN) as KC. cbn [fst snd] in KC.
      rewrite QJ1. destruct QC as (QC & _). lia. }
     
    apply orb_false_iff in C1 as (C1a & C1b). apply orb_false_iff in C4' as (C4a & C4b).
    apply Z.eqb_neq in C1a, C1b, C2, C3, C4a, C4b.
    pose proof (GzReadTurnPf.decomp_turn garb g (gz_blks g) gh had acc rc g1 gh1 z st st' zr hd' gh2
                  D (Permutation_refl _) W HA HH E1 RC A1 HS E2 C1a C1b C2 C3 C4b C4a) as T.
    cbv zeta in T. destruct T as (PR & D2 & HA2 & W2').
    assert (PR' : 0 < ZIface.zr_consumed zr \/ (0 < length (ZIface.zr_output zr))%nat).
    { destruct PR as [PR|PR]; [left | right; rewrite app_length in PR; lia].
      destruct (0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))); cbn in PR; lia. }
    assert (DM : dm g2 gh2 had (acc ++ ZIface.zr_output zr) < Z.of_nat n).
    { unfold dm. rewrite QJ1. destruct QC as (QC & _). rewrite QC.
      unfold dm in M. rewrite length_app, Nat2Z.inj_add. lia. }
    destruct (IH g2 gh2 had _ _ r gh' D2 W2' HA2 HH C4b DM H) as (I1 & I2 & I3 & I4 & I5).
    rewrite QJ1 in I1. destruct QC as (QC & QF).
    split; [clear -I1 QC Q1 K0; lia|].
    split; [rewrite I2, QJ2, QF; exact FD1|].
    split; [clear -LA I3; lia|]. split; [exact I4|].
    intros FRg EN LE.
     
    assert (LO : length (ZIface.zr_output zr) = 0%nat) by (clear -I3 LE; rewrite app_length in I3; lia).
    destruct PR' as [PR'|PR']; [|clear -PR' LO; lia].
    clear -I1 QC Q1 PR'. lia.
  Qed.

   
  Lemma dl_len : forall n g gh had ret acc r gh',
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> Z.of_nat (length acc) <= had -> had < 2 ^ 32 ->
    gz_decomp_loop StrError.strerror_m err hk n had ret acc g gh = MRet (r, gh') ->
    Z.of_nat (length (snd (fst r))) <= had.
  Proof.
    induction n as [|n IH]; intros g gh had ret acc r gh' D W HA HH H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). exact HA. }
    destruct (runLd_ex _ _ _ _ _ _ gh (RP.refill_run garb g (gz_blks g) D (Permutation_refl _)) W)
      as ([rc g1] & gh1 & E1 & W1 & K1 & RF).
    rewrite (sbind_ret _ _ gh _ _ E1) in H. cbv beta iota in H.
    destruct RF as (D1 & _).
    destruct (rc =? -1) eqn:RC; [apply GzReadCP0.sret_mret in H as (-> & ->); exact HA|].
    apply Z.eqb_neq in RC.
    destruct (gz_avail_in g1 =? 0) eqn:A1.
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & ->). exact HA. }
    apply Z.eqb_neq in A1.
    destruct (gz_strm g1) as [| |z st] eqn:HS.
    1, 2: (apply GzReadCP0.sret_mret in H as (-> & ->); exact HA).
    set (zc := ZIface.mkZCall (gz_in_bytes g1) (had - Z.of_nat (length acc)) z) in H.
    destruct (turn_zc g1 z st (had - Z.of_nat (length acc)) D1 HS A1 ltac:(lia)) as (ZC & LEN' & LEN & C4 & UI).
    destruct (runLd_ex _ _ _ _ _ _ gh1
                (RP.gz_runLd_hm garb st zc ZIface.Z_NO_FLUSH GzHeader.gz_header_zero K1 (dinv_fuel_wbits g1 z st D1 HS)) W1)
      as ([[st' zr] hd'] & gh2 & E2 & W2 & _).
    rewrite (sbind_ret _ _ gh1 _ _ E2) in H. cbv beta iota zeta in H.
    pose proof (GzReadCarPf.gz_inflate_hm_olen _ _ _ _ _ _ _ _ _ _ _ C4 LEN' ZC E2) as OL.
    assert (LA : Z.of_nat (length (acc ++ ZIface.zr_output zr)) <= had).
    { rewrite length_app, Nat2Z.inj_add. cbn [ZIface.zc_avail_out zc] in OL. lia. }
    set (q := match gz_next_in g1 with GpBuf q => q | GpAt _ => 0 end) in H.
    set (g2c := gz_set_strm (GzInf (ZIface.zr_strm zr) st')
                  (gz_set_avail_in (gz_avail_in g1 - ZIface.zr_consumed zr) (gz_set_next_in (GpBuf (q + ZIface.zr_consumed zr)) g1))) in H.
    set (b0 := 0 <? Z.of_nat (length (acc ++ ZIface.zr_output zr))) in H.
    set (g2 := if b0 then gz_set_junk 0 g2c else g2c) in H.
     
    assert (ERR : forall e m rr,
              ZIface.sbind (GzErrorS.gz_error_h hk g2 e m) (fun g3 => ZIface.sret (rr, acc ++ ZIface.zr_output zr, g3)) gh2
              = MRet (r, gh') -> Z.of_nat (length (snd (fst r))) <= had).
    { intros e m rr E3. apply GzReadCP0.sbind_mret in E3 as (g3 & gh3 & _ & E4).
      apply GzReadCP0.sret_mret in E4 as (-> & ->). exact LA. }
    destruct ((ZIface.zr_rc zr =? ZIface.Z_STREAM_ERROR) || (ZIface.zr_rc zr =? ZIface.Z_NEED_DICT)) eqn:C1.
    { exact (ERR _ _ _ H). }
    destruct (ZIface.zr_rc zr =? ZIface.Z_MEM_ERROR) eqn:C2.
    { exact (ERR _ _ _ H). }
    destruct (ZIface.zr_rc zr =? ZIface.Z_DATA_ERROR) eqn:C3.
    { destruct (gz_junk g2 =? 1); [apply GzReadCP0.sret_mret in H as (-> & ->); exact LA | exact (ERR _ _ _ H)]. }
    destruct ((had - Z.of_nat (length (acc ++ ZIface.zr_output zr)) =? 0) || (ZIface.zr_rc zr =? ZIface.Z_STREAM_END)) eqn:C4'.
    { apply GzReadCP0.sret_mret in H as (-> & ->). exact LA. }
    apply orb_false_iff in C1 as (C1a & C1b). apply orb_false_iff in C4' as (C4a & C4b).
    apply Z.eqb_neq in C1a, C1b, C2, C3, C4a, C4b.
    pose proof (GzReadTurnPf.decomp_turn garb g (gz_blks g) gh had acc rc g1 gh1 z st st' zr hd' gh2
                  D (Permutation_refl _) W HA HH E1 RC A1 HS E2 C1a C1b C2 C3 C4b C4a) as T.
    cbv zeta in T. destruct T as (_ & D2 & HA2 & W2').
    exact (IH g2 gh2 had _ _ r gh' D2 W2' HA2 HH H).
  Qed.

   
  Lemma dm_stable : forall n f g gh tgt had,
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 <= had < 2 ^ 32 ->
    dm g gh had [] < Z.of_nat n -> (n <= f)%nat ->
    gz_decomp_m StrError.strerror_m err hk f g tgt had gh = gz_decomp_m StrError.strerror_m err hk n g tgt had gh.
  Proof.
    intros n f g gh tgt had D W HA M NF. unfold gz_decomp_m, ZIface.sbind.
    rewrite (dl_stable garb n f g gh had Z_OK [] D W ltac:(cbn; lia) ltac:(lia) M NF). reflexivity.
  Qed.

  

  Lemma dout_exit : forall n g gh r gh',
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 2 * gz_size g < 2 ^ 32 ->
    dm g gh (2 * gz_size g) [] < Z.of_nat n ->
    gz_decomp_m StrError.strerror_m err hk n g GzToOut (2 * gz_size g) gh = MRet (r, gh') ->
    qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g /\ gz_have (snd r) = Z.of_nat (length (snd (fst r)))
    /\ (fst (fst r) <> -1 -> snd (fst r) = [] -> (gz_eof (snd r) = 0 \/ 0 < gz_avail_in (snd r)) ->
        gz_how (snd r) = LOOK /\ (fresh g = true -> qm (snd r) gh' < qm g gh)).
  Proof.
    intros n g gh r gh' D W HS M H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof D as (_ & SZ & _).
    destruct (dl_exit n g gh (2 * gz_size g) Z_OK [] _ gh1 D W ltac:(cbn; lia) HS
                ltac:(unfold Z_OK, ZIface.Z_STREAM_END; discriminate) M E1) as (X1 & X2 & _ & X4 & X5).
    cbn [fst snd] in X1, X2, X4, X5.
     
    set (g2 := match gz_out g1 with
               | Some (bo, oo) => gz_set_x (Z.of_nat (length bytes)) 0 (gz_pos g1) (gz_set_out (Some (bo, write_at oo 0 bytes)) g1)
               | None => gz_set_have (Z.of_nat (length bytes)) g1
               end) in H.
    assert (G2 : qm g2 gh1 = qm g1 gh1 /\ gz_fd g2 = gz_fd g1 /\ gz_eof g2 = gz_eof g1 /\ gz_avail_in g2 = gz_avail_in g1
                 /\ gz_have g2 = Z.of_nat (length bytes))
      by (unfold g2, qm; destruct (gz_out g1) as [[bo oo]|]; repeat split).
    destruct G2 as (G2a & G2b & G2c & G2d & G2e).
    destruct (ret =? ZIface.Z_STREAM_END) eqn:EN.
    - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      split; [unfold qm in *; cbn; unfold qm in G2a; lia|].
      split; [cbn; rewrite G2b; exact X2|].
      split; [cbn; exact G2e|].
      intros _ BN _. split; [reflexivity|].
      intros FR. apply Z.eqb_eq in EN. subst bytes. specialize (X5 FR EN eq_refl).
      unfold qm in *. cbn. lia.
    - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      split; [rewrite G2a; exact X1|]. split; [rewrite G2b; exact X2|]. split; [exact G2e|].
      intros RC BN EV. subst bytes. exfalso.
      apply Z.eqb_neq in EN.
      destruct X4 as [X4|[X4|[(X4a & X4b)|(X4a & X4b)]]].
      + exact (EN X4).
      + cbn in X4. lia.
      + rewrite G2c, G2d in EV. destruct EV; lia.
      + destruct (ret =? Z_OK) eqn:EO; [apply Z.eqb_eq in EO; exact (X4a EO) | exact (RC eq_refl)].
  Qed.

  

  Lemma duser_exit : forall n g gh m r gh',
    RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> 0 < m < 2 ^ 32 ->
    dm g gh m [] < Z.of_nat n ->
    gz_decomp_m StrError.strerror_m err hk n g GzToUser m gh = MRet (r, gh') ->
    qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g /\ Z.of_nat (length (snd (fst r))) <= m
    /\ gz_have (snd r) = Z.of_nat (length (snd (fst r)))
    /\ (fst (fst r) <> -1 -> snd (fst r) = [] -> (gz_eof (snd r) = 0 \/ 0 < gz_avail_in (snd r)) ->
        gz_how (snd r) = LOOK /\ (fresh g = true -> qm (snd r) gh' < qm g gh)).
  Proof.
    intros n g gh m r gh' D W HM M H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    destruct (dl_exit n g gh m Z_OK [] _ gh1 D W ltac:(cbn; lia) ltac:(lia)
                ltac:(unfold Z_OK, ZIface.Z_STREAM_END; discriminate) M E1) as (X1 & X2 & _ & X4 & X5).
    pose proof (dl_len n g gh m Z_OK [] _ gh1 D W ltac:(cbn; lia) ltac:(lia) E1) as XL.
    cbn [fst snd] in X1, X2, X4, X5, XL.
    cbv beta iota zeta in H.
    destruct (ret =? ZIface.Z_STREAM_END) eqn:EN.
    - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      split; [unfold qm in *; cbn; lia|]. split; [cbn; exact X2|]. split; [exact XL|]. split; [reflexivity|].
      intros _ BN _. split; [reflexivity|].
      intros FR. apply Z.eqb_eq in EN. subst bytes. specialize (X5 FR EN eq_refl). unfold qm in *. cbn. lia.
    - apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
      split; [unfold qm in *; cbn; lia|]. split; [cbn; exact X2|]. split; [exact XL|]. split; [reflexivity|].
      intros RC BN EV. subst bytes. exfalso. apply Z.eqb_neq in EN.
      destruct X4 as [X4|[X4|[(X4a & X4b)|(X4a & X4b)]]].
      + exact (EN X4).
      + cbn in X4. lia.
      + cbn in EV. destruct EV; lia.
      + destruct (ret =? Z_OK) eqn:EO; [apply Z.eqb_eq in EO; exact (X4a EO) | exact (RC eq_refl)].
  Qed.
End DecompExit.

 
Lemma gz_error_m_keep : forall g e m a,
  gz_strm (gz_error_m g e m a) = gz_strm g /\ gz_have (gz_error_m g e m a) = gz_have g
  /\ gz_size (gz_error_m g e m a) = gz_size g /\ gz_in (gz_error_m g e m a) = gz_in g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; repeat split. Qed.

Section LookExit.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_h_keep : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') ->
    ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh /\ gz_fd g' = gz_fd g /\ gz_strm g' = gz_strm g /\ gz_have g' = gz_have g
    /\ gz_how g' = gz_how g /\ gz_avail_in g' = gz_avail_in g /\ gz_size g' = gz_size g /\ gz_in g' = gz_in g.
  Proof.
    intros g e m gh g' gh' H. pose proof (gz_error_h_sys garb g e m gh g' gh' H) as S.
    destruct (gz_error_h_shape hk g e m gh g' gh' H) as (a & ->).
    destruct (gz_error_m_keep g e m a) as (K1 & K2 & K3 & K4).
    split; [exact S|]. split; [apply gz_error_m_fd|]. split; [exact K1|]. split; [exact K2|].
    split; [apply GzReadCP0.gz_error_m_how|]. split; [apply GzReadCP0.gz_error_m_avail|]. split; [exact K3 | exact K4].
  Qed.

   
  Lemma gz_load_keep : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_strm (snd r) = gz_strm g /\ gz_have (snd r) = gz_have g /\ gz_how (snd r) = gz_how g /\ gz_in (snd r) = gz_in g.
  Proof.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). repeat split.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          destruct (gz_error_h_keep _ _ _ _ _ _ E4) as (_ & _ & K1 & K2 & K3 & _ & _ & K4).
          cbn [snd]. rewrite K1, K2, K3, K4. repeat split.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        destruct (gz_error_h_keep _ _ _ _ _ _ E4) as (_ & _ & K1 & K2 & K3 & _ & _ & K4).
        cbn [snd]. rewrite K1, K2, K3, K4. repeat split.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); repeat split.
  Qed.

   
  Lemma gz_avail_keep : forall g gh r gh', gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_strm (snd r) = gz_strm g /\ gz_have (snd r) = gz_have g /\ gz_how (snd r) = gz_how g.
  Proof.
    intros g gh r gh' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); repeat split|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); repeat split|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); repeat split].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    destruct (gz_load_keep _ _ _ _ _ E1) as (K1 & K2 & K3 & _). cbn [snd] in K1, K2, K3.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite ?K1, ?K2, ?K3; repeat split.
  Qed.

  Lemma gz_avail_nonneg : forall g gh r gh', 0 <= gz_avail_in g ->
    gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') -> 0 <= gz_avail_in (snd r).
  Proof.
    intros g gh r gh' A0 H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); exact A0|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); exact A0|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); exact A0].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (GzReadCP0.gz_load_frame StrError.strerror_m hk _ _ gh ((rc, bytes), g1) gh1 E1) as (_ & AV). cbn in AV.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; [rewrite AV; exact A0 | lia].
  Qed.

   
  Lemma gz_inf_reset_fresh : forall g z st gh g' gh', gz_strm g = GzInf z st -> GzReadCarS.car4 st ->
    gz_inf_reset hk g gh = MRet (g', gh') ->
    fresh g' = true /\ ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh /\ gz_fd g' = gz_fd g /\ gz_have g' = gz_have g
    /\ gz_avail_in g' = gz_avail_in g /\ gz_how g' = gz_how g.
  Proof.
    intros g z st gh g' gh' HS C4 H. unfold gz_inf_reset in H. rewrite HS in H.
    apply GzReadCP0.sbind_mret in H as ([[st' z'] rc] & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
    destruct (GzReadEndPf.resetH_fresh _ st z gh st' z' rc gh1 (GzReadEndPf.car_check st (proj1 C4)) E1) as (M1 & M2 & M3).
    split.
    { unfold fresh. cbn [gz_strm gz_set_strm]. rewrite M1, M2, M3. rewrite !Z.eqb_refl. reflexivity. }
    split; [exact (GzReadSysPf.gz_resetH_sys garb st z gh _ gh1 E1)|]. repeat split.
  Qed.

   
  Lemma gz_look_alloc_exit : forall g gh ok g1 gh1, GzReadM.gz_rhinv g ->
    gz_look_alloc err hk g gh = MRet ((ok, g1), gh1) ->
    ZHooksS.gs_sys gh1 = ZHooksS.gs_sys gh /\ gz_fd g1 = gz_fd g /\ gz_have g1 = gz_have g /\ gz_how g1 = gz_how g
    /\ (gz_avail_in g1 = gz_avail_in g \/ gz_avail_in g1 = 0) /\ 0 <= gz_avail_in g1 <= gz_size g1
    /\ (ok = true -> 0 < gz_size g1 /\ gz_in g1 <> None /\ exists z st, gz_strm g1 = GzInf z st /\ GzReadCarS.car4 st).
  Proof.
    intros g gh ok g1 gh1 RH H.
    pose proof RH as (_ & _ & R3 & _ & _ & R6 & _ & _ & _ & _ & _ & _ & R13 & R14 & R15 & _ & R17 & _).
    unfold gz_look_alloc in H.
    destruct (negb (gz_size g =? 0)) eqn:SZ.
    { apply GzReadCP0.sret_mret in H as (E & ->). injection E as Eok Eg1. subst ok g1.
      apply negb_true_iff in SZ. apply Z.eqb_neq in SZ.
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [left; reflexivity|]. split; [exact R6|]. intros _.
      destruct R3 as [(Z0 & _) | (Hp & bi & ii & bo & oo & EI & _)]; [lia|].
      split; [exact Hp|]. split; [rewrite EI; discriminate|].
      destruct (R13 Hp) as (z & st & HS). exists z, st. split; [exact HS | exact (R17 z st HS)]. }
    apply negb_false_iff in SZ. apply Z.eqb_eq in SZ.
    apply GzReadCP0.sbind_mret in H as (ri & gh2 & E2 & H).
    apply GzReadCP0.sbind_mret in H as (ro & gh3 & E3 & H).
    assert (S2 : ZHooksS.gs_sys gh2 = ZHooksS.gs_sys gh).
    { simpl in E2. unfold ZHooksS.tramp_alloc in E2.
      match type of E2 with context [if ?c then _ else _] => destruct c end; injection E2 as _ <-; reflexivity. }
    assert (S3 : ZHooksS.gs_sys gh3 = ZHooksS.gs_sys gh2).
    { simpl in E3. unfold ZHooksS.tramp_alloc in E3.
      match type of E3 with context [if ?c then _ else _] => destruct c end; injection E3 as _ <-; reflexivity. }
    assert (FREE : forall b s v s', ZHooksS.gh_free hk b s = MRet (v, s') -> ZHooksS.gs_sys s' = ZHooksS.gs_sys s)
      by (intros b s v s' E; simpl in E; unfold ZHooksS.tramp_free in E; injection E as _ <-; reflexivity).
    assert (FREEO : forall bo s v s', GzReadM.gz_free_opt hk bo s = MRet (v, s') -> ZHooksS.gs_sys s' = ZHooksS.gs_sys s)
      by (intros bo s v s' E; unfold GzReadM.gz_free_opt in E; destruct bo;
          [exact (FREE _ _ _ _ E) | apply GzReadCP0.sret_mret in E as (_ & ->); reflexivity]).
    destruct ri as [[bi fi]|], ro as [[bo fo]|].
    - apply GzReadCP0.sbind_mret in H as ([ost zr] & gh4 & E4 & H).
      pose proof (GzReadSysPf.gz_init2_sys garb ZIface.zstrm0 gh3 (ost, zr) gh4 E4) as S4.
      destruct ost as [st|].
      + apply GzReadCP0.sret_mret in H as (E & ->). injection E as Eok Eg1. subst ok g1. cbn.
        split; [rewrite S4, S3, S2; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [right; reflexivity|]. pose proof R14 as (W1 & _). split; [lia|]. intros _.
        split; [lia|]. split; [discriminate|]. exists (ZIface.zr_strm zr), st. split; [reflexivity|].
        exact (GzReadCarPf.gz_init2_car _ _ _ _ _ _ _ E4).
      + apply GzReadCP0.sbind_mret in H as (u1 & gh5 & E5 & H). apply GzReadCP0.sbind_mret in H as (u2 & gh6 & E6 & H).
        apply GzReadCP0.sbind_mret in H as (g2 & gh7 & E7 & H). apply GzReadCP0.sret_mret in H as (E & ->).
        injection E as Eok Eg1. subst ok g1.
        destruct (gz_error_h_keep _ _ _ _ _ _ E7) as (K0 & K1 & _ & K2 & K3 & K4 & K5 & _). cbn in K1, K2, K3, K4, K5.
        split; [rewrite K0, (FREE _ _ _ _ E6), (FREE _ _ _ _ E5), S4, S3, S2; reflexivity|].
        split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [right; exact K4|].
        split; [rewrite K4, K5; lia|]. intros X; discriminate X.
    - apply GzReadCP0.sbind_mret in H as (u1 & gh5 & E5 & H). apply GzReadCP0.sbind_mret in H as (u2 & gh6 & E6 & H).
      apply GzReadCP0.sbind_mret in H as (g2 & gh7 & E7 & H). apply GzReadCP0.sret_mret in H as (E & ->).
      injection E as Eok Eg1. subst ok g1.
      destruct (gz_error_h_keep _ _ _ _ _ _ E7) as (K0 & K1 & _ & K2 & K3 & K4 & K5 & _). cbn in K1, K2, K3, K4, K5.
      split; [rewrite K0, (FREEO _ _ _ _ E6), (FREEO _ _ _ _ E5), S3, S2; reflexivity|].
      split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [left; exact K4|].
      split; [rewrite K4, K5; exact R6|]. intros X; discriminate X.
    - apply GzReadCP0.sbind_mret in H as (u1 & gh5 & E5 & H). apply GzReadCP0.sbind_mret in H as (u2 & gh6 & E6 & H).
      apply GzReadCP0.sbind_mret in H as (g2 & gh7 & E7 & H). apply GzReadCP0.sret_mret in H as (E & ->).
      injection E as Eok Eg1. subst ok g1.
      destruct (gz_error_h_keep _ _ _ _ _ _ E7) as (K0 & K1 & _ & K2 & K3 & K4 & K5 & _). cbn in K1, K2, K3, K4, K5.
      split; [rewrite K0, (FREEO _ _ _ _ E6), (FREEO _ _ _ _ E5), S3, S2; reflexivity|].
      split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [left; exact K4|].
      split; [rewrite K4, K5; exact R6|]. intros X; discriminate X.
    - apply GzReadCP0.sbind_mret in H as (u1 & gh5 & E5 & H). apply GzReadCP0.sbind_mret in H as (u2 & gh6 & E6 & H).
      apply GzReadCP0.sbind_mret in H as (g2 & gh7 & E7 & H). apply GzReadCP0.sret_mret in H as (E & ->).
      injection E as Eok Eg1. subst ok g1.
      destruct (gz_error_h_keep _ _ _ _ _ _ E7) as (K0 & K1 & _ & K2 & K3 & K4 & K5 & _). cbn in K1, K2, K3, K4, K5.
      split; [rewrite K0, (FREEO _ _ _ _ E6), (FREEO _ _ _ _ E5), S3, S2; reflexivity|].
      split; [exact K1|]. split; [exact K2|]. split; [exact K3|]. split; [left; exact K4|].
      split; [rewrite K4, K5; exact R6|]. intros X; discriminate X.
  Qed.

  

  Lemma look_exit : forall g gh r gh', GzReadM.gz_rhinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g
    /\ (gz_have (snd r) = gz_have g \/ gz_have (snd r) <> 0)
    /\ (gz_how (snd r) = gz_how g \/ (gz_how (snd r) = GZIP /\ fresh (snd r) = true)
        \/ (gz_how (snd r) = COPY /\ gz_have (snd r) <> 0)).
  Proof.
    intros g gh r gh' RH W H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    destruct (gz_look_alloc_exit g gh ok g1 gh1 RH E1) as (S1 & FD1 & HV1 & HW1 & AV1 & AR1 & OK1).
    pose proof RH as (_ & _ & _ & _ & _ & R6 & _).
    assert (Q1 : qm g1 gh1 <= qm g gh) by (unfold qm; rewrite S1, FD1; destruct AV1 as [->| ->]; lia).
    assert (W1 : SysState.sys_wf (ZHooksS.gs_sys gh1)) by (rewrite S1; exact W).
     
    assert (COMMIT : forall g2 gh2 z st (j : Z), gz_strm g2 = GzInf z st -> GzReadCarS.car4 st ->
              qm g2 gh2 <= qm g gh -> gz_fd g2 = gz_fd g -> gz_have g2 = gz_have g ->
              ZIface.sbind (gz_inf_reset hk g2)
                (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP g3)))) gh2 = MRet (r, gh') ->
              qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g
              /\ (gz_have (snd r) = gz_have g \/ gz_have (snd r) <> 0)
              /\ (gz_how (snd r) = gz_how g \/ (gz_how (snd r) = GZIP /\ fresh (snd r) = true)
                  \/ (gz_how (snd r) = COPY /\ gz_have (snd r) <> 0))).
    { intros g2 gh2 z st j HS C4 Q2 F2 V2 E. apply GzReadCP0.sbind_mret in E as (g3 & gh3 & E3 & E).
      apply GzReadCP0.sret_mret in E as (-> & ->).
      destruct (gz_inf_reset_fresh g2 z st gh2 g3 gh3 HS C4 E3) as (FR & S3 & F3 & V3 & A3 & _). cbn [snd].
      split; [unfold qm in *; cbn; rewrite S3, F3, A3; lia|].
      split; [cbn; rewrite F3; exact F2|].
      split; [left; cbn; rewrite V3; exact V2|].
      right; left. split; [reflexivity|]. unfold fresh in *. cbn. exact FR. }
    destruct (negb ok) eqn:NOK.
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
      split; [exact Q1|]. split; [exact FD1|]. split; [left; exact HV1|]. left; exact HW1. }
    apply negb_false_iff in NOK. destruct (OK1 NOK) as (SP & IN & z & st & HS & C4).
    cbv zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
        destruct (gz_avail_fl garb StrError.strerror_m g1 gh1 (rc, g2) gh2 (sysok_of_wf _ W1) AR1 E2) as (_ & _ & F2 & Q2).
        destruct (gz_avail_keep g1 gh1 (rc, g2) gh2 E2) as (K1 & K2 & K3). cbn [snd] in F2, Q2, K1, K2, K3.
        destruct (rc =? -1).
        { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
          split; [lia|]. split; [rewrite F2; exact FD1|]. split; [left; rewrite K2; exact HV1|]. left; rewrite K3; exact HW1. }
        destruct (gz_avail_in g2 =? 0).
        { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
          split; [lia|]. split; [rewrite F2; exact FD1|]. split; [left; rewrite K2; exact HV1|]. left; rewrite K3; exact HW1. }
        refine (COMMIT g2 gh2 z st _ _ C4 _ _ _ H); [rewrite K1; exact HS | lia | rewrite F2; exact FD1 | rewrite K2; exact HV1].
      + refine (COMMIT g1 gh1 z st _ HS C4 Q1 FD1 HV1 H).
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
      destruct (gz_avail_fl garb StrError.strerror_m g1 gh1 (rc, g2) gh2 (sysok_of_wf _ W1) AR1 E2) as (_ & _ & F2 & Q2).
      destruct (gz_avail_keep g1 gh1 (rc, g2) gh2 E2) as (K1 & K2 & K3). cbn [snd] in F2, Q2, K1, K2, K3.
      destruct (rc =? -1).
      { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
        split; [lia|]. split; [rewrite F2; exact FD1|]. split; [left; rewrite K2; exact HV1|]. left; rewrite K3; exact HW1. }
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))) eqn:C0.
      { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
        split; [lia|]. split; [rewrite F2; exact FD1|]. split; [left; rewrite K2; exact HV1|]. left; rewrite K3; exact HW1. }
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      { refine (COMMIT g2 gh2 z st 0 _ C4 _ _ _ _); [rewrite K1; exact HS | lia | rewrite F2; exact FD1 | rewrite K2; exact HV1 |].
        exact H. }
      apply GzReadCP0.sret_mret in H as (-> & ->). cbn [snd].
      apply orb_false_iff in C0 as (C0 & _). apply Z.eqb_neq in C0.
      pose proof (gz_avail_nonneg g1 gh1 (rc, g2) gh2 (proj1 AR1) E2) as AN. cbn [snd] in AN.
      assert (RAW : forall g3 : gzst, gz_fd g3 = gz_fd g2 ->
                qm (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) gh2 <= qm g gh
                /\ gz_fd (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) = gz_fd g
                /\ (gz_have (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) = gz_have g
                    \/ gz_have (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) <> 0)
                /\ (gz_how (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) = gz_how g
                    \/ (gz_how (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) = GZIP
                        /\ fresh (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) = true)
                    \/ (gz_how (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) = COPY
                        /\ gz_have (gz_set_how COPY (gz_set_avail_in 0 (gz_set_x (gz_avail_in g2) 0 (gz_pos g2) g3))) <> 0))).
      { intros g3 F3. unfold qm. cbn. rewrite F3, F2.
        unfold qm in Q2, Q1. rewrite F2, FD1 in *. pose proof (fl_nonneg (ZHooksS.gs_sys gh2) (gz_fd g)).
        split; [lia|]. split; [first [reflexivity | exact FD1]|]. split; [right; exact C0|].
        right; right. split; [reflexivity | exact C0]. }
      destruct (gz_out g2) as [[bo oo]|]; apply RAW; reflexivity.
  Qed.
End LookExit.

 
Section LookStay.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

   
  Lemma gz_load_again : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    fst (fst r) <> -1 -> gz_again (snd r) <> 0 -> snd (fst r) <> [].
  Proof.
    intros g len gh r gh' H RC AG. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat) eqn:NB.
        * apply GzReadCP0.sret_mret in H as (-> & _). cbn. intros ->. discriminate.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
          exfalso. apply RC. reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & _ & H). apply GzReadCP0.sret_mret in H as (-> & _).
        exfalso. apply RC. reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); exfalso; apply AG; reflexivity.
  Qed.

   
  Lemma gz_avail_stay : forall g gh rc g2 gh2, sysok (ZHooksS.gs_sys gh) -> 0 <= gz_avail_in g <= gz_size g ->
    gz_avail_m StrError.strerror_m err hk g gh = MRet ((rc, g2), gh2) -> rc <> -1 ->
    (g2 = g /\ gh2 = gh) \/ gz_again g2 = 0 \/ qm g2 gh2 < qm g gh.
  Proof.
    intros g gh rc g2 gh2 OK AV H RC. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))).
    { apply GzReadCP0.sret_mret in H as (E & _). injection E as E0 _. lia. }
    destruct (negb (gz_eof g =? 0)).
    { apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->. left; split; reflexivity. }
    destruct (gz_in g) as [[bi ii]|].
    2: { apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->. left; split; reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([[rcl bytes] g1] & gh1 & E1 & H).
    assert (LL : 0 <= gz_size g - gz_avail_in g) by lia.
    destruct (gz_load_fl garb StrError.strerror_m _ _ gh ((rcl, bytes), g1) gh1 OK LL E1) as (_ & _ & F1 & _ & FD1).
    cbn [fst snd] in F1, FD1.
    destruct (rcl =? -1) eqn:RL.
    { apply GzReadCP0.sret_mret in H as (E & _). injection E as E0 _. lia. }
    apply Z.eqb_neq in RL.
    apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ EG. subst g2.
    destruct (gz_again g1 =? 0) eqn:AG.
    { right; left. cbn. apply Z.eqb_eq in AG. exact AG. }
    right; right. apply Z.eqb_neq in AG.
    pose proof (gz_load_again _ _ _ _ _ E1 RL AG) as NB. cbn [fst snd] in NB.
    assert (LB : 0 < Z.of_nat (length bytes)) by (destruct bytes; [contradiction | cbn; lia]).
    unfold qm. cbn. rewrite FD1. cbn. cbn in F1. lia.
  Qed.

   
  Lemma look_stay : forall g gh rc g1 gh1, GzReadM.gz_rhinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    gz_look_m StrError.strerror_m err hk g gh = MRet ((rc, g1), gh1) -> rc <> -1 -> gz_how g1 = LOOK -> gz_how g = LOOK ->
    (gz_avail_in g1 = 0 /\ gz_eof g1 <> 0) \/ qm g1 gh1 < qm g gh \/ (g1 = g /\ gh1 = gh).
  Proof.
    intros g gh rc g1 gh1 RH W H RC HL1 HL. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok ga] & gha & Ea & H).
    destruct (gz_look_alloc_exit garb g gh ok ga gha RH Ea) as (Sa & FDa & _ & HWa & AVa & ARa & OKa).
    assert (Wa : SysState.sys_wf (ZHooksS.gs_sys gha)) by (rewrite Sa; exact W).
    assert (Qa : qm ga gha <= qm g gh)
      by (pose proof RH as (_ & _ & _ & _ & _ & R6 & _); unfold qm; rewrite Sa, FDa; destruct AVa as [->| ->]; lia).
     
    assert (IDa : 0 < gz_avail_in ga -> ga = g /\ gha = gh).
    { intros P. unfold gz_look_alloc in Ea.
      destruct (negb (gz_size g =? 0)) eqn:SZ.
      - apply GzReadCP0.sret_mret in Ea as (E & ->). injection E as _ ->. split; reflexivity.
      - destruct AVa as [AVa|AVa]; [|lia].
        pose proof RH as (_ & _ & R3 & _ & _ & R6 & _). apply negb_false_iff, Z.eqb_eq in SZ.
        destruct R3 as [(_ & _ & _) | (Hp & _)]; [|lia]. rewrite AVa in P. lia. }
    destruct (negb ok) eqn:NOK.
    { apply GzReadCP0.sret_mret in H as (E & _). injection E as E0 _. lia. }
    apply negb_false_iff in NOK. destruct (OKa NOK) as (SP & IN & z & st & HS & C4).
    cbv zeta in H.
     
    assert (NOC : forall g2 gh2 (j : Z), ZIface.sbind (gz_inf_reset hk g2)
               (fun g3 => ZIface.sret (0, gz_set_direct 0 (gz_set_junk j (gz_set_how GZIP g3)))) gh2 = MRet ((rc, g1), gh1) ->
               False).
    { intros g2 gh2 j E. apply GzReadCP0.sbind_mret in E as (g3 & gh3 & _ & E). apply GzReadCP0.sret_mret in E as (E & _).
      injection E as _ EG. rewrite EG in HL1. cbn in HL1. unfold GZIP, LOOK in HL1. discriminate. }
    destruct ((gz_direct ga =? -1) || (gz_junk ga =? 0)).
    - destruct ((gz_junk ga =? 0) && (gz_avail_in ga =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc2 g2] & gh2 & E2 & H).
        destruct (rc2 =? -1) eqn:R2; [apply GzReadCP0.sret_mret in H as (E & _); injection E as E0 _; lia|].
        destruct (gz_avail_in g2 =? 0) eqn:A2; [|exfalso; exact (NOC _ _ _ H)].
        apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->. left.
        apply Z.eqb_eq in A2. apply Z.eqb_neq in R2. split; [exact A2|].
        exact (gz_avail_eof garb StrError.strerror_m ga gha rc2 g2 gh2 (sysok_of_wf _ Wa) ARa IN E2 R2 A2).
      + exfalso. exact (NOC _ _ _ H).
    - apply GzReadCP0.sbind_mret in H as ([rc2 g2] & gh2 & E2 & H).
      destruct (rc2 =? -1) eqn:R2; [apply GzReadCP0.sret_mret in H as (E & _); injection E as E0 _; lia|].
      apply Z.eqb_neq in R2.
      destruct (gz_avail_fl garb StrError.strerror_m ga gha (rc2, g2) gh2 (sysok_of_wf _ Wa) ARa E2) as (_ & _ & _ & Q2).
      cbn [snd] in Q2.
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4))) eqn:C0.
      + apply GzReadCP0.sret_mret in H as (E & ->). injection E as _ ->.
        apply orb_true_iff in C0 as [C0|C0].
        * left. apply Z.eqb_eq in C0. split; [exact C0|].
          exact (gz_avail_eof garb StrError.strerror_m ga gha rc2 g2 gh2 (sysok_of_wf _ Wa) ARa IN E2 R2 C0).
        * apply andb_prop in C0 as (C0 & C1). apply negb_true_iff, Z.eqb_neq in C0.
          destruct (gz_avail_stay ga gha rc2 g2 gh2 (sysok_of_wf _ Wa) ARa E2 R2) as [(-> & ->)|[AG|QL]].
          -- destruct (Z.eq_dec (gz_avail_in ga) 0) as [A0|A0].
             ++ left. split; [exact A0|].
                exact (gz_avail_eof garb StrError.strerror_m ga gha rc2 ga gha (sysok_of_wf _ Wa) ARa IN E2 R2 A0).
             ++ right; right. apply IDa. pose proof (proj1 ARa). lia.
          -- exfalso. exact (C0 AG).
          -- right; left. lia.
      + destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)); [exfalso; exact (NOC _ _ _ H)|].
        apply GzReadCP0.sret_mret in H as (E & _). injection E as _ EG. rewrite EG in HL1.
        destruct (gz_out g2) as [[bo oo]|]; cbn in HL1; unfold COPY, LOOK in HL1; discriminate.
  Qed.
End LookStay.

 
Lemma gz_error_m_skip : forall g e m a, gz_skip (gz_error_m g e m a) = gz_skip g.
Proof. intros g e m a. unfold gz_error_m. destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; reflexivity. Qed.

Section SkipKeep.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_error_h_skip : forall g e m gh g' gh', GzErrorS.gz_error_h hk g e m gh = MRet (g', gh') -> gz_skip g' = gz_skip g.
  Proof. intros g e m gh g' gh' H. destruct (gz_error_h_shape hk g e m gh g' gh' H) as (a & ->). apply gz_error_m_skip. Qed.

  Lemma gz_load_skip : forall g len gh r gh', gz_load_m StrError.strerror_m err hk g len gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof.
    intros g len gh r gh' H. unfold gz_load_m in H.
    apply GzReadCP0.sbind_mret in H as (u & gh1 & _ & H).
    apply GzReadCP0.sbind_mret in H as ([ret bytes] & gh2 & _ & H).
    destruct (ret <? 0).
    - apply GzReadCP0.sbind_mret in H as (e & gh3 & _ & H). destruct (e =? EAGAIN).
      + destruct (negb (length bytes =? 0)%nat).
        * apply GzReadCP0.sret_mret in H as (-> & _). reflexivity.
        * apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn. rewrite (gz_error_h_skip _ _ _ _ _ _ E4). reflexivity.
      + apply GzReadCP0.sbind_mret in H as (g2 & gh4 & E4 & H). apply GzReadCP0.sret_mret in H as (-> & _).
        cbn. rewrite (gz_error_h_skip _ _ _ _ _ _ E4). reflexivity.
    - destruct (ret =? 0); apply GzReadCP0.sret_mret in H as (-> & _); reflexivity.
  Qed.

  Lemma gz_avail_skip : forall g gh r gh', gz_avail_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof.
    intros g gh r gh' H. unfold gz_avail_m in H.
    destruct (negb ((gz_err g =? Z_OK) || (gz_err g =? Z_BUF_ERROR))); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (negb (gz_eof g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    destruct (gz_in g) as [[bi ii]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
    apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H).
    pose proof (gz_load_skip _ _ _ _ _ E1) as K. cbn in K.
    destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
  Qed.

  Lemma gz_look_skip : forall g gh r gh', gz_look_m StrError.strerror_m err hk g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof.
    intros g gh r gh' H. unfold gz_look_m in H.
    apply GzReadCP0.sbind_mret in H as ([ok g1] & gh1 & E1 & H).
    assert (K1 : gz_skip g1 = gz_skip g).
    { unfold gz_look_alloc in E1. destruct (negb (gz_size g =? 0)).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
      - apply GzReadCP0.sbind_mret in E1 as (ri & s2 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (ro & s3 & _ & E1).
        destruct ri as [[bi fi]|], ro as [[bo fo]|].
        + apply GzReadCP0.sbind_mret in E1 as ([ost zr] & s4 & _ & E1). destruct ost.
          * apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity.
          * apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
            apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
            injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity.
        + apply GzReadCP0.sbind_mret in E1 as (u1 & s5 & _ & E1). apply GzReadCP0.sbind_mret in E1 as (u2 & s6 & _ & E1).
          apply GzReadCP0.sbind_mret in E1 as (g2 & s7 & E7 & E1). apply GzReadCP0.sret_mret in E1 as (E & _).
          injection E as _ ->. rewrite (gz_error_h_skip _ _ _ _ _ _ E7). reflexivity. }
    assert (RS : forall g2 s g3 s', gz_inf_reset hk g2 s = MRet (g3, s') -> gz_skip g3 = gz_skip g2).
    { intros g2 s g3 s' E. unfold gz_inf_reset in E. destruct (gz_strm g2) as [| |z st].
      1, 2: apply GzReadCP0.sret_mret in E as (-> & _); reflexivity.
      apply GzReadCP0.sbind_mret in E as ([[st' z'] x] & s1 & _ & E). apply GzReadCP0.sret_mret in E as (-> & _). reflexivity. }
    destruct (negb ok); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    cbv zeta in H.
    destruct ((gz_direct g1 =? -1) || (gz_junk g1 =? 0)).
    - destruct ((gz_junk g1 =? 0) && (gz_avail_in g1 =? 0)).
      + apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
        pose proof (gz_avail_skip _ _ _ _ E2) as K2. cbn in K2.
        destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        destruct (gz_avail_in g2 =? 0); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
        apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3). exact K1.
    - apply GzReadCP0.sbind_mret in H as ([rc g2] & gh2 & E2 & H).
      pose proof (gz_avail_skip _ _ _ _ E2) as K2. cbn in K2.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((gz_avail_in g2 =? 0) || (negb (gz_again g2 =? 0) && (gz_avail_in g2 <? 4)));
        [apply GzReadCP0.sret_mret in H as (-> & _); cbn; rewrite K2; exact K1|].
      destruct ((3 <? gz_avail_in g2) && gz_magic4 (gz_in_bytes g2)).
      + apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
        rewrite (RS _ _ _ _ E3), K2. exact K1.
      + apply GzReadCP0.sret_mret in H as (-> & _). cbn. destruct (gz_out g2) as [[bo oo]|]; cbn; rewrite K2; exact K1.
  Qed.

  Lemma gz_decomp_loop_skip : forall fuel had ret acc g gh r gh',
    gz_decomp_loop StrError.strerror_m err hk fuel had ret acc g gh = MRet (r, gh') -> gz_skip (snd r) = gz_skip g.
  Proof.
    induction fuel as [|f IH]; intros had ret acc g gh r gh' H; cbn [gz_decomp_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H).
    assert (K1 : gz_skip g1 = gz_skip g).
    { destruct (gz_avail_in g =? 0).
      - exact (gz_avail_skip _ _ _ _ E1).
      - apply GzReadCP0.sret_mret in E1 as (E & _). injection E as _ ->. reflexivity. }
    destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    destruct (gz_avail_in g1 =? 0).
    { apply GzReadCP0.sbind_mret in H as (g2 & gh2 & E2 & H). apply GzReadCP0.sret_mret in H as (-> & _). cbn.
      destruct (gz_again g1 =? 0); [rewrite (gz_error_h_skip _ _ _ _ _ _ E2); exact K1|].
      apply GzReadCP0.sret_mret in E2 as (-> & _). exact K1. }
    destruct (gz_strm g1) as [| |z st]; [apply GzReadCP0.sret_mret in H as (-> & _); exact K1 | apply GzReadCP0.sret_mret in H as (-> & _); exact K1|].
    apply GzReadCP0.sbind_mret in H as ([[st' zr] hd'] & gh2 & _ & H). cbv zeta in H.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end;
    try (apply GzReadCP0.sbind_mret in H as (g3 & gh3 & E3 & H); apply GzReadCP0.sret_mret in H as (-> & _);
         cbn; rewrite (gz_error_h_skip _ _ _ _ _ _ E3); cbn; exact K1);
    try (apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K1);
    try (rewrite (IH _ _ _ _ _ _ _ H); cbn; exact K1).
  Qed.

  Lemma gz_decomp_skip : forall fuel g tgt n gh r gh', gz_decomp_m StrError.strerror_m err hk fuel g tgt n gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof.
    intros fuel g tgt n gh r gh' H. unfold gz_decomp_m in H.
    apply GzReadCP0.sbind_mret in H as ([[ret bytes] g1] & gh1 & E1 & H).
    pose proof (gz_decomp_loop_skip _ _ _ _ _ _ _ _ E1) as K. cbn in K.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzReadCP0.sret_mret in H as (-> & _); cbn;
      destruct tgt; [destruct (gz_out g1) as [[bo oo]|]| |destruct (gz_out g1) as [[bo oo]|]|]; cbn; exact K.
  Qed.
End SkipKeep.

 
Definition QMAX : Z := 2 * GZ_RD_FILE_MAX + GZ_RD_BUF_MAX.
 
Definition CD : nat := Z.to_nat (QMAX + 2 * GZ_RD_BUF_MAX + 1).



Definition fw (g : gzst) : Z :=
  if gz_how g =? LOOK then 1 else if gz_how g =? GZIP then (if fresh g then 0 else 2) else 0.
Definition fm (g : gzst) (gh : ZHooksS.zgS) : Z := 2 * qm g gh + fw g.

 
Definition fj (g : gzst) (gh : ZHooksS.zgS) : Prop :=
  GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g /\ SysState.sys_wf (ZHooksS.gs_sys gh) /\ GzReadCP0.gz_cp0 g
  /\ qm g gh <= QMAX.

Lemma qm_nonneg : forall g gh, GzReadM.gz_rhinv g -> 0 <= qm g gh.
Proof.
  intros g gh RH. unfold qm. pose proof (fl_nonneg (ZHooksS.gs_sys gh) (gz_fd g)).
  pose proof RH as (_ & _ & _ & _ & _ & AV & _). lia.
Qed.

Lemma fw_range : forall g, 0 <= fw g <= 2.
Proof. intros g. unfold fw. destruct (gz_how g =? LOOK); [lia|]. destruct (gz_how g =? GZIP); [destruct (fresh g)|]; lia. Qed.

Section FetchStable.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

  Lemma size_bound : forall g, GzReadM.gz_rhinv g -> 0 <= gz_size g <= GZ_RD_BUF_MAX.
  Proof.
    intros g RH. pose proof (GzReadM.gz_rhinv_want g RH) as (_ & S). pose proof RH as (_ & _ & R3 & _).
    unfold GZ_RD_BUF_MAX. destruct R3 as [(-> & _) | (P & _)]; lia.
  Qed.

   
  Lemma dec_out_at : forall c g gh, (CD <= c)%nat -> RP.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
    qm g gh <= QMAX ->
    gz_decomp_m strerr err hk0 c g GzToOut (2 * gz_size g) gh
    = gz_decomp_m strerr err hk0 (S (Z.to_nat (dm g gh (2 * gz_size g) []))) g GzToOut (2 * gz_size g) gh.
  Proof.
    intros c g gh LC D W QB. pose proof D as ((RH & _) & SP & _). pose proof (size_bound g RH) as SB.
    pose proof (qm_nonneg g gh RH) as Q0.
    apply (dm_stable ZHooksD.G0); [exact D | exact W | unfold GZ_RD_BUF_MAX in SB; lia | |].
    - unfold dm. cbn [length Z.of_nat]. lia.
    - unfold CD, QMAX, dm in *. cbn [length Z.of_nat]. unfold GZ_RD_BUF_MAX, GZ_RD_FILE_MAX in *. lia.
  Qed.

  Lemma fl_stable : forall n b c g gh,
    fj g gh -> gz_have g = 0 -> fm g gh < Z.of_nat n -> (n <= b)%nat -> (CD <= c)%nat ->
    gz_fetch_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr c) hk0 b g gh
    = gz_fetch_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr CD) hk0 n g gh.
  Proof.
    induction n as [|n IH]; intros b c g gh J H0 M NB LC.
    { exfalso. destruct J as ((RH & _) & _). pose proof (qm_nonneg g gh RH). pose proof (fw_range g). unfold fm in M. lia. }
    destruct b as [|b]; [lia|]. apply le_S_n in NB.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    cbn [gz_fetch_loop].
    destruct (gz_how g =? LOOK) eqn:HL.
    -  
      destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
        as ([rc g1] & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      rewrite (sbind_ret _ _ gh _ _ E1), (sbind_ret _ _ gh _ _ E1). cbv beta iota.
      destruct (rc =? -1); [reflexivity|]. destruct (gz_how g1 =? LOOK) eqn:HL1; [reflexivity|].
      destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AG; [|reflexivity].
      apply andb_prop in AG as (AG & _). apply Z.eqb_eq in AG, HL. apply Z.eqb_neq in HL1.
      assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
      pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc, g1) gh1 NC E1) as CP1. cbn [snd] in CP1.
      destruct (look_exit ZHooksD.G0 g gh (rc, g1) gh1 RH W E1) as (LQ & _ & _ & LH). cbn [snd] in LQ, LH.
      apply IH; [| exact AG | | exact NB | exact LC].
      + split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia].
      + unfold fm in *. destruct LH as [LH|[(LH & FR)|(LH & HV)]]; [rewrite HL in LH; contradiction | | contradiction].
        assert (FW : fw g = 1) by (unfold fw; rewrite HL; reflexivity).
        assert (FW1 : fw g1 = 0) by (unfold fw; rewrite LH; cbn; rewrite FR; reflexivity).
        rewrite FW in M. rewrite FW1. lia.
    - destruct (gz_how g =? COPY) eqn:HC; [destruct (gz_out g) as [[bo oo]|]; reflexivity|].
      destruct (gz_how g =? GZIP) eqn:HG; [|reflexivity].
       
      apply Z.eqb_eq in HG.
      assert (D : RP.dinv g) by exact (GzReadTurnPf.dinv_entry g RH MO RW HG).
      set (N0 := S (Z.to_nat (dm g gh (2 * gz_size g) []))).
      unfold GzReadFuel.rd_decomp. cbv beta.
      unfold ZIface.sbind.
      rewrite (dec_out_at c g gh LC D W QB), (dec_out_at CD g gh (le_n CD) D W QB). fold N0.
      destruct (GzReadRunPd.gz_decomp_out_runW g N0 (conj (conj RH H0) MO) RW HG gh W)
        as ([[rc bytes] g1] & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      unfold GzReadFuel.rd_decomp in E1. cbv beta in E1. rewrite E1. cbn [mbind fst snd].
      destruct (rc =? -1) eqn:RC; [reflexivity|].
      destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AG; [|reflexivity].
      apply andb_prop in AG as (AG & EV). apply Z.eqb_eq in AG. apply Z.eqb_neq in RC.
      assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun X => GzReadCP0.copy_not_gzip (eq_sym X))).
      pose proof (GzReadCP0.gz_decomp_cp0 strerr hk0 N0 g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 NC E1) as NC1.
      cbn [snd] in NC1.
      assert (DM0 : dm g gh (2 * gz_size g) [] < Z.of_nat N0)
        by (unfold N0; pose proof (qm_nonneg g gh RH); pose proof (size_bound g RH); unfold dm; cbn [length Z.of_nat]; lia).
      pose proof (size_bound g RH) as SB.
      destruct (dout_exit ZHooksD.G0 N0 g gh ((rc, bytes), g1) gh1 D W ltac:(unfold GZ_RD_BUF_MAX in SB; lia) DM0 E1)
        as (DQ & _ & DH & DX). cbn [fst snd] in DQ, DH, DX.
      assert (BN : bytes = []) by (destruct bytes; [reflexivity | cbn in DH; lia]).
      assert (EV' : gz_eof g1 = 0 \/ 0 < gz_avail_in g1)
        by (apply orb_true_iff in EV as [EV|EV]; [left; apply Z.eqb_eq in EV; exact EV | right; apply Z.ltb_lt in EV; exact EV]).
      destruct (DX RC BN EV') as (LK & FQ).
      apply IH; [| exact AG | | exact NB | exact LC].
      + split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|].
        split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | lia].
      + assert (FW1 : fw g1 = 1) by (unfold fw; rewrite LK; reflexivity).
        assert (FWg : fw g = if fresh g then 0 else 2) by (unfold fw; rewrite HG; reflexivity).
        unfold fm in *. rewrite FW1. rewrite FWg in M.
        destruct (fresh g) eqn:FR; [specialize (FQ eq_refl)|]; lia.
  Qed.

  

  Lemma fl_exit : forall n g gh r gh',
    fj g gh -> gz_have g = 0 -> fm g gh < Z.of_nat n ->
    gz_fetch_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr CD) hk0 n g gh = MRet (r, gh') ->
    qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g
    /\ (fst r <> -1 -> gz_have (snd r) = 0 ->
        (gz_avail_in (snd r) = 0 /\ gz_eof (snd r) <> 0) \/ fm (snd r) gh' < fm g gh \/ (snd r = g /\ gh' = gh)).
  Proof.
    induction n as [|n IH]; intros g gh r gh' J H0 M H.
    { exfalso. destruct J as ((RH & _) & _). pose proof (qm_nonneg g gh RH). pose proof (fw_range g). unfold fm in M. lia. }
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    cbn [gz_fetch_loop] in H. cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK) eqn:HL.
    -  
      destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
        as ([rc g1] & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      rewrite (sbind_ret _ _ gh _ _ E1) in H. cbv beta iota in H.
      destruct (look_exit ZHooksD.G0 g gh (rc, g1) gh1 RH W E1) as (LQ & LF & _ & LH). cbn [snd] in LQ, LF, LH.
      apply Z.eqb_eq in HL.
      assert (FW : fw g = 1) by (unfold fw; rewrite HL; reflexivity).
      destruct (rc =? -1) eqn:RC.
      { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
        split; [exact LQ|]. split; [exact LF|]. intros C. exfalso. exact (C eq_refl). }
      apply Z.eqb_neq in RC.
      destruct (gz_how g1 =? LOOK) eqn:HL1.
      { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
        split; [exact LQ|]. split; [exact LF|]. intros _ _. apply Z.eqb_eq in HL1.
        assert (FW1 : fw g1 = 1) by (unfold fw; rewrite HL1; reflexivity).
        destruct (look_stay ZHooksD.G0 g gh rc g1 gh1 RH W E1 RC HL1 HL) as [X|[X|X]].
        - left. exact X.
        - right. left. unfold fm. rewrite FW, FW1. lia.
        - right. right. exact X. }
      apply Z.eqb_neq in HL1.
      destruct ((gz_have g1 =? 0) && ((gz_eof g1 =? 0) || (0 <? gz_avail_in g1))) eqn:AG.
      + apply andb_prop in AG as (AG & _). apply Z.eqb_eq in AG.
        assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
        pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc, g1) gh1 NC E1) as CP1. cbn [snd] in CP1.
        assert (J1 : fj g1 gh1).
        { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia]. }
        assert (M1 : fm g1 gh1 < fm g gh).
        { unfold fm in *. destruct LH as [LH|[(LH & FR)|(LH & HV)]]; [rewrite HL in LH; contradiction | | contradiction].
          assert (FW1 : fw g1 = 0) by (unfold fw; rewrite LH; cbn; rewrite FR; reflexivity).
          rewrite FW1, FW. lia. }
        destruct (IH g1 gh1 r gh' J1 AG ltac:(lia) H) as (Q2 & F2 & X2).
        split; [lia|]. split; [rewrite F2; exact LF|].
        intros RC2 HV2. destruct (X2 RC2 HV2) as [X|[X|(-> & ->)]]; [left; exact X | right; left; lia | right; left; exact M1].
      + apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
        split; [exact LQ|]. split; [exact LF|]. intros _ HV0. left.
        pose proof RHE1 as ((_ & _ & _ & _ & _ & AV1 & _) & _). cbn [snd] in AV1.
        rewrite HV0, Z.eqb_refl in AG. cbn in AG. apply orb_false_iff in AG as (EF & AP).
        apply Z.eqb_neq in EF. apply Z.ltb_ge in AP. split; [lia | exact EF].
    - destruct (gz_how g =? COPY) eqn:HC.
      +  
        apply Z.eqb_eq in HC. specialize (CP HC).
        destruct (gz_out g) as [[bo oo]|].
        2:{ apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd]. split; [lia|]. split; [reflexivity|].
            intros C. exfalso. exact (C eq_refl). }
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (size_bound g RH) as SB.
        assert (L0 : 0 <= 2 * gz_size g) by lia.
        destruct (gz_load_fl ZHooksD.G0 strerr _ _ gh _ gh1 (sysok_of_wf _ W) L0 E1) as (_ & _ & LF & _ & LD).
        pose proof (GzReadCP0.gz_load_frame strerr hk0 _ _ gh _ gh1 E1) as (_ & LA). cbn in LF, LD, LA.
        assert (QG : qm (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, write_at oo 0 bytes)) g1)) gh1
                     <= qm g gh) by (unfold qm in *; cbn; rewrite LD, LA; cbn; lia).
        assert (FG : gz_fd (gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, write_at oo 0 bytes)) g1)) = gz_fd g)
          by (cbn; rewrite LD; reflexivity).
        destruct (rc =? -1) eqn:RC; apply GzReadCP0.sret_mret in H as (-> & ->); cbn [fst snd];
          (split; [exact QG|]); (split; [exact FG|]).
        * intros C. exfalso. exact (C eq_refl).
        * intros _ HV0. left. cbn in HV0 |- *.
          assert (BN : bytes = []) by (destruct bytes; [reflexivity | cbn in HV0; lia]).
          apply Z.eqb_neq in RC.
          split; [rewrite LA; cbn; exact CP|].
          exact (gz_load_eof ZHooksD.G0 strerr _ _ gh ((rc, bytes), g1) gh1 (sysok_of_wf _ W) L0 E1 RC BN).
      + destruct (gz_how g =? GZIP) eqn:HG.
        2:{ apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
            destruct (gz_error_h_qm ZHooksD.G0 g _ _ gh g1 gh1 E1) as (Q1 & F1 & _).
            split; [lia|]. split; [exact F1|]. intros C. exfalso. exact (C eq_refl). }
         
        apply Z.eqb_eq in HG.
        assert (D : RP.dinv g) by exact (GzReadTurnPf.dinv_entry g RH MO RW HG).
        set (N0 := S (Z.to_nat (dm g gh (2 * gz_size g) []))).
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
        unfold GzReadFuel.rd_decomp in E1. cbv beta in E1.
        rewrite (dec_out_at CD g gh (le_n CD) D W QB) in E1. fold N0 in E1.
        destruct (GzReadRunPd.gz_decomp_out_runW g N0 (conj (conj RH H0) MO) RW HG gh W)
          as ([[rc0 bytes0] g10] & gh10 & es & E10 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
        unfold GzReadFuel.rd_decomp in E10. cbv beta in E10. rewrite E10 in E1.
        injection E1 as <- <- <- <-.
        pose proof (size_bound g RH) as SB.
        assert (DM0 : dm g gh (2 * gz_size g) [] < Z.of_nat N0)
          by (unfold N0; pose proof (qm_nonneg g gh RH); unfold dm; cbn [length Z.of_nat]; lia).
        destruct (dout_exit ZHooksD.G0 N0 g gh ((rc0, bytes0), g10) gh10 D W ltac:(unfold GZ_RD_BUF_MAX in SB; lia) DM0 E10)
          as (DQ & DF & DH & DX). cbn [fst snd] in DQ, DF, DH, DX.
        destruct (rc0 =? -1) eqn:RC.
        { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
          split; [exact DQ|]. split; [exact DF|]. intros C. exfalso. exact (C eq_refl). }
        destruct ((gz_have g10 =? 0) && ((gz_eof g10 =? 0) || (0 <? gz_avail_in g10))) eqn:AG.
        * apply andb_prop in AG as (AG & EV). apply Z.eqb_eq in AG. apply Z.eqb_neq in RC.
          assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun X => GzReadCP0.copy_not_gzip (eq_sym X))).
          pose proof (GzReadCP0.gz_decomp_cp0 strerr hk0 N0 g GzToOut (2 * gz_size g) gh ((rc0, bytes0), g10) gh10 NC E10) as NC1.
          cbn [snd] in NC1.
          assert (BN : bytes0 = []) by (destruct bytes0; [reflexivity | cbn in DH; lia]).
          assert (EV' : gz_eof g10 = 0 \/ 0 < gz_avail_in g10)
            by (apply orb_true_iff in EV as [EV|EV]; [left; apply Z.eqb_eq in EV; exact EV | right; apply Z.ltb_lt in EV; exact EV]).
          destruct (DX RC BN EV') as (LK & FQ).
          assert (J1 : fj g10 gh10).
          { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|].
            split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | lia]. }
          assert (M1 : fm g10 gh10 < fm g gh).
          { assert (FW1 : fw g10 = 1) by (unfold fw; rewrite LK; reflexivity).
            assert (FWg : fw g = if fresh g then 0 else 2) by (unfold fw; rewrite HL, HG; reflexivity).
            unfold fm in *. rewrite FW1, FWg. destruct (fresh g) eqn:FR; [specialize (FQ eq_refl)|]; lia. }
          destruct (IH g10 gh10 r gh' J1 AG ltac:(lia) H) as (Q2 & F2 & X2).
          split; [lia|]. split; [rewrite F2; exact DF|].
          intros RC2 HV2. destruct (X2 RC2 HV2) as [X|[X|(-> & ->)]]; [left; exact X | right; left; lia | right; left; exact M1].
        * apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd].
          split; [exact DQ|]. split; [exact DF|]. intros _ HV0. left.
          pose proof RHE1 as ((_ & _ & _ & _ & _ & AV1 & _) & _). cbn [snd] in AV1.
          rewrite HV0, Z.eqb_refl in AG. cbn in AG. apply orb_false_iff in AG as (EF & AP).
          apply Z.eqb_neq in EF. apply Z.ltb_ge in AP. split; [lia | exact EF].
  Qed.
End FetchStable.

 
Section FetchTurn.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

  Lemma fl_turn_look : forall g gh rc g1 gh1, fj g gh -> gz_have g = 0 -> gz_how g = LOOK ->
    GzReadFuel.rd_look strerr hk0 g gh = MRet ((rc, g1), gh1) -> rc <> -1 -> gz_how g1 <> LOOK ->
    gz_have g1 = 0 -> (gz_eof g1 = 0 \/ 0 < gz_avail_in g1) ->
    fj g1 gh1 /\ fm g1 gh1 < fm g gh.
  Proof.
    intros g gh rc g1 gh1 J H0 HL E RC HL1 AG EV.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
      as ([rc' g1'] & gh1' & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
    pose proof (eq_trans (eq_sym E) E1) as EQ. injection EQ as <- <- <-.
    assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
    pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc, g1) gh1 NC E) as CP1. cbn [snd] in CP1.
    destruct (look_exit ZHooksD.G0 g gh (rc, g1) gh1 RH W E) as (LQ & _ & _ & LH). cbn [snd] in LQ, LH.
    split.
    - split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia].
    - unfold fm in *. destruct LH as [LH|[(LH & FR)|(LH & HV)]]; [rewrite HL in LH; contradiction | | contradiction].
      assert (FW : fw g = 1) by (unfold fw; rewrite HL; reflexivity).
      assert (FW1 : fw g1 = 0) by (unfold fw; rewrite LH; cbn; rewrite FR; reflexivity).
      rewrite FW, FW1. lia.
  Qed.

  Lemma fl_turn_decomp : forall c g gh rc bytes g1 gh1, (CD <= c)%nat -> fj g gh -> gz_have g = 0 -> gz_how g = GZIP ->
    GzReadFuel.rd_decomp strerr c hk0 g GzToOut (2 * gz_size g) gh = MRet ((rc, bytes, g1), gh1) -> rc <> -1 ->
    gz_have g1 = 0 -> (gz_eof g1 = 0 \/ 0 < gz_avail_in g1) ->
    fj g1 gh1 /\ fm g1 gh1 < fm g gh.
  Proof.
    intros c g gh rc bytes g1 gh1 LC J H0 HG E RC AG EV.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    assert (D : RP.dinv g) by exact (GzReadTurnPf.dinv_entry g RH MO RW HG).
    set (N0 := S (Z.to_nat (dm g gh (2 * gz_size g) []))).
    unfold GzReadFuel.rd_decomp in E. cbv beta in E.
    rewrite (dec_out_at c g gh LC D W QB) in E. fold N0 in E.
    destruct (GzReadRunPd.gz_decomp_out_runW g N0 (conj (conj RH H0) MO) RW HG gh W)
      as ([[rc' bytes'] g1'] & gh1' & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
    unfold GzReadFuel.rd_decomp in E1. cbv beta in E1.
    pose proof (eq_trans (eq_sym E) E1) as EQ. injection EQ as <- <- <- <-.
    assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun X => GzReadCP0.copy_not_gzip (eq_sym X))).
    pose proof (GzReadCP0.gz_decomp_cp0 strerr hk0 N0 g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 NC E) as NC1.
    cbn [snd] in NC1.
    pose proof (size_bound g RH) as SB.
    assert (DM0 : dm g gh (2 * gz_size g) [] < Z.of_nat N0)
      by (unfold N0; pose proof (qm_nonneg g gh RH); unfold dm; cbn [length Z.of_nat]; lia).
    destruct (dout_exit ZHooksD.G0 N0 g gh ((rc, bytes), g1) gh1 D W ltac:(unfold GZ_RD_BUF_MAX in SB; lia) DM0 E)
      as (DQ & _ & DH & DX). cbn [fst snd] in DQ, DH, DX.
    assert (BN : bytes = []) by (destruct bytes; [reflexivity | cbn in DH; lia]).
    destruct (DX RC BN EV) as (LK & FQ).
    split.
    - split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|].
      split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | lia].
    - assert (FW1 : fw g1 = 1) by (unfold fw; rewrite LK; reflexivity).
      assert (FWg : fw g = if fresh g then 0 else 2) by (unfold fw; rewrite HG; reflexivity).
      unfold fm. rewrite FW1, FWg. destruct (fresh g) eqn:FR; [specialize (FQ eq_refl)|]; lia.
  Qed.
End FetchTurn.



Section FetchSkip.
  Variable garb : Z -> Z -> Z.
  #[local] Abbreviation hk := (ZHooksS.hooksS garb).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).

  Lemma gz_fetch_loop_skip : forall c fuel g gh r gh',
    gz_fetch_loop StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof.
    intros c. induction fuel as [|f IH]; intros g gh r gh' H; cbn [gz_fetch_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & _). reflexivity. }
    cbv beta iota zeta in H.
    destruct (gz_how g =? LOOK).
    - apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
      pose proof (gz_look_skip garb g gh (rc, g1) gh1 E1) as K. cbn [snd] in K.
      destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      destruct (gz_how g1 =? LOOK); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
      match type of H with context [if ?c then _ else _] => destruct c end;
        [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
    - destruct (gz_how g =? COPY).
      + destruct (gz_out g) as [[bo oo]|]; [|apply GzReadCP0.sret_mret in H as (-> & _); reflexivity].
        apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota zeta in H.
        pose proof (gz_load_skip garb _ _ _ _ _ E1) as K. cbn in K.
        destruct (rc =? -1); apply GzReadCP0.sret_mret in H as (-> & _); cbn; exact K.
      + destruct (gz_how g =? GZIP).
        * apply GzReadCP0.sbind_mret in H as ([[rc bytes] g1] & gh1 & E1 & H). cbv beta iota in H.
          pose proof (gz_decomp_skip garb c g GzToOut (2 * gz_size g) gh ((rc, bytes), g1) gh1 E1) as K. cbn [snd] in K.
          destruct (rc =? -1); [apply GzReadCP0.sret_mret in H as (-> & _); exact K|].
          match type of H with context [if ?c then _ else _] => destruct c end;
            [rewrite (IH _ _ _ _ H); exact K | apply GzReadCP0.sret_mret in H as (-> & _); exact K].
        * apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & _).
          cbn [snd]. exact (gz_error_h_skip garb _ _ _ _ _ _ E1).
  Qed.

  Lemma gz_fetch_m_skip : forall c fuel g gh r gh',
    gz_fetch_m StrError.strerror_m err (@GzReadFuel.rd_look StrError.strerror_m)
      (@GzReadFuel.rd_decomp StrError.strerror_m c) hk fuel g gh = MRet (r, gh') ->
    gz_skip (snd r) = gz_skip g.
  Proof.
    intros c fuel g gh r gh' H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)); [apply GzReadCP0.sret_mret in H as (-> & _); reflexivity|].
    exact (gz_fetch_loop_skip c fuel g gh r gh' H).
  Qed.
End FetchSkip.

 
Lemma skip_have_rhinv : forall g, GzReadM.gz_rhinv g -> 0 < gz_have g -> GzReadM.gz_rhinv (GzReadM.gz_skip_have_m g).
Proof.
  intros g RH HP. pose proof (Z.min_spec (gz_have g) (gz_skip g)) as MS.
  destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & RR).
  unfold GzReadM.gz_skip_have_m. cbv zeta.
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  split; [cbn; lia|]. split.
  { cbn. intros _. destruct (R5 HP) as (N1 & N2). lia. }
  split; [exact R6|]. split; [exact R7|]. split; [cbn; lia | exact RR].
Qed.

Lemma skip_have_fj : forall g gh, fj g gh -> 0 < gz_have g -> fj (GzReadM.gz_skip_have_m g) gh.
Proof.
  intros g gh J HP. destruct J as ((RH & MO) & RW & W & CP & QB).
  split; [split; [exact (skip_have_rhinv g RH HP) | exact MO]|].
  split; [exact RW|]. split; [exact W|]. split; [exact CP | exact QB].
Qed.

Definition hz (g : gzst) : Z := if gz_have g =? 0 then 1 else 0.
Definition ez (g : gzst) : Z := if (gz_avail_in g =? 0) && negb (gz_eof g =? 0) then 0 else 1.
Definition sphi (g : gzst) (gh : ZHooksS.zgS) : Z := 4 * gz_skip g + fm g gh + 3 * hz g + 3 * ez g.

Lemma sphi_nonneg : forall g gh, fj g gh -> 0 <= sphi g gh.
Proof.
  intros g gh J. destruct J as ((RH & _) & _). pose proof (qm_nonneg g gh RH). pose proof (fw_range g).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & SK & _). unfold sphi, fm, hz, ez.
  destruct (gz_have g =? 0); destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)); lia.
Qed.

Lemma GZ_RD_FUEL_Z : Z.of_nat GZ_RD_FUEL = 5111872.
Proof. unfold GZ_RD_FUEL, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX, GZ_RD_LEN_MAX. rewrite Z2Nat.id; lia. Qed.

Lemma CD_Z : Z.of_nat CD = 2293761.
Proof. unfold CD, QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX. rewrite Z2Nat.id; lia. Qed.

Lemma CD_le : (CD <= GZ_RD_FUEL)%nat.
Proof.
  apply (proj2 (Nat2Z.inj_le CD GZ_RD_FUEL)). pose proof GZ_RD_FUEL_Z as G1. pose proof CD_Z as G2. lia.
Qed.

Lemma fm_lt_fuel : forall g gh, fj g gh -> fm g gh < Z.of_nat GZ_RD_FUEL.
Proof.
  intros g gh J. destruct J as (_ & _ & _ & _ & QB). pose proof (fw_range g). pose proof GZ_RD_FUEL_Z as G1.
  unfold fm, QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX in *. lia.
Qed.

Lemma fm_nonneg : forall g gh, fj g gh -> 0 <= fm g gh.
Proof.
  intros g gh J. destruct J as ((RH & _) & _). pose proof (qm_nonneg g gh RH). pose proof (fw_range g). unfold fm. lia.
Qed.

 
Lemma fj_intro : forall g gh, GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  GzReadCP0.gz_cp0 g ->
  (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) ->
  fj g gh.
Proof.
  intros g gh RHE RW W CP F2. split; [exact RHE|]. split; [exact RW|]. split; [exact W|]. split; [exact CP|].
  destruct RHE as (RH & _). pose proof (size_bound g RH) as SB. pose proof RH as (_ & _ & _ & _ & _ & AV & _).
  assert (FLM : fl (ZHooksS.gs_sys gh) (gz_fd g) <= GZ_RD_FILE_MAX).
  { unfold fl. destruct (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g)) eqn:E.
    - destruct ((0 <=? SysState.d_off d) && (SysState.d_off d <? SysState.s_size (ZHooksS.gs_sys gh))) eqn:C.
      + apply andb_prop in C as (C1 & C2). apply Z.leb_le in C1. apply Z.ltb_lt in C2.
        assert (B : SysState.s_size (ZHooksS.gs_sys gh) <= GZ_RD_FILE_MAX) by (apply F2; discriminate). lia.
      + unfold GZ_RD_FILE_MAX. lia.
    - unfold GZ_RD_FILE_MAX. lia. }
  unfold qm, QMAX. lia.
Qed.

Section SkipStable.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

   
  Lemma fetch_at : forall f g gh, fj g gh -> gz_have g = 0 -> (GZ_RD_FUEL <= f)%nat ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh
    = gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL g gh.
  Proof.
    intros f g gh J H0 LF. unfold gz_fetch_m.
    destruct (gz_serious g && (gz_again g =? 0)); [reflexivity|].
    pose proof (fm_lt_fuel g gh J) as M. pose proof CD_le as LC.
    pose proof (fl_stable GZ_RD_FUEL f f g gh J H0 M LF (Nat.le_trans _ _ _ LC LF)) as E1.
    pose proof (fl_stable GZ_RD_FUEL GZ_RD_FUEL GZ_RD_FUEL g gh J H0 M (le_n _) LC) as E2.
    exact (eq_trans E1 (eq_sym E2)).
  Qed.

   
  Lemma fetch_exit : forall g gh r gh', fj g gh -> gz_have g = 0 ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL g gh
      = MRet (r, gh') ->
    qm (snd r) gh' <= qm g gh /\ gz_fd (snd r) = gz_fd g
    /\ (fst r <> -1 -> gz_have (snd r) = 0 ->
        (gz_avail_in (snd r) = 0 /\ gz_eof (snd r) <> 0) \/ fm (snd r) gh' < fm g gh \/ (snd r = g /\ gh' = gh)).
  Proof.
    intros g gh r gh' J H0 H. unfold gz_fetch_m in H.
    destruct (gz_serious g && (gz_again g =? 0)).
    { apply GzReadCP0.sret_mret in H as (-> & ->). cbn [fst snd]. split; [lia|]. split; [reflexivity|].
      intros C. exfalso. exact (C eq_refl). }
    pose proof (fm_lt_fuel g gh J) as M.
    pose proof (fl_stable GZ_RD_FUEL GZ_RD_FUEL GZ_RD_FUEL g gh J H0 M (le_n _) CD_le) as E2.
    exact (fl_exit GZ_RD_FUEL g gh r gh' J H0 M (eq_trans (eq_sym E2) H)).
  Qed.

  

  Lemma skip_fix : forall k f g gh rc, gz_have g = 0 -> ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) = false ->
    gz_skip g <> 0 -> rc <> -1 ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh = MRet ((rc, g), gh) ->
    gz_skip_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 k f g gh = MRet ((-1, g), gh).
  Proof.
    induction k as [|k IH]; intros f g gh rc H0 EE SK RC E; cbn [gz_skip_loop].
    { reflexivity. }
    cbv beta iota zeta.
    destruct (negb (gz_have g =? 0)) eqn:NH; [rewrite H0 in NH; cbn in NH; discriminate|].
    destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:E2; [rewrite EE in E2; discriminate|].
    rewrite (sbind_ret _ _ gh _ _ E). cbv beta iota.
    destruct (rc =? -1) eqn:R; [apply Z.eqb_eq in R; contradiction|]. cbn [andb].
    destruct (gz_skip g =? 0) eqn:S0; [apply Z.eqb_eq in S0; contradiction|].
    exact (IH f g gh rc H0 E2 SK RC E).
  Qed.

   
  Lemma skip_stable : forall n a f g gh,
    fj g gh -> sphi g gh < Z.of_nat n -> (n <= a)%nat -> (GZ_RD_FUEL <= f)%nat ->
    gz_skip_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f g gh
    = gz_skip_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 n GZ_RD_FUEL g gh.
  Proof.
    induction n as [|n IH]; intros a f g gh J M NA LF.
    { exfalso. pose proof (sphi_nonneg g gh J). lia. }
    destruct a as [|a]; [lia|]. apply le_S_n in NA.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    cbn [gz_skip_loop]. cbv beta iota zeta.
    destruct (negb (gz_have g =? 0)) eqn:HV.
    -  
      apply negb_true_iff, Z.eqb_neq in HV.
      pose proof RH as (_ & _ & _ & H4 & _).
      assert (HP : 0 < gz_have g) by lia.
      destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0) eqn:S0; [reflexivity|].
      apply IH; [exact (skip_have_fj g gh J HP) | | exact NA | exact LF].
      apply Z.eqb_neq in S0.
      assert (F1 : fm (GzReadM.gz_skip_have_m g) gh = fm g gh) by reflexivity.
      assert (E1 : ez (GzReadM.gz_skip_have_m g) = ez g) by reflexivity.
      assert (K1 : gz_skip (GzReadM.gz_skip_have_m g) = gz_skip g - Z.min (gz_have g) (gz_skip g)) by reflexivity.
      assert (H1 : gz_have (GzReadM.gz_skip_have_m g) = gz_have g - Z.min (gz_have g) (gz_skip g)) by reflexivity.
      pose proof (Z.min_spec (gz_have g) (gz_skip g)) as MS.
      rewrite K1 in S0.
      assert (HZ1 : hz (GzReadM.gz_skip_have_m g) = 1).
      { unfold hz. rewrite H1. destruct MS as [(_ & MS)|(_ & MS)]; rewrite MS in S0 |- *; [rewrite Z.sub_diag; reflexivity | lia]. }
      assert (HZ0 : hz g = 0) by (unfold hz; destruct (gz_have g =? 0) eqn:X; [apply Z.eqb_eq in X; contradiction | reflexivity]).
      unfold sphi in *. rewrite F1, E1, K1, HZ1. rewrite HZ0 in M. lia.
    -  
      apply negb_false_iff, Z.eqb_eq in HV.
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE; [reflexivity|].
      destruct (GzReadRunPd.gz_fetch_runW g GZ_RD_FUEL (conj (conj RH HV) MO) RW gh W)
        as ([rc g1] & gh1 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      pose proof (eq_trans (eq_refl (gz_fetch_m strerr err (@GzReadFuel.rd_look strerr)
                    (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL g gh)) E0) as E1.
      pose proof (eq_trans (fetch_at f g gh J HV LF) E1) as Ef.
      rewrite (sbind_ret _ _ gh _ _ Ef), (sbind_ret _ _ gh _ _ E1). cbv beta iota.
      destruct ((rc =? -1) && (gz_have g1 =? 0)) eqn:RE; [reflexivity|].
      destruct (gz_skip g1 =? 0) eqn:S1; [reflexivity|].
      destruct (fetch_exit g gh (rc, g1) gh1 J HV E1) as (Q1 & FD1 & X1). cbn [fst snd] in Q1, FD1, X1.
      pose proof (gz_fetch_m_skip ZHooksD.G0 GZ_RD_FUEL GZ_RD_FUEL g gh (rc, g1) gh1 E1) as K1. cbn [snd] in K1.
      pose proof (GzReadCP0.gz_fetch_m_cp0 strerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL)
                    (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr GZ_RD_FUEL)
                    hk0 GZ_RD_FUEL g gh (rc, g1) gh1 CP E1) as CP1. cbn [snd] in CP1.
      assert (J1 : fj g1 gh1).
      { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia]. }
      assert (HZ : hz g = 1) by (unfold hz; rewrite HV; reflexivity).
      assert (EZ : ez g = 1).
      { unfold ez. destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)) eqn:X; [|reflexivity].
        rewrite andb_comm in X. rewrite X in EE. discriminate. }
      assert (FW1 : fm g1 gh1 <= fm g gh + 2) by (unfold fm; pose proof (fw_range g); pose proof (fw_range g1); lia).
      assert (HZ1 : 0 <= hz g1 <= 1) by (unfold hz; destruct (gz_have g1 =? 0); lia).
      assert (EZ1 : 0 <= ez g1 <= 1) by (unfold ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
      destruct (gz_have g1 =? 0) eqn:H1.
      +  
        apply Z.eqb_eq in H1.
        assert (RC : rc <> -1) by (intros ->; cbn in RE; discriminate).
        destruct (X1 RC H1) as [(A1 & EF1)|[FM1|(-> & ->)]].
        * apply IH; [exact J1 | | exact NA | exact LF].
          assert (EZ0 : ez g1 = 0) by (unfold ez; rewrite A1; cbn; destruct (gz_eof g1 =? 0) eqn:X;
                                      [apply Z.eqb_eq in X; contradiction | reflexivity]).
          unfold sphi in *. rewrite K1, EZ0, HZ, EZ in *. lia.
        * apply IH; [exact J1 | | exact NA | exact LF].
          unfold sphi in *. rewrite K1, HZ, EZ in *. lia.
        *  
          apply Z.eqb_neq in S1.
          rewrite (skip_fix a f g gh rc HV EE S1 RC Ef).
          rewrite (skip_fix n GZ_RD_FUEL g gh rc HV EE S1 RC E1). reflexivity.
      +  
        apply IH; [exact J1 | | exact NA | exact LF].
        assert (HZ0 : hz g1 = 0) by (unfold hz; rewrite H1; reflexivity).
        unfold sphi in *. rewrite K1, HZ0, HZ, EZ in *. lia.
  Qed.
End SkipStable.



Lemma xfer_rhinv : forall g n p, GzReadM.gz_rhinv g -> 0 <= n <= gz_have g ->
  GzReadM.gz_rhinv (GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) p (gz_skip g) g).
Proof.
  intros g n p RH HN.
  destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & RR).
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  split; [cbn; lia|]. split.
  { cbn. intros HP. assert (H0 : 0 < gz_have g) by lia. destruct (R5 H0) as (N1 & N2). lia. }
  split; [exact R6|]. split; [exact R7|]. split; [exact R8 | exact RR].
Qed.

Lemma xfer_fj : forall g gh n p, fj g gh -> 0 <= n <= gz_have g ->
  fj (GzReadM.gz_set_xfer (gz_have g - n) (gz_next g + n) p (gz_skip g) g) gh.
Proof.
  intros g gh n p J HN. destruct J as ((RH & MO) & RW & W & CP & QB).
  split; [split; [exact (xfer_rhinv g n p RH HN) | exact MO]|].
  split; [exact RW|]. split; [exact W|]. split; [exact CP | exact QB].
Qed.

Lemma xfer_pos_fj : forall g gh p, fj g gh ->
  fj (GzReadM.gz_set_xfer (gz_have g) (gz_next g) p (gz_skip g) g) gh.
Proof.
  intros g gh p J. pose proof (xfer_fj g gh 0 p J) as X.
  destruct J as ((RH & _) & _). pose proof RH as (_ & _ & _ & H4 & _).
  rewrite Z.sub_0_r, Z.add_0_r in X. exact (X ltac:(lia)).
Qed.

Lemma rdW_core : forall g1 g, RP.core_eq g1 g -> GzReadRun.gz_rdW g -> GzReadRun.gz_rdW g1.
Proof.
  intros g1 g C R. destruct C as (_ & _ & _ & _ & _ & EI & _ & ES & _).
  unfold GzReadRun.gz_rdW, GzReadRun.gz_rdWB, GzReadRun.gz_wq, GzReadRun.gz_ui in *. rewrite EI, ES. exact R.
Qed.

Definition rphi (len : Z) (g : gzst) (gh : ZHooksS.zgS) : Z := 4 * len + fm g gh + 3 * hz g + 3 * ez g.

Lemma rphi_lt_fuel : forall len g gh, fj g gh -> 0 <= len <= GZ_RD_LEN_MAX -> 0 <= rphi len g gh < Z.of_nat GZ_RD_FUEL.
Proof.
  intros len g gh J L. pose proof (fm_lt_fuel g gh J) as F. pose proof GZ_RD_FUEL_Z as G1.
  destruct J as ((RH & _) & _ & _ & _ & QB). pose proof (qm_nonneg g gh RH). pose proof (fw_range g).
  unfold rphi, fm, hz, ez, QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX, GZ_RD_LEN_MAX in *.
  destruct (gz_have g =? 0); destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)); lia.
Qed.

Section ReadStable.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

   
  Lemma rl_fix : forall k f len acc g gh rc,
    gz_have g = 0 -> ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) = false ->
    ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)) = true -> (len =? 0) = false -> rc <> -1 ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh = MRet ((rc, g), gh) ->
    gz_read_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 k f len acc g gh
    = MRet ((acc, g), gh).
  Proof.
    induction k as [|k IH]; intros f len acc g gh rc H0 EE FB LZ RC E; cbn [gz_read_loop].
    { reflexivity. }
    cbv beta iota zeta.
    destruct (negb (gz_have g =? 0)) eqn:NH; [rewrite H0 in NH; cbn in NH; discriminate|].
    destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:E2; [discriminate|].
    destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)) eqn:F2; [|discriminate].
    rewrite (sbind_ret _ _ gh _ _ E). cbv beta iota zeta.
    destruct (rc =? -1) eqn:R; [apply Z.eqb_eq in R; contradiction|]. rewrite LZ. cbn [andb orb].
    exact (IH f len acc g gh rc H0 E2 F2 LZ RC E).
  Qed.

  

  Lemma rl_stable : forall n a f len acc g gh,
    fj g gh -> 0 < len <= GZ_RD_LEN_MAX -> rphi len g gh < Z.of_nat n -> (n <= a)%nat -> (GZ_RD_FUEL <= f)%nat ->
    gz_read_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f len acc g gh
    = gz_read_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 n GZ_RD_FUEL
        len acc g gh.
  Proof.
    induction n as [|n IH]; intros a f len acc g gh J L M NA LF.
    { exfalso. pose proof (rphi_lt_fuel len g gh J ltac:(lia)). lia. }
    destruct a as [|a]; [lia|]. apply le_S_n in NA.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    assert (N0 : Z.min len 4294967295 = len) by (unfold GZ_RD_LEN_MAX in L; lia).
    cbn [gz_read_loop]. cbv beta iota zeta.
    destruct (negb (gz_have g =? 0)) eqn:HV.
    -  
      apply negb_true_iff, Z.eqb_neq in HV.
      pose proof RH as (_ & _ & _ & H4 & _).
      rewrite N0.
      set (k := Z.min len (gz_have g)).
      assert (KB : 1 <= k <= len /\ k <= gz_have g) by (unfold k; lia).
      destruct ((len - k =? 0) || negb (gz_err g =? Z_OK)) eqn:X; [reflexivity|].
      apply orb_false_iff in X as (X1 & _). apply Z.eqb_neq in X1.
      apply IH; [| lia | | exact NA | exact LF].
      + apply xfer_pos_fj. apply xfer_fj; [exact J | lia].
      + assert (KH : k = gz_have g) by (unfold k in *; lia).
        assert (HZ0 : hz g = 0) by (unfold hz; destruct (gz_have g =? 0) eqn:Y; [apply Z.eqb_eq in Y; lia | reflexivity]).
        set (g1 := GzReadM.gz_set_xfer (gz_have g - k) (gz_next g + k) (gz_pos g) (gz_skip g) g).
        set (g2 := GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + k)) (gz_skip g1) g1).
        assert (F2 : fm g2 gh = fm g gh) by reflexivity.
        assert (E2 : ez g2 = ez g) by reflexivity.
        assert (H2 : hz g2 = 1) by (unfold hz, g2, g1; cbn; rewrite KH, Z.sub_diag; reflexivity).
        unfold rphi in *. rewrite F2, E2, H2. rewrite HZ0 in M. lia.
    -  
      apply negb_false_iff, Z.eqb_eq in HV.
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE; [reflexivity|].
      assert (HZ : hz g = 1) by (unfold hz; rewrite HV; reflexivity).
      assert (EZ : ez g = 1).
      { unfold ez. destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)) eqn:X; [|reflexivity].
        rewrite andb_comm in X. rewrite X in EE. discriminate. }
      destruct ((gz_how g =? LOOK) || (Z.min len 4294967295 <? 2 * gz_size g)) eqn:FB.
      +  
        destruct (GzReadRunPd.gz_fetch_runW g GZ_RD_FUEL (conj (conj RH HV) MO) RW gh W)
          as ([rc g1] & gh1 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
        pose proof (eq_trans (eq_refl (gz_fetch_m strerr err (@GzReadFuel.rd_look strerr)
                      (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL g gh)) E0) as E1.
        pose proof (eq_trans (fetch_at f g gh J HV LF) E1) as Ef.
        rewrite (sbind_ret _ _ gh _ _ Ef), (sbind_ret _ _ gh _ _ E1). cbv beta iota zeta.
        destruct ((len =? 0) || ((rc =? -1) && (gz_have g1 =? 0))) eqn:RE; [reflexivity|].
        apply orb_false_iff in RE as (LZ & RE).
        destruct (fetch_exit g gh (rc, g1) gh1 J HV E1) as (Q1 & FD1 & X1). cbn [fst snd] in Q1, FD1, X1.
        pose proof (GzReadCP0.gz_fetch_m_cp0 strerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL)
                      (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr GZ_RD_FUEL)
                      hk0 GZ_RD_FUEL g gh (rc, g1) gh1 CP E1) as CP1. cbn [snd] in CP1.
        assert (J1 : fj g1 gh1).
        { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia]. }
        assert (FW1 : fm g1 gh1 <= fm g gh + 2) by (unfold fm; pose proof (fw_range g); pose proof (fw_range g1); lia).
        assert (EZ1 : 0 <= ez g1 <= 1) by (unfold ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
        destruct (gz_have g1 =? 0) eqn:H1.
        * apply Z.eqb_eq in H1.
          assert (RC : rc <> -1) by (intros ->; cbn in RE; discriminate).
          assert (HZ1 : hz g1 = 1) by (unfold hz; rewrite H1; reflexivity).
          destruct (X1 RC H1) as [(A1 & EF1)|[FM1|(-> & ->)]].
          -- apply IH; [exact J1 | exact L | | exact NA | exact LF].
             assert (EZ0 : ez g1 = 0) by (unfold ez; rewrite A1; cbn; destruct (gz_eof g1 =? 0) eqn:X;
                                         [apply Z.eqb_eq in X; contradiction | reflexivity]).
             unfold rphi in *. rewrite EZ0, HZ1, HZ, EZ in *. lia.
          -- apply IH; [exact J1 | exact L | | exact NA | exact LF].
             unfold rphi in *. rewrite HZ1, HZ, EZ in *. lia.
          -- rewrite (rl_fix a f len acc g gh rc HV EE FB LZ RC Ef).
             rewrite (rl_fix n GZ_RD_FUEL len acc g gh rc HV EE FB LZ RC E1). reflexivity.
        * apply IH; [exact J1 | exact L | | exact NA | exact LF].
          assert (HZ0 : hz g1 = 0) by (unfold hz; rewrite H1; reflexivity).
          unfold rphi in *. rewrite HZ0, HZ, EZ in *. lia.
      + destruct (gz_how g =? COPY) eqn:HC.
        *  
          apply Z.eqb_eq in HC. pose proof (CP HC) as A0.
          assert (PO : GzPathS.gz_path_ok g).
          { pose proof RH as RH'. unfold GzReadM.gz_rhinv in RH'.
            repeat match type of RH' with _ /\ ?B => destruct RH' as [_ RH'] end. exact RH'. }
          rewrite N0.
          assert (L0 : 0 <= len) by lia.
          destruct (RP.gz_load_runL2 ZHooksD.G0 g len (gz_blks g) L0 MO PO (Permutation_refl _) gh W)
            as ([[rc bytes] g1] & gh1 & es & EL & _ & _ & _ & _ & _ & _ & _ & _ & W1 & (_ & MO1 & CE & LB)).
          cbn [fst snd] in MO1, CE, LB.
          rewrite (sbind_ret _ _ gh _ _ EL), (sbind_ret _ _ gh _ _ EL). cbv beta iota zeta.
          destruct ((len - Z.of_nat (length bytes) =? 0) || (rc =? -1)) eqn:X; [reflexivity|].
          apply orb_false_iff in X as (X1 & X2). apply Z.eqb_neq in X1, X2.
          destruct (gz_load_fl ZHooksD.G0 strerr g len gh ((rc, bytes), g1) gh1 (sysok_of_wf _ W) L0 EL)
            as (_ & _ & LF1 & LB2 & LD). cbn [fst snd] in LF1, LB2, LD.
          pose proof (GzReadFacts.gz_load_m_keeps strerr _ _ _ len gh rc bytes g1 gh1 EL) as KP.
          assert (RH1 : GzReadM.gz_rhinv g1) by (destruct KP as (_ & _ & _ & _ & _ & _ & K7); exact (K7 RH)).
          pose proof CE as CE0.
          destruct CE as (_ & _ & _ & _ & _ & _ & _ & _ & CA & _ & CH & _ & CW & _).
          assert (QG : qm g1 gh1 = qm g gh - 2 * Z.of_nat (length bytes)) by (unfold qm; rewrite LD, CA; lia).
          assert (J1 : fj g1 gh1).
          { split; [exact (conj RH1 MO1)|]. split; [exact (rdW_core g1 g CE0 RW)|].
            split; [exact W1|]. split; [intros _; rewrite CA; exact A0|].
            pose proof (qm_nonneg g gh RH). lia. }
          apply IH; [exact (xfer_pos_fj g1 gh1 _ J1) | lia | | exact NA | exact LF].
          assert (FW0 : fw g = 0) by (unfold fw; rewrite HC; reflexivity).
          assert (FW1 : fw g1 = 0) by (unfold fw; rewrite CW, HC; reflexivity).
          assert (HZ1 : hz g1 = 1) by (unfold hz; rewrite CH, HV; reflexivity).
          assert (EZ1 : 0 <= ez g1 <= 1) by (unfold ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
          change (rphi (len - Z.of_nat (length bytes))
                    (GzReadM.gz_set_xfer (gz_have g1) (gz_next g1) (SysState.s64 (gz_pos g1 + Z.of_nat (length bytes)))
                       (gz_skip g1) g1) gh1)
            with (rphi (len - Z.of_nat (length bytes)) g1 gh1).
          unfold rphi, fm in *. rewrite QG, FW0, FW1, HZ1, HZ, EZ in *.
          destruct bytes as [|b bs].
          {  
            assert (EF : gz_eof g1 <> 0)
              by exact (gz_load_eof ZHooksD.G0 strerr g len gh ((rc, []), g1) gh1 (sysok_of_wf _ W) L0 EL X2 eq_refl).
            assert (EZ0 : ez g1 = 0).
            { unfold ez. rewrite CA, A0. cbn. destruct (gz_eof g1 =? 0) eqn:Y; [apply Z.eqb_eq in Y; contradiction | reflexivity]. }
            rewrite EZ0. cbn [length Z.of_nat] in *. lia. }
          cbn [length] in *. lia.
        *  
          apply Z.eqb_neq in HC.
          assert (HG : gz_how g = GZIP).
          { pose proof RH as (_ & R2 & _). apply orb_false_iff in FB as (FB1 & _). apply Z.eqb_neq in FB1.
            destruct R2 as [R2|[R2|R2]]; [contradiction | contradiction | exact R2]. }
          assert (D : RP.dinv g) by exact (GzReadTurnPf.dinv_entry g RH MO RW HG).
          rewrite N0.
          set (N1 := S (Z.to_nat (dm g gh len []))).
          pose proof (qm_nonneg g gh RH) as Q0.
          assert (DM0 : dm g gh len [] < Z.of_nat N1) by (unfold N1, dm; cbn [length Z.of_nat]; lia).
          assert (N1F : (N1 <= GZ_RD_FUEL)%nat).
          { apply (proj2 (Nat2Z.inj_le N1 GZ_RD_FUEL)). pose proof GZ_RD_FUEL_Z as G1. unfold N1, dm in *.
            cbn [length Z.of_nat] in *. unfold QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX, GZ_RD_LEN_MAX in *. lia. }
          unfold GzReadFuel.rd_decomp. cbv beta. unfold ZIface.sbind.
          rewrite (dm_stable ZHooksD.G0 N1 f g gh GzToUser len D W ltac:(lia) DM0 (Nat.le_trans _ _ _ N1F LF)).
          rewrite (dm_stable ZHooksD.G0 N1 GZ_RD_FUEL g gh GzToUser len D W ltac:(lia) DM0 N1F).
          destruct (GzReadRunPd.gz_decomp_user_runW g N1 len ltac:(lia) ltac:(lia) (conj (conj RH HV) MO) RW HG gh W)
            as ([[rc bytes] g1] & gh1 & es & E10 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
          unfold GzReadFuel.rd_decomp in E10. cbv beta in E10. rewrite E10. cbn [mbind fst snd].
          cbv beta iota zeta.
          destruct ((len - gz_have g1 =? 0) || (rc =? -1)) eqn:X; [reflexivity|].
          apply orb_false_iff in X as (X1 & X2). apply Z.eqb_neq in X1, X2.
          destruct (duser_exit ZHooksD.G0 N1 g gh len ((rc, bytes), g1) gh1 D W ltac:(lia) DM0 E10)
            as (DQ & DF & DL & DH & DX). cbn [fst snd] in DQ, DF, DL, DH, DX.
          assert (NC : gz_how g <> COPY) by (rewrite HG; exact (fun Y => GzReadCP0.copy_not_gzip (eq_sym Y))).
          pose proof (GzReadCP0.gz_decomp_cp0 strerr hk0 N1 g GzToUser len gh ((rc, bytes), g1) gh1 NC E10) as NC1.
          cbn [snd] in NC1.
          assert (J1 : fj (gz_set_have 0 g1) gh1).
          { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|].
            split; [exact (GzReadCP0.not_copy_cp0 _ NC1) | unfold qm in *; cbn; lia]. }
          apply IH; [exact (xfer_pos_fj _ gh1 _ J1) | lia | | exact NA | exact LF].
          change (rphi (len - gz_have g1)
                    (GzReadM.gz_set_xfer (gz_have (gz_set_have 0 g1)) (gz_next (gz_set_have 0 g1))
                       (SysState.s64 (gz_pos (gz_set_have 0 g1) + gz_have g1)) (gz_skip (gz_set_have 0 g1)) (gz_set_have 0 g1)) gh1)
            with (4 * (len - gz_have g1) + fm g1 gh1 + 3 * 1 + 3 * ez g1).
          assert (FWg : fw g = if fresh g then 0 else 2) by (unfold fw; rewrite HG; reflexivity).
          assert (EZ1 : 0 <= ez g1 <= 1) by (unfold ez; destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)); lia).
          unfold rphi in *. rewrite HZ, EZ in *.
          destruct bytes as [|b bs].
          2:{ cbn [length] in DH. unfold fm in *. pose proof (fw_range g1) as FR1. rewrite FWg in M.
              clear - M DQ DH EZ1 FR1. destruct (fresh g); lia. }
          cbn [length Z.of_nat] in DH.
          destruct ((gz_avail_in g1 =? 0) && negb (gz_eof g1 =? 0)) eqn:EG1.
          { assert (EZ0 : ez g1 = 0) by (unfold ez; rewrite EG1; reflexivity).
            rewrite EZ0. unfold fm in *. pose proof (fw_range g1) as FR1. rewrite FWg in M.
            clear - M DQ DH FR1. destruct (fresh g); lia. }
          assert (EV : gz_eof g1 = 0 \/ 0 < gz_avail_in g1).
          { pose proof RHE1 as ((_ & _ & _ & _ & _ & AV & _) & _). cbn in AV.
            apply andb_false_iff in EG1 as [Y|Y]; [right; apply Z.eqb_neq in Y; lia | left].
            apply negb_false_iff, Z.eqb_eq in Y. exact Y. }
          destruct (DX X2 eq_refl EV) as (LK & FQ).
          assert (FW1 : fw g1 = 1) by (unfold fw; rewrite LK; reflexivity).
          assert (EZ1' : ez g1 = 1) by (unfold ez; rewrite EG1; reflexivity).
          rewrite EZ1'. unfold fm in *. rewrite FW1. rewrite FWg in M.
          destruct (fresh g) eqn:FR; [specialize (FQ eq_refl)|]; clear - M DQ DH FQ; lia.
  Qed.
End ReadStable.

 
Lemma gz_error_h_fj : forall g gh e m g1 gh1, fj g gh ->
  In e [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g e m gh = MRet (g1, gh1) -> fj g1 gh1.
Proof.
  intros g gh e m g1 gh1 J IN H. pose proof J as ((RH & MO) & RW & W & CP & QB).
  pose proof (gz_error_h_sys ZHooksD.G0 g e m gh g1 gh1 H) as S.
  destruct (gz_error_h_shape _ g e m gh g1 gh1 H) as (a & ->).
  split; [split; [exact (GzReadFacts.rhinv_error_m g e m a RH IN) | apply RP.msgok_error_m]|].
  split; [unfold gz_error_m; destruct m; [destruct (e =? Z_MEM_ERROR); [|destruct a]|]; exact RW|].
  split; [rewrite S; exact W|].
  split; [unfold GzReadCP0.gz_cp0; rewrite GzReadCP0.gz_error_m_how, GzReadCP0.gz_error_m_avail; exact CP|].
  unfold qm. rewrite S, gz_error_m_fd, GzReadCP0.gz_error_m_avail. exact QB.
Qed.

Lemma end_fj : forall g gh, fj g gh -> fj (gz_set_past 1 (GzReadM.gz_set_xfer (gz_have g) (gz_next g) (gz_pos g) 0 g)) gh.
Proof.
  intros g gh J. destruct J as ((RH & MO) & RW & W & CP & QB).
  destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & RR).
  split; [split; [|exact MO]|].
  { split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|]. split; [exact R5|].
    split; [exact R6|]. split; [exact R7|]. split; [cbn; lia|]. split; [exact R9|]. split; [exact R10|].
    split; [cbn; right; reflexivity | exact RR]. }
  split; [exact RW|]. split; [exact W|]. split; [exact CP | exact QB].
Qed.

Lemma sphi_lt_sfuel : forall g gh, fj g gh -> sphi g gh < Z.of_nat (GzRdSFuel.GZ_RD_SFUEL g).
Proof.
  intros g gh J. pose proof (fm_lt_fuel g gh J) as F. pose proof GZ_RD_FUEL_Z as G1.
  destruct J as ((RH & _) & _ & _ & _ & QB). pose proof (qm_nonneg g gh RH). pose proof (fw_range g).
  pose proof RH as (_ & _ & _ & _ & _ & _ & _ & SK & _).
  unfold GzRdSFuel.GZ_RD_SFUEL. rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Z2Nat.id by lia. rewrite G1.
  unfold sphi, fm, hz, ez, QMAX, GZ_RD_FILE_MAX, GZ_RD_BUF_MAX in *.
  destruct (gz_have g =? 0); destruct ((gz_avail_in g =? 0) && negb (gz_eof g =? 0)); lia.
Qed.

Section PostFj.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

   
  Lemma fetch_fj : forall f g gh r gh', fj g gh -> gz_have g = 0 -> (GZ_RD_FUEL <= f)%nat ->
    gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh = MRet (r, gh') ->
    fj (snd r) gh'.
  Proof.
    intros f g gh r gh' J H0 LF H.
    pose proof (eq_trans (eq_sym (fetch_at f g gh J H0 LF)) H) as E.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    destruct (GzReadRunPd.gz_fetch_runW g GZ_RD_FUEL (conj (conj RH H0) MO) RW gh W)
      as (r' & gh1 & es & E0 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
    pose proof (eq_trans (eq_sym E) E0) as EQ. injection EQ as E1 E2. subst r' gh1.
    destruct (fetch_exit g gh r gh' J H0 E) as (Q1 & _ & _).
    pose proof (GzReadCP0.gz_fetch_m_cp0 strerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL)
                  (@GzReadCP0.rd_look_keep strerr) (@GzReadCP0.rd_decomp_keep strerr GZ_RD_FUEL)
                  hk0 GZ_RD_FUEL g gh r gh' CP E) as CP1.
    split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia].
  Qed.

   
  Lemma skip_post_fj : forall a f g gh r gh', fj g gh -> (GZ_RD_FUEL <= f)%nat ->
    gz_skip_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f g gh = MRet (r, gh') ->
    fj (snd r) gh'.
  Proof.
    induction a as [|a IH]; intros f g gh r gh' J LF H; cbn [gz_skip_loop] in H.
    { apply GzReadCP0.sret_mret in H as (-> & ->). exact J. }
    cbv beta iota zeta in H.
    destruct (negb (gz_have g =? 0)) eqn:HV.
    - apply negb_true_iff, Z.eqb_neq in HV. pose proof J as ((RH & _) & _). pose proof RH as (_ & _ & _ & H4 & _).
      assert (HP : 0 < gz_have g) by lia. pose proof (skip_have_fj g gh J HP) as J1.
      destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0);
        [apply GzReadCP0.sret_mret in H as (-> & ->); exact J1 | exact (IH f _ gh r gh' J1 LF H)].
    - apply negb_false_iff, Z.eqb_eq in HV.
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
      + apply GzReadCP0.sbind_mret in H as (g1 & gh1 & E1 & H). apply GzReadCP0.sret_mret in H as (-> & ->).
        cbn [snd]. apply end_fj.
        destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        * exact (gz_error_h_fj g gh ZIface.Z_BUF_ERROR _ g1 gh1 J ltac:(cbn; tauto) E1).
        * apply GzReadCP0.sret_mret in E1 as (-> & ->). exact J.
      + apply GzReadCP0.sbind_mret in H as ([rc g1] & gh1 & E1 & H). cbv beta iota in H.
        pose proof (fetch_fj f g gh (rc, g1) gh1 J HV LF E1) as J1. cbn [snd] in J1.
        destruct ((rc =? -1) && (gz_have g1 =? 0)); [apply GzReadCP0.sret_mret in H as (-> & ->); exact J1|].
        destruct (gz_skip g1 =? 0); [apply GzReadCP0.sret_mret in H as (-> & ->); exact J1 | exact (IH f g1 gh1 r gh' J1 LF H)].
  Qed.

  Lemma rhinv_path : forall g, GzReadM.gz_rhinv g -> GzPathS.gz_path_ok g.
  Proof.
    intros g RH. unfold GzReadM.gz_rhinv in RH.
    repeat match type of RH with _ /\ ?B => destruct RH as [_ RH] end. exact RH.
  Qed.

   
  Lemma fetch_exists : forall f g gh, fj g gh -> gz_have g = 0 -> (GZ_RD_FUEL <= f)%nat ->
    exists r gh', gz_fetch_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f g gh
                  = MRet (r, gh').
  Proof.
    intros f g gh J H0 LF. pose proof J as ((RH & MO) & RW & W & _).
    destruct (GzReadRunPd.gz_fetch_runW g GZ_RD_FUEL (conj (conj RH H0) MO) RW gh W)
      as (r & gh1 & es & E0 & _).
    exists r, gh1. exact (eq_trans (fetch_at f g gh J H0 LF) E0).
  Qed.

   
  Lemma skip_exists : forall a f g gh, fj g gh -> (GZ_RD_FUEL <= f)%nat ->
    exists r gh', gz_skip_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 a f g gh
                  = MRet (r, gh').
  Proof.
    induction a as [|a IH]; intros f g gh J LF; cbn [gz_skip_loop].
    { eexists; eexists; reflexivity. }
    cbv beta iota zeta.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    destruct (negb (gz_have g =? 0)) eqn:HV.
    - apply negb_true_iff, Z.eqb_neq in HV. pose proof RH as (_ & _ & _ & H4 & _).
      assert (HP : 0 < gz_have g) by lia.
      destruct (gz_skip (GzReadM.gz_skip_have_m g) =? 0);
        [eexists; eexists; reflexivity | exact (IH f _ gh (skip_have_fj g gh J HP) LF)].
    - apply negb_false_iff, Z.eqb_eq in HV.
      destruct ((negb (gz_eof g =? 0)) && (gz_avail_in g =? 0)) eqn:EE.
      + destruct ((gz_how g =? GZIP) && (gz_err g =? Z_OK)).
        * pose proof (rhinv_path g RH) as PO.
          pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) (gz_blks g)
                        MO (Permutation_refl _)) as RL.
          specialize (RL ltac:(intros s Hs b; injection Hs as <-; apply RP.req_ok_msg;
                                 [exact PO | unfold GzReadM.msg_unexpected_eof; cbn; lia])).
          destruct (RL gh W) as (g1 & gh1 & es & E1 & _).
          rewrite (sbind_ret _ _ gh _ _ E1). eexists; eexists; reflexivity.
        * eexists; eexists; reflexivity.
      + destruct (fetch_exists f g gh J HV LF) as ([rc g1] & gh1 & E1).
        rewrite (sbind_ret _ _ gh _ _ E1). cbv beta iota.
        pose proof (fetch_fj f g gh (rc, g1) gh1 J HV LF E1) as J1. cbn [snd] in J1.
        destruct ((rc =? -1) && (gz_have g1 =? 0)); [eexists; eexists; reflexivity|].
        destruct (gz_skip g1 =? 0); [eexists; eexists; reflexivity | exact (IH f g1 gh1 J1 LF)].
  Qed.
End PostFj.

 
Section Compose.
  #[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
  #[local] Abbreviation err := (@GzErrorS.gz_error_h).
  #[local] Abbreviation strerr := StrError.strerror_m.

  Lemma sfuel_ge : forall g, (GZ_RD_FUEL <= GzRdSFuel.GZ_RD_SFUEL g)%nat.
  Proof. intros g. unfold GzRdSFuel.GZ_RD_SFUEL. lia. Qed.

  Lemma rd_read_stable : forall f sf len g gh,
    fj g gh -> 0 <= len <= GZ_RD_LEN_MAX -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    gz_read_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f len g gh
    = gz_read_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL
        (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL len g gh.
  Proof.
    intros f sf len g gh J L LF LS. unfold gz_read_m.
    destruct (len =? 0) eqn:L0; [reflexivity|]. apply Z.eqb_neq in L0.
    pose proof (sphi_lt_sfuel g gh J) as SP.
    unfold ZIface.sbind.
    destruct (gz_skip g =? 0) eqn:SK.
    - cbn [ZIface.sret mbind fst snd]. cbv beta iota zeta.
      replace (0 =? -1) with false by reflexivity.
      pose proof (rphi_lt_fuel len g gh J L) as RP0.
      rewrite (rl_stable GZ_RD_FUEL f f len [] g gh J ltac:(lia) ltac:(lia) LF LF). reflexivity.
    - unfold gz_skip_m.
      rewrite (skip_stable (GzRdSFuel.GZ_RD_SFUEL g) sf f g gh J SP LS LF).
      destruct (skip_exists (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL g gh J (le_n _)) as ([rc0 g0] & gh0 & ES).
      rewrite ES. cbn [mbind fst snd]. cbv beta iota zeta.
      destruct (rc0 =? -1); [reflexivity|].
      pose proof (skip_post_fj _ GZ_RD_FUEL g gh _ gh0 J (le_n _) ES) as J0. cbn [snd] in J0.
      pose proof (rphi_lt_fuel len g0 gh0 J0 L) as RP0.
      rewrite (rl_stable GZ_RD_FUEL f f len [] g0 gh0 J0 ltac:(lia) ltac:(lia) LF LF). reflexivity.
  Qed.

   
  Lemma err_none_exists : forall g gh e, fj g gh ->
    exists g1 gh1, GzErrorS.gz_error_h hk0 g e None gh = MRet (g1, gh1).
  Proof.
    intros g gh e J. pose proof J as ((RH & MO) & RW & W & _).
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g e None (gz_blks g) MO (Permutation_refl _)) as RL.
    specialize (RL ltac:(intros s Hs; discriminate)).
    destruct (RL gh W) as (g1 & gh1 & es & E1 & _). exists g1, gh1. exact E1.
  Qed.

  Lemma sfuel_skip : forall g0 g, gz_skip g0 = gz_skip g -> GzRdSFuel.GZ_RD_SFUEL g0 = GzRdSFuel.GZ_RD_SFUEL g.
  Proof. intros g0 g K. unfold GzRdSFuel.GZ_RD_SFUEL. rewrite K. reflexivity. Qed.

  Lemma rd_gzread_stable : forall f sf len g gh,
    fj g gh -> 0 <= len <= GZ_RD_LEN_MAX -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    gzread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f len g gh
    = gzread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL
        (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL len g gh.
  Proof.
    intros f sf len g gh J L LF LS. unfold gzread_m.
    destruct (negb (gz_mode g =? GZ_READ)); [reflexivity|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [reflexivity|].
    unfold ZIface.sbind. cbv beta.
    destruct (negb (gz_again g =? 0)).
    - destruct (err_none_exists g gh Z_OK J) as (g0 & gh0 & E0).
      pose proof (gz_error_h_fj g gh Z_OK None g0 gh0 J ltac:(cbv; tauto) E0) as J0.
      pose proof (gz_error_h_skip ZHooksD.G0 g Z_OK None gh g0 gh0 E0) as K0.
      rewrite E0. cbn [mbind fst snd]. cbv beta.
      destruct (2147483648 <=? len); [reflexivity|].
      assert (LS0 : (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat) by (rewrite (sfuel_skip g0 g K0); exact LS).
      rewrite (rd_read_stable f sf len g0 gh0 J0 L LF LS0), (sfuel_skip g0 g K0). reflexivity.
    - cbn [ZIface.sret mbind fst snd]. cbv beta.
      destruct (2147483648 <=? len); [reflexivity|].
      rewrite (rd_read_stable f sf len g gh J L LF LS). reflexivity.
  Qed.

  Lemma rd_getc_stable : forall f sf g gh,
    fj g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    GzRdOpsM.gzgetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f g gh
    = GzRdOpsM.gzgetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL
        (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL g gh.
  Proof.
    intros f sf g gh J LF LS. unfold GzRdOpsM.gzgetc_m, GzRdOpsM.gz_again_clear.
    destruct (negb (gz_mode g =? GZ_READ)); [reflexivity|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [reflexivity|].
    assert (L1 : 0 <= 1 <= GZ_RD_LEN_MAX) by (unfold GZ_RD_LEN_MAX; lia).
    unfold ZIface.sbind. cbv beta.
    destruct (negb (gz_again g =? 0)).
    - destruct (err_none_exists g gh Z_OK J) as (g0 & gh0 & E0).
      pose proof (gz_error_h_fj g gh Z_OK None g0 gh0 J ltac:(cbv; tauto) E0) as J0.
      pose proof (gz_error_h_skip ZHooksD.G0 g Z_OK None gh g0 gh0 E0) as K0.
      rewrite E0. cbn [mbind fst snd]. cbv beta.
      destruct (negb (gz_have g0 =? 0)); [reflexivity|].
      assert (LS0 : (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat) by (rewrite (sfuel_skip g0 g K0); exact LS).
      rewrite (rd_read_stable f sf 1 g0 gh0 J0 L1 LF LS0), (sfuel_skip g0 g K0). reflexivity.
    - cbn [ZIface.sret mbind fst snd]. cbv beta.
      destruct (negb (gz_have g =? 0)); [reflexivity|].
      rewrite (rd_read_stable f sf 1 g gh J L1 LF LS). reflexivity.
  Qed.

  Lemma rd_fread_stable : forall f sf size nitems g gh,
    fj g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    0 <= size -> 0 <= nitems -> (size * nitems <= GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
    GzRdOpsM.gzfread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 f sf f size nitems g gh
    = GzRdOpsM.gzfread_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 GZ_RD_FUEL
        (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL size nitems g gh.
  Proof.
    intros f sf size nitems g gh J LF LS S0 N0 SN. unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear.
    destruct (negb (gz_mode g =? GZ_READ)); [reflexivity|].
    destruct (gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)); [reflexivity|].
    unfold ZIface.sbind. cbv beta.
    destruct (negb (size =? 0) && (2 ^ 64 <=? size * nitems)) eqn:OV.
    { destruct (negb (gz_again g =? 0)).
      - destruct (err_none_exists g gh Z_OK J) as (g0 & gh0 & E0). rewrite E0. reflexivity.
      - reflexivity. }
    destruct (size * nitems =? 0) eqn:SZ.
    { destruct (negb (gz_again g =? 0)).
      - destruct (err_none_exists g gh Z_OK J) as (g0 & gh0 & E0). rewrite E0. reflexivity.
      - reflexivity. }
    assert (L : 0 <= size * nitems <= GZ_RD_LEN_MAX).
    { apply andb_false_iff in OV as [OV|OV].
      - apply negb_false_iff, Z.eqb_eq in OV. subst size. cbn in SZ. discriminate.
      - apply Z.leb_gt in OV. destruct SN as [SN|SN]; [lia | lia]. }
    destruct (negb (gz_again g =? 0)).
    - destruct (err_none_exists g gh Z_OK J) as (g0 & gh0 & E0).
      pose proof (gz_error_h_fj g gh Z_OK None g0 gh0 J ltac:(cbv; tauto) E0) as J0.
      pose proof (gz_error_h_skip ZHooksD.G0 g Z_OK None gh g0 gh0 E0) as K0.
      rewrite E0. cbn [mbind fst snd]. cbv beta.
      assert (LS0 : (GzRdSFuel.GZ_RD_SFUEL g0 <= sf)%nat) by (rewrite (sfuel_skip g0 g K0); exact LS).
      rewrite (rd_read_stable f sf (size * nitems) g0 gh0 J0 L LF LS0), (sfuel_skip g0 g K0). reflexivity.
    - cbn [ZIface.sret mbind fst snd]. cbv beta.
      rewrite (rd_read_stable f sf (size * nitems) g gh J L LF LS). reflexivity.
  Qed.

   
  Ltac skip_tail g2 gh2 J2 K2 sf f LS LF :=
    destruct (negb (gz_skip g2 =? 0));
    [ unfold gz_skip_m;
      let SP := fresh "SP" in pose proof (sphi_lt_sfuel g2 gh2 J2) as SP;
      let LS2 := fresh "LS2" in
      assert (LS2 : (GzRdSFuel.GZ_RD_SFUEL g2 <= sf)%nat) by ((try rewrite (sfuel_skip g2 _ K2)); exact LS);
      rewrite (skip_stable (GzRdSFuel.GZ_RD_SFUEL g2) sf f g2 gh2 J2 SP LS2 LF);
      let r := fresh "r" in let gh3 := fresh "gh3" in let ES := fresh "ES" in
      destruct (skip_exists (GzRdSFuel.GZ_RD_SFUEL g2) GZ_RD_FUEL g2 gh2 J2 (le_n _)) as (r & gh3 & ES);
      (try rewrite (sfuel_skip g2 _ K2) in ES); (try rewrite (sfuel_skip g2 _ K2)); rewrite ES; reflexivity
    | reflexivity ].

  Lemma rd_ungetc_stable : forall f sf c g gh,
    fj g gh -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    GzRdOpsM.gzungetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f c g gh
    = GzRdOpsM.gzungetc_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0
        (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL c g gh.
  Proof.
    intros f sf c g gh J LF LS. unfold GzRdOpsM.gzungetc_m, GzRdOpsM.gz_again_clear.
    destruct (negb (gz_mode g =? GZ_READ)); [reflexivity|].
    unfold ZIface.sbind. cbv beta.
    pose proof J as ((RH & MO) & RW & W & CP & QB).
    destruct ((gz_how g =? LOOK) && (gz_have g =? 0)) eqn:LH; cbv beta iota.
    -  
      apply andb_prop in LH as (HL & H0). apply Z.eqb_eq in HL, H0.
      destruct (GzReadRunPd.gz_look_runW g (conj (conj RH H0) MO) RW gh W)
        as ([rc g1] & gh1 & es & E1 & _ & _ & _ & _ & _ & _ & _ & _ & W1 & ((RHE1 & _ & _) & RW1)).
      pose proof (eq_trans (eq_refl (GzReadFuel.rd_look strerr hk0 g gh)) E1) as E.
      rewrite E. cbn [mbind fst snd ZIface.sret]. cbv beta.
      assert (NC : gz_how g <> COPY) by (rewrite HL; exact (fun X => GzReadCP0.copy_not_look (eq_sym X))).
      pose proof (GzReadCP0.gz_look_cp0 strerr hk0 g gh (rc, g1) gh1 NC E) as CP1. cbn [snd] in CP1.
      destruct (look_exit ZHooksD.G0 g gh (rc, g1) gh1 RH W E) as (LQ & _). cbn [snd] in LQ.
      assert (J1 : fj g1 gh1).
      { split; [exact RHE1|]. split; [exact RW1|]. split; [exact W1|]. split; [exact CP1 | lia]. }
      pose proof (gz_look_skip ZHooksD.G0 g gh (rc, g1) gh1 E) as K1. cbn [snd] in K1.
      destruct (gz_serious g1 && (gz_again g1 =? 0) && (gz_size g1 =? 0)); [reflexivity|].
      destruct (negb (gz_again g1 =? 0)).
      + destruct (err_none_exists g1 gh1 Z_OK J1) as (g2 & gh2 & E2).
        pose proof (gz_error_h_fj g1 gh1 Z_OK None g2 gh2 J1 ltac:(cbv; tauto) E2) as J2.
        pose proof (gz_error_h_skip ZHooksD.G0 g1 Z_OK None gh1 g2 gh2 E2) as K2. rewrite K1 in K2.
        rewrite E2. cbn [mbind fst snd]. cbv beta.
        skip_tail g2 gh2 J2 K2 sf f LS LF.
      + cbn [ZIface.sret mbind fst snd]. cbv beta.
        skip_tail g1 gh1 J1 K1 sf f LS LF.
    - cbn [ZIface.sret mbind fst snd]. cbv beta.
      destruct (gz_serious g && (gz_again g =? 0) && (gz_size g =? 0)); [reflexivity|].
      destruct (negb (gz_again g =? 0)).
      + destruct (err_none_exists g gh Z_OK J) as (g2 & gh2 & E2).
        pose proof (gz_error_h_fj g gh Z_OK None g2 gh2 J ltac:(cbv; tauto) E2) as J2.
        pose proof (gz_error_h_skip ZHooksD.G0 g Z_OK None gh g2 gh2 E2) as K2.
        rewrite E2. cbn [mbind fst snd]. cbv beta.
        skip_tail g2 gh2 J2 K2 sf f LS LF.
      + cbn [ZIface.sret mbind fst snd]. cbv beta.
        assert (K0 : gz_skip g = gz_skip g) by reflexivity.
        skip_tail g gh J K0 sf f LS LF.
  Qed.

   
  Lemma consume_fj : forall g gh n, fj g gh -> 0 <= n <= gz_have g -> fj (GzGetsM.gz_x_consume n g) gh.
  Proof.
    intros g gh n J HN. destruct J as ((RH & MO) & RW & W & CP & QB).
    split; [split; [|exact MO]|].
    { destruct RH as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & RR).
      unfold GzGetsM.gz_x_consume.
      split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
      split; [cbn; lia|]. split.
      { cbn. intros HP. assert (H0 : 0 < gz_have g) by lia. destruct (R5 H0) as (N1 & N2). lia. }
      split; [exact R6|]. split; [exact R7|]. split; [exact R8 | exact RR]. }
    split; [exact RW|]. split; [exact W|]. split; [exact CP | exact QB].
  Qed.

  Lemma gets_loop_stable : forall k f left acc g gh, fj g gh -> 0 <= left -> (GZ_RD_FUEL <= f)%nat ->
    GzGetsM.gzgets_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 k f left acc g gh
    = GzGetsM.gzgets_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 k
        GZ_RD_FUEL left acc g gh.
  Proof.
    induction k as [|k IH]; intros f left acc g gh J L0 LF; cbn [GzGetsM.gzgets_loop]; [reflexivity|].
    unfold ZIface.sbind. cbv beta.
    assert (TAIL : forall rc g1 gh1, fj g1 gh1 ->
      mbind (MRet ((rc, g1), gh1)) (fun p => (fun '(r, g2) =>
        if (gz_have g =? 0) && (r =? -1) && (gz_have g2 =? 0) then ZIface.sret (acc, g2)
        else if gz_have g2 =? 0 then ZIface.sret (acc, gz_set_past 1 g2)
        else
          let n0 := Z.min (gz_have g2) left in
          let chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g2) in
          let '(n, found) := match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end in
          let g3 := GzGetsM.gz_x_consume n g2 in
          let acc2 := acc ++ firstn (Z.to_nat n) chunk in
          if (left - n =? 0) || found then ZIface.sret (acc2, g3)
          else GzGetsM.gzgets_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 k f
                 (left - n) acc2 g3) (fst p) (snd p)) = mbind (MRet ((rc, g1), gh1)) (fun p => (fun '(r, g2) =>
        if (gz_have g =? 0) && (r =? -1) && (gz_have g2 =? 0) then ZIface.sret (acc, g2)
        else if gz_have g2 =? 0 then ZIface.sret (acc, gz_set_past 1 g2)
        else
          let n0 := Z.min (gz_have g2) left in
          let chunk := firstn (Z.to_nat n0) (GzGetsM.gz_x_avail g2) in
          let '(n, found) := match GzGetsM.eol_index chunk 0 with Some i => (i + 1, true) | None => (n0, false) end in
          let g3 := GzGetsM.gz_x_consume n g2 in
          let acc2 := acc ++ firstn (Z.to_nat n) chunk in
          if (left - n =? 0) || found then ZIface.sret (acc2, g3)
          else GzGetsM.gzgets_loop strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0 k
                 GZ_RD_FUEL (left - n) acc2 g3) (fst p) (snd p))).
    { intros rc g1 gh1 J1. cbn [mbind fst snd]. cbv beta iota zeta.
      destruct ((gz_have g =? 0) && (rc =? -1) && (gz_have g1 =? 0)); [reflexivity|].
      destruct (gz_have g1 =? 0) eqn:H1; [reflexivity|].
      pose proof J1 as ((RH1 & _) & _). pose proof RH1 as (_ & _ & _ & H4 & _).
      destruct (GzGetsM.eol_index (firstn (Z.to_nat (Z.min (gz_have g1) left)) (GzGetsM.gz_x_avail g1)) 0); cbv iota.
      - rewrite orb_true_r. reflexivity.
      - destruct ((left - Z.min (gz_have g1) left =? 0) || false) eqn:X; [reflexivity|].
        apply IH; [apply consume_fj; [exact J1 | lia] | lia | exact LF]. }
    destruct (gz_have g =? 0) eqn:HV; cbv beta iota.
    - apply Z.eqb_eq in HV.
      destruct (fetch_exists GZ_RD_FUEL g gh J HV (le_n _)) as ([rc g1] & gh1 & E1).
      pose proof (fetch_fj GZ_RD_FUEL g gh (rc, g1) gh1 J HV (le_n _) E1) as J1. cbn [snd] in J1.
      rewrite (eq_trans (fetch_at f g gh J HV LF) E1), E1. exact (TAIL rc g1 gh1 J1).
    - exact (TAIL 0 g gh J).
  Qed.

   
  Ltac gets_after g3 gh3 J3 f LF len :=
    match goal with |- context [if ?c then _ else _] => destruct c; [reflexivity|] end;
    destruct (len - 1 =? 0) eqn:LZ; [reflexivity|];
    apply Z.eqb_neq in LZ;
    rewrite (gets_loop_stable _ f (len - 1) [] g3 gh3 J3 ltac:(lia) LF); reflexivity.

   
  Ltac gets_skip g2 gh2 J2 K2 sf f LS LF len :=
    destruct (negb (gz_skip g2 =? 0));
    [ unfold gz_skip_m;
      let SP := fresh "SP" in pose proof (sphi_lt_sfuel g2 gh2 J2) as SP;
      let LS2 := fresh "LS2" in
      assert (LS2 : (GzRdSFuel.GZ_RD_SFUEL g2 <= sf)%nat) by ((try rewrite (sfuel_skip g2 _ K2)); exact LS);
      rewrite (skip_stable (GzRdSFuel.GZ_RD_SFUEL g2) sf f g2 gh2 J2 SP LS2 LF);
      let rs := fresh "rs" in let g3 := fresh "g3" in let gh3 := fresh "gh3" in let ES := fresh "ES" in
      destruct (skip_exists (GzRdSFuel.GZ_RD_SFUEL g2) GZ_RD_FUEL g2 gh2 J2 (le_n _)) as ([rs g3] & gh3 & ES);
      let J3 := fresh "J3" in
      pose proof (skip_post_fj _ GZ_RD_FUEL g2 gh2 _ gh3 J2 (le_n _) ES) as J3; cbn [snd] in J3;
      (try rewrite (sfuel_skip g2 _ K2) in ES); (try rewrite (sfuel_skip g2 _ K2)); rewrite ES;
      cbn [mbind fst snd]; cbv beta iota zeta;
      gets_after g3 gh3 J3 f LF len
    | cbn [ZIface.sret mbind fst snd]; cbv beta iota zeta;
      gets_after g2 gh2 J2 f LF len ].

  Lemma rd_gets_stable : forall f sf len g gh,
    fj g gh -> 0 <= len -> (GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    GzGetsM.gzgets_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 sf f len g gh
    = GzGetsM.gzgets_m strerr err (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr GZ_RD_FUEL) hk0
        (GzRdSFuel.GZ_RD_SFUEL g) GZ_RD_FUEL len g gh.
  Proof.
    intros f sf len g gh J L LF LS. unfold GzGetsM.gzgets_m.
    destruct (len <? 1) eqn:L1; [reflexivity|]. apply Z.ltb_ge in L1.
    destruct (negb (gz_mode g =? GZ_READ)); [reflexivity|].
    destruct (negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0)
              && (gz_have g =? 0)); [reflexivity|].
    unfold ZIface.sbind. cbv beta.
    destruct (negb (gz_again g =? 0)).
    - destruct (err_none_exists g gh ZIface.Z_OK J) as (g2 & gh2 & E2).
      pose proof (gz_error_h_fj g gh ZIface.Z_OK None g2 gh2 J ltac:(cbv; tauto) E2) as J2.
      pose proof (gz_error_h_skip ZHooksD.G0 g ZIface.Z_OK None gh g2 gh2 E2) as K2.
      rewrite E2. cbn [mbind fst snd]. cbv beta.
      gets_skip g2 gh2 J2 K2 sf f LS LF len.
    - cbn [ZIface.sret mbind fst snd]. cbv beta.
      assert (K0 : gz_skip g = gz_skip g) by reflexivity.
      gets_skip g gh J K0 sf f LS LF len.
  Qed.
End Compose.

 
Theorem gz_rd_fuel_S : GzReadFuelS.gz_rd_fuel_stmtS.
Proof.
  intros g gh len f sf B MO RW CP W F2 L LF LS.
  destruct B as (RH & _).
  assert (J : fj g gh) by exact (fj_intro g gh (conj RH MO) RW W CP F2).
  split.
  { intros H0. unfold GzReadFuel.rd_fetch. exact (fetch_at f g gh J H0 LF). }
  split.
  { unfold GzReadFuelS.rd_skip2, gz_skip_m.
    exact (skip_stable (GzRdSFuel.GZ_RD_SFUEL g) sf f g gh J (sphi_lt_sfuel g gh J) LS LF). }
  split; [exact (rd_read_stable f sf len g gh J L LF LS)|].
  split; [exact (rd_gzread_stable f sf len g gh J L LF LS)|].
  split; [intros c; exact (rd_ungetc_stable f sf c g gh J LF LS)|].
  split; [exact (rd_getc_stable f sf g gh J LF LS)|].
  split; [intros size nitems S0 N0 SN; exact (rd_fread_stable f sf size nitems g gh J LF LS S0 N0 SN)|].
  exact (rd_gets_stable f sf len g gh J ltac:(lia) LF LS).
Qed.

Theorem gz_rd_fuel_S1 : GzReadFuelS.gz_rd_fuel_stmtS1.
Proof.
  intros g gh len f B MO RW CP W F2 L LS.
  pose proof (Nat.le_trans _ _ _ (sfuel_ge g) LS) as LF.
  exact (gz_rd_fuel_S g gh len f f B MO RW CP W F2 L LF LS).
Qed.
