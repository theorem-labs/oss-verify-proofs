(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope bool_scope.
Local Open Scope Z_scope.

 
Lemma entry_of_eq : forall s k,
  entry_of s k = if nthz (s_pos s) k <? nthz (s_len s) k then nthz (nth (Z.to_nat k) (s_tab s) []) (nthz (s_pos s) k) else -1.
Proof. reflexivity. Qed.

Lemma ticked_eq : forall s k,
  ticked s k = with_counts s (setz (s_pos s) k (m32 (nthz (s_pos s) k + 1)))
                             (setz (s_calls s) k (m32 (nthz (s_calls s) k + 1))).
Proof. reflexivity. Qed.

 
Lemma set_slot_fds_length : forall s i d, (Z.to_nat i < length (s_fds s))%nat -> length (s_fds (set_slot s i d)) = length (s_fds s).
Proof.
  intros s i d H. unfold set_slot, with_fds. cbn [s_fds].
  rewrite length_app, firstn_length_le by lia. cbn [length]. rewrite length_skipn. lia.
Qed.

Lemma fd_slot_set_slot : forall s i d, 0 <= i -> (Z.to_nat i < length (s_fds s))%nat -> fd_slot (set_slot s i d) i = d.
Proof.
  intros s i d Hi H. unfold fd_slot, set_slot, with_fds. cbn [s_fds].
  rewrite app_nth2 by (rewrite firstn_length_le; lia). rewrite firstn_length_le by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma firstn_set_slot : forall s i d, (Z.to_nat i < length (s_fds s))%nat ->
  firstn (Z.to_nat i) (s_fds (set_slot s i d)) = firstn (Z.to_nat i) (s_fds s).
Proof.
  intros s i d H. unfold set_slot, with_fds. cbn [s_fds].
  rewrite firstn_app, firstn_firstn, firstn_length_le by lia. rewrite Nat.min_id, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.

Lemma skipn_set_slot : forall s i d, (Z.to_nat i < length (s_fds s))%nat ->
  skipn (S (Z.to_nat i)) (s_fds (set_slot s i d)) = skipn (S (Z.to_nat i)) (s_fds s).
Proof.
  intros s i d H. unfold set_slot, with_fds. cbn [s_fds].
  rewrite skipn_app, firstn_length_le by lia. rewrite skipn_all2 by (rewrite firstn_length_le; lia).
  replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia. reflexivity.
Qed.

 
Lemma Forall_firstnL : forall {A : Type} (P : A -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof.
  intros A P n l. revert n. induction l as [|x l IH]; intros n H; destruct n; cbn; try constructor.
  - inversion H; subst. assumption.
  - inversion H; subst. apply IH. assumption.
Qed.

Lemma Forall_skipnL : forall {A : Type} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof.
  intros A P n l. revert n. induction l as [|x l IH]; intros n H; destruct n; cbn; try assumption; try constructor.
  inversion H; subst. apply IH. assumption.
Qed.

Lemma Forall_setz : forall (P : Z -> Prop) l k v, Forall P l -> P v -> Forall P (setz l k v).
Proof.
  intros P l k v HL HV. unfold setz. apply Forall_app. split.
  - apply Forall_firstnL. exact HL.
  - constructor; [exact HV | apply Forall_skipnL; exact HL].
Qed.

Lemma length_setz : forall l k v, (Z.to_nat k < length l)%nat -> length (setz l k v) = length l.
Proof.
  intros l k v H. unfold setz. rewrite length_app, firstn_length_le by lia. cbn [length]. rewrite length_skipn. lia.
Qed.

Lemma m32_range : forall x, 0 <= m32 x < 2 ^ 32.
Proof. intros x. unfold m32. apply Z.mod_pos_bound. lia. Qed.

Lemma sys_wf_ticked : forall s k, 0 <= k < 6 -> sys_wf s -> sys_wf (ticked s k).
Proof.
  intros s k Hk WF. rewrite ticked_eq. unfold with_counts.
  destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  unfold sys_wf. cbn [s_bytes s_fds s_tab s_len s_pos s_calls s_size].
  refine (conj LB (conj BB (conj LF (conj LT (conj FT (conj LL (conj _ (conj _ (conj SZ (conj RL (conj _ (conj _ RF)))))))))))).
  - rewrite length_setz; [exact LP | lia].
  - rewrite length_setz; [exact LC | lia].
  - apply Forall_setz; [exact RP | apply m32_range].
  - apply Forall_setz; [exact RC | apply m32_range].
Qed.

Lemma sys_wf_set_slot : forall s i d, 0 <= i < NFD -> sys_wf s ->
  (- 2 ^ 31 <= d_used d < 2 ^ 31 /\ - 2 ^ 31 <= d_acc d < 2 ^ 31 /\ - 2 ^ 31 <= d_status d < 2 ^ 31 /\
   - 2 ^ 31 <= d_cloexec d < 2 ^ 31 /\ - 2 ^ 63 <= d_off d < 2 ^ 63) ->
  sys_wf (set_slot s i d).
Proof.
  intros s i d Hi WF HD.
  destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  unfold NFD in *. change (Z.to_nat 64) with 64%nat in *.
  unfold sys_wf. unfold set_slot, with_fds. cbn [s_bytes s_fds s_tab s_len s_pos s_calls s_size].
  refine (conj LB (conj BB (conj _ (conj LT (conj FT (conj LL (conj LP (conj LC (conj SZ (conj RL (conj RP (conj RC _)))))))))))).
  - unfold NFD. change (Z.to_nat 64) with 64%nat.
    rewrite length_app, firstn_length_le by lia. cbn [length]. rewrite length_skipn. lia.
  - apply Forall_app. split; [apply Forall_firstnL; exact RF |]. constructor; [exact HD | apply Forall_skipnL; exact RF].
Qed.

 
Lemma Forall_repeatL : forall {A : Type} (P : A -> Prop) x n, P x -> Forall P (repeat x n).
Proof. intros A P x n H. induction n as [|n IH]; cbn; constructor; assumption. Qed.

Lemma sys_wf_zero : sys_wf sys_zero.
Proof.
  unfold sys_wf, sys_zero. cbn [s_bytes s_fds s_tab s_len s_pos s_calls s_size].
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
  - apply repeat_length.
  - apply Forall_repeatL. lia.
  - apply repeat_length.
  - apply repeat_length.
  - apply Forall_repeatL. split; [apply repeat_length | apply Forall_repeatL; lia].
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - apply Forall_repeatL. unfold PLAN_MAX. lia.
  - apply Forall_repeatL. lia.
  - apply Forall_repeatL. lia.
  - apply Forall_repeatL. cbn. lia.
Qed.

 
Lemma length_upd_range : forall l lo xs, length (upd_range l lo xs) = length l.
Proof.
  intros l lo xs. unfold upd_range. rewrite !length_app, length_skipn.
  destruct (Nat.le_gt_cases (Z.to_nat lo) (length l)) as [H|H].
  - rewrite firstn_length_le by lia. rewrite length_firstn. lia.
  - rewrite firstn_all2 by lia. replace (length l - Z.to_nat lo)%nat with 0%nat by lia. cbn. lia.
Qed.

Lemma Forall_upd_range : forall (P : Z -> Prop) l lo xs, Forall P l -> Forall P xs -> Forall P (upd_range l lo xs).
Proof.
  intros P l lo xs HL HX. unfold upd_range. apply Forall_app. split; [apply Forall_firstnL; exact HL |].
  apply Forall_app. split; [apply Forall_firstnL; exact HX | apply Forall_skipnL; exact HL].
Qed.

Lemma sys_wf_bytes : forall s b, sys_wf s -> length b = length (s_bytes s) -> Forall (fun x => 0 <= x < 256) b ->
  sys_wf (with_bytes s b).
Proof.
  intros s b WF HL HB. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  unfold sys_wf, with_bytes. cbn [s_bytes s_fds s_tab s_len s_pos s_calls s_size].
  refine (conj _ (conj HB (conj LF (conj LT (conj FT (conj LL (conj LP (conj LC (conj SZ (conj RL (conj RP (conj RC RF)))))))))))).
  rewrite HL. exact LB.
Qed.

Lemma sys_wf_size : forall s n, sys_wf s -> 0 <= n < 2 ^ 64 -> sys_wf (with_size s n).
Proof.
  intros s n WF Hn. destruct WF as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  exact (conj LB (conj BB (conj LF (conj LT (conj FT (conj LL (conj LP (conj LC (conj Hn (conj RL (conj RP (conj RC RF)))))))))))).
Qed.

Lemma sys_wf_absent : forall s b, sys_wf s -> sys_wf (with_absent s b).
Proof. intros s b WF. exact WF. Qed.

Lemma sys_wf_truncate : forall s n, sys_wf s -> 0 <= n < 2 ^ 64 -> sys_wf (file_truncate s n).
Proof.
  intros s n WF Hn. unfold file_truncate.
  apply sys_wf_size; [| exact Hn].
  destruct (n <? zmin (s_size s) FILE_MAX); [| exact WF].
  pose proof WF as (LB & BB & _). apply sys_wf_bytes; [exact WF | apply length_upd_range |].
  apply Forall_upd_range; [exact BB | apply Forall_repeatL; lia].
Qed.

Lemma sys_wf_copy_in : forall s pos src n, sys_wf s -> Forall (fun x => 0 <= x < 256) src -> sys_wf (file_copy_in s pos src n).
Proof.
  intros s pos src n WF HS. unfold file_copy_in.
  destruct (pos <? FILE_MAX); [| exact WF].
  pose proof WF as (LB & BB & _). apply sys_wf_bytes; [exact WF | apply length_upd_range |].
  apply Forall_upd_range; [exact BB | apply Forall_firstnL; exact HS].
Qed.

 
Definition desc_ok (d : desc) : Prop :=
  - 2 ^ 31 <= d_used d < 2 ^ 31 /\ - 2 ^ 31 <= d_acc d < 2 ^ 31 /\ - 2 ^ 31 <= d_status d < 2 ^ 31 /\
  - 2 ^ 31 <= d_cloexec d < 2 ^ 31 /\ - 2 ^ 63 <= d_off d < 2 ^ 63.

Lemma desc_of_some : forall s fd d, desc_of s fd = Some d -> 0 <= fd - FD_BASE < NFD /\ d = fd_slot s (fd - FD_BASE).
Proof.
  intros s fd d H. unfold desc_of in H.
  destruct ((fd <? FD_BASE) || (fd >=? FD_BASE + NFD)) eqn:E; [discriminate|].
  apply Bool.orb_false_iff in E. destruct E as [E1 E2]. apply Z.ltb_ge in E1. rewrite Z.geb_leb in E2. apply Z.leb_gt in E2.
  destruct (d_used (fd_slot s (fd - FD_BASE)) =? 0); [discriminate|]. injection H as <-. split; [lia | reflexivity].
Qed.

Lemma fd_slot_ok : forall s i, sys_wf s -> 0 <= i < NFD -> desc_ok (fd_slot s i).
Proof.
  intros s i WF Hi. destruct WF as (_ & _ & LF & _ & _ & _ & _ & _ & _ & _ & _ & _ & RF).
  unfold fd_slot, desc_ok. apply (proj1 (Forall_forall _ _) RF). apply nth_In. unfold NFD in *. rewrite LF. lia.
Qed.

Lemma first_free_range : forall l k i, first_free l k = Some i -> k <= i < k + Z.of_nat (length l).
Proof.
  induction l as [|d l IH]; intros k i H; cbn in H; [discriminate|].
  destruct (d_used d =? 0); [injection H as <-; cbn [length]; lia |].
  apply IH in H. cbn [length]. lia.
Qed.

Lemma s64_range : forall x, - 2 ^ 63 <= s64 x < 2 ^ 63.
Proof.
  intros x. unfold s64, m64. pose proof (Z.mod_pos_bound x (2 ^ 64) ltac:(lia)).
  destruct (x mod 2 ^ 64 <? 2 ^ 63) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia.
Qed.

Lemma short_count_range : forall m arg, 2 <= m -> 1 <= short_count m arg <= m - 1.
Proof.
  intros m arg Hm. unfold short_count. cbv zeta.
  destruct (arg mod SHORT_N =? 22); [| destruct (arg mod SHORT_N =? 23)];
  match goal with |- context [if ?k <? 1 then _ else _] => destruct (Z.ltb_spec k 1) end;
  match goal with |- context [if ?k >? m - 1 then _ else _] => destruct (Z.gtb_spec k (m - 1)) end; lia.
Qed.

Lemma b2z_range : forall b, 0 <= b2z b <= 1.
Proof. intros b. destruct b; cbn; lia. Qed.

Lemma land_mask_range : forall a b, 0 <= b < 2 ^ 31 -> 0 <= Z.land a b < 2 ^ 31.
Proof.
  intros a b Hb. split; [apply Z.land_nonneg; right; lia |].
  assert (E : Z.land a b = Z.land (Z.land a b) (Z.ones 31)).
  { rewrite <- Z.land_assoc. f_equal. rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. lia. }
  rewrite E, Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

 
Lemma sys_close_wf : forall s e fd, sys_wf s -> sys_wf (snd (sys_close s e fd)).
Proof.
  intros s e fd WF. unfold sys_close. rewrite tick_split. cbv beta iota.
  pose proof (sys_wf_ticked s K_CLOSE ltac:(unfold K_CLOSE; lia) WF) as WT.
  destruct (desc_of (ticked s K_CLOSE) fd) as [d|] eqn:D; cbn [snd]; [| exact WT].
  apply desc_of_some in D. destruct D as [Hfd ->].
  pose proof (fd_slot_ok _ _ WT Hfd) as OK. unfold desc_ok in OK.
  destruct (entry_class K_CLOSE (entry_of s K_CLOSE) =? 1); cbn [snd];
    (apply sys_wf_set_slot; [exact Hfd | exact WT |]); cbn [d_used d_acc d_status d_cloexec d_off]; lia.
Qed.

Lemma sys_fcntl_wf : forall s e fd cmd arg, sys_wf s -> sys_wf (snd (sys_fcntl s e fd cmd arg)).
Proof.
  intros s e fd cmd arg WF. unfold sys_fcntl. rewrite tick_split. cbv beta iota.
  pose proof (sys_wf_ticked s K_FCNTL ltac:(unfold K_FCNTL; lia) WF) as WT.
  destruct (desc_of (ticked s K_FCNTL) fd) as [d|] eqn:D; cbn [snd]; [| exact WT].
  apply desc_of_some in D. destruct D as [Hfd ->].
  pose proof (fd_slot_ok _ _ WT Hfd) as OK. unfold desc_ok in OK.
  destruct (cmd =? F_GETFL); cbn [snd]; [exact WT |].
  destruct (cmd =? F_GETFD); cbn [snd]; [exact WT |].
  destruct (cmd =? F_SETFL); cbn [snd].
  - apply sys_wf_set_slot; [exact Hfd | exact WT |]. cbn [d_used d_acc d_status d_cloexec d_off].
    pose proof (land_mask_range arg SETFL_BITS ltac:(split; vm_compute; [discriminate | reflexivity])). lia.
  - destruct (cmd =? F_SETFD); cbn [snd]; [| exact WT].
    apply sys_wf_set_slot; [exact Hfd | exact WT |]. cbn [d_used d_acc d_status d_cloexec d_off].
    unfold b2z. destruct (negb _); lia.
Qed.

Lemma sys_lseek_wf : forall s e fd off whence, sys_wf s -> sys_wf (snd (sys_lseek s e fd off whence)).
Proof.
  intros s e fd off whence WF. unfold sys_lseek. rewrite tick_split. cbv beta iota.
  pose proof (sys_wf_ticked s K_LSEEK ltac:(unfold K_LSEEK; lia) WF) as WT.
  destruct (desc_of (ticked s K_LSEEK) fd) as [d|] eqn:D; cbn [snd]; [| exact WT].
  apply desc_of_some in D. destruct D as [Hfd ->].
  pose proof (fd_slot_ok _ _ WT Hfd) as OK. unfold desc_ok in OK.
  destruct (whence =? SEEK_SET); [| destruct (whence =? SEEK_CUR); [| destruct (whence =? SEEK_END)]];
    cbv beta iota zeta; cbn [snd]; try exact WT.
  all: match goal with |- context [s64 ?x <? 0] => pose proof (s64_range x); destruct (Z.ltb_spec (s64 x) 0) end;
       cbn [snd]; try exact WT.
  all: destruct (entry_class K_LSEEK (entry_of s K_LSEEK) =? 1); cbn [snd]; try exact WT;
       destruct (entry_class K_LSEEK (entry_of s K_LSEEK) =? 2); cbn [snd]; try exact WT.
  all: apply sys_wf_set_slot; [exact Hfd | exact WT |]; unfold set_off; cbn [d_used d_acc d_status d_cloexec d_off]; lia.
Qed.

Lemma sys_open_wf : forall s e flags, sys_wf s -> sys_wf (snd (sys_open s e flags)).
Proof.
  intros s e flags WF. unfold sys_open. rewrite tick_split. cbv beta iota.
  pose proof (sys_wf_ticked s K_OPEN ltac:(unfold K_OPEN; lia) WF) as WT.
  destruct (negb (open_check (ticked s K_OPEN) flags =? 0)); cbn [snd]; [exact WT |].
  cbv zeta.
  destruct (entry_class K_OPEN (entry_of s K_OPEN) =? 1); cbn [snd]; [exact WT |].
  destruct (entry_class K_OPEN (entry_of s K_OPEN) =? 2); cbn [snd]; [exact WT |].
  destruct (entry_class K_OPEN (entry_of s K_OPEN) =? 3); cbn [snd]; [exact WT |].
  destruct (entry_class K_OPEN (entry_of s K_OPEN) =? 4); cbn [snd]; [exact WT |].
  unfold open_commit. cbv zeta.
  set (s1 := if s_absent (ticked s K_OPEN) then file_truncate (with_absent (ticked s K_OPEN) false) 0
             else if negb (Z.land flags O_TRUNC =? 0) then file_truncate (ticked s K_OPEN) 0 else ticked s K_OPEN).
  assert (W1 : sys_wf s1).
  { unfold s1. destruct (s_absent (ticked s K_OPEN)).
    - apply sys_wf_truncate; [apply sys_wf_absent; exact WT | lia].
    - destruct (negb (Z.land flags O_TRUNC =? 0)); [apply sys_wf_truncate; [exact WT | lia] | exact WT]. }
  destruct (first_free (firstn (Z.to_nat NFD) (s_fds s1)) 0) as [i|] eqn:FF; cbv beta iota; cbn [snd]; [| exact W1].
  apply first_free_range in FF.
  pose proof W1 as (_ & _ & LF1 & _).
  rewrite firstn_length_le in FF by (rewrite LF1; lia). unfold NFD in FF. change (Z.of_nat (Z.to_nat 64)) with 64 in FF.
  apply sys_wf_set_slot; [unfold NFD; lia | exact W1 |]. cbn [d_used d_acc d_status d_cloexec d_off].
  pose proof (land_mask_range flags O_ACCMODE ltac:(unfold O_ACCMODE; lia)).
  pose proof (land_mask_range flags OPEN_STATUS_BITS ltac:(change OPEN_STATUS_BITS with 3072; lia)).
  pose proof (b2z_range (negb (Z.land flags O_CLOEXEC =? 0))). lia.
Qed.

Lemma rw_ok_sum : forall a b, 0 <= a < 2 ^ 63 -> 0 <= b < 2 ^ 63 -> rw_overflows a b = false -> a + b < 2 ^ 63.
Proof.
  intros a b Ha Hb H. unfold rw_overflows, s64, m64 in H. cbv zeta in H.
  rewrite (Z.mod_small a), (Z.mod_small b), (Z.mod_small (a + b)) in H by lia.
  destruct (Z.ltb_spec (a + b) (2 ^ 63)) as [E|E]; [exact E |]. apply Z.ltb_ge in H. lia.
Qed.

 
Lemma read_m_props : forall off size n, 0 <= n -> 0 <= size ->
  let m1 := if (0 <=? off) && (off <? size) then size - off else 0 in
  let m2 := if m1 >? n then n else m1 in
  let m3 := if m2 >? MAX_RW_COUNT then MAX_RW_COUNT else m2 in
  0 <= m3 <= n /\ (0 < m3 -> 0 <= off).
Proof.
  intros off size n Hn Hs. cbv zeta.
  destruct (Z.leb_spec 0 off); destruct (Z.ltb_spec off size); cbn [andb];
  match goal with |- context [if ?m >? n then _ else _] => destruct (Z.gtb_spec m n) end;
  match goal with |- context [if ?m >? MAX_RW_COUNT then _ else _] => destruct (Z.gtb_spec m MAX_RW_COUNT) end;
  unfold MAX_RW_COUNT in *; lia.
Qed.

Lemma sys_read_wf : forall s e fd n bn, sys_wf s -> 0 <= n -> sys_wf (snd (sys_read s e fd n bn)).
Proof.
  intros s e fd n bn WF Hn. unfold sys_read. rewrite tick_split. cbv beta iota.
  pose proof (sys_wf_ticked s K_READ ltac:(unfold K_READ; lia) WF) as WT.
  pose proof WT as (_ & _ & _ & _ & _ & _ & _ & _ & SZT & _).
  destruct (desc_of (ticked s K_READ) fd) as [d|] eqn:D; cbn [snd]; [| exact WT].
  apply desc_of_some in D. destruct D as [Hfd Ed].
  pose proof (fd_slot_ok _ _ WT Hfd) as OK. rewrite <- Ed in OK. unfold desc_ok in OK.
  destruct (d_acc d =? O_WRONLY); cbn [snd]; [exact WT |].
  destruct (Z.gtb_spec n SSIZE_MAX) as [NS|NS]; cbn [snd]; [exact WT |].
  destruct (rw_overflows (d_off d) n) eqn:RW; cbn [snd]; [exact WT |].
  assert (RS : 0 <= d_off d -> d_off d + n < 2 ^ 63)
    by (intro; apply rw_ok_sum; [lia | unfold SSIZE_MAX in NS; lia | exact RW]).
  pose proof (read_m_props (d_off d) (s_size (ticked s K_READ)) n Hn ltac:(lia)) as RM. cbv zeta in RM |- *.
  match type of RM with 0 <= ?M <= _ /\ _ => set (MM := M) in * end.
  destruct (bn && negb (MM =? 0)); cbn [snd]; [exact WT |].
  repeat match goal with
         | |- context [if MM >=? 2 then _ else _] => destruct (Z.geb_spec MM 2)
         | |- context [if ?c then _ else _] => destruct c; cbn [snd]; try exact WT
         end.
  all: apply sys_wf_set_slot; [exact Hfd | exact WT |]; unfold set_off; cbn [d_used d_acc d_status d_cloexec d_off].
  all: try (pose proof (short_count_range MM (entry_arg K_READ (entry_of s K_READ)) ltac:(lia))).
  all: destruct (Z.le_gt_cases 0 (d_off d)); [specialize (RS ltac:(lia)) |]; lia.
Qed.

Lemma sys_write_wf : forall s e fd src n bn, sys_wf s -> Forall (fun b => 0 <= b < 256) src -> 0 <= n ->
  sys_wf (snd (sys_write s e fd src n bn)).
Proof.
  intros s e fd src n bn WF HS Hn. unfold sys_write. rewrite tick_split. cbv beta iota.
  pose proof (sys_wf_ticked s K_WRITE ltac:(unfold K_WRITE; lia) WF) as WT.
  pose proof WT as (_ & _ & _ & _ & _ & _ & _ & _ & SZT & _).
  destruct (desc_of (ticked s K_WRITE) fd) as [d|] eqn:D; cbn [snd]; [| exact WT].
  apply desc_of_some in D. destruct D as [Hfd Ed].
  pose proof (fd_slot_ok _ _ WT Hfd) as OK. rewrite <- Ed in OK. unfold desc_ok in OK.
  destruct (d_acc d =? O_RDONLY); cbn [snd]; [exact WT |].
  destruct (n >? SSIZE_MAX); cbn [snd]; [exact WT |].
  destruct (rw_overflows (d_off d) n); cbn [snd]; [exact WT |].
  cbv zeta.
  destruct (Z.eqb_spec n 0) as [N0|N0].
  { repeat match goal with |- context [if ?c then _ else _] => destruct c; cbn [snd]; try exact WT end. }
  match goal with |- context [if ?p >=? INT64_MAX then _ else _] => set (P := p) in * end.
  assert (PR : 0 <= P) by (unfold P, m64; destruct (negb _); [lia | apply Z.mod_pos_bound; lia]).
  destruct (Z.geb_spec P INT64_MAX) as [PB|PB]; cbn [snd]; [exact WT |].
  match goal with |- context [if ?w >? INT64_MAX - P then _ else _] => set (W1 := w) in * end.
  assert (W1R : 1 <= W1) by (unfold W1, MAX_RW_COUNT; destruct (Z.ltb_spec n 2147479552); lia).
  set (W2 := if W1 >? INT64_MAX - P then INT64_MAX - P else W1) in *.
  assert (W2R : 1 <= W2 <= INT64_MAX - P) by (unfold W2; destruct (Z.gtb_spec W1 (INT64_MAX - P)); unfold INT64_MAX in *; lia).
  destruct bn; cbn [snd]; [exact WT |].
  repeat match goal with
         | |- context [if W2 >=? 2 then _ else _] => destruct (Z.geb_spec W2 2)
         | |- context [if ?c then _ else _] => destruct c; cbn [snd]; try exact WT
         end.
  all: try (pose proof (short_count_range W2 (entry_arg K_WRITE (entry_of s K_WRITE)) ltac:(lia))).
  all: apply sys_wf_set_slot; [exact Hfd | | unfold set_off; cbn [d_used d_acc d_status d_cloexec d_off]; unfold INT64_MAX in *; lia].
  all: first [apply sys_wf_size; [apply sys_wf_copy_in; [exact WT | exact HS] | unfold INT64_MAX in *; lia]
             | apply sys_wf_copy_in; [exact WT | exact HS]].
Qed.

 
Lemma sys_wf_reset : forall s, sys_wf s -> sys_wf (sysm_reset s).
Proof.
  intros s WF. pose proof (sys_wf_truncate s 0 WF ltac:(lia)) as WT.
  destruct WT as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & RL & RP & RC & RF).
  unfold sysm_reset, with_absent. cbv zeta. unfold sys_wf. cbn [s_bytes s_fds s_tab s_len s_pos s_calls s_size s_absent].
  refine (conj LB (conj BB (conj _ (conj LT (conj FT (conj _ (conj _ (conj _ (conj SZ (conj _ (conj _ (conj _ _)))))))))))).
  - apply repeat_length.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - apply Forall_repeatL. unfold PLAN_MAX. lia.
  - apply Forall_repeatL. lia.
  - apply Forall_repeatL. lia.
  - apply Forall_repeatL. cbn. lia.
Qed.

 
Definition lseek_body (s : sysS) (e fd off whence en : Z) : Z * Z * sysS :=
  match desc_of s fd with
  | None => (-1, EBADF, s)
  | Some d =>
    let base := if whence =? SEEK_SET then Some 0 else if whence =? SEEK_CUR then Some (m64 (d_off d))
                else if whence =? SEEK_END then Some (s_size s) else None in
    match base with
    | None => (-1, EINVAL, s)
    | Some b =>
      let nw := s64 (b + m64 off) in
      if nw <? 0 then (-1, EINVAL, s)
      else
        let cls := entry_class K_LSEEK en in
        if cls =? 1 then (-1, ESPIPE, s)
        else if cls =? 2 then (-1, EINVAL, s)
        else (nw, e, set_slot s (fd - FD_BASE) (set_off d nw))
    end
  end.

Lemma sys_lseek_body : forall s e fd off whence,
  sys_lseek s e fd off whence = lseek_body (ticked s K_LSEEK) e fd off whence (entry_of s K_LSEEK).
Proof. intros. unfold sys_lseek. rewrite tick_split. reflexivity. Qed.
