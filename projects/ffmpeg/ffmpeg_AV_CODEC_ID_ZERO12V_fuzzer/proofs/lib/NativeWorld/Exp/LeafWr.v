From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Write ranges across the driver's state changes: the writable ranges (in_wrange) after a coalesce, a posix_memalign
   site's relayout (precall, split_slot, statics, tables) or a free site's relayout lie within those before; the
   env updates pm_env / post_env keep every atom below k. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP02 YP03 YP06 YO0f.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YO0d YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs Drv2PmSite.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

(* the env updates keep the atoms below k *)
Lemma post_env_keeps : forall E k regs g n, (n < k)%nat -> ew (post_env E k regs g) n = ew E n.
Proof. intros E k regs g n Hn. exact (proj1 (post_env_agree E k regs g) n Hn). Qed.
Lemma pm_env_agree : forall E k regs g q, env_agree k E (pm_env E k regs g q).
Proof.
intros E k regs g q. unfold pm_env. eapply env_agree_trans; [apply post_env_agree|].
eapply env_agree_le; [| apply env_agree_ewset]. lia.
Qed.
Lemma pm_env_keeps : forall E k regs g q n, (n < k)%nat -> ew (pm_env E k regs g q) n = ew E n.
Proof. intros E k regs g q n Hn. exact (proj1 (pm_env_agree E k regs g q) n Hn). Qed.

(* rs' writes nowhere rs does not: each writable region of rs' lies, with its base, inside one of rs *)
Definition wdom (rs' rs : smem) : Prop :=
forall r', In r' rs' -> r_wlo r' < r_whi r' ->
exists r, In r rs /\ r_base r = r_base r' /\ r_wlo r <= r_wlo r' /\ r_whi r' <= r_whi r.
Lemma in_wrange_dom : forall E rs' rs a, wdom rs' rs -> in_wrange E rs' a -> in_wrange E rs a.
Proof.
intros E rs' rs a H (r' & Hin & Ha). destruct (H r' Hin ltac:(lia)) as (r & Hr & Hb & Hl & Hh).
exists r. split; [exact Hr|]. rewrite Hb. lia.
Qed.
Lemma wdom_refl : forall rs, wdom rs rs.
Proof. intros rs r Hin _. exists r. split; [exact Hin|]. split; [reflexivity|]. lia. Qed.
Lemma wdom_trans : forall rs1 rs2 rs3, wdom rs1 rs2 -> wdom rs2 rs3 -> wdom rs1 rs3.
Proof.
intros rs1 rs2 rs3 H12 H23 r1 Hin1 Hlt. destruct (H12 r1 Hin1 Hlt) as (r2 & Hin2 & Hb2 & Hl2 & Hh2).
destruct (H23 r2 Hin2 ltac:(lia)) as (r3 & Hin3 & Hb3 & Hl3 & Hh3).
exists r3. split; [exact Hin3|]. split; [congruence|]. lia.
Qed.
Lemma wdom_skel : forall rs' rs, skeleton rs' = skeleton rs -> wdom rs' rs.
Proof.
intros rs' rs Hs r' Hin _. assert (Hm : In (skel r') (skeleton rs)) by (rewrite <- Hs; apply in_map; exact Hin).
apply in_map_iff in Hm as (r & Hsk & Hr). exists r. split; [exact Hr|].
unfold skel in Hsk. injection Hsk as Hb _ _ Hwl Hwh. split; [exact Hb|]. lia.
Qed.
Lemma wdom_filter : forall f rs, wdom (List.filter f rs) rs.
Proof. intros f rs r Hin _. apply filter_In in Hin as [Hin _]. exists r. split; [exact Hin|]. split; [reflexivity|]. lia. Qed.

(* a change of env that keeps the bases' atoms keeps the write ranges *)
Lemma in_wrange_agree : forall k E E' rs a, env_agree k E E' -> mem_atoms_lt k rs = true ->
in_wrange E' rs a -> in_wrange E rs a.
Proof.
intros k E E' rs a HA Hat (r & Hin & Ha). exists r. split; [exact Hin|].
pose proof (forallb_In _ _ r Hat Hin) as Hr. unfold region_atoms_lt in Hr. apply andb_prop in Hr as [Hob _].
rewrite <- (base_val_agree k E E' (r_base r) HA Hob). exact Ha.
Qed.

(* skeletons *)
Lemma add_chunk_at_skel : forall rs i c rs', add_chunk_at rs i c = Some rs' -> skeleton rs' = skeleton rs.
Proof.
induction rs as [|r rs IH]; intros i c rs' H; [destruct i; discriminate|].
destruct i as [|i]; cbn in H.
- destruct (r_base r) as [n|] eqn:Hb; [discriminate|].
  destruct (chunk_inside r c); [|discriminate]. injection H as <-. unfold skeleton, skel. cbn. rewrite Hb. reflexivity.
- destruct (add_chunk_at rs i c) as [rs''|] eqn:E; [|discriminate]. injection H as <-.
  unfold skeleton in *. cbn [map]. rewrite (IH i c rs'' E). reflexivity.
Qed.
Lemma drv_add_statics_skel : forall B rs kg rs', drv_add_statics B rs kg = Some rs' -> skeleton rs' = skeleton rs.
Proof.
intros B rs kg rs' H. unfold drv_add_statics in H.
destruct (abs_region_index rs (ms_got_guard B) 0) as [i1|]; [|discriminate].
destruct (abs_region_index rs (ms_libc B + 3) 0) as [i2|]; [|discriminate].
destruct (abs_region_index rs (ms_guard B) 0) as [i3|]; [|discriminate].
unfold add_statics in H.
destruct (add_chunk_at rs i1 _) as [r1|] eqn:E1; [|discriminate].
destruct (add_chunk_at r1 i2 _) as [r2|] eqn:E2; [|discriminate].
rewrite (add_chunk_at_skel _ _ _ _ H), (add_chunk_at_skel _ _ _ _ E2), (add_chunk_at_skel _ _ _ _ E1). reflexivity.
Qed.
Lemma add_tabs_skel : forall rs rs', add_tabs rs = Some rs' -> skeleton rs' = skeleton rs.
Proof.
intros rs rs' H. unfold add_tabs in H. destruct (abs_region_index rs TDEB 0) as [i|]; [|discriminate].
exact (add_chunk_at_skel _ _ _ _ H).
Qed.
Lemma map_snd_combine_seq : forall {X} (l : list X) s, map snd (combine (seq s (length l)) l) = l.
Proof. intros X l. induction l as [|x l IH]; intros s; [reflexivity|]. cbn. f_equal. apply IH. Qed.
Lemma precall_skel : forall keep sp stk rs, skeleton (map snd (precall keep sp stk rs)) = skeleton rs.
Proof.
intros keep sp stk rs. unfold precall.
replace (length rs) with (length (map (precall_region keep sp stk) rs)) by apply length_map.
rewrite map_snd_combine_seq. unfold skeleton. rewrite map_map. apply map_ext. intros r.
unfold precall_region. destruct (r_base r) as [[|n]|] eqn:Hb; unfold with_chunks, skel; cbn; rewrite ?Hb; reflexivity.
Qed.
Lemma split_slot_dom : forall s l, wdom (map snd (flat_map (split_slot s) l)) (map snd l).
Proof.
intros s l r' Hin Hlt. apply in_map_iff in Hin as ([i r1] & Hr1 & Hin). cbn [snd] in Hr1. subst r1.
apply in_flat_map in Hin as ([j r0] & Hin0 & Hx). exists r0. split; [apply in_map with (f := snd) in Hin0; exact Hin0|].
unfold split_slot in Hx. cbn [snd fst] in Hx.
destruct (obase_eqb (r_base r0) (Some 0%nat) && (r_lo r0 <=? s) && (s + 8 <=? r_hi r0)).
- destruct Hx as [Hx|[Hx|[]]]; injection Hx as _ <-; unfold carve; cbn; split; try reflexivity; lia.
- destruct Hx as [Hx|[]]. injection Hx as _ <-. split; [reflexivity|]. lia.
Qed.
Lemma filter_snd_dom : forall f (l : list (nat * YP09.region)), wdom (map snd (List.filter f l)) (map snd l).
Proof.
intros f l r' Hin _. apply in_map_iff in Hin as (x & <- & Hin). apply filter_In in Hin as [Hin _].
exists (snd x). split; [apply in_map; exact Hin|]. split; [reflexivity|]. lia.
Qed.

(* coalescing merges adjacent fully writable frame regions *)
Definition fullP (r : YP09.region) : Prop := r_base r = Some 0%nat /\ r_wlo r = r_lo r /\ r_whi r = r_hi r.
Lemma in_wrange_cons : forall E r rs a, in_wrange E (r :: rs) a ->
base_val E (r_base r) + r_wlo r <= a < base_val E (r_base r) + r_whi r \/ in_wrange E rs a.
Proof. intros E r rs a (x & [<-|Hin] & Ha); [left; exact Ha | right; exists x; auto]. Qed.
Lemma in_wrange_app : forall E l1 l2 a, in_wrange E (l1 ++ l2) a -> in_wrange E l1 a \/ in_wrange E l2 a.
Proof. intros E l1 l2 a (x & Hin & Ha). apply in_app_or in Hin as [H|H]; [left|right]; exists x; auto. Qed.
Lemma in_wrange_incl : forall E l1 l2 a, (forall r, In r l1 -> In r l2) -> in_wrange E l1 a -> in_wrange E l2 a.
Proof. intros E l1 l2 a Hi (x & Hin & Ha). exists x. auto. Qed.
Lemma merge_adj_wr : forall E a f l, Forall fullP l -> in_wrange E (merge_adj f l) a -> in_wrange E l a.
Proof.
intros E a. induction f as [|f IH]; intros l Hl H; [exact H|]. cbn [merge_adj] in H.
destruct l as [|r1 [|r2 t]]; try exact H.
inversion Hl as [|? ? P1 Hl']; subst. inversion Hl' as [|? ? P2 Ht]; subst.
destruct (r_hi r1 =? r_lo r2) eqn:Hadj.
- apply Z.eqb_eq in Hadj. apply IH in H.
  + apply in_wrange_cons in H as [H|H].
    * destruct P1 as (B1 & L1 & H1). destruct P2 as (B2 & L2 & H2). unfold merge2 in H. cbn [r_base r_wlo r_whi] in H.
      destruct (Z.lt_ge_cases a (base_val E (r_base r1) + r_hi r1)).
      -- exists r1. split; [left; reflexivity|]. lia.
      -- exists r2. split; [right; left; reflexivity|]. rewrite B2. rewrite B1 in *. lia.
    * apply (in_wrange_incl E t); [intros r Hr; right; right; exact Hr | exact H].
  + constructor; [| exact Ht]. destruct P1 as (B1 & L1 & H1). unfold merge2, fullP. cbn. auto.
- apply in_wrange_cons in H as [H|H].
  + exists r1. split; [left; reflexivity | exact H].
  + apply IH in H; [| constructor; assumption].
    apply (in_wrange_incl E (r2 :: t)); [intros r Hr; right; exact Hr | exact H].
Qed.
Lemma ins_lo_In : forall r l x, In x (ins_lo r l) -> x = r \/ In x l.
Proof.
intros r l. induction l as [|y l IH]; intros x H; cbn in H; [destruct H as [<-|[]]; left; reflexivity|].
destruct (r_lo r <=? r_lo y).
- destruct H as [<-|H]; [left; reflexivity | right; exact H].
- destruct H as [<-|H]; [right; left; reflexivity|]. destruct (IH x H) as [->|H']; [left; reflexivity | right; right; exact H'].
Qed.
Lemma sort_lo_In : forall l x, In x (sort_lo l) -> In x l.
Proof.
induction l as [|y l IH]; intros x H; [exact H|]. cbn in H.
destruct (ins_lo_In y (sort_lo l) x H) as [->|H']; [left; reflexivity | right; apply IH; exact H'].
Qed.
Lemma coalesce_wr : forall E rs a, in_wrange E (coalesce rs) a -> in_wrange E rs a.
Proof.
intros E rs a H. unfold coalesce in H. destruct (forallb nonempty rs); [|exact H].
apply in_wrange_app in H as [H|H].
- apply (merge_adj_wr E a (length rs)) in H.
  + apply (in_wrange_incl E (sort_lo (List.filter full0 rs)) rs); [| exact H]. intros r Hr. apply sort_lo_In, filter_In in Hr. exact (proj1 Hr).
  + apply Forall_forall. intros r Hr. apply sort_lo_In, filter_In in Hr as [_ Hf].
    unfold full0 in Hf. repeat rewrite andb_true_iff in Hf. destruct Hf as (((Hb & Hl) & Hh) & _).
    apply obase_eqb_eq in Hb. apply Z.eqb_eq in Hl. apply Z.eqb_eq in Hh. unfold fullP. auto.
- apply (in_wrange_incl E (List.filter (fun r => negb (full0 r)) rs) rs); [| exact H]. intros r Hr. apply filter_In in Hr. exact (proj1 Hr).
Qed.

(* two distinct entries of a pairwise list are related one way or the other *)
Lemma pairwise_map_two : forall {X Y} (R : Y -> Y -> Prop) (f : X -> Y) l u v,
pairwise R (map f l) -> In u l -> In v l -> u <> v -> R (f u) (f v) \/ R (f v) (f u).
Proof.
intros X Y R f l. induction l as [|w l IH]; intros u v H Hu Hv Hne; [destruct Hu|].
cbn [map pairwise] in H. destruct H as [H1 H2].
destruct Hu as [<-|Hu]; destruct Hv as [<-|Hv].
- exfalso. apply Hne. reflexivity.
- left. apply H1. apply in_map. exact Hv.
- right. apply H1. apply in_map. exact Hu.
- exact (IH u v H2 Hu Hv Hne).
Qed.

End NativeWorldImage.
