(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl KInv MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Shadow MI_Pres1.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_MI_Pres2 () := KReplay.lz_vm "##r{I47Corelib4Init5Logic3and00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6MI_Inv5inv_R!snjA!snjM!snjL!snjG!snjS!sne6!sn$H00C!sob4INVLC35stdpp4base6lookup!t#^alloc4cptr!zp29Datatypes4prod!u4`!t3%a!t307Numbers7BinNums1Z00I!uR'gma!s'%00!uf'9decidable;prod_eq_dec!sv>N00C4!sb%7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!x-i7s_slots!x1<6option00K!#4E62eq01I!s@;!sZ3!s|51K!yQA1C!#5c7not!uo\8MI_Pres23inTC!tM;3fstC56Stdlib6ZArith6BinInt1Z3sub!}Hc6sstart!smc2MRK!|#?2!sD=8positive!wL/!sK=3!v,=add!shG2I!zkccellval!#3Xd9cell_read!spc:get_shadow!yc=snd!v\<2le!x0@1!w>=mul!#6YcUNIT!uzitride!sqc2IB!~8e=blk!wZ&_ok!|qc8is_valid!soc:live_gro!#7]d:m_last_idx!sqc;slot_start'!#7p9x!#?gd5hosts!#7t76eq_in!v|]7MI_Geom>!u?-_eq!#3sb4ghdr!#3pd8s!x`%sK!t^h1!wOc7is_p!#9oe4one5!#D#<bool!#F5etbit!wHc7m_availK!t{A1!t6ffreedC4!#7V%5Lists4List2In!{b,!s>%7ListDef3map!vFc3bl!#5=c5bslot!#C8C2!t6c6x_pend!#D}9x!#Cy98!#3'$_r!sD87and_ind!#4n75False00!#538or00!#4E8or_i!tv:3an!#Er:9!t<$_ind!u><tran!#5a<sym!tx84True!#HU9!sB%1I!#OG-5NoDup!}:fboff!ysfizeK!slc!#S]$!#J39iffK!xQ;1!s@<2!~u=list02!t;,7Classes9MorphismsBsubrelation_proper!sU?:respectful!sM5>!sM+_Prop@!{9$ff_m!s=&!sX-Program6Basics4flip!sD=imp!#5Q=unit!vo/!u'5F!uZ/!u7?!sY,@!sY1f!sS@5flip!w+@Iiff_flip_impl_!t'-!s\?NReflexive_partial_app!vm7!wG9?or!wF;!vB5r!t:,!xt$_proxy!uK@!sY,!sc0!s\7?R!uf'!s6%=iff_!uU+!yaEnot!uA:!#6B-f_equal!#=j<!{v$0!#\4/7elem_of!#4$/<list_!s@&!#YA+>!s=$!x%'!su%:NoDup_cons!s~0?!si/_In!#4-[!#J2';!#_1$!t9%!std>!st&write_T!#>166in_!#=qbExt8ce!#Z@$!soc:inv_R_ctrl!uve7!ss%X!#>Keorph!uRhA!uRa!sq/M!vEoM!vEhidle!smfzomb!vAhL!w4mG!w4oG!w4e7x_fres!zTiS!vFe!#Nt&end".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition inT (rid : N) (lo hi : Z) (q : aptr) : Prop := fst q = rid /\ lo <= snd q < hi.

Section WRITE_T.
Variables (X : extras) (st st' : mstate) (BL : list blk) (LS : lhead -> list aptr).
Hypothesis IM : inv_M X st LS.
Hypothesis IG : inv_G X st LS.
Hypothesis IS : inv_S X st BL.
Hypothesis ISH : inv_SH st BL.
Variables (m bm : aptr) (i : Z).
Hypothesis Hm : hosts st bm m.
Hypothesis Hi : 0 <= i <= m_last_idx (MR st m).
Hypothesis NH : s_groups st !! (fst bm, sstart (MR st m) i) = None.
Hypothesis NB : forall k, In k BL -> bslot k <> (fst bm, sstart (MR st m) i).
Let lo := sstart (MR st m) i - 3.
Let hi := sstart (MR st m) (i + 1) - 4.
Hypothesis CE : ctrl_eq st st'.
Hypothesis TK : s_tick st' = s_tick st.
Hypothesis RD : forall q, ~ inT (fst bm) lo hi q ->
  cell_read (get_shadow st' (fst q)) (snd q) = cell_read (get_shadow st (fst q)) (snd q).
Hypothesis DOM : forall rid sh, s_shadow st' !! rid = Some sh -> exists r, s_regions st !! rid = Some r /\ r_kind r = RKGroup.
Hypothesis TKS : forall rid sh, s_shadow st' !! rid = Some sh ->
      (forall o v t, r_cells sh !! o = Some (v, t) -> 0 <= v < 256 /\ (t <= s_tick st)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= s_tick st)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= s_tick st)%N).

Local Notation R := (MR st).

Lemma known_out q v : ~ inT (fst bm) lo hi q -> known st q v -> known st' q v.
Proof. intros Hq K. unfold known, SHd in *. rewrite RD by exact Hq. exact K. Qed.
Lemma unknown_out q : ~ inT (fst bm) lo hi q -> unknown st q -> unknown st' q.
Proof. intros Hq K. unfold unknown, SHd in *. rewrite RD by exact Hq. exact K. Qed.

Lemma not_inT_lo q : snd q < lo -> ~ inT (fst bm) lo hi q.
Proof. intros H [_ [H1 _]]. lia. Qed.
Lemma not_inT_hi q : hi <= snd q -> ~ inT (fst bm) lo hi q.
Proof. intros H [_ [_ H2]]. lia. Qed.
Lemma not_inT_rid q : fst q <> fst bm -> ~ inT (fst bm) lo hi q.
Proof. intros H [H1 _]. exact (H H1). Qed.

Theorem inv_SH_write_T : inv_SH st' BL.
Proof.
  pose proof (ce_metas _ _ CE) as HMe. pose proof (ce_groups _ _ CE) as HG. pose proof (ce_slots _ _ CE) as HS. pose proof (ce_regions _ _ CE) as HR.
  pose proof (MR_ext st st' HMe) as ME. pose proof (hosts_ext st st' HG) as HE.
  destruct ISH as [D1 D2 D3 D4 D5 D6]. constructor.
  - intros rid sh H. rewrite HR. eapply DOM. exact H.
  - intros rid sh H. rewrite TK. eapply TKS. exact H.
  - (* [comment removed for export] *)
    intros b2 m2 i2 Hb2 Hi2. apply HE in Hb2. rewrite ME in Hi2 |- *.
    apply known_out; [| exact (D3 b2 m2 i2 Hb2 Hi2)].
    destruct (N.eq_dec (fst b2) (fst bm)) as [Ef|Nf]; [| apply not_inT_rid; exact Nf].
    unfold cnt_of in Hi2.
    destruct (aptr_eq_dec m2 m) as [Em|NEm]; [destruct (Z.eq_dec i2 i) as [Ei|NEi]|].
    + subst m2 i2. apply not_inT_lo. subst lo hi. cbn. unfold IB. lia.
    + destruct (sep_hdr0 _ _ _ _ IM IG IS m bm i Hm Hi NH m2 b2 i2 Hb2 Ef Hi2 (or_intror NEi)) as [A|A];
        [apply not_inT_lo| apply not_inT_hi]; cbn; subst lo hi; unfold IB; lia.
    + destruct (sep_hdr0 _ _ _ _ IM IG IS m bm i Hm Hi NH m2 b2 i2 Hb2 Ef Hi2 (or_introl NEm)) as [A|A];
        [apply not_inT_lo| apply not_inT_hi]; cbn; subst lo hi; unfold IB; lia.
  - (* [comment removed for export] *)
    intros b2 m2 o Hb2 Ho. apply HE in Hb2. apply unknown_out; [| exact (D4 b2 m2 o Hb2 Ho)].
    destruct (N.eq_dec (fst b2) (fst bm)) as [Ef|Nf]; [| apply not_inT_rid; exact Nf].
    destruct (sep_ghdr _ _ _ _ IM IG IS m bm i Hm Hi NH m2 b2 Hb2 Ef) as [A|A];
      [apply not_inT_lo| apply not_inT_hi]; cbn; subst lo hi; unfold IB; lia.
  - (* [comment removed for export] *)
    intros b2 m2 p2 i2 Hb2 Hml Hs. apply HE in Hb2. rewrite ME in Hml. rewrite HS in Hs. rewrite !ME.
    destruct (D5 b2 m2 p2 i2 Hb2 Hml Hs) as ((v3 & K3 & E3 & R3) & K2 & K1 & Q).
    destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bp2 Hp2] & Hi2 & Eb2).
    rewrite (slot_start'_eq _ _ _ IM _ _ _ Hp2) in Eb2.
    assert (OUT : forall d, 1 <= d <= 3 -> ~ inT (fst bm) lo hi (fst b2, snd b2 - d)).
    { intros d Hd. subst b2. cbn [fst snd].
      destruct (N.eq_dec (fst bp2) (fst bm)) as [Ef|Nf]; [| apply not_inT_rid; exact Nf].
      assert (NE : p2 <> m \/ i2 <> i).
      { destruct (aptr_eq_dec p2 m) as [->|]; [right| left; assumption]. intros ->.
        pose proof (hosts_inj _ _ _ IM _ _ _ Hp2 Hm). subst bp2. destruct Hb2 as [ai2 Hb2]. rewrite Hb2 in NH. discriminate. }
      destruct (sep_h3 _ _ _ _ IM IG IS m bm i Hm Hi NH p2 bp2 i2 Hp2 Ef Hi2 NE) as [A|A];
        [apply not_inT_lo| apply not_inT_hi]; cbn; subst lo hi; lia. }
    split; [exists v3; split; [apply known_out; [apply (OUT 3); lia| exact K3]| auto]|].
    split; [apply known_out; [apply (OUT 2); lia| exact K2]|].
    split; [apply known_out; [apply (OUT 1); lia| exact K1]| exact Q].
  - (* [comment removed for export] *)
    intros k m2 i2 Hk Hs. rewrite HS in Hs. rewrite !ME.
    destruct (D6 k m2 i2 Hk Hs) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b2 Hb2] & Hi2 & Ek).
    rewrite (slot_start'_eq _ _ _ IM _ _ _ Hb2) in Ek.
    destruct (is_blocks _ _ _ IS k Hk) as (m2' & i2' & Hs' & Hoff & Hsz & Hfit). rewrite Hs in Hs'. inversion Hs'. subst m2' i2'. clear Hs'.
    pose proof (stride_ge _ _ _ IG _ _ Hb2) as [SG _].
    assert (NH2 : s_groups st !! (fst b2, sstart (R m2) i2) = None).
    { destruct Hb2 as [ai2 Hb2']. pose proof (is_part _ _ _ IS _ _ _ _ Hb2' Hi2) as P. cbn zeta in P.
      rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ ai2 Hb2')) in P.
      unfold one5 in P. destruct (s_groups st !! (fst b2, sstart (R m2) i2)) eqn:E; [| reflexivity]. exfalso.
      assert (U : In (fst b2, sstart (R m2) i2) (map bslot BL)) by (rewrite <- Ek; apply in_map; exact Hk).
      assert (H : s_groups st !! (fst b2, sstart (R m2) i2) <> None) by congruence. tauto. }
    assert (NE : m2 <> m \/ i2 <> i).
    { destruct (aptr_eq_dec m2 m) as [->|]; [right| left; assumption]. intros ->.
      pose proof (hosts_inj _ _ _ IM _ _ _ Hb2 Hm). subst b2. exact (NB k Hk Ek). }
    assert (OUT : forall o, sstart (R m2) i2 - 4 <= o < sstart (R m2) (i2 + 1) - 4 -> ~ inT (fst bm) lo hi (fst (bslot k), o)).
    { intros o Ho. rewrite Ek. cbn [fst].
      destruct (N.eq_dec (fst b2) (fst bm)) as [Ef|Nf]; [| apply not_inT_rid; exact Nf].
      destruct (sep_ext _ _ _ _ IM IG IS m bm i Hm Hi NH m2 b2 i2 Hb2 Ef Hi2 NE NH2) as [A|A];
        [apply not_inT_lo| apply not_inT_hi]; cbn; subst lo hi; lia. }
    assert (Esnd : snd (bslot k) = sstart (R m2) i2) by (rewrite Ek; reflexivity).
    rewrite sstart_succ in OUT. unfold UNIT, IB in *.
    split; [apply known_out; [apply OUT; lia| exact A1]|].
    split; [apply known_out; [apply OUT; lia| exact A2]|].
    split; [apply known_out; [apply OUT; lia| exact A3]|].
    split; [apply known_out; [apply OUT; lia| exact A4]|].
    split; [exact A5|]. split.
    + intros Hr. destruct (A6 Hr) as (B1 & B2 & B3 & B4 & B5 & B6).
      repeat split; try (apply known_out; [apply OUT; lia| assumption]). exact B6.
    + split; [intros Hr; apply known_out; [apply OUT; lia| apply A7; exact Hr]|].
      intros a Ha. apply unknown_out; [apply OUT; lia| apply A8; exact Ha].
Qed.
End WRITE_T.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma inv_R_X X X' st L : x_orph X' = x_orph X -> inv_R X st L -> inv_R X' st L.
Proof. intros E I. destruct I; constructor; try assumption. rewrite E. assumption. Qed.
Lemma inv_M_X X X' st LS : x_idle X' = x_idle X -> x_zomb X' = x_zomb X -> inv_M X st LS -> inv_M X' st LS.
Proof. intros E1 E2 I. destruct I; constructor; rewrite ?E1, ?E2; assumption. Qed.
Lemma group_ok_X X X' st LS m b ai : x_fresh X' = x_fresh X -> group_ok X st LS m b ai -> group_ok X' st LS m b ai.
Proof. intros E I. destruct I; constructor; rewrite ?E; assumption. Qed.
Lemma inv_G_X X X' st LS : x_fresh X' = x_fresh X -> x_orph X' = x_orph X -> inv_G X st LS -> inv_G X' st LS.
Proof.
  intros E1 E2 I. destruct I; constructor; rewrite ?E1, ?E2; try assumption.
  intros. eapply group_ok_X; [exact E1|]. eauto.
Qed.

(* [comment removed for export] *)
Lemma inv_SH_incl st BL BL' : (forall k, In k BL' -> In k BL) -> inv_SH st BL -> inv_SH st BL'.
Proof. intros Hsub I. destruct I; constructor; try assumption. intros k m i Hk Hs. apply ish_blk; [apply Hsub; exact Hk| exact Hs]. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma bl_remove_split BL k : NoDup (map bslot BL) -> In k BL ->
  exists l1 l2, BL = l1 ++ k :: l2 /\ bl_remove (bslot k) BL = l1 ++ l2 /\ ~ In (bslot k) (map bslot l1) /\ ~ In (bslot k) (map bslot l2).
Proof.
  induction BL as [|b BL IH]; intros ND Hin; [destruct Hin|].
  cbn in ND. apply NoDup_cons in ND as [N1 N2].
  destruct Hin as [<-|Hin].
  - exists [], BL. cbn. rewrite aptr_eqb_refl. repeat split; auto. intros H. apply N1. apply list_elem_of_In. exact H.
  - destruct (IH N2 Hin) as (l1 & l2 & E1 & E2 & M1 & M2).
    assert (NE : bslot b <> bslot k).
    { intros E. apply N1. rewrite E. apply list_elem_of_In. apply in_map. exact Hin. }
    exists (b :: l1), l2. cbn. rewrite (aptr_eqb_neq (bslot b) (bslot k)) by exact NE. rewrite E1, E2 at 1. rewrite <- E1.
    repeat split; auto. cbn. intros [H|H]; [exact (NE H)| exact (M1 H)].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section REMOVE_BLOCK.
Variables (X : extras) (st st' : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (k : blk).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hk : In k BL.
Hypothesis NP : x_pend X = None.
Let X' := mkX (x_idle X) (x_zomb X) (Some (bslot k)) (x_orph X) (x_fresh X).
Let BL' := bl_remove (bslot k) BL.
(* [comment removed for export] *)
Hypothesis CE : ctrl_eq st st'.
Hypothesis TK : s_tick st' = s_tick st.
Hypothesis RD : forall m i, s_slots st !! (bslot k) = Some (m, i) ->
  forall q, ~ inT (fst (bslot k)) (sstart (MR st m) i - 3) (sstart (MR st m) (i + 1) - 4) q ->
  cell_read (get_shadow st' (fst q)) (snd q) = cell_read (get_shadow st (fst q)) (snd q).
Hypothesis DOM : forall rid sh, s_shadow st' !! rid = Some sh -> exists r, s_regions st !! rid = Some r /\ r_kind r = RKGroup.
Hypothesis TKS : forall rid sh, s_shadow st' !! rid = Some sh ->
      (forall o v t, r_cells sh !! o = Some (v, t) -> 0 <= v < 256 /\ (t <= s_tick st)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= s_tick st)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= s_tick st)%N).

Theorem INVL_remove_block : INVL X' st' L BL' LS.
Proof.
  destruct INV as (IR & IA & IM & IL & IG & IS & ISH).
  destruct (is_blocks _ _ _ IS k Hk) as (m & i & Hs & Hoff & Hsz & Hfit).
  destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bm Hm] & Hi & Ek).
  rewrite (slot_start'_eq _ _ _ IM _ _ _ Hm) in Ek.
  destruct (bl_remove_split BL k (is_nodup _ _ _ IS) Hk) as (l1 & l2 & EBL & EBL' & M1 & M2).
  assert (SUB : forall k', In k' BL' -> In k' BL /\ bslot k' <> bslot k).
  { intros k' H. subst BL'. rewrite EBL' in H. rewrite EBL. apply in_app_iff in H. split.
    - apply in_app_iff. cbn. tauto.
    - intros E. destruct H as [H|H]; [apply M1| apply M2]; rewrite <- E; apply in_map; exact H. }
  (* [comment removed for export] *)
  assert (IS' : inv_S X' st BL').
  { destruct IS as [S1 S2 S3 S4 S5 S6]. constructor.
    - exact S1.
    - exact S2.
    - intros b m2 ai2 i2 Hb Hi2. pose proof (S3 b m2 ai2 i2 Hb Hi2) as P. cbn zeta in P |- *. cbn [x_pend X'].
      rewrite NP in P.
      assert (MEMk : In (slot_start' (MR st m2) i2) (map bslot BL) <->
                     In (slot_start' (MR st m2) i2) (map bslot BL') \/ slot_start' (MR st m2) i2 = bslot k).
      { subst BL'. rewrite EBL' , EBL. rewrite !map_app. cbn. rewrite !in_app_iff. cbn. intuition congruence. }
      assert (NOTk : In (slot_start' (MR st m2) i2) (map bslot BL') -> slot_start' (MR st m2) i2 <> bslot k).
      { intros H E. subst BL'. rewrite EBL' in H. rewrite map_app, in_app_iff in H. rewrite E in H. tauto. }
      unfold one5 in P |- *.
      assert (D : @eq (option aptr) (Some (bslot k)) (Some (slot_start' (MR st m2) i2)) <-> slot_start' (MR st m2) i2 = bslot k) by (split; [intros H; inversion H; reflexivity| intros ->; reflexivity]).
      assert (N5 : ~ (@None aptr = Some (slot_start' (MR st m2) i2))) by discriminate.
      set (U := In (slot_start' (MR st m2) i2) (map bslot BL)) in *.
      set (U' := In (slot_start' (MR st m2) i2) (map bslot BL')) in *.
      set (E := slot_start' (MR st m2) i2 = bslot k) in *.
      set (A := tbit (m_avail (MR st m2)) i2 = true) in *. set (F := tbit (m_freed (MR st m2)) i2 = true) in *.
      set (Hh := s_groups st !! slot_start' (MR st m2) i2 <> None) in *.
      set (P5 := @eq (option aptr) (Some (bslot k)) (Some (slot_start' (MR st m2) i2))) in *.
      set (Q5 := None = Some (slot_start' (MR st m2) i2)) in *.
      fold P5. fold Q5 in P. clearbody U U' E A F Hh P5 Q5. clear - P MEMk NOTk D N5; tauto.
    - intros s Hs'. cbn in Hs'. inversion Hs'. subst s. rewrite Hs. discriminate.
    - subst BL'. rewrite EBL'. pose proof S5 as ND. rewrite EBL in ND. rewrite !map_app in ND |- *. cbn in ND.
      apply NoDup_app in ND as (A1 & A2 & A3). apply NoDup_cons in A3 as [_ A3].
      apply NoDup_app. split; [exact A1|]. split; [| exact A3]. intros x Hx Hx2. apply (A2 x Hx). right. exact Hx2.
    - intros k' Hk'. apply S6. apply SUB. exact Hk'. }
  assert (ISH' : inv_SH st' BL').
  { eapply (inv_SH_write_T X' st st' BL' LS (inv_M_X X X' st LS eq_refl eq_refl IM) (inv_G_X X X' st LS eq_refl eq_refl IG) IS'); try eassumption.
    - apply (inv_SH_incl st BL). { intros k' H. apply SUB. exact H. } exact ISH.
    - (* [comment removed for export] *)
      destruct Hm as [ai Hm']. pose proof (is_part _ _ _ IS _ _ _ _ Hm' Hi) as P. cbn zeta in P.
      rewrite (slot_start'_eq _ _ _ IM _ _ _ (ex_intro _ ai Hm')) in P. unfold one5 in P.
      destruct (s_groups st !! (fst bm, sstart (MR st m) i)) eqn:E; [| reflexivity]. exfalso.
      assert (U : In (fst bm, sstart (MR st m) i) (map bslot BL)) by (rewrite <- Ek; apply in_map; exact Hk).
      assert (H : s_groups st !! (fst bm, sstart (MR st m) i) <> None) by congruence. tauto.
    - intros k' Hk' E. destruct (SUB k' Hk') as [_ NE]. apply NE. rewrite E, Ek. reflexivity.
    - intros q Hq. apply (RD m i Hs). rewrite Ek. exact Hq. }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - apply (inv_R_ctrl X' st st' L CE). apply (inv_R_X X); [reflexivity| exact IR].
  - apply (inv_A_ctrl st st' CE). exact IA.
  - apply (inv_M_ctrl X' st st' LS CE). apply (inv_M_X X); [reflexivity| reflexivity| exact IM].
  - apply (inv_L_ctrl st st' LS CE). exact IL.
  - apply (inv_G_ctrl X' st st' LS CE). apply (inv_G_X X); [reflexivity| reflexivity| exact IG].
  - apply (inv_S_ctrl X' st st' BL' CE). exact IS'.
  - exact ISH'.
Qed.

(* [comment removed for export] *)
End REMOVE_BLOCK.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition blk_shadow_ok (st : mstate) (k : blk) (m : aptr) (i : Z) : Prop :=
  let rid := fst (bslot k) in
  let p := snd (bslot k) + UNIT * boff k in
  let e := snd (bslot k) + get_stride (MR st m) - IB in
  let res := e - p - bsize k in
  let q := (p - snd (gbase (MR st m)) - UNIT) / UNIT in
  known st (rid, p - 4) 0
  /\ known st (rid, p - 3) (i + 32 * Z.min res 5)
  /\ known st (rid, p - 2) (byte_of q 0) /\ known st (rid, p - 1) (byte_of q 1) /\ 0 <= q < 2^16
  /\ (5 <= res -> known st (rid, e - 4) (byte_of res 0) /\ known st (rid, e - 3) (byte_of res 1)
                /\ known st (rid, e - 2) (byte_of res 2) /\ known st (rid, e - 1) (byte_of res 3)
                /\ known st (rid, e - 5) 0 /\ res < 2^32)
  /\ (0 < res -> known st (rid, e - res) 0)
  /\ (forall a, p <= a < p + bsize k -> unknown st (rid, a)).

Lemma inv_SH_cons st BL k m i :
  inv_SH st BL -> s_slots st !! (bslot k) = Some (m, i) -> blk_shadow_ok st k m i -> inv_SH st (k :: BL).
Proof.
  intros I Hs Hk. destruct I; constructor; try assumption.
  intros k' m' i' [<-|Hk'] Hs'.
  - rewrite Hs in Hs'. inversion Hs'. subst. exact Hk.
  - apply ish_blk; assumption.
Qed.

Section ADD_BLOCK.
Variables (X : extras) (st st' : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr).
Variables (c : cptr) (off n : Z).
Let k : blk := ((c, off), n).
Hypothesis INV : INVL X st L BL LS.
Hypothesis HP : x_pend X = Some c.
Let X' := mkX (x_idle X) (x_zomb X) None (x_orph X) (x_fresh X).
Let BL' := k :: BL.
Hypothesis CE : ctrl_eq st st'.
Hypothesis TK : s_tick st' = s_tick st.
Hypothesis RD : forall m i, s_slots st !! c = Some (m, i) ->
  forall q, ~ inT (fst c) (sstart (MR st m) i - 3) (sstart (MR st m) (i + 1) - 4) q ->
  cell_read (get_shadow st' (fst q)) (snd q) = cell_read (get_shadow st (fst q)) (snd q).
Hypothesis DOM : forall rid sh, s_shadow st' !! rid = Some sh -> exists r, s_regions st !! rid = Some r /\ r_kind r = RKGroup.
Hypothesis TKS : forall rid sh, s_shadow st' !! rid = Some sh ->
      (forall o v t, r_cells sh !! o = Some (v, t) -> 0 <= v < 256 /\ (t <= s_tick st)%N)
      /\ (forall u hl ch, r_hav sh !! u = Some hl -> In ch hl -> (snd ch <= s_tick st)%N)
      /\ (forall pg t, r_havp sh !! pg = Some t -> (t <= s_tick st)%N).
Hypothesis BLK : forall m i, s_slots st !! c = Some (m, i) ->
  0 <= off <= 255 /\ 0 <= n /\ UNIT * off + n <= get_stride (MR st m) - IB /\ blk_shadow_ok st' k m i.

Theorem INVL_add_block : INVL X' st' L BL' LS.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_Pres2 ()) [] "#,6}p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,3INVg0000S10g000KS11p,1Xp,2stp,1LO3S12Q!sC$1SS13!s?$O1!s8%2[S14!sU-2LSO3S15!sD%3cS16!s@-2S17!s@%4kS18!s^59!sD%63S1:!sD/B!tT$;g007;S1<!s=-2S1=O2S1>O2S1?O2S1@O2S1AO2S1BO2Q10Q12Q1Bg008Dp,2X'p,3st'p,1Lp,3BL'!tK%5S1Cf!sR&!s[$!u^,AQ!sA%!s800Q15Q1@!sA&!s1%0Q17Q1?!s:&!s1%0Q19Q1>!s:&!s1%0Q1;Q1=!s:&;Q1=g009IS1Dg009]S1Eg00:bS1Fg00;BS1Gg00<GS1HO2S1Ig00<eS1JQ!s>$=9g00=WS1Kg00>5S1LQ1Hg00>NS1MO4S1Ng00>gQ1KQ1Lg00?HQ1HQ1Mg00?fO6S1OQ1IO4S1Pg00@DS1QQ1GQ1NQ!s?+Rp,1cg00@]S1S!uz&O6S1Tg00AeS1UQ1IO1S1Vg00BGS1WQ1Vf0O2g00BaS1XQ1VQ1Tf0O3S1YQ!sU$Q1Y!t4$HQ!sE$f3g00C;S1ZQ!uU$C]S1[!sG%f1f0O4O2S1\O3!uh%D=S1]g00DVS1^g00E\S1_!uV$Hp,1cO3g00F9S1`g00FVS1ag00G]S1b!u2$f3O2S1cf2!to$H`S1dg00I>S1eg00IcS1fO1O1S1gO2S1hQ1`Q1aQ!uw$JHS1if2Q1dQ!sK$2O2Q!sd$JeS1jQ1j!s=%!sd$kO2S1l!u2$1Q1Xg00KJg00LTS1mg00M^S1n!zH%Q!u3'f1O3S1o!tf$Ni!s:/pO2Q1mQ1n!u8$Q1oO2Q1pO2O3S1qpB1000i20!s1$120S1r!s:'11i!s:$1i221m!s1$2!w?04Q!vv%0!}/%OFS1sg00ObS1tp,3offO2S1uQ1s!s4%!ur$e!s%7!up&!s$,S1vO2S1wO2S1x!t0$sQ1tp,1nO2S1y!s8'ig00P@S1zg00P]S1{!tE'!sP'|Q!x8$QbS1}Q!x3'2O2S1~O1g00RmS20O2O2S21g00T0S22!~B+kf2f1O4O2!sG%3!v7%!v2%!v,'Ci233BLK!s6$3i242RD!s2$4i252Hs!s2$5f1!zv$F!v]/Q1TQ!zr$f0O2!z]$!sA-!s>$3O2!w$&r!tI7!sV44!sV'!ty:!tr%!tl%!tf&0!t`4\!tY7Q!|`+4f3O4!tfQ!sc,5f4O!ts@g00U@!#7b0f<p,1cf4f3f2O8!z$%VIS24!x:%4!#7M%!y8&!vR%s!~r$WTS25!xc+4O2S26!}/'XQ1G!#4H%X_S27Q26f3O2O3!sE%0Q!t-'5!t-2!t>$sf4Q!t%-5O2S28!t%3Q27Q28f4!s|%!#7V$!s|'7!}^$YkS29!v9$Gg00ZES2:!sE%0f9O3i261bpB0126!tP08O2S2;Q1sf8!tS/9O2S2<!tS8<f8!tS+!w:%!xf%!t=,;!}}'!t2&;!u\%;!t//<O2S2=!t/8=f;!t/'!sk-<!sk%<!sk/=O2S2>!sk8>f<!{n%Cf!sk->!sk%>!sk/?O2S2?!sk7!sH'@O2S2@f?O2O3g00[KS2A!uh$!sI,AO2S2Bf@O!zp%!sl'f0O3i271a!w@$7f0!z|$K!{9$!#6i&6O3Q1aQ!sd%O4S2Cg00[gS2D!#?{0fUfAf6f@f5O8O6!tx/CO3f>fBfAQ1W!|66BfA!#3}%!w]%!#5X$!#5L'|Q1`Q!#4~,BO2S2EO1Q!#4y$Q!#4q/!sr,2!srGCO2S2F!sr:CfB!sr%!wk&!srBFO2!so:FfE!so'!sg?G!sg<GfF!#3P$!tV$!sg<J!sg<JfIO!#3B&!s_6K!s_<KfJO4!tF&!s_6M!s_<NfMO4Q29!ya$!#5w$Ug00]7S2GO1Q1D!z_$GQ1JQ!#Az'2GO4S2HQ!#B6-!s:%IfEg00^>S2J!tG$O1O6Q1ZQ2Gg00_GS2K!yk$GfPO2f!t\$O3i282ai!{?$8Q1CfC!tV+Q!tQ12HQ2IfGQ!t&4Q!s}+R!s},g00`N!#7[1[fHfSf1fRf0fCO:!}//SO2fR!}+$g00aVS2L!#@q$b[S2Mg00c;S2Ng00d@S2O!s\+TO2S2PO1fSO2g00eHS2QO3S2RQ1XQ2MQ!sY$ehS2SQ!sM'Q!sH%Tg00g0S2UQ1Gf0g00gGS2Vg00gcS2WQ1Eg00hgS2X!#J2$4S2YO3S2ZQ1]!v;>0!v;/g00imS2[!sP$O3O1S2\!sb&1GO1g00jOS2]p,1XO1!v_&0O2S2^O3S2_O5i291spB2129Q!#4X'2P!u<$1GQ!vA$!u\%Q!v2-UO2S2`O1fT!uc+a!sO-SQ!sC2bQ2ZQ2\Q2_O5!#55=I!#55%!tM$O4S2cQ!#503hfTfIfSg00kVS2d!{:/!vM8J!yb?U!yb,!z[%!#BV%8O6Q2LQ2RQ2TQ!x-$Q2cQ2YO3!wb@!sK$!t<-!w^-!w[-Q!wV1Q2cO2O3O5g00l0S2e!}#$!v:4J!v:&`fTO2O4!wc>VO2S2fO1fU!wF+g!wc1!sC1h!wc6p,1cfC!u|&aQ2b!u|%!#9:$!zd$i!v$@!sO%!v%9S2j!v+=p,1cO2S2kO3O5!zP$!sM4!s7'!ut9WO2S2lO1fV!uW&!uq1!s@02iQ!tZ0f0Q!tG%i2:1o!v&$:f0!tg$E!tg'mp,2HP!v8&gQ2h!sl4Q2m!sm$S2nO5!vV$E!vV-og00lNS2p!#?M%!t~$qQ1sfW!#?P-XO2O1O2g00lkS2rQ!sI%X!sI/Y!sI%Q2pQ1uQ1wQ2r!s/'pg00mHS2s!vA8\O2S2tO1f[!xr+uQ!sR0SQ!sF2vQ2s!u_$sQ2jQ2nO2S2wO2S2xO2O2S2!#;N$]Q10Q2uQ2vO2O1!s91i!s95j!s95n!s92v!s_5v!s_5v!s_5i!sL&S2z!s<1!sO$S2{!s9'j!s9+|O2S2}O2S2~!#@D$!s$'Q2rQ!uX/!vr7]O2S30O1f\!vR'31!vo0!sC22!t~131!u_431!u_431!u_432!s_52!s_52!s_'!uR5p!uL>^O2S33O1f]!u/+4!uL1!sC15!vh$36!tH-4!tn54!tn54!uO55!s_55!s_55!uO9Q2rQ!tU/!uS7_O2S37O1f^!u6+8!tB58!tB58!t{4!v10!sy19!sy59!sy59!u=;!wd?`O2S3:O1f_!t<+;!t<&S3<!t+-;!t?5;!u:A!s|1=!u:5=!sy5=!u:7!wO$<Q!wO@aO2S3>O1f`!t@+?!t,5?!u$A!sf1@!u$5@!sy5@!u$9!w:?bO2S3AO1fa!t:+B!#3q&3C!t&-B!t}A!si1D!t}5D!t}5D!t}5S3E!w$$CQ!w$@cO2S3FO1fb!tA+G!tnA!sS1H!tn5H!tn5H!tn7I!vnAdO2S3JO1fc!t;+K!#78&3L!tk:!sV1M!tk5M!tk5M!tk3S3N!vY$!t3:!to'eO2S3OO1fd!t?+P!t?5P!t?5P!t?5Q!v&7!t9,fO2S3RO1fe!t9+S!~-+T!t%-S!t<5S!t<1S3U!uS$T!uSAgO2S3VO1ff!t@+W!t&5W!t&3X!u>AhO2S3YO1fg!s|+Z!|2+[!t#-Z!t#/S3\!u%$[!u%AiO2S3]O1fh!t'+^!sm1_!tlAjO2S3`O1fi!sg+a!z0+bQ2~!tT$!s/%pQ2zQ2}Q2r!s/'pQ2{Q2|!s8${Q2|g00mbS3c!{C8pO2S3dO1fo!t9+e!#BG2!sF2fQ2xO2S3g!tT$e!s}8qO2S3hO1fp!s]+i!ua8rO2S3jO1fq!sO+kfDg00n>S3l!t&8sO2S3mO1fr!sY+n!t~1!sC1o!#oP%1i2;3H16pB012;i2<2H4!s2$<Q3iQ3kQ2!#f0%S3p!#a@&f1O1Q3pQ3nQ2ifDQ!ta:uO2S3qO1ft!tD+rQ2i!tG'!t@%S3s!t='nQ2i!t=-t!s/'uf0f3O1Q3tf0fMO1Q2r!t>8vO2S3vO1fu!t>+wQ2jfE!to;!ww$xO1fw!sW+yQ2j!to1i2=2H!#Mv$=S3zQ!sz$!tu-{!s/'|f0f6O1Q3{Q3yQ2n!tF=zO2S3}O1fy!tF+~Q2n!tF1!t@%!sq%!t=,40!wK+8O1Q40Q1W!#L-+kO2S41!sq'1pB212=!{Y$r!y~8|O2S42O1f{!tW'43Q2ifG!u01!sW,~O2S44O1f}!sW+5!xA+S46!vS,>2H8!s2$>Q43Q!x;+47!s~8}O2S48O1f|!s~+9Q2jfF!tW:p+01@O2S4:O1f~!sZ+;!x+6?2H9!s2$?Q49Q!wu'Q45!wi6!t-0AO2S4<O1!t:&!t1&=!wo4i2@3H10!s3$@Q45Q!wj'!#L;$!|-%!s1%!vE&>!sa,A3H1!s3%AS4?Q2i!tp+S4@f0fX!yg%2iQ2n!sp,!tP&S4A!yD0AS4BQ2i!tO+S4Cf0fZ!y>%!y-3AS4D!y1&2jQ2n!xc%!s1%!t+&E!tv,B3H1!#Ya$BS4FQ2j!t3-Gg00nYS4HQ2rf@O2!t,$B!t`%!t=,!s<'212Ai2C3H1!sO%C!sE-@!s+$?!s+$>!{g%!{-,!s<'212=i2D2H7!s2$D!sD-<!s2/i2E2H6!s2$E!s8'F3H1!#55$FQ3gQ!#8M/SQ!#7B04IQ2xQ2rQ4I!}|0!#7?04JQ3o!~I=tO2S4KO1fs!sW+!#XM-SQ!sC2M!~c6FQ!t3$!~c+!yt&3nQ!#6:%EQ3uQ4LQ2jfCQ3l!#4Q$!#3T74L!{h,3rQ2nfB!u0;wO2S4NO1fv!tk+O!#4S8DQ3r!{[,!vo0!#74/4PQ2ifA!}%3!#7$04Q!#8q3!s+$>Q4P!#3M'f0f5!#8_&P!#8_2!#3\+yO2S4RO1fx!t++SQ2j!uj3!sW,{O2S4TO1fz!sW+U!vi9?S4VQ4S!}d-W!#79%3{Q4U!vx+49!vR9?Q4UQ!#7s,:!}[9?!}X&4?Q!~m/4BQ!~90!~#'4FQ4GQ!}?%=O2S4X!sl$!}B@!s+$!};+012?!tL,!sH-!s2%!}W2!s22!}A/!}%%F!sx$<Q2xQ3cQ2iQ2w!ty$iQ3nQ4M!#8-$3!x+1!#>q04Y!v\6<!se%!{x34LQ2i!}B%3w!y]9E!{i$t!{i-!#7G%4O!|B;3r!|B-wQ2n!|s&y!{t<w!{t9!|\2ZQ2i!y;&S!{Z<Z!t{,4QQ2j!|M6!#?//4[!zn:Q4Q!#;C,SQ2nf@!tJ$U!u=9@Q4S!#:h2?Q!#:Y+!s+$A!zT%S!#:C-?Q!#:4+S4\!sN'Cf0fU!zm2!#9c$BQ!#9_+!s+$B!{',1O2S4]!zm%S4^!ss%!{-G!zj8!z^5<!sx$FQ2w!z^$j!#BJ$Q2jQ4LQ4Y!#;Z$3wQ4P!#7>6S4_!sN%!zG2S4`!yq$i!{F%4O!zJ:S4a!yt$!#AS'bQ3zQ3|!sX$n!#H#4!#4z1c!z?:S4dQ4O!#=7,e!yR$i!zv%4[!z':S4f!y;$!t\+gQ4VQ4W!sX$n!z7%43!yD:S4hQ4[!tB-i!yJ&@!yJ$S4j!sT-AS4k!yP%T!yP$f0f9!#7l$!yY%A!yY$S4l!sZ-C!yY%W!#5~8CS4m!yk0D!yk$S4n!si-BQ4Gf0f?!si9BS4o!#6E&!z:$8O2!s]%!sI,i2G3H15!s3$G!z;'012C!tW,!s<'!zK2!zWS!#67'nQ4_Q4`Q4aQ!y5,dQ4eQ4fQ!wi,hQ4iQ!vt1!vk&@Q!#DT2!vh%V!u}$f0f;!wA%4^!tq-B!u1ef0O!#Pc$F!s0+!s:/C!s0&G!w&+!#Mz$F!vo+!s6%!#:Z+!s6%C!s+$@!s6+!#:R+!s6%@!s+$>!s6+?!s+$D!s6+!#E,+!s6%D!s+$E!s6+=!s+$<f5O5i2H2H!#Fs$Hi2I2H!x~%IfDO5i2J2H!vt%Ji2K2H!#Iv$KfHO5i2L1H!s5$LQ1]Q2oO1S4peQ4pQ1DQ1E!#vk;S4q!#w=+W!s1'f0!$3z%!s@&4qf0O3S4r!s8%Q4r!sD-f1!#wX+i2M1EpB112Mf1Q2G!sk1!#|A$!$>H%4!#|x0!s@$1O2!sr,!sb2!s>+S4sg00o8!sC+!s@&!t/,2O2S4tg00oV!sh6f0O4f1!$4Y%!si3tO3!#y@%!s>0!tu+UQ2Gp-0f0Q2rg0102S4un10112:000210!s#$i2N1e!wU$Ng010NS4v!ti&3O2f0O6!~Q,0O2S4w!{+$Ki2O3Heq!s3$O!x<,4sO1S4xeQ4xQ!#xZ']O2S4yQ1sf]Q25Q33!#x-$rQ!s;%^!s;$7!#xC;Q2sQ3B!s+$DQ!#w@%4!#uU,3BQ3D!#`j1B!#cR,3CQ3E!#i{&rQ!sa0GQ3H!sa2G!#d54G!#as&3IO!#jk13KQ3MO2O1S4{!sX-K!sk5K!#b`,3LQ3N!ta-!sa-!#Mb/!#ew/4|!s{44|!#c]34|!#am&3QO!#lh=!#eh04}!#eh&4~!sr-}!t,5}!#k#,3TQ3U!u=-~!u=:!#ea/50!s{450!#k|33W!uc'3X!u=@!#eg/5!#yS&S52!t,-!#yV5Z!y7/[Q3\!u=,!sa/!t90!#eu-!sx5^!xa5^!yN+_!u:@!#f5-!#f2&53!so-a!t&5a!ye/b!#kT'!u7$3!u77!#O-+kO2O1fj!vS+!#zj45!#zj454!#lg2!#h^@l!t3$k!t3+!#{>&S5!#z^,5!#{A45!#{A1!uG$6!uGAmO2S57O1fl!t=+!#z~458!t#3!u5?nO2S59O1fm!sy+:!yr+;!s|-:!s|/!t{$;!t{Ao!v7$n!y^2!sd%!#3\'f!xu+<!#l%%!s/&!#l%DQ3cQ3wQ2sQ4P!#k<$5=Q2rQ3wQ4OQ4Q!#O7%cQ4S!#PJ7!sK$!#e%+5>!#T4'1O1Q5>Q4c!#iN7!#Up05?!#iB45@!t1'c!#Gn+5A!#i6'Q5?!#Q#'!t$0!#d%/5B!#O&8<Q5?!#O&'!#XQ&{f0fO!#j24!#e{05CQ!#h^6!#cd2!#R/:5CQ!#hF4!#Gf2!#O;&!y$6p+01CO2!t;%B!tc+D!#h9>p+01E!sZ'D!sZ+E!#S0:5D!#S0+!su:D!su'C!su+F!#h3BF!sZ'E!vB+!#Se85F!#Se+5EQ!#h&AG!s}'F!wA@@Q5E!#T3+4?Q4@!#IL%C!#IL2CS5GQ4C!#Lm%C!#SZ3S5H!#Lm$!#[z&!#L['X!sG%!#LT+!s+$G!s2-!#ey@D!xq,!s<'!s2+<!s24!#f#-!#T205=Q3cQ4Z!#eL&ZQ3yQ4S!#Zn%~Q4[!#T26!sK%!#[P3cQ!}B&EQ5AQ3~!#dJ'!{f0!#oa/5I!#[H;~!xJ-?Q!#`j&5B!|?<?!w|-3!#c|$!#p'+!s+$>Q47!#cM'Q45!#Zz'4=!tU9>Q45!~\/7!~\'R!#d/;!|}&!z$%A!u^+J!u8,F!z6<J!#b|E@Q!#b|,Q!z>%!y}<HQ2rf:!#SZ4!s+$!z+8!#ON%!t:&!s<'!s2+>!s24!#bjYfQf0!vb%3~Q4U!#4A$5IQ43!v9'S5Ki2P3H17!sj$P!vI%!sU%!#[B25L!y:$!#[B%5B!#4_,S5M!sf-EQ5?!#8t,NQ!z?%!{U$5C!xs-S5O!s]-=Q5I!#hE+5P!zE&!#9J4!#uq-!xU-S5Q!st-DQ5B!#ZT+5R!zH$!#[p&=!u20S!s]-!zK%!u2+TQ!#vy$!yk%J!u20U!s]-?Q4;!u2-V!t1$!#\I%5D!ts0W!s]-@Q4=!ts-X!#\I$Q!#\B%!sJ%!#bi%9!{|'U!#\?,Q!#\8%!sP%!#\8%<!z_&!#[~/Q!#[w%!sP%!#[w%[!{18B!{1C!#[^w;!s+$!#c=<!zQ%5K!sG$!#5y%S5YQ!zT'Q!zA&!sA%ES5ZQ!z8'Q!y}&!#5L%S5[Q!yt'Q!yJ&!#56%S5\Q!yA'Q!y-&!#4S%S5]Q!x}'Q!xj&!#;i%S5^Q!xa'Q!xN&!#3u%S5_Q5X!#]V$Q2iQ!#g]%CS5`!#:r+?!#:r5a!wh%V!wh3w!sG%!#:rX!#_wB!vm&!vX%!vC%!v-$!uq%!u\%!uG/!u;%!tz1!#_^,w!tpq!#_^~!#_^~!#_^%;!s6&!#_#$IfJ!s6&J!s+$KfNO!#eU$L!}5&Mi2Q1g!s1$!#7m$4s!#^z,!#]?'!sS&!#[d-112Q00!y9+M!s+$:!sf$!%'S1!s7$2X'!s8&3BL'O3S5bfaQ1GQ!$t+/D!s5$IQ1PQ1Rf2Q!%#h,!$zY'!$qI&2!$n|11O2S5cQ1sf1Q25Q1~!$n-$S5d!t+$Gf3Q27Q1~f1!$s=&!#9o'!$t}'!s+$9!te,!$q#&2f1O3Q!sp&!tv3!s}$c!t^%!t~/!$m903f2O4!$^p$!#;5+!tJ46!v1-!$`,>3!$`,>!ul$e!u^$2O3S5fQ10Q!v9/c!v9'gQ!$vH$2!$c=728O1f3!#A/'h!#A[/!sC2i!$^L/2129S5j!ua:8!ug32_Q1]!xr91!vr02[!%,T$5kO3S5lO1S5m!t,-9g010jS5nQ1EQ2YO2S5oQ2WQ2UQ2Wf0!%2y&5pQ!xS+!$lM+0!tO-E!xK-Xf3O1!zH8!z9'g011?S5qf!#c?$1sQ!s2%Q1vO2!$nq+tg!#8L$r!sN,1iQ1zQ1{Q!sc+!sD,!$nd/1!#U[$0O2S5s!#YU$!}K&!}S'!{6+i2R1k!v,$Rg013J!}23f5f4!y|05fQ5gf9f5!$}J$f1f0O6Q5j!$a}V6O2S5tO1f4!y0+u!yM0!sC2v!$gM&7Q5!$~1$5w!$a$$5x!y&'!{h8Q5w!$gZE!$bd%GQ5w!$gS$!vI$:f0Q!$bo/5hQ5i!tX,28f3O2S5y!$i1E5y!$f-;5zQ!$cd0!tY&yO2S5{!$f#$!#iy&lO2S5|Q1sflQ25Q57!$cL$14RS5}!$Fz%!$gn%5wO3Q5xO2!s='E!s=1S5~O2Q!ss%m!ss$9!#jY0!sw3!$rI,8O2S60!x4$61O3!v1&61!wY%62!tC361O3S63Q62O2S64O2!#k[,!%%$4:O2S65!{M%!tR565!tM%6O3S67!tI'6!tI&8!tI4!sN$9Q68!#`;$!t=$9!t=/;O2S6:!t=$3l!t=42=!t^%;O3S6<!t=';!t=&=O2S6>!t@1!%%&$!s|$?O3S6@!s['?!s[&AO2S6B!}<%!t{2;O3Q!s{%C!tX1!sq%DQ!sc%E!sc&6>Q3cQ!s=$Q6BQ6Dg014kS6F!t]1!u`'>O2f<O2S6GO3S6H!tf'G!tf&If0!$q_%EQ6Ag015ES6JQ6HQ!sA/!#@t'=Q6C!tM$@!tM$E!s/$F!u&/!t5$KQ!t#2Q6JQ!s<2!sz,O!$LE%!s+$Hf6!}A&I!s+$JfY!s6&!#HH$Lf]O5!y:$!u?$5wQ2VQ2WQ1EQ2Xg015_S6LQ2Wp,1k!#7{%O4S6MO3Q5~O2S6NeQ6N!sg,!vI-7O2S6Of5O2S6PQ6MO3S6Q!ws2PO3S6R!vd'P!vd$O2!}F$6?p-0!s%%i2S1BpB112Si2T1A!s1$Tg016nS6S!sM+!x@&5}Q!s;'Q5}Q5}O4S6TO4Q10g017US6UQ!s\112S!s\2g018G!sI+g018eS6VO4S6WO4S6XO4g019Cg019cS6Y!ss6!sj$:V!su%O2S6ZQ6TQ6XQ!sT'!sK%Q6Z!s+$Wg01;C!s=%!sF&6Vf0f1O2i2U1y!ws$Ui2V1x!s1$Vg01;eO4O8O8!$T_0OQ60O1f6!#8G&6[!$U#2!sF2\Q2s!#4,+!wn%]!sZ$!#74>61!#74;6^Q!#74-[!s-%!#79$61O2S6_O3S6`O2S6aO2S6bO2S6c!#3}$!t}%!tc%64Q!sG%dO2S6e!y,$<[S6f!x'7TQ2sg01=VS6gQ6[g01>GS6h!x>+?:!s1+@0O3S6iQ6[O4S6jQ6cQ6eQ!s}=Q6gQ6\Q!ss'Q6iQ6\O4S6kQ6bQ6d!sF$]Q64f0Q6a!s%$!sQ/aO4O6O;O!#nL,6[Q6\O2O1S6l!s<1]O2S6mO1S6n!s?1^!sU%o!s<1`!s<%p!s<-\!sk&qO1S6r!s?1!sk&s!s<1!sk&t!s<-]!sR$S6uO1S6v!s?1!x#$wO1S6x!s<'^!sk+yO2S6zO2S6{O2S6|O2S6!{f$~O2S70O2S71O2S7!#C4%!uu34O2S73O1S74!s9$!ue$!uU3!sK$5O1S76!s9$!uE$!u504!u5%77O1S78!s?1`O2S79O1S7:Q!t}$7;O2S7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2!y7<10Q6UQ6l!xd1lO4Q72Q7B!sC$nQ74g01@`S7CQ6mQ73!suC[Q6j!yl'O;O3Q71Q7A!s\Co!tS1oO4Q70Q7@!s^Cp!s^1pO4Q6~Q7?!sC$rQ76Q7CQ6qQ75!spC\Q6k!u-06}Q7>!s\Cs!tN1sO4Q6|Q7=!s^Ct!s^1tO4Q6{Q7<!sC$vQ78!u-$uQ77!s8$!}['^!s%$!s`/^!}[$3Q6zQ7;!sR$xQ7:!sd$wQ79!sd0`!s%$!sd/`!sd'y!s%$!sA/y!sA$!~^$!s+-=i2W5lemm!%AC$Wf0!#dE%!#FC36PO2S7DO3S7EQ6!#R2%Q6R!sS26_O3S7F!sE&7E!sr3!#Hw+!#71'6O2S7G!$5I%!#@x'6:f9O2S7HO3S7I!sv%f0Q7F!tl8!%G&$7O2S7JO2S7KO3g01AR!sP+1G!s1,U!s4$Gf0!%15$!$4p/1270!$9Q$NQ2mQ7Gf0O6Q67!#AC,7HO3f0Q6<Q!%3I$6?Q1!u^%Ef0Q6GO3i2X1c!sk$XQ1WQ1EQ6?O2p!%ER$!$Xp$!#A=&!#YD&!#ZM&0!#`@%Kn2002!te%00010!#NG+!vb-0Q7KO3Q69!#Rq&012:Q6_!#Lv$!$c/+7KO2!t7&!#BN%Q6R!u5$EQ61!u5$[Q1F!s/$HO2S7LQ1H!s:$EQ1Hf0!%Sz%4p,1nO4Q2W!wK0!%3^-E!#Yc$!sF$!#S`2f!#X}?rfq!#X}$Q1!%Pm<uft!%Pm'S7M!s<$]Q1^!%7e+7O3Q1hQ!%YR+q!#V,,!#W@4!%R'?vfu!%Rh,!%G4021!%D&'f6!%VD/7N!t47XQ1Gf5!%9f5j!%9f$3qftO2O4O3!s~,5!tP%Q2LQ4OQ4Z!#AU$f7!#Q\Df7!%;fF!ww%7O2!#\5%7!#S9$Q1]!%6L$f8!#G0$1!t73!$B1+f9!t79!vA$!#D>02FO1f!#vT'7O!#D>2!sF2P!#D>+27Q2FfAO2S7Q!#LP$7R!#DHC7Q!#DH;7S!u|5:!u|'Q7QO2O3S7T!#Yl&!#=N+7OQ7PO!$2c/7OQ7R!s95S!s95T!s92P!s_5P!s_5P!s_5R!sL5R!sL+!s6%S!s6&!u9'!s$/Q!#M<6DO2fBO2S7U!#N8-Q6LQ2Wf:!#N1+7VO3!#MS'f;Q7U!#V3'7U!#MN'!v}5<!v}+!tC-EO2fC!tc$3i2Y3EQ!%ba$Yi2Z1P!s1$Zi2[2NH!s2$[i2\2NU!s2$\i2]2P!|q%]i2^3SH!%`-$^i2_2E!#^L$_!s+$!%^L/i2`2H!t%%`pB212R!#7M&[Q!#5K0Q61!#5LMQ7J!#5M;Q66!#5N>qfp!#5NDtfs!#48,!#5K2!|/$?f=O2S7W!#5VX7MQ!#4f<Q6?!#4g5i!#4g$4Kfs!#4g4uft!#4g$3wQ4P!y8'W!#_FE7W!#4iKQ7W!}l,WO2S7X!#4n/!v6$@f>O2S7Y!#4yC!sT$Bf?O2!#5%LEO1f!$tZ'7Z!#5%3!sF1[!#5%0Ef@O2S7\!#5%%!#RKD7\!#5%<^!v<6\!v<,\!#5&$_!#5&5ZQ7[!#3U1ZQ7]!s95^!s95_!s92[!s_5[!s_5[!s_5]!sL5]!sL+!s6%^!s6&!#5&@7QQ!#4R/!s7$QO3!#6k$2!#AL-!v9&UO!#jx&Y!s+$Z!s+$[!s+$!#|F$]!s+$!$d<$_!s+$!#^+$!#]x$!#]^$!#3U&,1cf0p,2HPfmflfkf]fPfHfGfFf2f1O!#xU$LO4Q5}Q7EQ6RO2Q6`!#k@/[!#E~,!s-'!$S}&Q!$Sx6!sz$NS7`Q4vQ7K!$Sj'w!#Cx/1]Q6`O1S7aeQ7a!v<%!#FO$JO3S7b!tR$!s8%1E!|R$Z!#Ec%XfIQ66!#`i'LQ7b!st$8O1!#I~&8p-0Q7Ip-!$KO02=O1f:!{g&!sC1SQ2>O1f;!sC/!#[0?G!{c;!s~&!v^+mQ7X!t<+!vt4!xc%YO2!sI%2pQ2sf4Q2sf3Q2sf6Q2s!wp$!yp&S7c!zR+f4f3O2O1S7d!s:/6!zw0f4f2!sK%e!s:/1!sK13!s\33!s\'f!s:/!s\26!sK'g!s:/1!|4,!u0&!|26Q10!u_0Q2sf5f6O2S7h!ui%0!sQ/!uX0Q7h!tV'!uK10!u:2!sO/!u>0!sO1Q7h!u?%!s800!u=00O!~I;!wW/5f4!v/%i!s:/7!te15!w|'j!s:/!tO$S7k!uF/!s_+!uu%!uc/7!sk%!s7/!u9%7f!tr6!$N6&f6f!%Ni$7!#\O+f6f8!sq16!u<'m!s:/!t>25!s\,!ud%!uE/8!sh'n!s:/!sh%7d!tm4!xz%!{Q$5!xz&7f8O2S7o!y;$f!sQ0!u20Q7o!tU+!t}$!zJ/5!sD/!ts%!v~,Q7o!tt%!s802!tr%e!tr3!tK$!tH/7f9!wG3!vy&p!s:/!u~&q!u%-!s_,!sv%!w,/9!sk%!s7/!tr%7i!t\4!xC+8f:!t4%!#c]+f8!~/%S7s!s:/!t'27!s_%!s7/!s\&t!tg$!u@-:!s@'u!s:/!sv%7l!th2!x>%8!x6$!x>&9f:O2S7v!xW$f4!sQ/!tk'!{T$S7w!s:-Q7!%\@'!u?%!yg/7!sD/!u#%!w,,Q7v!#5%1Q7v!vj'm!vj3!tY$!v]/9!t\'x!s:/!uy&y!u+/;!tQ+w!tu,!sC%;!~X3;!ta&7t!tI2!x9+:!|d%S7!$fB+f:!sm39f<!s73!s\&{!tQ$!u&-<!s@'|!s:/!sv%7w!tR0!w{%:!ws$!w{&;f<O2S7}!x<$!u2$!sQ+!ti'!{2$S7!$dG+f:Q7}!v2+!u=$!yJ/9!sD/!t}%!%_H,7}!#4:1Q7}!vR's!vR1!tY&!vG/;!uc&80!tp/=!t=+~!ta,!sC%=!}z3=!tM&7{!t30!we+<!uf&8!xC0>!sk1;!}E&8!vG-;!t83>!sK'3!s:/!sK%7!%W<-!w]%<!wU$!w]&=f>O2S84!wv$!u$$!sQ+!tu'!zT$S85!s:-Q8!#5D0f<!tQ'6!v6$!y8-;!sR-!u<%!vq-Q84!#3=1Q84!vV'zO!wi4O2Q!vM/<f?!t%+!tm$8!$d&+f?!|],!s7'!t9%8!su/!wU+=f@!u8%7!sX,=!|'%S88!s:/!s}2@!sK'9!s:/!sK%85O!wB1>!w:$!wB&?f@O2S8!|5$!v_%!wB2>!z/%S8!#u-+f>Q8!#6g1>!tO'<!uy$!xs-=!sR-!u:1!w;3:!~e2Q8:!vL'6O!wM8!vE$!tg%8!%`&+fA!|2,!s7'!t$%8!yr,!w:+?!{U%S8=!sV,?!sg3B!sK'>!s:/!sK%8;O!v|/@!vt$!v|&AfBO2S8?!w=$!tS$!v|2!&00$1S8@!s:-Q8?!tM1@!tM'A!ua$!xS-?!sR-!u81!vj3?!~52Q8!sJ'8<O!v|8!su$!tA%!s{%Cf!tf2C!sz&8=!vt3A!uN'B!sT,D!{D'C!s:/!sy%8@!va-B!vY$!va&CfDO2S8D!vz$!t>$!va2BfA!s}%E!s:-Q8D!x03!tK&F!uL$!x6-A!sR4A!sR'G!s:/!v]3!uE&!s80!v,&A!vo9!v&-E!u'%!s7/!st%8G!vg1FfB!tZ%H!sR,F!sc&8E!vQ+!v=$C!vQ&EfFO2S8I!vj$!s~$!vQ2DfC!s{%J!s:-Q8I!ta1D!tI'K!uT$!w|-C!sR4C!sR'L!s:/!v?3I!sL%!s80!um&F!vQ9!ul-G!sc&8L!v>/H!uA'MQ!uD%2sfF!u{$!v'&GfHO2S8N!vD$!si$!v'2FfE!uB1FQ8N!s82f!y8$S8O!u'$!tc-E!sR4E!sR'P!s:/!un3NfD!s84!uU&K!v$9MQ8PQ2pfEfJ!#wT%If!#xV&!um%H!ue$!um&IfJO2S8Q!v-$!t;$!um2H!&8&%!s7,Q8Q!s82!&96$S8R!s:/!|;2G!s]4G!&9m%!s7-!uc3Q!sI2Q8Q!sJ&8O!uu7!ul-JfG!ul&3cfJ!ua$Q2sfL!ux$!uJ$2O2S8S!v3&!sH+Q2sfKfLO2S8T!sR%F!v35Jf!{>$S8U!s:-Q8!#m80fJfH!sL%V!s:/!uk2I!s]4IfH!s73!u|3T!sI2Q8T!sJ&8R!v68JfKfKfFQ3lfMfL!$iq/!$X@$LfKfK!$fR1!$xh$!s=-fMfP!sk%OfQ!sk1S8!$]p$LfMfP!$gB28X!$xY$!s@-fOfN!sq%QfO!sq3!#a7$LfOfN!sq4Z!$mT$!s@-!sh$!sq$SfP!sq3!#av$LfQfO!sq4\!$me$!s@-fRfV!sq%TfW!vD8RfV!vD3Sf!$qc$fUfT!sZ6<fSf!$q_2fTfSfDQ3lfV!sZ8=fT!sZ5XfUfCQ3lfZfV!u]3!#dI$EfXf!$k_38^fYfUfBQ3lf[!s`3!s+$DS8_fY!s`6`fVfV!s`%X!v-3S8!$-&$>S8bfV!v44S8c!$I3$fYQ2sfX!|h&Zf[O2S8dQ2sfWfUO2S8eO2S8fO2S8gO2S8h!{^,YfXO2S8iO1S8!#Y[,YQ8dO2S8kO1S8!#W@,YfWO2S8mO1S8!#S5,Y!t5%oO1S8!#U/,X!sl&qO1S8!#R`,X!sl%sO1S8t!s=/!sl$uO1S8!$:_,8d!sU%wO1S8x!s>0!sV$yO1S8z!sj&!ug&{O1S8|O2S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96Q6FfYQ8gf>O3Q3lQ8jQ95Q8iQ2pfZfYQ2rfZfZf?!$r/%f9!}o$_!{>,9f2O1f\!s7/3!s70!$lL%!tG$!%aW$!$zJ$L!$/=&2!$cr&!$d`$!$dp+@Q8je!tc$lQ94Q8k!tc$Q2sf[f\O2S98!tm$Q2sf\f]O2S99Q3cf]f^Q2rf]fCf0O1fZfE!s-$_f<f1O!$gH-!%YD-!tJ%@f^f>!ua'7!ua$!uP-7!ua2!uP&!vv$:!sl$E!#kV&!sx-!$gP'!uT5l!uT%nQ93Q8m!w9%X!w9%Yf;!tV'4!tV$Z!tE-]!$3$&!vY?n!t'%pQ92Q8o!t'%V!t'%Wf`!$wG&!v%&!sl&S9;!so5p!so%rQ91Q8qQ2pfYQ!wA%YQ!w82@f2!u&%:!xs$`!vZ,:f4O1f]!s7/5!s71G!sH$^fI!wt$cf@!wt&f3!s{&!w5&7O2S9!yY%H!x54!%%C-!yw/!xM,!tq_Bf4!sb%;!s@$!sb-;f6!s715f7!u'%9!%'8-!y6/!tyC!yN>r!wX%tQ90Q8s!wX$!yN%YfYf?!vV'!}P%_!}P=f9!uh$!s7-?!uW'8!uW$^!s@,3f6!wK/6O2S9!%lo-I!uJ@!zc<t!u@%vQ8~Q8u!u@%!zc$YfW!u@`d!u@&!t~&4O2S9>!trYv!tr%xQ8}Q8wQ2pQ98!w5$Q98fY!{f0!#3h&f5!u$$[!t^,E!#3B$fG!{D$af>!{D:5O2S9!{8%!{D5!w1/B!{8+!tC=!{R+!vN%!x=-!%/N$!{l$5!vy0Q!tK&!zb%!zn/!tK71!zb=x!vT%zQ8|Q8y!vT&V!vT&W!vT0a!u7'Df1O1f[fF!vC$`f=!#7W&!#9/%!v&/G!u|2!sk+!yL+8!v,$!}u-8!u|$!s7,!s}'!u\/G!uVKzeQ8{Q2pfX!zo%XfWf;!tI'4!tI$!#7Y+fb!xT'!#8w%>S9@!vn-!z:<|eO4!s$5!wV-!#3^-!{@5H!s2-I!s2-K!s2-J!s2'012CQ8S!#LD'M!#O+$HO2O2S9AQ!#L=$K!#LB&Q2sfLfMO2S9B!sP%G!#L=4K!&_e$S9!#Tj,KQ9!#QC0fK!#Lc%9D!s:/!#P+1J!s]-!#M4/!sO2Q9BfI!s84!sJ&!sX$!tx%1!#L=9LfLfGQ3lfNfM!#FQ5CfLfL!xG+!xM&MQ!#Kk%JQ8X!s_$EQ3lfPfN!sh6KfNf!%p82fOfM!#I,$Q!sZ8IfO!sZ7S!#I,$Q!#Ia7HfO!#Ia4!#LQ$!s=,fQfQ!sk%SfR!#HV19E!sn&QfQ!sn2S9F!#LQ%!s@,!sh$!sq$UfS!sq3!%%T$HfSfR!sq4H!%3,$!s@-fXQ!#K?%HQ8^Q8_Q8`Q8bQ!#Iq$8hQ96Q6JfYQ8gQ6FfXQ8ff=O3!#FAA1!#5t00fA!}d%@!#>H2@!#>H2@!#>H1!#3@&K!|P-!~-%C!s2'!#FNL!#FE&!#B&6!#:q-0fB!t~%A!tm$a!s@,A!#=D2Af6!s71H!#85$fJf0O1fd!#9u59!%D0-!#6g-I!u`4F!u`-!#B71!t~k@!#:>&<!s@$!sb-<!z4$!s7-5f8!u80!#5h$!#5P$<!u8N!#HvZ!ynof=!un'9!un$!#A%,3!#E#'!#BU-=!uW:!zKH!#J@?!uMpe!uM&Q9>!u#_!#KPM!#Ob29f!#ObF;!#ObL!#=_%!y~/!#I0b8!#OXB=!v=A!#Gs<Q!#O>6!#FVM9!#FVK;!#3_4!w1%!#3_4!{$/!#CN+!t9==!#FL\<!wr4!tK7!#FL~f`f:!#FLV<!#FLS!u\/!#FL_8!#FL:Q!#F:%!zMB!#F:I!t~%E!s2-=!u>4!s2%!#3<4!%A:$LQ9AQ3cfNQ2s!#j_$S9I!#F,%L!#F2&Q2sfMfNO2S9J!sN%H!#F,4L!&~3$S9K!s:-Q9J!#E`0Lf!s74!#jv1K!sZ-!#Fy/!#j|29J!sr2Q9!#lJ%Q8V!#Ew7NfMfMfH!#jI$!#DY6LfM!#DY4NfQ!#FS$P!#Cl2!s+$JfN!#Ci3fOQ!#jM%KQ8ZfPfN!#FS$R!#jt2!s+$IfP!#jq3fPfT!#FS$RfU!#Ew7PfT!sZ3QQ!#EM%<Q9FfRfQ!#gL$T!u-'S9L!#iG1R!#Et5MfVfSfA!#h-$!#GC6EfV!#GC68!#GC0XfT!sk%Z!u73S9N!sn&X!u:4S9O!%ZA$!s@-fVQ!#iM%E!#FD8JfXQ8fQ6FQ8dQ8eQ6JfZf[f<O3!s$%!#FX=>!#=A2>f!#X~1!#=R'?!#=A2?!#=A2!s7%c!sb/E!sb%@!#BX2@!vM$!s7-8!&2T&!#Bi%!#QG-I!~#:!#Q;1!#Gci?!#Ec2?!#@C2!#Et'@!#Ec2@!#GcB<!#;&4!#Br%S9P!s/$!#Gf:!uc5!#?b+!u%o!#@+&!tDC!#FrZ!z0p;!#FrE!#?&-D!vuF!#FrX!uMp!#Fr+7!u#_!#FrM;!t|<<!t|3<!t|3!#kD2!#CN&Q!{86!~5/!#M`$H!s2'!{2&!tX^!zy'!t,=!#H,Z:!xL$!#De/@!tc%;!#gu2;!#gu2:!#j7D!zb6!vG/@!u@-!#j,X!u6_!#j,'!zK&!thT!#JKM7!#JKK9!#JK:!%mT-A!vu4!#GM+!t9<!#MH&!sW1!#IW~f`!#GW'!#IWN!%bL,0!#HrU6!#Hr:!#h@3!v_/!#I%V!sf%>!sr4!#hI4!#H{:!#h1&9IQ3cfKf!$;3&M!#Hv&Q2sfNfOO2S9QQ2s!#g=%!#Hq1MfL!#H:0MQ9!$7e1M!'HI%!s7-!$>'1L!sZ-!#Ib/!#g`3Q!sr2Q9Q!sJ&9D!#Hn7KfNfNfI!#H:$!#GP6CfN!#GP4OfR!#IJ$Q!#di2!s+$JfO!#df3!t,$G!#H+$P!#h57P!$3`3fQQ!$3~%IQ8\fQfU!#IJ$S!$147HfQ!$113fRfR!#IJ$T!tx8<fR!tx5SQ!#f~%=Q9HfWfT!#IJ$Y!#J47EfW!#J44XQ!#H>%DQ9OfUfU!#He$W!u-8>fU!u-5!#H_$!s=,!#HQ=J!#HQ&FfWfUf;!#HQE=!#>x2=!#;H2=!#7J2!#;Y'>!#<z2>!#HQ2>!$#D2!#Hb'?!#HQ<=!}O-!#SR:J!}[4!#_h$!%m2$!#3#2>!#HQO>!#FN2>!#FN2>!#>J2!#F_'?!#HQB!#\U;@S9R!s/$!#HQ4!uc;!u]%>f^!u%q!#@g$!w{7=!#M_26!#i9'!u+%!#F`-E!u8N!#AP:>!#IEA!z|o!#<h&!yqT!#Hh?!|np!#Hh+:!v{F!u#<!#HhM:!t|3:!t|<;!#HhB!#a}+!{O5!~L;!{I,!tX_!#E+$!#IL/D!sQ%<!#4O26!#Nx1!%{c4!tyC!{2>!#I\?9!#GL29!#E\2!#G]':!#GL1!zy'!tc5!xr<!#I#?!tY^!#I#,:!vM@!th<!#I#M!#p:26!#Er1!yx/!#<P&^f7!sT$!uC78!#6E1!vv'!&%|$E!sn01!xU=!#Haf7!#HaI>!#k:-8f1!{y:9!#k:9G!uP-G!uVK!#IF6!$B62!xM<!#Hx=!&</-!#HrR!#jo%fJf5!v`$O!s-&LfPfPfK!#ED$Q!#BR5AfP!$Sd3fQfTfJ!#E6$!#Cp6JfQ!#Cp4RfQfIQ!#fc1KQ9MfSfQ!#GJ$U!#i:7IfS!#i:4SfW!#GJ$UfX!#F`7SfW!sZ3TfT!$Sp$V!u+8<fT!u+5UfT!#Gp$W!sZ8=fU!sZ5YfV!#Gp$[!$U$7E!#3Q%!sZ0ZfV!$01$\!sZ8D!#;z%!sZ0WfW!sZ%Y!uz8>fW!uz4Q!$S#$ZQ!$S+%Q98Q2sfXfVO2S9SO2S9TO2S9U!#NX-ZfYO2S9VO1S9W!s=-Q98O2S9XO1S9Y!sU/XO2S9ZO1S9[!s=/!t2$\O1S9]!s=,Y!sl&^O1S9_Q10Q!$T#/!s[%`O1S9a!#Nj,8!t2%bO1S9c!s>0!sV$dO1S9e!sj&!uS&fO1S9gO2S9hO2S9iO2S9jO2S9kO2S9lO2S9mO2S9nO2S9oO2Q6JfZQ9U!#Je$9TQ6FQ98Q9SQ6Ff[f\!#J]09WQ9oQ9VQ2pf[fZQ2rf[f[!#gx$!#3x-<f2!#<?0<!#4$1!#_/40fC!#4S$=f5O1fd!s@,=!$/j2!#EW30fG!#5Q&9!#=N/<!#3@9K!#3F9!#6X$!#V^:9We!u{$YQ9nQ9X!u{$Q99!u|$Q2sf]f^O2S9pQ3cf^f_Q2rf^!#Cp%!u_-!#Cp$!uE04!#<V0=!#`32!#@7&!#6U&!u/;!u%%@f_!tDp!#B$%!sb-;!wX3!wG+!#J%+!#Ya:K!u8H!#dS<9Y!wK%[Q9mQ9Z!zH%Y!zH%Z!zHq!#d[$!#D_/!#Lq%4!#DN'!$;O->!uWF!yr<[!uM%]Q9lQ9\!uM%W!uM%X!uMqf!#J^&!#@f%!u#Z]!u#%_Q9kQ9^!#SR%!{s$ZQ!{j29!t|3!#?o2!$Qw%!t|6!{Y'!}z5!{S,!t,^!#F8%!sb-:!#RV4F!{B'7!{BB<!tyB!{<>_e!#Z=&j!#Z=4!#CX$!zG-!#Ey2!$/t%!#Cz/!#U/%7!~F3!~5+4!#li'!$bv->!u@@!#z{A9aQ9iQ9`!u6%!z}$ZfX!u6`e!#Jh&!zl&!thS9a!th%cQ9hQ9bQ2pQ99!vy$Q99fZ!zf04!#TU2!#G`&!#FN,!#ic,_!sW=!uX&!w=0!#q9%9!#Q=4E!yn0!#lc'!#K4-!tK4!#k0<9c!uh%eQ9gQ9d!uh&W!uh&X!uh0bf!#l68_!s@+!$>J%!|J-7!#9R2!}b+9!'L0-!#Jm4!u'@eeQ9f!#Q8$!yN$YfXf3!tI$!#m+,!#Nb'cf2!y+0!&_h1!t19g!$VLZ!#K5:!#5x$!#?Q$!#KA&!~B'C!%Ue+!s:-E!s0&!&Qd&M!tl'!s+$!&QdB!&QT+!&Qd$!&Qt+!$3:%!s6+!&Qt$H!s6+!&8t$I!s6+!&R+$K!s6+!%vm+!s6%!&9+&;O5i2a2Q!&KH$ai2b2P!s2%bi2c2Hh!s2$ci2d1!#{2$d!s+$T!s+$Mi2e1U!s1$ei2f3NU'!s3$fi2g2N!sm%gi2h1!w>%hO2!&G'26OO1f5!%XP%!%Xj/!s@16QQ1!%Xj?P!+/5G!%XQ%7DO3O5e!tc$Y!s+$Z!&FR25y!%lu-!&T1%4S9qO3Q!&E|1]p,2X'O1Q!&Ex$eQ5y!tj$LQ5uQ!&H}&f0Q!sb$!+5K/!sb-2^O3S9rO!&Op%!tj%Zi2i3Hi!%`&$ii2j2H!+Fl$ji2k2!s>&ki2l3a!s3&li2m2m!s2%m!s+$6Q1GQ9rQ5l!%_I6!%^p$5ef1!%^p75mei2n3Hs'!s7$!&c1$9Q1Eg01AoS9sQ1E!#t'$!&PO$6LQ1Ef1f0!+Fg']g01BOS9tQ1EQ!sV&g01BdS9u!s3$f2f1O5O1!sh%!%\e$S9v!~n%!#M%%!sd0Q!s_'1f0!s_-!+?4$!tU/2f1O3!&OI&S9wQ9v!sF03f2!sF,g01C@!u3+f0n2001!&#a%20!'7>&o1!&fV$!+1$$V!td0wpB1!s@$112V!&&7$Q2YQ3l!u8<!sI&O5S9xO1S9yQ5oQ9xf?!sO+1EQ10!uu:0f1!+1k&f1f!&Xt'S9z!s;&0f1O3!vZ<2O5S9!&sj&9{!sZ&2f3!so'g01Cg!v0,1!v07!u}%!v1%!u'/9z!u}%!v1%f0Q2Yp,1cf1O3!yv%!#U8%LQ9yef2O4!s>&L!wg'MO2e!&W,/!&^A$Q!%mu%Wp,1kf!&N,%2Wf1!%wF%!&WKP4O!&WK@Q5qf4!&WF,!sV$!&WF0Q5r!sI,!&WA-4!&WA&!s/&!&W$;f0!uH-2O3Q2A!s4&!uv$!uFO2!uFF2!uF-2!uF92!uF72!uF'2!uFBi2p2k!#35$pQ2d!u5Mp,1k!u71S9|!u:7!sO%!u<'!s]'!u>$S9}!uA/!sP'S9~!uF2!sj+!sK-:0!uM<fiQ!+CG+!u8'9|!%zC2jf0!%zh&0Q!tY%!tH%:0!&]3%3`O!+Lh&!t6/fhQ!&9+%!+^1+!s},ifhO4O2S:1!&0T2!+Ms,3]!t$&S:2O2S:3O2S:4O2fg!t%$xQ:4fS!s1$yQ:3fOfK!#AT$!uF0!t0'!u22:!t}+eO4O4f3!#A1/1!};&2!};&f!sG%2i2q3H!xy&qf0O!#3H+102110!s3&!sn%!yG%O9i2r2S!t&%ri2s2S!#@=$si2t2S!%su$ti2u2S!%t/$ui2v2S!vd%vi2w2S!#3_$w!&`%0i2x8is_validi2y8is_totali2z7is_parti2{!s1$endi2|8is_nodupi2}9is_blocksn30!#5Z+6112x12y12z12{12|12}Q5bg01DD!+R1&2BL!~6$ZfYg01ER!&lT,!sG-2LSfnfffbfafZfOfYQ!+JLEP!&iE>[!+JL38f7O4fJ!+MP$!%u9$G!t+3F!&$f$O2!t4,0!#B58!s{$7f1!&%K5O!&%K$!&-`&ZO2fYO2O4fHO6Q2WQ5p!tE$EQ2Xf1O!sh7Q!sh%2tf[O2O4S:5O3S:6f5Q!+K8:R!sX%30f\O2S:7O4S:8!vL$!#;O$!&#F$:!'vT$X!%x5$!#6/'EQ!s?'g01Fc!#Cz,2BLf2f1O6Q:8!{X$,1cfKO!'/}&MQ1]Q:6O!'Nj%q!{%%p,2CEp,2TKQ!&<J4PO3!+oV&!v>&[O2S::fZO2Q1gO!&i:$aQ::Q1ifZ!+oo0k!xC$4O1fYf\f[!+^U8\f[!&<6$f1!vM&:5!tW60!tW%:7!tD/30Q1if\!tD52!#kY'X!+N/%JO6O5i2~2H!um%~!s+$0p,3DOMp,3TKSOE!tO$P!#7x+!s3$!#8K>f0!&2<4[fZ!&rc&012QfX!sv$3st'O1g01G>!|^1CEO3O6f;O8Q1<!s<'3BL'O2S:;Q3lQ11!+zD1!#6S%3!s|'!s4$4!sK0!+|+$:!%]X$6!s</2S:!%Zs$8!sW7!%Wk$:!sA0!&ws%:?Q:;O2S:@O2S:AO2S:BO2S:CO2g01HG!&nB/!tx&!uV$g01I!#3O&!sH+1L!&'^&K!v5$J\!&6[$O2S:DfwO6O6!ur$!u[,:Cg01Kc!v\3fsO4Q3lQ:<Q:Bg01Ln!tW52LS!tX'N9!tX32LSQ1WQ9sQ1G!tY$OC!tY'!s>1PJ!s>'foO7!tn%:=Q:Ag01QQ!t?8fkO5!sM$>Q:@g01R\!tk@Sg!tk:!#Lt%g01U1!tk+:Dfg!tV+?Q:;g01V9!t/5!,$a%CEf1O6!}G$!s$+i304ISH'pB2130i313IS!s3%!&JY$[!s+$\!s+$]!s+5i323Hm'pB013!#:q$8f1f0O2!#HI/112V!#;}&^i334Hfit!sZ$3!sT7!#Hw,Li342Hn!sR$4!sRE54Hoff!sT$5!sT?212!#[]$!&28$_i362Hi!s^$6!t4E72Hm!sR$7i382b!s2%!unCL!t^E!&3j7!#4s$!#>S$2i391pi3:1z!sn$13901!t6%713:!tV$9f0!#V@%VQ1TQ5kO!&?K05k!&M_$:E!+x6>:E!+yd84HQ1Cg01W!+ap/BLf6p,1c!&5Y$2O7!#DS%!uD0!&4q&1021!u0%f0p,2RD!z^$K!#Me%!#VK$:i3;3ISH!uH$;i3<2IS!s2$<!wdE=2IG!sR$=!sRE>2IL!sR$>!sRE?2IM!sR$?!sRE@2IA!sR$@!sREA2IR!sR$A!y8B1o").
Qed.
End ADD_BLOCK.
