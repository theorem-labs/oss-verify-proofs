(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_Pres2.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree Malloc MallocCtrl KInv MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Shadow MI_Pres1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_MI_Pres2 () := KReplay.lz_vm "#$0?I47Corelib4Init9Datatypes4list00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only4Spec6MI_Inv3blkC!tD;8list_indI35stdpp4base5NoDup!t[r!s>$4cptr!t\,5Lists7ListDef3map!uvu5bslotC46Std!tA+4List2In!wU25Logic2ex00!s@83and!sA:2eq00!w-<3appK!xiA2!uqu9bl_removeC!uD8not!tcB1!ub85False00C!yK/7elem_of!y`0<!yv$!s@&00C4!sB%>!s=$relation!t:%:!z3$_cons!w#9or!w#4!s@%6eq_indK!x:;1!s\88!s\%_r!}I=bool00K!sFA1K!y@<!sA92eq01!vY0?!vD/_In!}-u8aptr_eqb!y{rKit=!t%'_refl!|v76in_map!vfB2!wl,7Classes9MorphismsBsub!yE'_proper!sU?:respectful!{`9iff!sf5>!sf+_Prop@and_iff_m!s=&!sX-Program6Basics4flip!sD=impl!us=unit!za/!uD5F!us/!uP7!sY5@!sY1f!sS@5flip!wE@Iiff_flip_impl_!t'-!s\?<PER!v[7!sO&?R!sj'!s6&Equivalence_PER!sXE>eq_e!s[,!tZ?NReflexive_partial_app!tl>!vj-r!sa,!z8DI!sS,!s]0xy!s\?J!sR,eq_dom!sc,!u|E<eq_R!sU=!t4,?eq!u8&!t`EF!uk3!sY;!t\3=iff!t]-!#3us<!#3u'neqI!#>ltinv_R00!t$zA!t$|M!t$|L!t$|G!t$|S!t$w6!t$$H!#Hsv4INVL!#>R/6lookup!#@'<prod!#Hqwapt!#AJ,7Numbers7BinNums1Z00!#Ci'gma!s'%!#D:+9decidable;prod_eq_dec!sv>N!#DE+7n!sB%1N6!s]%!s?4Z!s?'!t<'countable>!t<$!s5+!sG5;N!sD@Z!sD5!uP$;gmap_!wS%!w3u7s_slots!xU<6option!#E\=!sH'1K!yAA1!u4n8MI_Pres23inTC!tF;3fstC5!#D>%6ZArith6BinInt1Z3sub!|Vu6sstart!t#u2MRK!{z?2!sD=8positive!wi/!sK=3!vQ=add!shG2I!zfucellval!#3wv9cell_read!t&u:get_shadow!ze=snd!w:<2le!xf@1!wt=mul!#7DuUNIT!vF{tride!t'u2IB!#4&v=blk!xJ&_ok!~Qu8is_valid!t%u:live_gro!#9Jv:m_last_idx!t'u;slot_start'!v6u5hosts!s~n7MI_Geom>!u,-_!#JVq!}N%ghdr!#5tv8s!y>%sK!u&z1!x5u7is_p!#<uw4one5!s}vtbit!x&u7m_avail!t$xfreed!#DDC!#g|u6x_pend!#<>1!#_?$7and_i!sC:6or!sB<9False!sE<8eq_trans!t#9eq_sym!#g]74True!#Ge3!sB/!{gv4boff!#5uubsizeK!s~u!#S9$!#h}9or!s@>!#am5!#du1?or!#dt:!sW9@not!sX:!z$/f_equal!#?@v;!#U?$_cons!t-w>!t-&write_!#CUpI_Ext8ce!#Pf$!t%u:inv_R_ctr!wAx7!t,%X!#4eworph!v0zA!v0s!t'/M!w5~!t,$!w5yidle!t#xzomb!w1zL!x6~_G!x6~!t,$!x6v7x_fres!|F{S!w6w!#EY&end".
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
  -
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
  -
    intros b2 m2 o Hb2 Ho. apply HE in Hb2. apply unknown_out; [| exact (D4 b2 m2 o Hb2 Ho)].
    destruct (N.eq_dec (fst b2) (fst bm)) as [Ef|Nf]; [| apply not_inT_rid; exact Nf].
    destruct (sep_ghdr _ _ _ _ IM IG IS m bm i Hm Hi NH m2 b2 Hb2 Ef) as [A|A];
      [apply not_inT_lo| apply not_inT_hi]; cbn; subst lo hi; unfold IB; lia.
  -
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
  -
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

Lemma inv_SH_incl st BL BL' : (forall k, In k BL' -> In k BL) -> inv_SH st BL -> inv_SH st BL'.
Proof. intros Hsub I. destruct I; constructor; try assumption. intros k m i Hk Hs. apply ish_blk; [apply Hsub; exact Hk| exact Hs]. Qed.

Lemma bl_remove_split BL k : NoDup (map bslot BL) -> In k BL ->
  exists l1 l2, BL = l1 ++ k :: l2 /\ bl_remove (bslot k) BL = l1 ++ l2 /\ ~ In (bslot k) (map bslot l1) /\ ~ In (bslot k) (map bslot l2).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MI_Pres2 ()) [] "#$6Wp%1p%2p'2g0000S10g000PS11O1Q11g001fQ11Q10Q11O1g002HS12g002]S13g0044S14!sI$!s4$PS15f0O4S16O2S17g005hS18Q11f2f1O3g006?S19!sy'!s-,!s94g006YS1:g0074S1;!s>'f4g007NS1<Q11f1g007kS1=Q11f5f0O3O3S1>O3Q1:Q!s[,g008KS1?Q15f5O1f4O2Q!sg&f0O3S1@!sX$g009gS1AQ18Q13!sS&Q!uX'Q15f1O4S1BO3O1Q!sM46O3O1O2S1CO2O2i202l2pB0120O2i212l1!s4$1O2pB1000!s+%i222BL!s@$2Q12!sw$!t?,g00:@S1D!u<$O4S1EO2!tE$1f1Q!s='3g00:`S1FQ!vxH!v91!sl'Q!vT5Q!vO+!t9+2Q!vI%!uY$!uS'!uM'f0n010000100i233Hin!sA$3i242ND!s2$4!yg-Q17!uB&3f1O3!u4Wf4!x6'Q!xr%6!xr%!uA:6!xj'!x^%!x206O1Q!xI6!s=$!xI&!uk7!x:/!x-5!td&!{c$O4!x&+4!s>&3f2!tz%3!tw$3!uU&!sl%=Q13!z^%O2!t{%g00;=S1G!sV-g00;RS1H!s3$!t6$!wu$2!sb$!t~%1!~:$I!uf'!sd/Q!s_'1f0!s_-0O2O2!tU0!u7%2S1J!u`'J!sv@3f2!sv-2!tW,g00;n!uO+f1n2!yE$!yL$2!s-%0i251l!v~$5i261x!s1$6!t50IpB1125!s+$6f0!}a74O4S1Kf2!xX,!tx7!s`+K!t~,Q1K!uw%!s]A6!t?25O4S1L!sm/LO2!}IY!y3$9f8O3S1M!{H2:!{H@:O1Q1M!{I:!sC$!{I5!s=$!{I>f0!u~@8!u~27O4!u{/!s@-8O4S1NO2g00<US1O!u5$1f:f;O3!|$&;f9!~hY!v<&=f<O3S1P!vS2>!#85$Q!vV<>O1Q1P!vV:>!vV9>!vV+S1R!vY:6!uZ&;f<O3g00<oS1SQ11f<!v5$!vA4<O4S1T!#83+f=!#5oY@!ux24!yM@4O1f@!ut:4!ut94O!#5oN!x?\@f?O3S1U!uE23!uE@!tz$U!uF:3!uF93!uFBi272IHpB1127i281k!s?$8!x26;!#88,!zN$!x/X?!uh2@!#@l&V!uk:@O1f?!uj:@!uj9@!uj-S1W!x5Cg00=KS1X!x:[?f>O3S1Y!uP2?!uP'Z!uP:?O1Q1Y!uQ:?!uQ9?!uQ0[!uQ5!#A/+X!u3H>f=O3S1\!u3%!sd,!#3ZA\O2!sX1!uc%!#3i7E!u<%!#3R/f<g00=eS1]g00>CS1^g00>cQ1^!tB3\Q1\!tX5^!yg+0f=!uA'!to,f=O2O3!#C>%0020000!#3z$!tn%FO!#5J5!{R-=O4S1_!|D,i291b!u0$9g00?CS1`!t]0PQ1P!ts3f<!#7[$a!tC;=O1Q1TO3S1bO1S1cO2S1dO2g00?^S1e!t+-O2Q1`Q1aQ1dQ!s?,f<!s>&!t&'cQ1Ff0i2:1H!tz$!tE+eQ1bf5!s^$!wQ$!tx%!#@q70f1O5!tr%f1f2O3S1f!#5D&!s;$0!#FS$!#BN92O5!#By&gQ1f!sN:2f3!sN'g00@8!#Ap+0!#Ap6!uC$6!s+$5S1h!u>0g!#Ac$!#Ao$S1if0!x70>O4S1j!|H&f1O3i2;2H0pB212;O1!vE'ceO4O4O4g00@US1k!we+!s,$!wZ$B0!s4'1O6!zM3P!|M3P!|M<=!x@+!|M0<!|M7!sR$!|M&c!zH%!tw$!u,$7f=f0f:O7!u;%f0O1!#7D%<f:O3f:f2f0!#C1Xf=Q!#4d>f=!#4c'!#405!tAZ>Q!#8Q?>!tA+!#7v5!#<wX!#<k2A!#<k?AO!#<k=!sC$!#7T4!s=$!#EYA!v>K!#A02B!t|@B!#A0=B!t{9B!t{:!tiEA!ti&2!ti&C!ti@CO1fA!{f'!zb$!{`6CO!#7702O4!u#4C!u#8!#Bs]DfCO3S1l!w02E!#H4$m!uH<EO1Q1l!w4:E!w49E!u3+S1n!y4E!w60C!to&4Q!tcAfC!w,+4!w,9!tT$K!tk%!tT&!t:2D!sg&!#UJ&Ff1!xJ>FO1fD!tC+5!sR%!tC3FO1Q1L!v04F!vG+!tU%!x5\HfGO3S1o!x52I!zT@IO1Q1o!x2:IO!x28!s=$!~=B!vh,F!t^&7!tu+3!t^AfG!vh+8f4!vh7!tO$N!tf9K!vh,!t,6JO1fH!t,+9f5!t,7JO!};19O4S1p!t=4!sM$!x>$!w}`LfKO3S1q!w}2M!w}@MO1Q1q!w}:!sC$!w}5!s=$!w}K!t6&LO1fJ!vN+;f7!vN7!t#$T!t>9N!v>'!sY1NO1Q!#E?$!s=5!w0&!vo\PfOO3S1r!vo2Q!vo@QO1Q1r!vo:!sC$!vo5!s=$!#Y`D!sU'PO!ym1?O4S1s!s|9!vl&;!s:/5fRO1O3S1tfIQ1]!sA&SO!sv%!#FT8!t?0RO4S1uO5i2<1c!ts$<Q1hQ!#Dk$uQ15fTO1g00CP!sZ-fTfGO6O3pB212:!tT&f0O6O1i2=1E!sn$=!u8$tO1S1veQ1vQ!#Pd\TfSO3S1w!x+2U!x+@UO1Q1w!x+:!sC$!x+5!s=$!x+<!tE&RfBO3S1x!#PeJSfRO3S1y!u4%!s;+CO3S1z!uX+!uA?TO1Q1y!}%'Q1z!#:`8!sM$!#hh-z!#>h5T!uY8f>!yT$^g00Ck!#Q05y!u,'!wI&C!u-+?O3O3S1{O3S1|O3S1}!sb3!#QV-R!sn,!uP'fRO2S1~O3S20!#Q\0!tB3f?O3S21O3S2!#fr,O!{y,!{^$!s{$O3S23!v8<fCO4O3S24O2!v<7!}6$O2S25!v?+9!#:\-Q!t_&B!x:+>O3S26O3S27O3g00DKS28p-0!s%%i2>1BpB112>i2?1A!s1$?g00E:S29!sM+!#Ok'EaS2:Q!s@'Q2:Q2:O4S2;O4S2<!#tt$F:S2=Q!sd112>Q!s_1g00Fl!sI+g00GJS2>O4S2?O4S2@O4S2Ag00GhS2Bg00HHS2C!sy7:g00I;!s{%O2S2DQ2;Q2@Q!sT'!sK%Q2D!s+$?g00Ih!s=%!sF'>f0f1O2i2@1y!vq$@!s+$6g00JJO4O8O8S2EQ1}!yR0|Q!yk$2Fg00K@S2G!sA,!sL+O1S2Hg00Ki!sC+!s6$L[!sH,O3S2I!{,$|g00MLS2J!x|$!}u1!#S@%2K!t+$!so$!#4O42HQ2HO4S2L!xm%O1g00NGQ11Q2K!#UG%2M!s`$1Q!sq/LO4S2Ng00O4S2OQ2MQ!s4%jS2P!sR&2LQ2P!t@6g00Pa!uD-4O4O3!tM'O4S2QfSg00QPS2R!zP$O2S2SfRQ1{f0O;!vf%Q2R!vw-O2O9!}`220Q22O3S2TQ25O2S2UQ2Ug00R<S2V!xS'O!yp+RoO3S2WQ2UO4O=i2A5lemma!xE$Af!#4u5SO1fQ!#>w'B!|D%XO3Q2J!z27@Q1:Q!|U-!sA%!#Yw%!{n$Q2=Q2AQ2BQ2EO7Q2FQ!tv,WQ2FO4Q2U!u[32!u[&Y!u[&Z!sl$TQ2YQ!yu-2HQ2I!v0%Q!yB%!x90!wB'Q2QfSQ2SQ1~Q21!w2$!t/$!w2/22!w2$25!s%$!to/5O4O6O;!vP&6Q1S!s['fQ!vZ,!#9I70O3S2[Q2[O3Q2Z!#4T%5Q!#_r1!#:N%QO3S2\Q2!#as5!sH%Q2XO3S2]Q2]O3S2^!#6Z5R!#6Z$SO1O!#6W,S!#6W1BO4O3O2S2_O1S2`!#6Z/!sR$jO3O1S2aO2S2bO2!#`Q,Q2\O2Q1`Q2^Q2b!s?0]!s?&`Q2aQ2_Q1OQ23Q24Q1F!#Ew%!#7c+5fUO1O3f3f0!#]j&!#[U'!#=z+!u%-DO4O3f5!sU1!#_a,2!s-$1!#_c';Q2`eQ2`ef!}>%4Q27f:O6!#J~$k!vJ22g00S_!s;1f0O3!#^v32!#hE'xQ26!#>I;S!vG+!sS&f>!#>I6!w^2Q1x!#>I%2aO!#^z+i2B2NEpB212Bi2C2M!y]%Ci2D2M!v+%Df1f0O2!v-+101!v/%!v+&:i2E2E!s^%E!sREF2E!s~%F!sRC!s+$0!sL+1!sL,126!sL11!sL=i2G1e!uW$G!sQ$3!xK0102!sX$!s'$i2H2N!u?%Hi2I2N!tw%I!tw?2124!#G'$!t+%!s+$!#bq%!s+$!#>|%f1O5!s0$8!s<%o").
Qed.

Section REMOVE_BLOCK.
Variables (X : extras) (st st' : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (k : blk).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hk : In k BL.
Hypothesis NP : x_pend X = None.
Let X' := mkX (x_idle X) (x_zomb X) (Some (bslot k)) (x_orph X) (x_fresh X).
Let BL' := bl_remove (bslot k) BL.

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
      fold P5. fold Q5 in P. clearbody U U' E A F Hh P5 Q5. clear - P MEMk NOTk D N5. tauto.
    - intros s Hs'. cbn in Hs'. inversion Hs'. subst s. rewrite Hs. discriminate.
    - subst BL'. rewrite EBL'. pose proof S5 as ND. rewrite EBL in ND. rewrite !map_app in ND |- *. cbn in ND.
      apply NoDup_app in ND as (A1 & A2 & A3). apply NoDup_cons in A3 as [_ A3].
      apply NoDup_app. split; [exact A1|]. split; [| exact A3]. intros x Hx Hx2. apply (A2 x Hx). right. exact Hx2.
    - intros k' Hk'. apply S6. apply SUB. exact Hk'. }
  assert (ISH' : inv_SH st' BL').
  { eapply (inv_SH_write_T X' st st' BL' LS (inv_M_X X X' st LS eq_refl eq_refl IM) (inv_G_X X X' st LS eq_refl eq_refl IG) IS'); try eassumption.
    - apply (inv_SH_incl st BL). { intros k' H. apply SUB. exact H. } exact ISH.
    -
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

End REMOVE_BLOCK.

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
  ltac2:(KReplay.run1z (kr_t_MI_Pres2 ()) [] "#,;^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p,3INVg006YS10g00U>S11p,1Xp,2stp,1LO3S12Q!sC$VXS13!s?$O1!s8%X2S14!sU-2LSO3S15!sD%YLS16!s@-2S17!s@%ZfS18!s^59!sD%\@S1:!sD/B!tT$;g00]ZS1<!s=-2S1=O2S1>O2S1?O2S1@O2S1AO2S1BO2Q10Q12Q1Bg00_5p,2X'p,3st'p,1Lp,3BL'!tK%5S1Cf!sR&!s[$!u^,AQ!sA%!s800Q15Q1@!sA&!s1%0Q17Q1?!s:&!s1%0Q19Q1>!s:&!s1%0Q1;Q1=!s:&;Q1=g00`LS1Dg002]S1Eg00``S1Fg00a@S1Gg00bWS1HO2S1Ig00c5S1JQ!s>$c!s6$gS1Kg00dES1LQ1Hg00d^S1MO4S1Ng00e7Q1KQ1Lg00eXQ1HQ1Mg00f6O6S1OQ1IO4S1Pg00fTS1QQ1GQ1NQ!s?+Rp,1cg00fmS1S!uz&O6S1Tg00hGS1UQ1IO1S1Vg00?^S1WQ1Vf0O2g0074S1XQ1VQ1Tf0O3S1YQ!sU$Q1Y!t4$HQ!sE$f3g00hiS1ZQ!uU$iKS1[!sG%f1f0O4O2S1\O3!uh%9gS1]g00ikS1^g00kCS1_!uV$Hp,1cO3g00k`S1`g00l=S1ag00mVS1b!u2$f3O2S1cf2!to$nkS1dg00oIS1eg00onS1fO1O1S1gO2S1hQ1`Q1aQ1cg010SS1if2Q1dQ!sK$2O2Q1dg0110S1jQ1j!s=%!sd$kO2S1l!u2$1Q1Xg011Ug0131S1mg014MS1n!zH%Q!u3'f1O3S1oO2g015j!s:/pO2Q1mQ1n!u8$Q1oO2Q1pO2O3S1qpB1000i20!s1$120S1r!s:'11i!s:$1i221m!s1$2!w?04Q!vv%0!}/$16GS1sg016cS1tp,3offO2S1uQ1s!s4%!ur$e!s%7!up&!s$,S1vO2S1wO2S1x!t0$sQ1tp,1nO2S1y!s8'ig017AS1zg017^S1{!tE'!sP'|Q1`g0195S1}Q!x3'2O2S1~O1g01:RS20O2O2S21g01;gS22!~B+kf2f1O4O2!sG%3!v7%!v2%!v,'Ci233BLK!s6$3i242RD!s2$4i252Hs!s2$5f1!zv$F!v]/Q1TQ!zr$f0O2!z]$!sA-!s>$3O2!w$&r!tI7!sV44!sV'!ty:!tr%!tl%!tf&0!t`4\!tY7Q!|`+4f3O4!tfQ!sc,5f4O!ts@g01=I!#7b0f<p,1cf4f3f2O8!z$%>dS24!x:%4!#7M%!y8&!vR%sf3g01@AS25!xc+4O2S26!}/'XQ1G!#4H$1A^S27Q26f3O2O3!sE%0Q!t-'5!t-2!t>$sf4Q!t%-5O2S28!t%3Q27Q28f4!s|%!#7V$!s|'7O2g006?S29!v9$Gg01C<S2:!sE%0f9O3i261bpB0126!tP08O2S2;Q1sf8!tS/9O2S2<!tS8<f8!tS+!w:%!xf%!t=,;!}}'!t2&;!u\%;!t//<O2S2=!t/8=f;!t/'!sk-<!sk%<!sk/=O2S2>!sk8>f<!{n%Cf!sk->!sk%>!sk/?O2S2?!sk7!sH'@O2S2@f?O2O3g00<oS2A!uh$!sI,AO2S2Bf@O!zp%!sl'f0O3i271a!w@$7f0!z|$K!{9$!#6i&6O3Q1aQ!sd%O4S2Cg01DTS2D!#?{0fUfAf6f@f5O8O6!tx/CO3f>fBfAQ1W!|66BfA!#3}%!w]%!#5X$!#5L'|Q1`Q!#4~,BO2S2EO1Q!#4y$Q!#4q/!sr,2!srGCO2S2F!sr:CfB!sr%!wk&!srBFO2!so:FfE!so'!sg?G!sg<GfF!#3P$!tV$!sg<J!sg<JfIO!#3B&!s_6K!s_<KfJO4!tF&!s_6M!s_<NfMO4Q29!ya$!#5w$Ug01F6S2GO1Q1D!z_$GQ1JQ!#Az'2GO4S2HQ!#B6-!s:%IfEg01GOS2J!tG$O1O6Q1ZQ2Gg01HjS2K!yk$GfPO2f!t\$O3i282ai!{?$8Q1CfC!tV+Q!tQ12HQ2IfGQ!t&4Q!s}+R!s},g01JC!#7[1[fHfSf1fRf0fCO:!}//SO2fR!}+$g01K]S2LQ1Xg00>CS2Mg01M4S2Ng01NKS2O!s\+TO2S2PO1fSO2g00>cS2QO3S2RQ1XQ2MQ!sY$OeS2SQ!sM'Q!sH%Tg005hS2UQ1Gf0g0044S2Vg000PS2WQ1Eg004PS2X!#J2$4S2YO3S2ZQ1]!v;>0!v;/g01Q?S2[!sP$O3O1S2\!sb&1GO1g01QaS2]p,1XO1!v_&0O2S2^O3S2_O5i291spB2129Q!#4X'2P!u<$1GQ!vA$!u\%Q!v2-UO2S2`O1fT!uc+a!sO-SQ!sC2bQ2ZQ2\Q2_O5!#55=I!#55%!tM$O4S2cQ!#503hfTfIfSg00=KS2d!{:/!vM8J!yb?U!yb,!z[%!#BV%8O6Q2LQ2RQ2TQ!x-$Q2cQ2YO3!wb@!sK$!t<-!w^-!w[-Q!wV1Q2cO2O3O5g00=eS2e!}#$!v:4J!v:&`fTO2O4!wc>VO2S2fO1fU!wF+g!wc1!sC1h!wc6p,1cfC!u|&aQ2b!u|%!#9:$!zd$i!v$@!sO%!v%9S2j!v+=p,1cO2S2kO3O5!zP$!sM4!s7'!ut9WO2S2lO1fV!uW&!uq1!s@02iQ!tZ0f0Q!tG%i2:1o!v&$:f0!tg$E!tg'mp,2HP!v8&gQ2h!sl4Q2m!sm$S2nO5!vV$E!vV-og01S:S2p!#?M%!t~$qQ1sfW!#?P-XO2O1O2g00:`S2rQ!sI%X!sI/Y!sI%Q2pQ1uQ1wQ2r!s/'pg00<US2s!vA8\O2S2tO1f[!xr+uQ!sR0SQ!sF2vQ2s!u_$sQ2jQ2nO2S2wO2S2xO2O2S2!#;N$]Q10Q2uQ2vO2O1!s91i!s95j!s95n!s92v!s_5v!s_5v!s_5i!sL&S2z!s<1!sO$S2{!s9'j!s9+|O2S2}O2S2~!#@D$!s$'Q2rQ!uX/!vr7]O2S30O1f\!vR'31!vo0!sC22!t~131!u_431!u_431!u_432!s_52!s_52!s_'!uR5p!uL>^O2S33O1f]!u/+4!uL1!sC15!vh$36!tH-4!tn54!tn54!uO55!s_55!s_55!uO9Q2rQ!tU/!uS7_O2S37O1f^!u6+8!tB58!tB58!t{4!v10!sy19!sy59!sy59!u=;!wd?`O2S3:O1f_!t<+;!t<&S3<!t+-;!t?5;!u:A!s|1=!u:5=!sy5=!u:7!wO$<Q!wO@aO2S3>O1f`!t@+?!t,5?!u$A!sf1@!u$5@!sy5@!u$9!w:?bO2S3AO1fa!t:+B!#3q&3C!t&-B!t}A!si1D!t}5D!t}5D!t}5S3E!w$$CQ!w$@cO2S3FO1fb!tA+G!tnA!sS1H!tn5H!tn5H!tn7I!vnAdO2S3JO1fc!t;+K!#78&3L!tk:!sV1M!tk5M!tk5M!tk3S3N!vY$!t3:!to'eO2S3OO1fd!t?+P!t?5P!t?5P!t?5Q!v&7!t9,fO2S3RO1fe!t9+S!~-+T!t%-S!t<5S!t<1S3U!uS$T!uSAgO2S3VO1ff!t@+W!t&5W!t&3X!u>AhO2S3YO1fg!s|+Z!|2+[!t#-Z!t#/S3\!u%$[!u%AiO2S3]O1fh!t'+^!sm1_!tlAjO2S3`O1fi!sg+a!z0+bQ2~!tT$!s/%pQ2zQ2}Q2r!s/'pQ2{Q2|!s8${Q2|g01SWS3c!{C8pO2S3dO1fo!t9+e!#BG2!sF2fQ2xO2S3g!tT$e!s}8qO2S3hO1fp!s]+i!ua8rO2S3jO1fq!sO+kfDg00?CS3l!t&8sO2S3mO1fr!sY+n!t~1!sC1o!#oP%1i2;3H16pB012;i2<2H4!s2$<Q3iQ3kQ2!#f0%S3p!#a@&f1O1Q3pQ3nQ2ifDQ!ta:uO2S3qO1ft!tD+rQ2i!tG'!t@%S3s!t='nQ2i!t=-t!s/'uf0f3O1Q3tf0fMO1Q2r!t>8vO2S3vO1fu!t>+wQ2jfE!to;!ww$xO1fw!sW+yQ2j!to1i2=2H!#Mv$=S3zQ!sz$!tu-{!s/'|f0f6O1Q3{Q3yQ2n!tF=zO2S3}O1fy!tF+~Q2n!tF1!t@%!sq%!t=,40!wK+8O1Q40Q1W!#L-+kO2S41!sq'1pB212=!{Y$r!y~8|O2S42O1f{!tW'43Q2ifG!u01!sW,~O2S44O1f}!sW+5!xA+S46!vS,>2H8!s2$>Q43Q!x;+47!s~8}O2S48O1f|!s~+9Q2jfF!tW:p+01@O2S4:O1f~!sZ+;!x+6?2H9!s2$?Q49Q!wu'Q45!wi6!t-0AO2S4<O1!t:&!t1&=!wo4i2@3H10!s3$@Q45Q!wj'!#L;$!|-%!s1%!vE&>!sa,A3H1!s3%AS4?Q2i!tp+S4@f0fX!yg%2iQ2n!sp,!tP&S4A!yD0AS4BQ2i!tO+S4Cf0fZ!y>%!y-3AS4D!y1&2jQ2n!xc%!s1%!t+&E!tv,B3H1!#Ya$BS4FQ2j!t3-Gg01T3S4HQ2rf@O2!t,$B!t`%!t=,!s<'212Ai2C3H1!sO%C!sE-@!s+$?!s+$>!{g%!{-,!s<'212=i2D2H7!s2$D!sD-<!s2/i2E2H6!s2$E!s8'F3H1!#55$FQ3gQ!#8M/SQ!#7B04IQ2xQ2rQ4I!}|0!#7?04JQ3o!~I=tO2S4KO1fs!sW+!#XM-SQ!sC2M!~c6FQ!t3$!~c+!yt&3nQ!#6:%EQ3uQ4LQ2jfCQ3l!#4Q$!#3T74L!{h,3rQ2nfB!u0;wO2S4NO1fv!tk+O!#4S8DQ3r!{[,!vo0!#74/4PQ2ifA!}%3!#7$04Q!#8q3!s+$>Q4P!#3M'f0f5!#8_&P!#8_2!#3\+yO2S4RO1fx!t++SQ2j!uj3!sW,{O2S4TO1fz!sW+U!vi9?S4VQ4S!}d-W!#79%3{Q4U!vx+49!vR9?Q4UQ!#7s,:!}[9?!}X&4?Q!~m/4BQ!~90!~#'4FQ4GQ!}?%=O2S4X!sl$!}B@!s+$!};+012?!tL,!sH-!s2%!}W2!s22!}A/!}%%F!sx$<Q2xQ3cQ2iQ2w!ty$iQ3nQ4M!#8-$3!x+1!#>q04Y!v\6<!se%!{x34LQ2i!}B%3w!y]9E!{i$t!{i-!#7G%4O!|B;3r!|B-wQ2n!|s&y!{t<w!{t9!|\2ZQ2i!y;&S!{Z<Z!t{,4QQ2j!|M6!#?//4[!zn:Q4Q!#;C,SQ2nf@!tJ$U!u=9@Q4S!#:h2?Q!#:Y+!s+$A!zT%S!#:C-?Q!#:4+S4\!sN'Cf0fU!zm2!#9c$BQ!#9_+!s+$B!{',1O2S4]!zm%S4^!ss%!{-G!zj8!z^5<!sx$FQ2w!z^$j!#BJ$Q2jQ4LQ4Y!#;Z$3wQ4P!#7>6S4_!sN%!zG2S4`!yq$i!{F%4O!zJ:S4a!yt$!#AS'bQ3zQ3|!sX$n!#H#4!#4z1c!z?:S4dQ4O!#=7,e!yR$i!zv%4[!z':S4f!y;$!t\+gQ4VQ4W!sX$n!z7%43!yD:S4hQ4[!tB-i!yJ&@!yJ$S4j!sT-AS4k!yP%T!yP$f0f9!#7l$!yY%A!yY$S4l!sZ-C!yY%W!#5~8CS4m!yk0D!yk$S4n!si-BQ4Gf0f?!si9BS4o!#6E&!z:$8O2S4p!s`%!sL,i2G3H15!s3$G!z>'012C!tZ,!s<'!zN2!zZS!#6:'nQ4_Q4`Q4aQ!y8,dQ4eQ4fQ!wl,hQ4iQ!vw1!vn&@Q!#DW2!vk%V!v$$f0f;!wD%4^!tq-B!u1ef0O!#Pf$F!s0+!s:/C!s0&G!w&+!#M}$F!vo+!s6%!#:]+!s6%C!s+$@!s6+!#:U+!s6%@!s+$>!s6+?!s+$D!s6+!#E0+!s6%D!s+$E!s6+=!s+$<f5O5i2H2H!#Fv$Hi2I2H2!s2$IfDO5i2J2H!vt%Ji2K2H!#Iy$KfHO5i2L1H!s5$LQ1]Q2oO1S4qeQ4qQ1DQ1E!#vn;S4r!#w@+W!s1'f0!$3}%!s@&4rf0O3S4s!s8%Q4s!sD-f1!#w[+i2M1EpB112Mf1Q2G!sk1!#|D$!$>K%4!#|{0!s@$1O2!sr,!sb2!s>+S4tg01TR!sC+!s@&!t/,2O2S4ug01U0!sh6f0O4f1!$4\%!si3uO3!#yC%!s>0!tu+UQ2Gp-0f0Q2rg01ULS4vn10112:000210!s#$i2N1e!wU$Ng01UhS4w!ti&3O2f0O6!~T,0O2S4x!{+$Ki2O3Heq!s3$O!x<,4tO1S4yeQ4yQ!#x]']O2S4zQ1sf]Q25Q33!#x1$rQ!s;%^!s;$7!#xF;Q2sQ3B!s+$DQ!#wC%4{!#_Y,BQ3D!#`m1B!#cU,3CQ3E!#i~&rQ!sa0GQ3H!sa2G!#d84G!#av&3IO!#jn13KQ3MO2O1S4|!sX-K!sk5K!#bc,3LQ3N!ta-!sa-!#Me/!#ez/4}!s{44}!#c`34}!#ap&3QO!#lk=!#ek04~!#ek&50!sr-~!t,5~!#k&,3TQ3U!u=,!sa/!t90!#ed/5!#xR45!#xR5W!uc'3X!u=@!#ej/5!#xu&S53!t,-2!t,5Z!y7/[Q3\!u=-3!u=:!#ex-!sx5^!xa5^!yN+_!u:@!#f8-!#f5&54!so-a!t&5a!ye/b!#kW'!u7$4!u77!#O1+kO2O1fj!vS+!#z445!#z445!#z43!#ha@l!t3$k!t3+6!yw+7!s{-6!t656!t61!uG$7!uGAmO2S58O1fl!t=+!#z-45!#z-1!u5AnO2S5:O1fm!sy+!#yh&S5!#xJ,5;!s|/!t{$<!t{Ao!v7$n!y^2!sd%!#3\'f!xu+=!#l+%!s/&!#l+DQ3cQ3wQ2sQ4P!#k?$5>Q2rQ3wQ4OQ4Q!#O:%cQ4S!#PM7!sK$!#e++5?!#T7'1O1Q5?Q4c!#iQ7!#Us05@!#iE45A!t1'c!#Gq+5B!#i9'Q5@!#Q&'!t$0!#d+/5C!#O,8<Q5@!#O,'!#XT&{f0fO!#j54!#e~05DQ!#ha6!#cg2!#R2:5DQ!#hI4!#Gi2!#O>&!y$6p+01CO2!t;%B!tc+E!#h<>p+01E!sZ'D!sZ+F!#S3:5E!#S3+!su:D!su'C!su+G!#h6BF!sZ'E!vB+!#Sh85G!#Sh+5FQ!#h,AG!s}'F!wA@@Q5F!#T6+4?Q4@!#IL%C!#IL2CS5HQ4C!#Lp%C!#S]3S5I!#Lp$!#[}&!#L^'X!sG%!#LT+!s+$G!s2-!#e|@D!xq,!s<'!s2+<!s24!#f&-!#T505>Q3cQ4Z!#eO&ZQ3yQ4S!#Zq%~Q4[!#T56!sK%!#[S3cQ!}B&EQ5BQ3~!#dM'!{f0!#od/5J!#[K;~!xJ-@Q!#`m&5C!|?<@!w|-3!#d#$!#p-+!s+$>Q47!#cP'Q45!#Z}'4=!tU9>Q45!~\/7!~\'R!#d2;!|}&!z$%A!u^+K!u8,G!z6<K!#c#E@Q!#c#,Q!z>%!y}<HQ2rf:O2!z+M!#ON%!t:&!s<'!s2+>!s24!#bmYfQf0!vb%3~Q4U!#4A$5JQ43!v9'S5Li2P3H17!sj$P!vI%!sU%!#[E25M!y:$!#[E%5C!#4_,S5N!sf-EQ5@!#8t,OQ!z?%!{U$5D!xs-S5P!s]-=Q5J!#hH+5Q!zE&!#9J4!#ut-!xU-S5R!st-DQ5C!#ZW+5S!zH$!#[s&=!u20T!s]-!zK%!u2+UQ!#v|$!yk%K!u20V!s]-?Q4;!u2-W!t1$!#\L%5E!ts0X!s]-@Q4=!ts-Y!#\L$Q!#\E%!sJ%!#bl%9!{|'U!#\B,Q!#\;%!sP%!#\;%<!z_&!#\%/Q!#[z%!sP%!#[z%[!{18B!{1C!#[^w;!s+$!#c@<!zQ%5L!sG$!#5y%S5ZQ!zT'Q!zA&!sA%ES5[Q!z8'Q!y}&!#5L%S5\Q!yt'Q!yJ&!#56%S5]Q!yA'Q!y-&!#4S%S5^Q!x}'Q!xj&!#;i%S5_Q!xa'Q!xN&!#3u%S5`Q5Y!#]V$Q2iQ!#g`%CS5a!#:r+?!#:r5b!wh%V!wh3x!sG%!#:rX!#_wB!vm&!vX%!vC%!v-$!uq%!u\%!uG/!u;%!tz1!#_^,x!tpq!#_^~!#_^~!#_^%;!s6&!#_#$IfJ!s6&J!s+$KfNO!#eU$L!}5&Mi2Q1g!s1$!#7m$4t!#^z,!#]?'!sS&!#[d-112Q00!y9+M!s+$:!sf$!%'V1!s7$2X'!s8&3BL'O3S5cfaQ1GQ!$t//D!s5$IQ1PQ1Rf2Q!%#k,!$z\'!$qL&2!$o#11O2S5dQ1sf1Q25Q1~!$n1$S5e!t+$Gf3Q27Q1~f1!$s@&!#9o'!$u$'!s+$9!te,!$q&&2f1O3Q!sp&!tv3!s}$c!t^%!t~/!$m<03f2O4!$^s$!#;5+!tJ46!v1-!$`0>3!$`0>!ul$f!u^$2O3S5gQ10Q!v9/c!v9'hQ!$vK$2!$c@728O1f3!#A/'!$;v0!sC2j!$^O/2129S5k!ua:8!ug32_Q1]!xr91!vr02[!%,W$5lO3S5mO1S5n!t,-9g002HS5oQ1EQ2YO2S5pQ2WQ2UQ2Wf0!%2|&5qQ!xS+!$lP+0!tO-E!xK-Xf3O1!zH8!z9'g01VDS5rf!#c?$1sQ!s2%Q1vO2!$nt+tg01W[S5s!sN,1iQ1zQ1{Q!sc+!sD,!$ng/1!#U[$0O2S5t!#YU$!}K&!}S'!{6+i2R1k!v,$Rg01Y3!}23f5f4!y|05gQ5hf9f5!$}M$f1f0O6Q5k!$b$V6O2S5uO1f4!y0+v!yM0!sC2w!$gP&7Q5uf4O2S5x!$a'$5y!y&'!{h8Q5x!$g]E!$bg%GQ5x!$gV$!vI$:f0Q!$br/5iQ5j!tX,28f3O2S5z!$i4E5z!$f1;5{Q!$cg0!tY&zO2S5|!$f&$!#iy&lO2S5}Q1sflQ25Q58!$cO%EaS5~!$F}%!$gq%5xO3Q5yO2!s='E!s=1S60O2Q!ss%m!ss$:!#jY0!sw3!$rL,8O2S61!x4$62O3!v1&62!wY%63!tC362O3S64Q63O2S65O2!#k[,!%%'4:O2S66!{M%!tR566!tM%7O3S68!tI'7!tI&9!tI4!sN$:Q69!#`;$!t=$9!t=/;O2S6;!t=$3l!t=42=!t^%<O3S6=!t='<!t=&>O2S6?!t@1!%%,$!s|$@O3S6A!s['@!s[&BO2S6!%':%!t{2<O3Q!s{%D!tX1!sq%EQ!sc%F!sc&6?Q3cQ!s=$Q6CQ6Eg01ZMS6G!t]1!u`'>O2f<O2S6HO3S6I!tf'H!tf&Jf0!$qb%EQ6Bg01ZgS6KQ6IQ!sA/!#@t'=Q6D!tM$A!tM$F!s/$!%&S,Q!t5%LQ!t#2Q6KQ!s<2!sz,O!$LH%!s+$Hf6!}A&I!s+$JfY!s6&K!s+$Lf]O5!y:$!u?$5xQ2VQ2WQ1EQ2Xg007kS6MQ2Wp,1k!#7{%O4S6NO3Q60O2S6OeQ6O!sg,!vI-7O2S6Pf5O2S6QQ6NO3S6R!ws2QO3S6S!vd'Q!vd$O!%>C$DKp-0!s%%i2S1BpB112Si2T1A!s1$Tg00E:S6T!sM+!x@&5~Q!s;'Q5~Q5~O4S6UO4!%FD$F:S6VQ!s\112S!s\2g00Fl!sI+g00GJS6WO4S6XO4S6YO4g00Ghg00HHS6Z!ss6!sj$I;!su%O2S6[Q6UQ6YQ!sT'!sK%Q6[!s+$Xg00Ih!s=%!sF&6Wf0f1O2i2U1y!ws$Ui2V1!#JP$Vg00JJO4O8O8!$Tb0OQ61O1f6!#8G&6\!$U&2!sF2]Q2s!#4,+!wn%^!sZ$!#74>62!#74;6_Q!#74-[!s-%!#79$62O2S6`O3S6aO2S6bO2S6cO2S6d!#3}$!t}%!tc%65Q!sG%eO2S6f!y,$MLS6g!x'7UQ2sg01[AS6hQ6\g00R<S6i!x>+O4!s1+RoO3S6jQ6\O4S6kQ6dQ6fQ!s}=Q6hQ6]Q!ss'Q6jQ6]O4S6lQ6cQ6e!sF$^Q65f0Q6b!s%$!sQ/bO4O6O;O;!#nL+6\Q6]O2O1S6m!s<1^O2S6nO1S6o!s?1_!sU%p!s<1a!s<%q!s<-]!sk&rO1S6s!s?1!sk&t!s<1!sk&u!s<-^!sR$S6vO1S6w!s?1!x#$xO1S6y!s<'_!sk+zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S7!%:s%!uu35O2S74O1S75!s9$!ue$!uU3!sK$6O1S77!s9$!uE$!u505!u5%78O1S79!s?1aO2S7:O1S7;Q!t}$7<O2S7=O2S7>O2S7?O2S7@O2S7AO2S7BO2S7CO2!y7<10Q6VQ6m!xd1mO4Q73Q7C!sC$oQ75g01\2S7DQ6nQ74!suC\Q6k!yl'O;O3Q72Q7B!s\Cp!tS1pO4Q71Q7A!s^Cq!s^1qO4Q70Q7@!sC$sQ77Q7DQ6rQ76!spC]Q6l!u-06~Q7?!s\Ct!tN1tO4Q6}Q7>!s^Cu!s^1uO4Q6|Q7=!sC$wQ79!u-$vQ78!s8$!}['_!s%$!s`/_!}[$3Q6{Q7<!sR$yQ7;!sd$xQ7:!sd0a!s%$!sd/a!sd'z!s%$!sA/z!sA$!~^$!s+-=i2W5lemm!%AF$Wf0!#dE%!#FC36QO2S7EO3S7FQ64!#@E&S!sS26`O3S7G!sE&7F!sr3!#Hw+!#71'7O2S7H!$5I%!#@x'6;f9O2S7IO3S7J!sv%f0Q7G!tl8!%G,$!sp$KO2S7LO3g01\d!sP+1G!s1,U!s4$Gf0!%18$!$4p/1270!$9Q$NQ2mQ7Hf0O6Q68!#AC,7IO3f0Q6=Q!%3L$6@Q1E!u3%f0Q6HO3i2X1c!sk$XQ1WQ1EQ6@O2p!%EU$!$Xs$!#A=&!#YD&!#ZM&0!#`@%Kn2002!te%00010!#NG+!vb-0Q7LO3Q6:!#Rq&012:Q6`!#Lv$!$c2+7LO2!t7&!#BN%Q6S!u5$EQ62!u5$[Q1F!s/$HO2S7MQ1H!s:$EQ1Hf0!%S}%4p,1nO4Q2W!wK0!%3a-E!#Yc$!sF$!#S`2f!#X}?rfq!#X}$Q1!%Pp<uft!%Pp'S7N!s<$]Q1^!%7h+7O3Q1hQ!%YU+q!#V,,!#W@4!%R-?vfu!%Rk,!%G7021!%D,'f6!%VG/7O!t47XQ1Gf5!%9i5j!%9i$3qftO2O4O3!s~,5!tP%Q2LQ4OQ4Z!#AU$f7!#Q\Df7!%;iF!ww%7O2!#\5%7!#S9$Q1]!%6O$f8!#G0$1!t73!$B1+f9!t79!vA$!#D>02FO1f!#vT'7P!#D>2!sF2Q!#D>+27Q2FfAO2S7R!#LP$7S!#DHC7R!#DH;7T!u|5:!u|'Q7RO2O3S7!$9~%!#Zm%]Q10Q7PQ7QO!$2c/7PQ7S!s95T!s95U!s92Q!s_5Q!s_5Q!s_5S!sL5S!sL+!s6%T!s6&!u9'!s$/Q!#M<6DO2fBO2S7V!#N8-Q6MQ2Wf:!#N1+7WO3!#MS'f;Q7V!#V3'7V!#MN'!v}5<!v}+!tC-EO2fC!tc$3i2Y3EQ!%bd$Yi2Z1P!s1$Zi2[2NH!s2$[i2\2NU!s2$\i2]2P!|q%]i2^3SH!%`1$^i2_2E!#^L$_!s+$!%^O/i2`2H!t%%`pB212R!#7M&[Q!#5K0Q62!#5LMQ7K!#5M;Q67!#5N>qfp!#5NDtfs!#48,!#5K2!|/$?f=O2S7X!#5VX7NQ!#4f<Q6@!#4g5i!#4g$4Kfs!#4g4uft!#4g$3wQ4P!y8'X!#_FE7X!#4iKQ7X!}l,XO2S7Y!#4n/!v6$@f>O2S7Z!#4yC!sT$Bf?O2!#5%LEO1f!$t]'7[!#5%3!sF1\!#5%0Ef@O2S7]!#5%%!#RKD7]!#5%<_!v<6]!v<,]!#5&$`!#5&5[Q7\!#3U1[Q7^!s95_!s95`!s92\!s_5\!s_5\!s_5^!sL5^!sL+!s6%_!s6&!#5&@7RQ!#4R/!s7$RO3!#6k$2!#AL-!v9&VO!#jx&Y!s+$Z!s+$[!s+$!#|F$]!s+$!$d?$_!s+$!#^+$!#]x$!#]^$!#3U&,1cf0p,2HPfmflfkf]fPfHfGfFf2f1O!#xU$LO4Q5~Q7FQ6SO2Q6a!#k@/[!#E~,!s-'!$S}&Q!$Sx6!sz$NS7aQ4wQ7L!$Sj'x!#Cx/1]Q6aO1S7beQ7b!v<%!#FO$KO3S7c!tR$!s8%1E!|R$Z!#Ec%XfIQ67!#`i'LQ7c!st$9O1!#I~&9p-0Q7Jp-!$KO02=O1f:!{g&!sC1SQ2>O1f;!sC/!#[0?H!{c;!s~&!v^+mQ7Y!t<+!vt4!xc%ZO2!sI%2pQ2sf4Q2sf3Q2sf6Q2s!wp$!yp&S7d!zR+f4f3O2O1S7e!s:/6!zw0f4f2!sK%f!s:/1!sK13!s\33!s\'g!s:/!s\26!sK'h!s:/1!|4,!u0&!|26Q10!u_0Q2sf5f6O2S7i!ui%0!sQ/!uX0Q7!$O4'!uK10!u:2!sO/!u>0!sO1Q7i!u?%!s800!u=00O!~I;!wW/5f4!v/%j!s:/7!te15!w|'k!s:/!tO$S7l!uF/!s_+!uu%!uc/7!sk%!s7/!u9%7g!tr6!$N6&f6f!%Nl$7!#\O+f6f8!sq16!u<'n!s:/!t>25!s\,!ud%!uE/8!sh'o!s:/!sh%7e!tm4!xz%!{Q$5!xz&7f8O2S7!{t%f!sQ0!u20Q7p!tU+!t}$!zJ/5!sD/!ts%!v~,Q7p!tt%!s802!tr%f!tr3!tK$!tH/7f9!wG3!vy&q!s:/!u~&r!u%-!s_,!sv%!w,/9!sk%!s7/!tr%7j!t\4!xC+8f:!t4%!#c]+f8!~/%S7t!s:/!t'27!s_%!s7/!s\&u!tg$!u@-:!s@'v!s:/!sv%7m!th2!x>%8!x6$!x>&9f:O2S7w!xW$f4!sQ/!tk'!{T$S7x!s:-Q7w!vJ+!u?$!yg/7!sD/!u#%!w,,Q7w!#5%1Q7w!vj'n!vj3!tY$!v]/9!t\'y!s:/!uy&z!u+/;!tQ+x!tu,!sC%;!~X3;!ta&7u!tI2!x9+:!|d%S7!$fB+f:!sm39f<!s73!s\&|!tQ$!u&-<!s@'}!s:/!sv%7x!tR0!w{%:!ws$!w{&;f<O2S7~!x<$!u2$!sQ+!ti'!{2$S8!$dG+f:Q7~!v2+!u=$!yJ/9!sD/!t}%!%`:,7~!#4:1Q7~!vR't!vR1!tY&!vG/;!uc&8!v9-:f=!sw'!ts%!sW/=!}z3=!tM&7|!t30!we+<!uf'!uz-;f>!sk1;!}E&83!s:/!t82>!sK'4!s:/!sK%80!tJ-!w]%<!wU$!w]&=f>O2S85!wv$!u$$!sQ+!tu'!zT$S8!%^K+f<Q8!~\2<!tQ'7!v6$!y8-;!sR-!u<%!vq-Q85!#3=1Q8!#8[&7{O!wi4O2Q!vM/<f?!t%+!tm$8!$d&+f?!|],!s7'!t9%83O!wU6=f@!u8%8!sX,=!|'%S89!s:/!s}2@!sK':!s:/!sK%8!{N02sf>!w:$!wB&?f@O2S8;!w[$!tk$!wB2>!z/%S8!$dT+f>Q8!tO2>!tO'=!uy$!xs-=!sR-!u:1!w;3;!~e2Q8!z8&Q87O!wM8!vE$!tg%!tG%!t%%A!|2,!s7'!t$%89O!w:4?!{U%S8>!sV,?!sg3B!sK'?!s:/!sK%8<O!v|/@!vt$!v|&AfBO2S8!s:$!vA%!v|2!&03$1S8A!s:-Q8@!tM1@!tM'B!ua$!xS-?!sR-!u81!vj3@!~52Q8!yK&Q8=O!v|8!su$!tA%!s{%C!{Q,!s7'!sz%8>!vt3A!uN'!%`b+fD!{D'D!s:/!sy%8A!va-B!vY$!va&CfDO2S8E!vz$f>!va5BfA!s}%F!s:-Q8E!x03!tK&G!uL$!x6-A!sR4A!sR'H!s:/!v]3Ef@!s84!v,&B!vo9!v&-E!u'%!s7/!st%8H!vg1FfB!tZ%I!sR,F!sc&8F!vQ+D!vI$!vQ&EfFO2S8J!vj$!s~$!vQ2DfC!s{%K!s:-Q8J!ta1D!tI'L!uT$!w|-C!sR4C!sR'M!s:/!v?3J!sL%!s80!um&G!vQ9!ul-G!sc&8M!v>/H!uA'NQ!uD%2sfF!u{$!v'&GfHO2S8O!vD$fB!v'5Ff!xm2FQ8O!s82fD!t3%P!u'$!tc-E!sR4E!sR'Q!s:/!un3OfD!s84!uU&L!v$9NQ8QQ2pfEf!#wT&If!$:<&!um%H!ue$!um&IfJO2S8R!v-$!t;$!um2H!&8,%!s7,Q8R!s82!&99$S8S!s:/!u/1fG!s]4G!&9p%!s7-!uc3R!sI2Q8R!sJ&8P!uu7!ul-Jf!#{D&3cf!{I$IQ2sfL!ux$f!y]&S8T!v3&!sH+Q2sfKfLO2S8U!sR%F!v35JfI!uh%V!s:-Q8!#m80fJfH!sL%W!s:/!uk2I!s]4IfH!s73!u|3U!sI2Q8U!sJ&8S!v68JfKfKfFQ3lfMfL!$iq/!$X@$LfKfK!$fR1!$xh$!s=-fMfP!sk%OfQ!sk1S8!$]p$LfMfP!$gB28Y!$xY$!s@-fOfN!sq%QfO!sq3!#a1$LfOfN!sq4[!$mT$!s@-!sh$!sq$SfP!sq3!#ap$LfQfO!sq4]!$me$!s@-fRfV!sq%TfW!vD8RfV!vD3Sf!$qc$fUfT!sZ6<fSf!$q_2fTfSfDQ3lfV!sZ8=fT!sZ5XfUfCQ3lfZfV!u]3!#dC$EfXf!$k_38_fYfUfBQ3lf[!s`3!s+$DS8`fY!s`6afVfV!s`%X!v-3S8!&Ld$>S8cfV!v44S8d!$I3$fYQ2sfX!|h&Zf[O2S8eQ2sfWfUO2S8fO2S8gO2S8hO2S8i!{^,YfXO2S8jO1S8!#Y[,YQ8eO2S8lO1S8!#W@,YfWO2S8nO1S8!#S5,Y!t5%pO1S8!#U/,X!sl&rO1S8!#R`,X!sl%tO1S8u!s=/!sl$vO1S8!$:_,8e!sU%xO1S8y!s>0!sV$zO1S8!&0M%!ug'|O1S8}O2S8~O2S90O2S91O2S92O2S93O2S94O2S95O2S96O2S97Q6GfYQ8hf>O3Q3lQ8kQ96Q8jQ2pfZfYQ2rfZfZf?!$r/%f9!}o$_!{>,9f2O1f\!s7/3!s70!$lL%!tL$8pB!$zJ'L!$/=&2!$cr&!$d`$!$dp+@Q8ke!tc$mQ95Q8l!tc$Q2sf[f\O2S99!tm$Q2sf\f]O2S9:Q3cf]f^Q2rf]f`!u'$1]f_O1fD!u/$[fFf0O1f`f=f1O!$gU-!%YT-!$g[$!t]%@f^f>!ut'7!sk$!uc-7!ut2!uc&!w6$!$mp$E!#ki&!sx-!$gc'!ug5m!ug%oQ94Q8n!wL%X!wL%Yf;!tV'4!tV$Z!tE-!%TD$I!vlAo!t'%qQ93Q8p!t'%V!t'%W!vL&!v/,!sl&S9<!so5q!so%sQ92Q8rQ2pfYQ!wT%YQ!wK2@f2!u&%:!y-$`!vZ,:f4O1f]!s7/5!s71df4!x/%cO1fH!sD$_fJ!x/$dfA!x/&f4!t0&Q4p!u/$H!x>:!%%_-!z;/!xV,!tz_B!tz$2rf;!s@$!sb-;f6!s715f7!u#&!yC$7O2S9!tk%D!yI4!u'C!ya>s!wk%uQ91Q8t!wk$!ya%YfYf?!v\'!}v%_!}v=f9!ur$!s7-?!ua'8!ua$^!s@,3f6!uP/6O2S9!$pl$!s+%I!uJ@!zv<u!u@%wQ90Q8v!u@%!zv$YfW!u@`!yw%!t~+4O2S9?!trYw!tr%yQ8~Q8xQ2pQ99!w5$Q99fY!{y0<!u$'5!u$$[!t^,b!z?$1]faO1fF!u5$]fH!{W$b!u_,!{W+!vz&!{W;!w:/B!{K+!tL=!{e+!vW%!xF-!%/}$!|#$5!w&0!vW&5O2S9!$vQ$!zu%!{%/!tU71!zu=y!vg%{Q8}Q8z!vg&V!vg&W!vg0a!uA'!s/%1]f`O1fE!#7:$fG!vV$af>!#88&!xI&!vG/;!vM-!vA,!s~+!w9+8!sz$!~M-8!wc%!v#,!#:z%!uo/G!uiK{eQ8|Q2pfX!{=%XfWf;!x\0!#8:,!y;&2rQ!#9X%>S9A!w%-!z`<}eO4!s$5!wi-!#4+-!{f5H!s2-I!s2-K!s2-J!s2'012CQ8T!#M8'M!#Ox$HO2O2S9BQ!#M1$K!#M6&Q2sfLfMO2S9C!sP%G!#M14K!&`\$S9!#U^,KQ9C!#LA0K!#MW%9E!s:/!#Px1J!s]-!#N$/!sO2Q9C!su%!s80!sJ&!sX$!tx%1!#M19LfLfGQ3lfNfM!#GE5CfLfL!xG+!xM&MQ!#L_%JQ8Y!s_$EQ3lfPfN!sh6KfNf!%q/2fOfM!#Iy$Q!sZ8IfO!sZ7S!#Iy$Q!#JU7HfO!#JU4!#ME$!s=,fQfQ!sk%SfR!sk%S9F!#IM'9!%%X$HfQfQ!sq2S9H!#MH%!s@,!sk$!st$Uf!%JU%S9I!st,!$M#$HfSfR!st4K!%4#$!s@-fXQ!#L9%HQ8_Q8`Q8aQ8cQ!#Jk$8iQ97Q6KfYQ8hQ6GfXQ8gf=O3!#G;A1!#6?00fA!}j%@!#>~2@!#>~2@!#>~1!#3F&K!|V-!#6O$C!s2'!#GHL!#G?&!#Bi6!#;E-0fB!t~%A!tm$a!s@,A!#=p2Af6!s71ef5!#6q$dO1fI!#@q$fKf0O1fe!#:I5!#Bz%!#3c$!#:I4I!us4F!us-!#C$1!u9k@!#:t&<!s@$!sb-<!zJ$!s7-5f8!#6r%!#C/-!#5i$<!u8N!#IpZ!z%of=!un'9!un$!#Ah,3!#Ep&!#C</=!uW:!z^H!#K:?!uMp!zP%!#=~+!u#Z!#LJM!#Po?:f!#PoL;!#PoL!#>3%!z9/!#J&b8!#PeB=!vPA!#Hm<Q!#PK6!#GPM9f!#GPW<f!#GP9!#4,:!{N/!#D5+!tL==!#GPU!#GF%<!x,4!tK7!#GF~!#GF2!#E@&!#GFU!w/+!#GFK!uo/!#GF_8f!#GF9Q!#G4%!zsB!#G4I!t~%E!s2-=!u>4!s2%!#3u4!%C$$LQ9BQ3cfNQ2s!#lM$S9L!#G#%L!#G+&Q2sfMfNO2S9M!sN%H!#G#4L!'#|$S9N!s:-Q9M!#FZ0Lf!#up1L!#ld2K!sZ-!#Gs/!#lj29M!sr2Q9M!sJ&8W!#Fq7NfMfMfH!#l7$!#ES6LfM!#ES4NfQ!#GM$P!#Df&!sZ0JfN!#D`3fOQ!#l;%KQ8[fPfN!#GM$R!#lb2!s+$IfP!#l_3fPfT!#GM$RfU!#Fq7PfT!sZ3QQ!#FD%<Q9HfRfQ!#i:$T!u-8=fR!u-5VfSfA!#in$!#H76EfV!#H768!#H70XfT!sk%Z!u13S9!%{a$EfX!u44S9P!%\%$!s@-fVQ!#k5%E!#G28KfXQ8gQ6GQ8eQ8fQ6KfZf[f<O3!s$%!#GF=>!#=t2>f!#Z@1!#>,'?!#=t2?!#=t2!s7%c!sb/E!sb%@!#C32@!vM$!s7-8!&4?&!#CD%!#R;-I!}y:!#R/1!#HQi?!#F>2?!#@v2!#FO'@!#F>2@!#HQ?0fF!s^%J!v,%fLf0O1ff!#XM'!#:d$!#HZ,>S9Q!s/$!#8?-!uy%G!v,F!#@L+!uKo!#@n&!tDC!#GoZ!zRp;!#GoE!#>4$!#97$D!vuF!#GoX!uMp!#Go+8!u#_!#GoM;!t|<<!t|3<!t|3!#m;/!~s+!#QH2!#rM'!{Z6!~m%!#m;4!#O#$H!s2'!{T&!tz^!{C'!t,=!#I9Z:!xn$!#E^/@!tc%;!#i{2;!#i{2:!#l=D!{+6!vG/@!u@-!#l3X!u6_!#l3'!zm&!thT!#KWM7!#KWH0fC!sM%G!t{$^fI!zE$c!#fT+!#73'!#:1%!#EJ$!zT/!w3%G!s2-!w?%!#HU+!t[<!#Nv&!sW1!#Jr~!#8/'!#NI2!#Rd'9@!uX4!uR%!#K%@!%ed,0!#JDU6!#JD:!#jd3!w%/!#JSV!sf%>!sr4!#jm4!#JM:!#jU&9LQ3cfKfJ!#JC%M!#JH&Q2sfNfOO2S9RQ2s!#ia%!#JC1MfL!#Id0MQ9!$:}1M!'Kd%!s7-!#i[0fL!sZ-!#K4/!#j+3R!sr2Q9R!sJ&9E!#J@7KfNfNfI!#Id$!#Hz6CfN!#Hz4OfR!#Jt$QfS!#J@7O!#g+3!t,$G!#IV$P!#jY7P!$6x3fQQ!$7>%IQ8]fQfU!#Jt$S!$4L7HfQ!$4I3fRfR!#Jt$T!tx8<fR!tx5SQ!#iD%=Q9KfWfT!#Jt$Y!#K^7EfW!#K^4XQ!#In%DQ9PfUfU!#J=$W!u-'S9S!sk0>fU!$6T49T!#J=%!s@,!#J/=K!#J/&GfWfUf;!#J/E=!#@42=!#<:2=!#8<2!#<K'>!#>62>!#J/2>!$&F2!#>K'?!#J/<!#Ys-!#U&:J!}a4!#ay$!%pP$!#3,2>!#J/O>!#Gb2>!#Gb2>!#?<2!#6j'?!#kZO!#^S;@S9U!s/$!#k]:!uv;!up%>f^!u<q!#Al$!x67=!#OP26!#k]'!#9T$!#H/-E!u8N!#BU:>!#JlA!{7o!#=K&!z+T!#J7?!}%p!#J7+;!v{F!u#<!#J7M:!t|3:!t|<;!#J7?!$8L2!#c{+!{b;!~r;!{\,!tk_!#FD$!#Jd/D!sQ%<!#4u26!#PZ1!&#O4!tyC!{E>!#Jt?9!#Hd29!#Ft2!#Hu':!#Hd1!{4'!tc5!y,<!#J??!tY^!#J?,;!vM@!th<!#J?M!#rq?7!#FS1!z35!#=4&^f7!sZ$!uV78!#6k1!w1'!&,{$E!sn01!xh=!#m^s!#kX&!#m^H>!#m^-!sa$!|G89!#m^9!#M--G!uiK!#J@6!$F52!xs<!#Ir=!&@A-!#IlR!#m;%fJf5!vf$OfR!yY'QO1!#L/$fMfQfQfLQ!$/t'!tn%A!#hS$UfK!#EG$!#E{0!sJ%JfR!#E{4SfRfJQ!$/t'!sP%KQ9KfTfR!#Hk$V!#F=1!sJ%IfT!#F=4TfX!#Hk$VfY!sZ6HfT!|;$!sZ0UfUfGQ!#El'!sP%<Q9TfVfU!$X7$X!uF8=fV!uF5ZfW!#Hw$\fX!sZ6EfZfW!sZ3[fW!#Hw$]!sZ8Df[!sZ5XfX!sZ%Z!u`8>fX!u`4Q!$Vj$[Q2sfZQ2sQ9:Q2s!$Ui%9VO2S9!s0$X!#O'-[fZO2S9YO1S9Z!s=-Q9:O2S9[O1S9\!sU/YO2S9]O1S9^!s=/!t$$_O1S9`!s=,Z!sl&aO1S9b!s>-!sl%cO1S9!%5X,Z!sl%eO1S9!%4]+Q9:!sU%gO1S9h!s>0!sV$iO1S9jQ8oO2S9kO2S9lO2S9mO2S9nO2S9!s?$pO2S9qO2S9rO2Q6Kf[Q9XQ6KfZQ9WQ6GQ9:Q9VQ6Gf\f]!#n309ZQ9rQ9YQ2pf\f[Q2rf\f\!#Fe$!#_k02!$1S2!#}J1!#`F$!#\k/!#<z%=f5O1fe!s@,=f6O1fb!s7/7!s710fH!#5&&9!#=M/<!~q:K!~w:!#67$!#W1$!#sz$F!#W1,9Ze!u{$\Q9qQ9[!u{$Q2sf]f^O2S9s!v,$Q2sf^f_O2S9tQ3cf_f`Q2rf_!#D3%!uh-!#D3$!uN0!#@-1!v%%!#@?/E!#67/!u8;!u2%@f`!tDpfDf!$6{/!#On,!$6{$!#s0/I!sQ%7!wY2!#ZF4?!wYF!uG'!#B4&!wc6\!wc%^Q9pQ9]!z`%Z!z`%[!z`q8!#MC4!#rf%4!#De'!$>X->!uWF!z2<^!uM%`Q9oQ9_!uM%X!uM%Y!uMqg!#K0&!#@j%!u#Z`!u#%bQ9nQ9aQ2pf[Q!|&%[Q!{y29!t|3!$1Q39!t|;!{h'!~:5!{b,!t,^fCf!$[a/!|>-;!#4=2!#4+'7!#Rx1!{Q;<!u0B!{K>b!v{%dQ9mQ9c!v{$!{K%[f[!#CX%!zV-!$2@C!#jS+7!#M24!~S&4!#nO'!$g0->!u@@!y3<d!u6%fQ9lQ9e!u6%!{4$[fY!u6`f!#K6&!z{&!thTf!th%hQ9kQ9gQ2pQ9s!vy$Q9sf[!zu04!#G`4B!zS0!v;%F!zG+!sW<fAf!#[^$!zY&!#3Z/!$:3/!{+-0fG!y}0!yw%!yq%!y}/F!tZ61!yq=h!uw%jQ8oQ9i!uw&!#N/$s!#N/$!uw+c!#Mj1!u`,!s@'f@!#K,+!#T_1!x2%!#:s6!#L2%!|?5;!u:Kje!#[v43f1!$F-9d!wC&!yJ'!#Jq-!y>;8o!$Z0Z!#KS:!#6M$!#PW$!ue%!#Ke&!~f'C!%ZC+!s:-E!s0&!&VB&M!tr'!s+$!&VBB!&V2+!&VB$!&VR+E!s+$<!s6+!&VR$H!s6+!$DL$I!s6+!&Vb$K!s6+!%{K+!s6%!&=b&;O5i2a2Q!&O~$ai2b2P!s2%bi2c2Hh!s2$ci2d1!zx%d!s+$T!s+$Mi2e1!#[|$ei2f3NU'!s3$fi2g2N!sm%gi2h1!wD%hO2!&Ka26PO1f5!%]-%!%]H/!s@16RQ1!%]H?Q!+3nG!%]/%7EO3O5e!tc$Y!s+$Z!&K025z!%qS-!&Xg%4S9uO3Q!&JZ1]p,2X'O1Q!&JV$eQ5z!tj$LQ5vQ!&M[&f0Q!sb$!+:+/!sb-2^O3S9vO!&TN%!tj%Zi2i3Hi!%d`$ii2j2H!$9X$ji2k2!s>&ki2l3a!s3&li2m2m!s2%m!s+$6Q1GQ9vQ5m!%d#6!%cN$5ff1!%cN75nei2n3Hs'!s7$!&gg$9!+=?$00S9wQ1E!#uI$!&U,$6MQ1Ef1f0!+KH']g00;=S9xQ1EQ!sV&g00;RS9y!s3$f2f1O5O1!sh%!%aC$S9z!~t%!#Mc%!sd0Q!s_'1f0!s_-!+Cm$!tU/2f1O3!&T#&S9{Q9z!sF03f2!sF,g00;n!u3+f0n2001!&+?%20!';t&o1!&k4$!+5a$V!td0{pB1!s@$112V!&-m$Q2YQ3l!u8<!sI&O5S9|O1S9}Q5pQ9|f?!sO+1EQ10!uu:0f1!+6L&f1f!&]R'S9!%ke$E!sG$3!vZ<2O5S:!#TH&:0!sZ&2f3!so'g00@8!v0,1!v07!u}%!v1%!u'/9~!u}%!v1%f0Q2Yp,1cf1O3!yv%!#V'%LQ9}ef2O4!s>&L!wg'NO2e!&[c/!&bw$Q!%rS%Wp,1k!uU$!sG%1!%{|%!&\%P4O!&\%@Q5rf4!&[|,!sV$!&[|0Q5s!sI,!&[w-4!&[w&!s/&!&[^;f0!uH-2O3Q2A!s4&!uv$!uFO2!uFF2!uF-2!uF92!uF72!uF'2!uFBi2p2k!#35$pQ2d!u5Mp,1k!u71S:1!u:7!sO%!u<'!s]'!u>$S:!uA0!sP'S:3!uF2!sj+!sK/4!uM<fiQ!+H$+!u8':1!%~y2jf0!&#F&0Q!tY%!tH%:4!&ai%3`O!+QI&!t6/fhQ!&=b%!+bj+!s},ifhO4O2S:5!&522!+RT,3]!t$&S:6O2S:7O2S:8O2fg!t%$xQ:8fS!s1$yQ:7fOfK!#AZ$!uF0!t0'!u22:!%V5'eO4O4f3!#A1/1!};&2!};&f!sG%2i2q3H!xy&qf0O!#3H+102110!s3&!sn%!yG%O9i2r2S!t&%ri2s2S!#@=$si2t2S!%xS$ti2u2S!%xe$ui2v2S!vd%vi2w2S!#3_$w!&d_0i2x8is_validi2y8is_totali2z7is_parti2{!s1$endi2|8is_nodupi2}9is_blocksn30!#5Z+6112x12y12z12{12|12}Q5cg01]A!+Vj&2BL!~6$ZfYg01^a!&q2,!sG-2LSfnfffbfafZfOfYQ!+O,EP!&m{>[!+O,38f7O4fJ!+R1$!%yo$G!t+3F!&,D$O2!t4,0!#B58!s{$7f1!&-%5O!&-%$!&3>&ZO2fYO2O4fHO6Q2WQ5q!tE$EQ2X!#pQ$!sh4Q!sh%2tf[O2O4S:9O3S::f5Q!+Oq:R!sX%30f\O2S:;O4S:<!vL$!#;O$!&'|$:!#GZ$X!%|k$!#6/'EQ!s?'g00CP!#Cz,2BLf2f1O6Q:!&y]$,1cfKO!'4[&MQ1]Q::O!'SH%q!{%%p,2CEp,2TKQ!&A$4PO3!+t7&!v>&[O2S:>fZO2Q1gO!&mp$aQ:>Q1ifZ!+tP0k!xC$4O1fYf\f[!+c68\f[!&@l$f1!vM&:9!tW60!tW%:;!tD/30Q1if\!tD52!#lL'X!+Rh%JO6O5i2~2H!um%~!s+$0p,3DOMp,3TKSOE!tO$P!#7x+!s3$!#8K>f0!&6r4[fZ!&wA&012QfX!sv$3st'O1g01`D!|^1CEO3O6f;O8Q1<!s<'3BL'O2S:?Q3lQ11!+~}1!#6S%3!s|'!s4$4!sK0!,$e$:!+~Z$6!s</2S:!%`=$8!sW7!%^o$:!sA0!&|Q%:CQ:?O2S:DO2S:EO2S:FO2S:GO2g01a_!&rx/!tx&!uV$g01c<!#3O%!sH+1L!&0<&K!v5$dX!&;9$O2S:HfwO6O6!ur$!u[,:Gg01f1!v\3fsO4Q3lQ:@Q:Fg01gN!tW52LS!tX'hk!tX32LSQ1WQ9wQ1!+_V$jG!tY'!s>1k`!s>'foO7!tn%:AQ:Eg01m9!t?8fkO5!sM$BQ:Dg01nV!tk?203!tk:!#Lt%g021O!tk+:Hfg!tV+CQ:?g022i!t/5!,,B%CEf1O6!}G$!s$+i304ISH'pB2130i313IS!s3%!&O7$[!s+$\!s+$]!s+5i323Hm'pB013!#:q$8f1f0O2!#HI/112V!#;}&^i334Hfit!sZ$3!sT7!#Hw,Li342Hn!sR$4!sRE54Hoff!sT$5!sT?212!+,H$!&6n$_i362Hi!s^$6!t4E72Hm!sR$7i382b!s2%!unCL!t^E!&8H7!#4s$!#>S$2i391pi3:1z!sn$13901!t6%713:!tV$9!$#g$!#Bv&5lO!&D%05l!&R=$:I!+|o>:I!+~E84HQ1Cg024F!'0b0f6p,1c!&:7$2O7!#DS%!uD0!&9O&1021!u0%f0p,2RD!z^$K!#Me%!#VK$:i3;3ISH!uH$;i3<2IS!s2$<!wdE=2IG!sR$=!sRE>2IL!sR$>!sRE?2IM!sR$?!sRE@2IA!sR$@!sREA2IR!sR$A!y8B1o").
Qed.
End ADD_BLOCK.
