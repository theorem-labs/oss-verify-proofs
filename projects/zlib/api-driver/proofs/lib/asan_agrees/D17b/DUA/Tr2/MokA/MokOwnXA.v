(*                    (         piece (B), part 3, the owned blocks' allocator caps; DEV r0): [OWNX X st], the part of
   J3's OwnA.OWN_A that reads the allocator state only (qshape, achunk_wf, alloc_capA, the a_nres bound, the owned
   class bytes; O2-O6) at MokReqA / MokRoomA's caps, plus [secms] (a held large chunk's map is sec_map_size of its
   request) and the owned large map bytes under SEC_LIVE. MokRulesA's OWNA_A carries it (               item 3);
   owna_push / owna_pop keep it by the two lemmas below, from the call's result facts (apost's amalloc_post, fpost's
   afree_xpost), as J3's AMallocOwn.amallocD_STOT / AFreeOwn.afreeD_STOT do. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import STree AsanCtrl AsanCtrlProps AsanCtrlSt AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import OwnA J3CapSites AMallocOwn AFreeOwn.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA MokReqA MokRoomA.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_MokOwnXA () := KReplay.lz_vm "##i`I99OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4Spec8AsanCtrl6astate00I47Corelib7Numbers7BinNums1Z00C!t6Z9AsanQTotM5akeep!t4,4Init5Logic3and!t1]=!uA'Props7addr_ok!sti3awfC!w%_QTot4qinv!sleacap!wMe6nfresh!soV3DUA4OwnA:alloc_capAC<!t^UD17b3DUA3Tr24MokA8MokRoomA;ALLOC_CAP_AC56Stdlib6ZArith6BinInt1Z2leK!zi?2!sD=8positive03!sKG1!wzeheldK!{Y19Datatypes4list01!}yfchunk00!v6@1!wrq3H_AC!u0e_nres!snhsec!snd<a_qloc_byt!tdf=a_qglob!su%!#5P72eq00!{Q<6modulo!tWd;a_ptr_array!ssd2PG!#6Zh6cls_!#6]aCtrl9max_count!sqd7get_cl!xie@c_allocated_user!ycec_mapp!suk;c_num_freed!ssdC!tj+free!y~j7c!xCj:K_USER_MAP!wLeK_FREEAR!su$!~1,5Lists7ListDef6Forall!#@a\!t>$QTot8chunk_okC!#9;:3app!w2e!#98$s!t~d5nsec!sme7cls_!#@}]!wv,size_of_class!#6g;3mul!sC=add!#>mF2!t|d4UWIN!zbqX!wRdB!va0_ge32!vI=eqb!u6gBATCH_CLASSI!#At;bool!#<'>of_nat!|G<6lengthC4!sf&!}y%4List6filt!#6ca!{t$cprim!#Cfebatch!#3Ua!sp%_qlo!#A^d7!#@h%!wC34Znat5Nat2Z9is_nonneg!w$+9micromega9SatDivModCZ_mod!sP&!sW'!xA;7div_modC!#PS7not!zW=div!sC<=mod_pos_bound!#K?=t!siAneg!si25!ud$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!ub74Tru!#KfX3Lib9LiaTuning9zify_doneK!#Et:1!}7<:comparison!}=>7!sL%e!#LtA2I!y<5:ZM!s1';!s|%!uZ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N!wA=!vR%!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF3!sJF4K!ulL!te77EnvRing5PExpr!zzF3Op205K!v?A1!sF<6option!t7K!u%F!w3G7!smE3!sIE5!u&I3!ys<8B!t_&!sH6!}H-CZ!sT$Checker_soun!#Zp=bool01!sxA=!sx0!sR6!|x&4f!{c5!#7>$5False!#6s=Bdiv_le_lower!#:2%!so78eq_ind_r!sp<Dmul_le_mono!#=<&!sT=8mul_comm!wcD!#6K%5!sOK7".
Open Scope Z_scope.

(** a held large chunk's map is its request's sec_map_size *)
Definition secms (st : astate) : Prop :=
  Forall (fun ch => match ch with CSec _ ms m => ms = sec_map_size m | CPrim _ _ => True end) (achunks st).

Definition OWNX (X : list (aptr * Z)) (st : astate) : Prop :=
  qshape st /\ Forall achunk_wf (achunks st) /\ alloc_capA MokRoomA.ALLOC_CAP_A st
  /\ a_nres st <= CNT_CAP_A + QSEC + K_CHUNKS_BLOCK /\ prim_sizesA X <= PRIM_CAP_A
  /\ secms st /\ MokReqA.lsecA X <= MokReqA.SEC_LIVE.

Lemma Forall_incl_A : forall {T} (P : T -> Prop) l l', Forall P l -> incl l' l -> Forall P l'.
Proof. intros T P l l' H Hi. rewrite List.Forall_forall in *. intros x Hx. exact (H x (Hi x Hx)). Qed.

(** malloc: the new block joins X; the result facts are amalloc_post's *)
Lemma ownx_push : forall AV ATOP X st (r : astate * option aptr) n p,
  akeep st -> OWNX X st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) X) ->
  (forall q m, In (q, m) X -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  MokReqA.REQOK_A X n -> amalloc_post AV ATOP st n r -> snd r = Some p ->
  OWNX ((p, n) :: X) (fst r).
Proof.
  intros AV ATOP X st [st' r] n p HK (S1 & S2 & S3 & S4 & S5 & S6 & S7) HO HI HR HP Ep. cbn [fst snd] in *. subst r.
  destruct HR as (R1 & R2 & R3 & R4).
  destruct HP as (K1 & CV1 & NR1 & QL1 & QLB1 & QG1 & QGB1 & SR & NX & ch & LV & SZ & HCp & HCs).
  cbn [fst snd] in *. injection SR as ->.
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  assert (FR : (a_live st) !! (a_next st) = None).
  { destruct ((a_live st) !! (a_next st)) eqn:E; [|reflexivity]. apply Hfr in E. lia. }
  assert (WCH : achunk_wf ch).
  { split; [rewrite SZ; lia|]. destruct (is_primary n) eqn:Hp.
    - rewrite (HCp eq_refl). split; [exact Hp| reflexivity].
    - destruct (HCs eq_refl) as (mb & -> & _). exact (MokReqA.sec_big_A n ltac:(lia) Hp). }
  assert (MCH : match ch with CSec _ ms m => ms = sec_map_size m | CPrim _ _ => True end).
  { destruct (is_primary n) eqn:Hp.
    - rewrite (HCp eq_refl). exact I.
    - destruct (HCs eq_refl) as (mb & -> & _). reflexivity. }
  pose proof (achunks_insert st st' (a_next st) ch FR LV QL1 QG1) as PA.
  assert (HPX : forall x, In x X -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (HI q m Hx) as (chq & Lq & Sq). apply prim_bytes_le_any.
    destruct (live_wf _ _ _ S2 Lq) as (Wq & _). lia. }
  split; [exact (qshape_queues st st' QL1 QG1 S1)|].
  split; [eapply Permutation_Forall; [apply Permutation_sym; exact PA| constructor; [exact WCH| exact S2]]|].
  split; [exact (alloc_cap_step PRIM_CAP_A MokRoomA.ALLOC_CAP_A CNT_CAP_A st st' X caps_ok_A HK S1 S2 S3 HO HPX S5 CV1)|].
  split.
  { (* a_nsec counts the live and the queued secondaries: at most |X| + 4177 *)
    destruct Hcap as (_ & A2 & _). rewrite app_nil_r in A2. unfold achunks in A2. rewrite nsecs_app in A2.
    pose proof S2 as W. unfold achunks in W. apply Forall_app in W as [_ WQ].
    destruct (qmem_state st 1 Hq S1 WQ) as [_ QS].
    pose proof (nsecs_le_len (map snd (map_to_list (a_live st)))) as NL. rewrite length_map in NL.
    assert (LX : (length (map_to_list (a_live st)) <= length X)%nat).
    { rewrite <- (length_map fst (map_to_list (a_live st))), <- (length_map fst X).
      apply List.NoDup_incl_length; [apply NoDup_ListNoDup; apply NoDup_fst_map_to_list|].
      intros k Hk. apply in_map_iff in Hk as ([k' v] & Ek & Hk). cbn [fst] in Ek. subst k'.
      apply in_map_iff. exists (k, chunk_size v). split; [reflexivity|]. apply HO.
      apply elem_of_map_to_list. apply list_elem_of_In. exact Hk. }
    assert (QQ : nsecs (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= 4177) by (unfold Q_CACHE, Q_MAX in QS; lia).
    assert (NS : a_nsec st + K_CHUNKS_BLOCK <= CNT_CAP_A + QSEC + K_CHUNKS_BLOCK) by (unfold QSEC; lia).
    eapply Z.le_trans; [exact NR1|]. apply Z.max_lub; [exact S4| exact NS]. }
  split; [change (prim_sizesA ((a_next st, n) :: X)) with (prim_bytes n + prim_sizesA X); lia|].
  split; [eapply Permutation_Forall; [apply Permutation_sym; exact PA| constructor; [exact MCH| exact S6]]|].
  change (MokReqA.lsecA ((a_next st, n) :: X)) with (MokReqA.lsec1 n + MokReqA.lsecA X). lia.
Qed.

(** free: the block leaves X; the result facts are afree_xpost's (AsanQTot.afree_total_x's post) *)
Lemma ownx_pop : forall X st st' p n,
  akeep st -> OWNX ((p, n) :: X) st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) ((p, n) :: X)) ->
  (forall q m, In (q, m) ((p, n) :: X) -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  Forall (fun b => snd b <= Q_MAX) ((p, n) :: X) ->
  incl (achunks st') (achunks st) -> a_qloc st' = a_qloc (afree_qs st p) -> a_qglob st' = a_qglob (afree_qs st p) ->
  (forall c, 1 <= c <= 31 -> carve_ok (size_of_class c) (get_cls st c) (get_cls st' c)) -> a_nres st' = a_nres st ->
  OWNX X st'.
Proof.
  intros X st st' p n HK (S1 & S2 & S3 & S4 & S5 & S6 & S7) HO HI HQ Hinc QL QG CV NR.
  assert (HPX : forall x, In x ((p, n) :: X) -> 0 <= prim_bytes (snd x)).
  { intros [q m] Hx. cbn [snd]. destruct (HI q m Hx) as (chq & Lq & Sq). apply prim_bytes_le_any.
    destruct (live_wf _ _ _ S2 Lq) as (Wq & _). lia. }
  assert (Hn : 1 <= n <= Q_MAX).
  { destruct (HI p n (or_introl eq_refl)) as (chq & Lq & Sq). destruct (live_wf _ _ _ S2 Lq) as (Wq & _).
    inversion HQ as [|x l Hx _]; subst. cbn [snd] in Hx. lia. }
  pose proof (HPX (p, n) (or_introl eq_refl)) as Pn. cbn [snd] in Pn.
  pose proof (MokReqA.lsec1_le n ltac:(unfold Q_MAX in Hn; lia)) as Ln.
  split; [exact (qshape_queues (afree_qs st p) st' QL QG (qshape_afree_qs st p S1))|].
  split; [exact (Forall_incl_A _ _ _ S2 Hinc)|].
  split; [exact (alloc_cap_step PRIM_CAP_A MokRoomA.ALLOC_CAP_A CNT_CAP_A st st' ((p, n) :: X) caps_ok_A HK S1 S2 S3
                   HO HPX S5 CV)|].
  split; [rewrite NR; exact S4|].
  split; [change (prim_sizesA ((p, n) :: X)) with (prim_bytes n + prim_sizesA X) in S5; lia|].
  split; [exact (Forall_incl_A _ _ _ S6 Hinc)|].
  change (MokReqA.lsecA ((p, n) :: X)) with (MokReqA.lsec1 n + MokReqA.lsecA X) in S7. lia.
Qed.

(** the start: nothing owned, nothing carved *)
Lemma ownx_init : forall sb pa, OWNX [] (ainit sb pa).
Proof.
  intros sb pa. unfold OWNX.
  split; [unfold qshape; cbn [ainit a_qloc a_qglob app]; constructor|].
  split; [unfold achunks; cbn [ainit a_live a_qloc a_qglob]; rewrite map_to_list_empty; cbn; constructor|].
  split; [intros c Hc; unfold get_cls; cbn [ainit a_cls]; rewrite lookup_empty; cbn; unfold MokRoomA.ALLOC_CAP_A,
          UWIN, K_USER_MAP; lia|].
  split; [cbn [ainit a_nres]; unfold CNT_CAP_A, QSEC, K_CHUNKS_BLOCK; lia|].
  split; [cbn; unfold PRIM_CAP_A; lia|].
  split; [unfold secms, achunks; cbn [ainit a_live a_qloc a_qglob]; rewrite map_to_list_empty; cbn; constructor|].
  cbn. unfold MokReqA.SEC_LIVE. lia.
Qed.

(* ================================================================================================================= *)
(** ** The room ties at OWNX: what HPRE / HFPRE read *)
(* ================================================================================================================= *)
(** the class a request carves from holds at most H_A chunks: acap's exact count under alloc_capA *)
Lemma held_le_H : forall st c, akeep st -> alloc_capA MokRoomA.ALLOC_CAP_A st -> 1 <= c <= 31 ->
  held st [] 0 c <= MokRoomA.H_A c.
Proof.
  ltac2:(KReplay.run1z (kr_t_MokOwnXA ()) [] "#&V?p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001:S1!s-$Xf1O1g002`S11g003;S12f2O1Q!s5$4IS13!s5,5SS14!s5,6YS15f2!sg$7_S16f2O1O2O2O2g008hS17g009oS18f3O2!s[%;IS19g00;eS1:g00<CS1;O1!sG%9f3Q!s<%hS1<Q!s%,;O1O1S1=O1S1>!s2%?O2!sY$g00=MS1@f5g00>SS1Ag00?3S1B!tg$@=S1Cf4O4g00@[S1Df4O1O2pB1000!s+%f0Q12f4!uM$Q13f5!s0&4!s0+5!s0%6f5!uW'!sQ&6!sQ+!s0'5!s0%6f6!sQ%Q17Q18f7!sY&9Q1:!uE$!s8%9f7Q!u@+Q1@f9Q1AQ1BO1Q1Cf8O4Q1Df8!u#73f8!tJ+9!tJ+!s0$6f9!tJ'!sE$:!sE+!s0$6f:O1!tg+;!tg4!s8$9f;!tg1=!tg/<!tg%<!tg74f<!t>+=!t>%=!t>%!s9$>!s9%!s,$!tO$?!tO4!s8$9f?!tO1A!tO/@!tO%@!tO75f@!t2%A!t2+B!t24!s8$9fB!t2+!sD%Cg00AmS1EfD!u&+!s=&C5S1F!s=5D=S1G!s=5EKS1H!s=+g00FZS1IQ!}+$G4S1Jg00GTS1KfD!ze$HaS1LO2Q1CO3Q10!t|20!t|%0!t|&S1Mg00IeS1Ng00K2S1OfFf1!},$L=S1P!s4%!v9'i201cpB1120!z{%!vr+E!vr/D!vr%!u&$f;!u@%Q1EfF!uR0Q1FfG!s82G!s84H!s8-I!uF$JQ1KfGO1Q!u]1MQ1NQ1OfIf!sU$P!s/%!xC-!u'0!tR-H!tR4!s83H!s8-!tR-H!tR<J!tR'J!tR;!vU&I!vU/H!vU%!t:$f0!to,J!to4K!to4K!to7K!to<M!to'M!to=!t>-L!t>4L!t>7L!t><N!t>'N!t>9!v,&M!v,/L!v,%L!v,1GfN!t[4O!t[7O!t[<Q!t['Q!t[;!t&-P!t&7P!t&<R!t&'R!t&7!u]&Q!u]/P!u]%P!u]1HfR!tG7S!tG<U!tG'U!tG9!sn1T!sn<V!sn'V!sn5!u5&U!u5/T!u5%T!u5'!t3-V!t3<Y!t3'Y!t35f0fWfD!u%&!#5]+MFS1QQ1PfXfWO2S1RO1S1S!vq&Sg00NXS1TQ!s>%UO!#701OgS1V!sC$!s>1Q4S1W!s[&X!tB4RIS1Y!sD&Z!t9&ZQ1O!tR%!t2+!ui+Ug00SRS1[!uj+!sA+Xg00T^S1\!sA&!se%!si+!z/+!uY$YfXO2S1]O1S1^!tF&^Q1TQ!s9%_!zc2V!s>$!s90W!sQ&`!t-3Y!s?&a!s}&a!wU%X!uE7_Q!u@7`Q!u;4!y-&Z!y-/Y!y-%Y!y-'!uX1[fZO2S1bO1S1c!sg&c!uX$bO1!uU5Pf\f[O2S1d!u^5dO1S1e!u^6!s?$f!t'&fQ1O!sk%!u^5T!sR$!uc8e!uc7!th1]f\O2S1g!th5gO1S1h!th6!s?$i!th&iQ1O!sk%!th8g!th:h!th3!wK&^!wK/]!wK%]!#3b0!u,$_f^O2!u&5Pf`f_O2S1jO1S1k!u36!s?$l!t>&lQ1O!sX%!u38j!u3:k!u35!tS1af`O2S1mO1S1n!tS6!s?$o!tS&oQ1O!sX%!tS8m!tS:n!tS1!v^&b!v^/a!v^%a!v^1!tp$cfb!v^-!tj/PfdfcO2S1pO1S1q!t$&qQ1O!s?%!ts8p!ts:W!sA&!tx1!t@4efdO2S1rO1S1s!t@&sQ1O!s?%!t@8r!t@=r!t@1!v8&f!v8/e!v8%e!~=4!t]$gffO2O1S1t!sd&tQ1O!s<&!tZ7PfhfgO2S1u!tc=u!tc3!sj4ifhO2S1v!sj=v!sj/!uM&j!uM/i!uM%i!#:l3!t/$kfjO2!t+=Pflfk!sG%!t2,1g00UmS1wQ1Bg00VNS1xg00WXS1y!s9%X5S1zf!zd$!tW%O3S1{!sb$!t-%g00Y>S1|Q1{O1Q1FfmO1!sE&!w:%CO2S1}!tX$Mg00ZES1~Q1Pfo!#<U$@fo!uZ/1O4g00[NS20f1O1O3!#Bk9n!s[/m!v7%m!v7$\Q!uE$Q1xQ!u;$Q1zfo!u6/!u3-Q1|!sK,p!sK0!uB$p!uB+!u7&Q!u2%r!u2'r!u22Q!u,=!tA7q!tA5q!tA:s!tA's!tAI!vF&!to0q!vF%q!yW1!t^-s!t^5s!t^:v!t^'v!t^K!si4w!si'w!siG!uG&!t=0u!uG%u!uG'!t-1z!t-'z!t-Gf0fxfe!wp-g00\]S21g00]:S22Q22!#:=%yfxO2S2!v@$YQ23!#6h$@fy!t6/xO4O2Q20fx!sE%Q!sO%!|%'22Q1T!s9$!#[Q$]WS24Q!s%2!#[W%25O1S26O1S27O1S28!s<%9O2g00^<S2:!x^&W!sw$g00_BS2;!#4~221Q!u</zfyO2S2<!u<&<O!vL7y!u<'y!u<+<!u<5<O1Q29O2Q!tX/!s;$;!}j-{!t#/z!x%%z!zJ0!tp2|f{O2S2=!tp&!#YV%@f|!so/{!tp'{!tp+=!tp41Pf}f|O2S2>!ty7>!ty-!s\1~f}O2S2?!s\7?!s\&!uU%p+01@!tg/~!uX%~!#=6+!s|'p+01A!sV$O2!t#6!sG%B!sL$!sG%;O2fo!s;$f!#?W&9!#F'$p+01C!s@$O2S2@O1S2AQ18!sr&TQ2@O!vr%AQ1!#E6-!se-D!sj$O2S2BO1S2C!se0B!se&C!se&!ub,!#YK-!sm$!ue$!s0%!#?x+!t3'F!sY$!#9v$!t,,!sB%G!sG$O2S2D!t<%1QQ!s1$!tA%g00`Q!sN$f!#>|&:Q28O1S2EQ20!s@$O!#[\$aep+01Hg00bB!s7$cQS2FQ2F!s\$CQ22g00d1S2Gg00dQS2H!#;+$e1S2I!s1&LS2Jp+01JO1!#5o'p+01KO!#9:/O2S2KO1S2L!t,$0f0!vF$GQ2Hg00fSS2MQ1yQ2Mg00g]S2N!sj&g00heS2O!s5&O3!v2%CO2Q1Cn010!s#$20000O2O2f0g00inS2PQ2HQ!sz'Q!su%JO1Q!sp%J!sp%S2QO!#<g&2GQ2Q!{y$2PQ2K!s>,L!v8$jSS2R!wJ,L!t^%2S2SO1S2T!#?,%!sX%T!s1+1[O2S2U!s4'J!sg,!t_$MO2S2V!x$+!#6]'000Q2R!{B,M!tA$O2S2WO1S2XQ1\fX!#A'%CQ1\O2S2Y!t3-WQ2VO1S2Z!sB&!tT$\!t#%g00kDS2]Q!sD&g00keS2^!#:}&\Q1CO3S2_O1S2`!s<'!tX'!v\$NO2O1S2a!x0$1Q1\g00l>S2bQ2a!sz$O2Q1J!s3'S2cO2!#92&g00l[S2d!sC'g00mBS2e!u>,f!#AB,J!tG,!tL%O2S2gO1S2!#MH$S2iO2Q2eQ2i!tF&!t4+m^S2jQ!sN&Q2e!uO&2S2kQ11!s7'!t/-!|A$PO2S2lO1S2m!t/&n!x:%2n!sd$!t/-nES2oQ!sN&Q2_!#79&b!sy,R!s~$O2S2pO1S2q!#Dy+!sl,kS2rQ!sA'!sl+!tg/S!sq$O2S2sO1S2t!sQ&t!sl-oQS2ug00omS2vQ!sI&S2weQ2wQ2]!z4,T!sw$O2S2xO1S2y!zu%!xk,[!xk&zO1S2{!s<'!sd'U!si$O2S2|O1S2}!xn'[Q2bQ2}!#5I'J!s3'S2~!xi,Q2d!s>'Q!x_&[O2S30!x_1!t;'V!t@$O2S31O1S32!sT&3!sd%33!|B0Q2jQ!sI&!t&$!u>$2S34!xZ'[!t&0W!t/$O2S35O1S36!t&&!#q2$Q37!xZ0Q2oQ!sI&Q2z!xU-!st'X!sy$O2S38O1S39!~j&!xU+Q2rQ!s<'!sg+!t]/Y!sl$O2S3:O1S3;!t]&<Q3;!sj,uQ2vQ!sB+=eQ3=f4g0118S3>g011RS3?g0128S3@!v|'O2Q30eS3AO1S3B!w/9Z!tQ$O2S3CO1S3D!t0&E!w/&E!so&f;Q3>Q3?Q!t+&!~E%2feS3FO1S3G!}n9[!t1$O2S3HO!#Mb$S3I!t%&I!sl+!za-\!s\$O2O1S3J!vS&!zH4]!sP$!sK%K!zE03K!uo'1J!s3'S3L!zE1!s>&Q!z:;^!t2$!t,%M!si&N!u'&N!z75!sI%Q!z+;_!sy$!st%O!st&P!z%&P!z%5O!z%>`!sv$!sq%Q!sq&R!z%3Q!z%>a!sl$O2S3SO1S3!#:V$S3UQ3T!sj,bQ!s?&!sd3b!si$O2S3VO1S3W!sK+2]!x`,c!sP$O2S3XO1S3Y!#4^%!#9A3d!sS$O2S3ZO1S3[!#9D'!tO$[!y2'1J!s3'S3\!x52!s>%Q!#9&:e!t5$O2S3]O1S3^!sl&_!x8&_!#9&/!x8$!sI%Q!#8r:f!s|$O2S3`O1S3!#:~%3b!x;&b!x;5a!#8m=g!sy$O2S3cO1S3d!st&e!x>3d!#8k=h!so$O2S3fO1S3g!sj&hQ3g!x>0!s?%!sd3i!si$O2S3iO1S3j!sK'f5Q!~3%k!vw+f0O2S3lQ2ef0!vV&S3mf=Q!#3b$n!sO,8!v}$f8!|6&S3op-0!s%+!tQ$!s%6g012YS3pg0139S3qg013eS3rg014QS3s!sI%5:S3t!s1&cS3uQ!s%'g016BS3vO1O1S3wO1S3xO1S3yO2Q!sc$Q!s^$Q3xO2!s1'vO2S3zO3O3g016aS3{O2S3|Q3pQ3qQ!s/~!s/R1AQ3q!#Gl%!s$@g017MS3}!sU$g017mS3~!ua$!s+3g018KS40Q10f7O2S41f8g018iS42Q10O1O4f8Q!s2,2!si0!s^%8O2S43f4Q!sY8O4f1!sU03O2f8!s805!s8$!s2%6O2O4O4O4g019GS44!sm$g019eS45g01:IS46!s;';4S47g01;SS48Q48g01<3S49g01<SS4:Q!sQ&Q47Q!sG$Q!sB$=7S4;!sB7f:O6g01=[S4<!sb:>?S4=!vX%>jS4>!zt$<Q1<!#Vv,4?O1O2S4@g01?MS4AQ!sN%2!w%$B!uS$@4S4CO7O7S4Dg01@TS4EQ48O1Q45!tI7!s=<!tw8Q!tr$!tE&1>O2S4Fg01A6S4Gg01A]S4H!sA$CO2S4IO4Q4CO7S4JQ!tT+!s~E24Q4?O1S4KO2S4LQ4G!s?&4?O2S4M!s|&O8S4NQ!uTZ!t_S1<Q25O1S4O!wI%P!td$I!tY-Q!tYD!yM8Q!yH:;O6S4R!tlBLQ4AQ4F!tT'7S4S!v/Yg01B@S4T!vK:O6!vMJMQ!xv$BdS4U!{3%CGS4V!sB$FQ4PO3Q4LO3!vU+!t|D!xOEQQ!{GwF!vx$!xN'!t1,:!sr\L!sr+!x_9<O6S4W!v3HS!uixB!uin!sr%@!uiB=O6S4X!uiHD!sHD!t^@Ig01CjS4Y!#4i&;O2S4Z!#4N'[!t,bQ!t$+!#7T&2S4\!t,+]!t,a@!#3s/S4^!suaL!su2_!~;J!u\%U!s2$Z!s/'\Q4IO3!~1-!s$?g01DQ!t1,9O2S4`g01E3f0f2Q3>Q2Fg01EeS4aO2Q1I!s6%FEf0f2O2Q4aO3dg01G1!x3$Cf1O3O4S4bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x3!s4$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__p!t>%<i2=4__p!t>%=i2>4__p!t>%>i2?4__p!t>%?!#FWFQ11f8Q2ef4f6!#L?$IQ10f6Q!#yj+f5f4!#H|'!s8%7!#Z#$4c!s6&:!s6&d!sL'1f<Q2ef6f8!s{-9!sL$g01GPS4e!sw222Q21f:f<O2!s[$!t?'4d!sd'f8!tT2;!tD&f!s6&>!s6&g!sL%S4hQ2ef<Q!#ee$1Q2ef=f;O2fB!#Ls'11fAQ2ef;f=!#UA$ef?!sV/@f>O2fE!sV/BQ2ef>f@O!#j^&C!$J[%Q1Cf=!uc+A!t[&iQ4i!#Oc%22f?Q22f@!#NG%!#e%0!s+t124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?f0!$QW%CO2S4jQ19!x[%2S4k!uj&:O2S4l!s3&3O2S4mf;Q1\Q1[f3f:!#TN+mp+01lO2S4nO1!#j{$!#iz2m!#iz'm!#jl'!sO%1BQ2I!s+$J!sm%!#l>0m!#l>2O1f2f<f=f1f@fDfEfFfBfLfAfQfRfofpOKi2@7__arith!~6$@i2A3H13!s3$Ai2B3H18!s3$Bi2C2r0!s2$Ci2D2q!s2%Di2E3H21!s3$Ei2F3H2!s@%Fi2G3H19!s3$G!sk'H3H17!s3$Hi2I1r!s1$Ii2J1q!s1$Ji2K3H16!s3$Ki2L3H15!s3$Li2M3H14!s3$M!tp'N3H12!s3$Ni2O2H!tJ%Oi2P2H!t6%P!z9+!ve9Y!ve2Z!ve5!sb,!wr2Z!wr+Z!#o`/O2O2ei2Q3H1!v8%Qi2R3H1!tl%Ri2S2H!v7%Si2T2H!w&%T!t~%i2U2H!uw%Ui2V2H!uv%Vi2W2H!uu%Wi2X2H!wm%Xi2Y2H!uz%Y!ut'Z1H!s1$Zi2[7__sat3!sT%[i2\!s7&!sq%\i2]5cst!xJ&]i2^4cst!w_%^Q!#q]$!vQ2I!vQ2J!#sP34o!#qm-4o!#qm$!#qU,K!s^%2S4pO1S4q!#]?%!sX$4qO2Q!#qJ12W!#q;>2SO1S4rQ1\fWO3Q!#py-2X!#Yh$4s!#[=+]!s<'!#^3+2Z!#]t/!#q1%O2Q2[!#j?1Z!#]i42c!#]G$2c!#]G3!#pT%!#]G/2!$?3%2i!#\}3!#ou'!#\},!#o$&!#\c0!#o>31J!#nd+q!#hd1!s?&S4teQ4t!#fL%2sO1S4u!#bj%!#f@&2y!#mK0!#n@$!#`u$!s3&S4v!v22!#ne%!#f+-2~O2S4w!v5$~!#eh3!#m}&!#eh-3!$:[%33!v54!#mP'!#eI,!#l`&!#_r16!#e24!#lI%S4xQ39!#kv2!sB'yeQ4yQ!#kI-3<!xD%3<!uy'!#ja43CO1S4z!v|&{!sW%4{!yS+!w/$3HO1S4|!t7&}!w2,3J!#j80J!w2-!s3&S4!#qW,S5!#e+$!sA&51!w803L!t~&L!w50S52Q2j!#k0'53!w;1N!w;&N!w;0S54!w>$!#jz%55!wA1!#jC%56!wD-S57!wG$!sB'8!wJ1!#j'%59Q3Q!sY,:Q3R!v$$UQ!#hs'3VO1S5;!}W23Y!#hM0Y!w&'1J!s3'S5<!#hM1Y!}b53\!vD&\!}b4!#h|'!}b-3_!v>&_!zS5^!}b5!#h@&5=!zV3a!}e5!#gw&5>Q3d!sS+3e!ue$h!s+$kQ3mQ3nQ3o!sZ$!#bF$Q!#aw%!#`$%1O2S5?Q!#_x%!#L@;[!#KkXI!#Vk/`Q4bpB21!#>/%!#9l$!#HH$4!u#$l!#<\'f1!vP0!#Bl$f0!#<s8k!#9H1l!#@Z5QO!t=%@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!sJ-!#;V$I!s+$J!s+$K!s+$L!s+$M!sz-N!s+$O!s+$!#>{BX!u-2Y!#>{5!u|%e!sv$Q!s+$R!s+$S!s+$!#>3%!s+$U!s+$V!s+$W!s+$X!s+$Y!t`-Z!s+$[!s+$\!s+$^i2_1bn0112_0002010!wd%_!#4Y&@p+01I!$4M1HO4O2S5@eQ5@g01GmQ18!$3D%IO1!s[&J!s[2IO4S5A!#=`/!#>P%2S5BO1S5!#zu$!tH&5CO!#=`0!$0V%!#=[74!$MQ$fV!#=X14r!}`2]!s9'!#=U,X!#=U0X!~|'4s!#:I1X!~q/2\Q2eQ2[!~i4!#=|'!#=M-!$XI%2c!#=M4!#sL52!$UJ,!~f,!#=w4nQ2m!#=E2!$-Z%5DeQ5D!#=E&pO1S5!#~'$!#99+4u!#99/!#=e%!#5m$!s3+!uw/!#>/&!#90-4vO2S5FQ2eQ4v!wg0!v&$!#=t&!#9,,2~!v&&~!v&5!$+p&!#9#-!#=V%!#5j1!#=l237Q36!#=72!$+&%5GeQ5G!#=7/4x!#7q$4x!uk'!#=75:O1S5H!vn&!$$f%5!$$f-!$&-&5J!vt-|!vt1|!vt/|!vt2S5K!vw$!#=w%5L!vz1~!ts&!#A;0S5MQ2j!#=a+N!#=+0L!#9l%L!#=+1OQ2o!#=a+P!w'1M!w'3S5Q!w-$!#=\&R!w1-PQ3O!sN,SQ56Q10Q59Q!#<v+SO1S5T!|x25;!|x0!#=>%!v9%!s3&S5U!z21!#=c'!#<v,5!#B<%5<!}34!#=M'!#<v-\!v0&\!#<v4[!}35!#=2&!z/2!#=H23bQ3a!sH+5=!uW$>Q!#<hD!#<^E!#<S?H!tv$EO2Q4YQ!#du+5V!#=;LA!s^,!#=0F19Q2Ef0O2S5W!vr$Cf1!#=240p+01jO1fR!#<[~!#<[;!$9+$!tT%WO1!#;|yQ1VQ5BO!#d1$Y!#9n%0!#;8%L!#;81KO!v]$!tb%L!sP$g01HY!s;$1f!$}:%0!$}=$!$Nm&f4f3O2f2O2!$p@$i2`1z!wR$`g01I7f!sN'3!sJ'S5Xf0Q3>!t:,M!$N|$IQ!$Gq$!s:+3S5YeS5ZQ5Y!sV&!u/%O!u/2NO4S5[!si+2Q5[O3S5\eS5]Q5\!sb'YQ2gO1S5^!sP+4Q5^O3S5_eS5`Q5_!sP'VQ2lO1S5a!sP+6Q5aO3S5beS5cQ5bQ2RQ!#:@%S5d!~G'EO2Q2UQ5F!z'+000S5eQ2R!$@X$f!t=$fQ!$F`2xO1S5g!~}0S5hQ2]Q!s<&S5i!$3}/2|O1S5j!#4O0j!#4O-!s3%S5k!#7e-lQ2d!sA,m!$3t531O1S5!$hQ$S5o!#4h%o!ti2pQ2jQ!sL+q!$3k535O1S5!#@K$S5!$N{%5s!#831tQ2oQ!sL+u!$3b238O1S5v!#572S5wQ2rQ!s?&S5x!s^,5IQ5H!sN,y!#<I%!#;]'zeS5{Q5zQ5JQ5KQ5LQ5MQ5NQ5OQ5PQ5QQ5RQ5S!#=#&!#OG&|eS5}Q5|!#=&/59!v;&!#S^$O2S5~!#=,2!#9J%S60!sR%6!$3v'61Q2]Q!$9m%S6!$>W03XO1S63!#=0/63!#=0,!s3+!ua+64Q2d!s>'S65!$>N53ZO1S6!#?K%67!t`&7!#=C068Q2jQ!sL+9!$>H53]O1S6:!sH&!#j,%6;!xI16<Q2oQ!sL+=!$>B23`O1S6>!#=^36?Q2rQ!s?&S6@!$>923cO1S6!$Wx$Q6A!s^,B!vC$!s?%S6C!sX-fO1S6!#A1%6E!tQ$]Q!$8o%S6F!$=e5jp+01iO2O1S6G!|r06G!|r-!s3+!tT,H!wL$!s>%S6I!$=e;k!#9t$!t0$J!sT&K!wX&K!|{16L!wX$!sL'M!$=h;l!t#$!sz%N!sT&O!wd&O!wd2P!wd$!sL'Q!}/34nO1S6R!}/46S!wd$!s?%S6T!$=_8np+01m!tW%U!sj%6U!sj,V!vg$!s?%S6W!sd3o!si$!sd%!#cX%6YQ!#@7f!#?Z-[!#?0F5W!x%%!#>~4fUfZO!#TS~!#TS?fB!#>nyi2a6heq_n!#{d$ai2b!s6$cn!s6$bi2c!s6$hd!s6$ci2d!s6$sz!s6$dQ!#=C$!#<e$!#<A$!#;u$5dQ5eQ5fQ5hQ5iQ5lQ5mQ5pQ5qQ5tQ5uQ5wQ5xQ5yQ!#7EF!#73'!#6p$61Q62Q64Q65Q68Q69Q6<Q6=Q6?Q6@Q6BQ!~m%!~Z%6FQ6HQ6IQ6LQ6MQ6PQ6QQ6SQ6TQ6VQ!zM%!z-4!#|K-!#|N?0!$@y&r!$C10wO2S6Z!s:1uQ3vO1O2S6[Q!$CB$Q3{O2S6\!sk&!s/~!s/R!$C=K!}D+!$C34!$B,%f9!$Ao/9O2f9!$BI/!$B~13f6!sE,S6]!$C'-!$Bw,!sZ01f5!$CP,!t,-f3!sc/!#LGC!$4=9!$;qHP!$;q+6^!$6Dw!$C?&26!y]%_!$0{06`!#MyI!$A#$OO2S6a!$A8+!$?p$!$D=%6bO2S6c!#ND'S6d!uIZ!tdQ24Q4K!uT%e!$A=26f!tQD!x/:W!tIA6aQ4AQ6_!x/-g!x/[!$@u86`O6S6h!v$I6c!up$!#hv$V!s8$_Q6eO3S6iQ6a!$@qM!w{E!vrF!zhV6_!$>-/S6j!t4,:!su[6a!su&Q!$=nH!x2]!ze@P!uQ2k!uQ`!su&!$CGB>O6S6l!ulH!#4%D_!sHD!|;CG!$CR6!}IQ!#q_E!#5E&!$A&%6m!vCB?O6S6n!taF]!#4@IZ!#s6,!$?x&6mO3Q4Z!$?{I!#EI@!$>S$!$>K$!$>C$!$>;$!$>3$!$>'$!$={&e4__x!s:%e!s+$<!s+$=!s+$>!s+$?i2f4__p!sx%f!#@RM11f9Q2ef5f7O2O2Q!$=Q'6f5!#az'!s8%8Q1CO3Q4f!s<'1f=Q2ef7f9!sa%dQ!$=T18!#Mg$!$<4$!sL$!sx'!$=2':f9!t52<!t5%!s3%?!s3$S6o!sI&2ef=Q1!$<v+>f<O2fC!#dh'!$<v&<f>!tb$2e!$<D%!sV&Af?O2fF!#M4+pQ11fCQ2ef?fAO2S6q!#[O'@!tJ&rQ6r!#OA'f?O2S6sfJO2Q6s!%`$$!#^4$@fAO2f?!#N9+!s+z!$=UTe!$=[:!s+$f!$=a$WQ1Op+023p+02!%+p$4jQ4kQ4lQ!$=O9!sR,1fWfXfV!$<H9ufvfzp+01CO!#L\$!#M^~!#M^6f!#{2$2fEfD!yE%!#zY~a!s+$!~Y%c!s+$dO5Q21f!$$d$6tg01Ie!s4%O6Q19Q6tQ21Q5Xf!%>C$!#d_-N!#d_,1!s:-3S6ueQ6u!#d\/P!#d\1OO4S6v!sf+3Q6vO3S6weQ6w!#dY,lO1S6x!sM+5Q6xO3S6yeQ6y!#dV,pO1S6z!sM+7Q6zO3S6{eQ6{Q2R!#w''!#s%%u!#dP$4w!z~/Q2R!#cn$f_!#{W-5k!#ob+]!#c<&!#qU,n!#d+0n!#Z8&5o!#qJ1!%M#%!#qJ/s!#`K%s!#Yc/Q2j!#bm&!#Y]2!#bL&6|!#YI%|!#qU3!#c0&!#YC-!#bX%!#qU1!s<'!sP+4{Q4z!sH,uQ2vQ!$6'&6}eQ6}Q4}Q50Q51Q52Q53Q54Q55Q57Q58Q5:!#c8&!$3B%6~eQ6~!$7J0U!uh%3U!#a~&!#c2-5!sD&5U!vd'2]!#b+&!#by+66!#bq06!sq'67!w91!s@&!#bc/6;!#]v%;!#bP/Q2j!#a]&!#bJ2!#a<&7!%Ej%70!w94!#ax&!#a\'6C!w12!#ab&!sH,EQ6D!sH,bQ!#aR%!{8$!#ah$i!$Ax%!x2$]!#`^&!z9,6J!#aK0J!vS'6K!u~2J!z956O!u~&O!z94!#_w%!z93!#_V&71!u~&1!u~5R!yg26W!u~3U!sH3YQ6X!u~0!$+_%1!#_v/!#3d$oO!%Oe+!#XhZ!s%+!#VU$!#Xq&g01JGS7!t#%!#Xh'!s%%yO1S73O1S74O1O2S75Q6ZO3!#Y>%!sZ%75Q6[!s:+!sh%74!$v&173!s7+!s\$g01K!tZ$2EO2S76!s}66!s}&z!#X-0{O2S77!u:&!s/~!s/R!#Z@n<!#Z@/<!#Z@B!sL$;O2f<!#Y_,5!#ZDD!s^$:O2f7!s^-!$w%-3Q6]!#ZF]6l!#V`I6b!ys%8!#ZV279!#PAY!#X3K@Q4GQ!#YN-7:!#TQe!v-:n!t[E!#XE07;!uv[!#X%U6iQ4@!#WsM!vHh!s_:!#WFf!$nQC@O6!u^H!wK\!#W1f78!u<BA!u<J!|YD!#qT-5!t}VMQ4YQ!#Uk,!sr_!$y<$!#U@-!#Fo$=O2S7<Q6aO3Q4\!#UP%!{%$M!tFg78!#YBP^!~hZ!#YdE!#_D,!xf9BO6!w+c!t7$7<!ud4!waFZ!wE&!x`-!#Yp@O!#Yvo!#Yn$i2g5__x10!s5$gi2h!s5$!$q1$hi2i!s5$!$q2$i!s+$!#ZC5!s+$f!#A}V!$pF&8f:!#TH$!$oc+!$DI+4hQ11f@Q2e!$p=$!#Nh'!$S}$!#Z;29!#Z;%>f@O2f!$U{-4g!s_'f:!s;+6o!s;&B!#ED-!#Y6$EQ6qO2Q2efC!#Yc-DfBO2fI!#Z;-FQ2efBfD!tl%9Q2E!&;h&?f>!u#'!$9$+BfCO2f>O2f=O2f@!#[]'F!#Z9$7=Q7=!#Z9+FO2S7>fPO2Q7>!t+$1!sh&D!#Z2~!s+8!#ZDZg!s+$h!s+$i!s+$!#ZVAX!#ZV%4p+02!%vZ$!#ZV9fXfY!#ZZ+!sV'S7?O1Q1QQ!s-%8fW!#Zf;[f]fffvfwf{p+01DO!#Y$$!#Zl$!#Yv$!#ZN$!#Zl%i2j3H!}-&j!s+$!#Zy:!#Zs-!#[,$!#Zy:!#Yq$T!xL&C!&04$8!#Zm&!#[?$!#Zsd!#ZmA!s+$Zi2k2!$%D%ki2l2!$%`%li2m2!$%|%mi2n2!$&@%nO5Q19Q5A!%d-%IO1O2ei2o2H!$sn$oi2p3S3!vN%pi2q2_HpB012qi2r2H!#3r$r!$B;$n20!%a;&12!s/&i2s1!t{%si2t3_H!#4[$t!sj%!s^=!sF$Zi2u2C!t2%u!t2?v2c!$o{$vi2w2A!#6H$wi2x3_!tq&x!t9C!te%!sLH!u,,1!tY5y2F!#7c$yi2z2F!#7u$z!u_E{2F!u,%{!sRE|2F!#9%$|!sRE}2F!#8P$}!u+=!sR'~2F!vL%~!sR?!w,$302W!u^$30i313_H!t_$31!t_D323_H!t`$32!w4H!x$~!x$0332Hc!tf$3i342HA!s2$4i353Hfr!s3$5i364Hcap!s4$6!ubE72Hq!sR$7!sRE83Hwf!sS$8!sSE93Hao!sS$9!uoH0i3:2s!}+$3:o").
Qed.

(** the pointer array's one possible commit fits PTR_MAX_A, and the large malloc's sec_room *)
Lemma ptr_ok : forall X st, OWNX X st -> 8 * (a_nres st + K_CHUNKS_BLOCK) <= MokRoomA.PTR_MAX_A.
Proof.
  intros X st (_ & _ & _ & S4 & _). pose proof caps_ok_A as (_ & _ & _ & _ & K4).
  unfold MokRoomA.PTR_MAX_A. lia.
Qed.

Lemma sec_room_ok : forall X st, akeep st -> OWNX X st -> sec_room st.
Proof.
  intros X st (_ & (W1 & _) & _) HO. pose proof (ptr_ok X st HO) as P. unfold sec_room, MokRoomA.PTR_MAX_A in *. lia.
Qed.

(** a large request's map is within RMAP_MAX_A *)
Lemma rmap_ok : forall n, 0 <= n <= MokReqA.RQ_MAX -> is_primary n = false -> sec_map_size n <= MokRoomA.RMAP_MAX_A.
Proof.
  intros n Hn Hp. pose proof (MokReqA.sec_big_A n ltac:(lia) Hp) as B.
  pose proof (sec_map_size_bounds n ltac:(unfold MokReqA.RQ_MAX in Hn; lia)) as S.
  unfold MokRoomA.RMAP_MAX_A. lia.
Qed.

(** sec_total counts each held large chunk's map *)
Definition secb (ch : achunk) : Z := match ch with CSec _ ms _ => ms | CPrim _ _ => 0 end.
Definition secsum (l : list achunk) : Z := fold_right (fun ch acc => secb ch + acc) 0 l.

Lemma fsum_app : forall l1 l2 : list Z, fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2.
Proof. induction l1 as [|x l1 IH]; intros l2; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma secsum_app : forall l1 l2, secsum (l1 ++ l2) = secsum l1 + secsum l2.
Proof. induction l1 as [|x l1 IH]; intros l2; unfold secsum in *; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma sec_total_secsum : forall st, MokInvA.sec_total st = secsum (achunks st).
Proof.
  intros st. unfold MokInvA.sec_total, MokInvA.sec_totalx, MokInvA.secs, asec_ranges. rewrite app_nil_r.
  induction (achunks st) as [|ch l IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, fsum_app, IH.
  unfold secsum. cbn [fold_right]. destruct ch as [c m|mb ms m]; cbn [sec_iv map fold_right fst snd secb]; lia.
Qed.

(** the live chunks' maps are X's large map bytes *)
Lemma secsum_live : forall X st,
  Forall achunk_wf (achunks st) -> secms st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) X) ->
  (forall q m, In (q, m) X -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  List.NoDup (map fst X) ->
  secsum (map snd (map_to_list (a_live st))) = MokReqA.lsecA X.
Proof.
  intros X st HW HS HO HI ND.
  unfold achunks, secms in *. apply Forall_app in HW as [HW _]. apply Forall_app in HS as [HS _].
  set (L := map_to_list (a_live st)) in *.
  assert (E1 : secsum (map snd L) = MokReqA.zsumf MokReqA.lsec1 (map (fun qc : aptr * achunk => (fst qc, chunk_size (snd qc))) L)).
  { clear -HW HS. induction L as [|[q ch] L IH]; [reflexivity|].
    cbn [map] in HW, HS |- *. apply Forall_cons_iff in HW as [Hw HW]. apply Forall_cons_iff in HS as [Hs HS].
    unfold secsum, MokReqA.zsumf in *. cbn [fold_right snd fst] in *. rewrite (IH HW HS).
    assert (secb ch = MokReqA.lsec1 (chunk_size ch)); [|lia].
    destruct ch as [c m|mb ms m]; destruct Hw as (W1 & W2); cbn [secb chunk_size] in *; unfold MokReqA.lsec1.
    - destruct W2 as (W2 & _). rewrite W2. reflexivity.
    - rewrite large_not_primary by lia. exact Hs. }
  assert (P : Permutation (map (fun qc : aptr * achunk => (fst qc, chunk_size (snd qc))) L) X).
  { apply Stdlib.Sorting.Permutation.NoDup_Permutation.
    - apply (NoDup_map_inv fst). rewrite map_map. cbn [fst]. apply NoDup_ListNoDup. apply NoDup_fst_map_to_list.
    - exact (NoDup_map_inv fst X ND).
    - intros [q m]. split.
      + intros Hx. apply in_map_iff in Hx as ([q' ch] & Eg & Hx). cbn [fst snd] in Eg.
        injection Eg as <- <-. apply HO. apply elem_of_map_to_list. apply list_elem_of_In. exact Hx.
      + intros Hx. destruct (HI q m Hx) as (ch & Lq & Sq). apply in_map_iff. exists (q, ch).
        split; [cbn [fst snd]; rewrite Sq; reflexivity|].
        apply list_elem_of_In. apply elem_of_map_to_list. exact Lq. }
  rewrite E1. change (MokReqA.lsecA X) with (MokReqA.zsumf MokReqA.lsec1 X). apply MokReqA.zsumf_perm. exact P.
Qed.

Lemma bsum_nonneg_wf : forall l, Forall achunk_wf l -> 0 <= bsum l.
Proof.
  induction l as [|ch l IH]; intros HW; [unfold bsum; cbn; lia|].
  apply Forall_cons_iff in HW as [(W1 & _) HW]. rewrite bsum_cons. specialize (IH HW). lia.
Qed.

(** the queued chunks' maps: each within 12296 of its chunk, their bytes within the batches' *)
Lemma secsum_q : forall l, Forall achunk_wf l ->
  Forall (fun ch => match ch with CSec _ ms m => ms = sec_map_size m | CPrim _ _ => True end) l ->
  bsum l <= 2 ^ 40 -> secsum l <= bsum l + 12296 * nsecs l.
Proof.
  induction l as [|ch l IH]; intros HW HS HB; [unfold secsum, bsum, nsecs; cbn; lia|].
  apply Forall_cons_iff in HW as [Hw HW]. apply Forall_cons_iff in HS as [Hs HS].
  pose proof (bsum_nonneg_wf l HW) as B0. rewrite bsum_cons in HB. pose proof (proj1 Hw) as Hw1.
  specialize (IH HW HS ltac:(lia)). unfold secsum in *. cbn [fold_right]. rewrite nsecs_cons, bsum_cons.
  destruct ch as [c m|mb ms m]; destruct Hw as (W1 & W2); cbn [secb csec chunk_size] in *; [lia|].
  subst ms. pose proof (sec_map_size_bounds m ltac:(lia)). lia.
Qed.

Lemma bsum_batches : forall bs, Forall bshape bs -> bsum (flat_map b_chunks bs) <= batches_bytes bs.
Proof.
  induction bs as [|b bs IH]; intros HS; [unfold bsum; cbn; lia|].
  apply Forall_cons_iff in HS as [(S1 & _) HS]. cbn [flat_map]. rewrite bsum_app, bb_cons, S1.
  specialize (IH HS). unfold Q_BATCH_BYTES. lia.
Qed.

(** the bound HPRE / HFPRE give MokInvA r11's sec_total premise from *)
Definition QSEC_BYTES : Z := Q_CACHE + Q_MAX + 12296 * 4177.

Lemma sec_total_le : forall X st, akeep st -> OWNX X st ->
  (forall q ch, (a_live st) !! q = Some ch -> In (q, chunk_size ch) X) ->
  (forall q m, In (q, m) X -> exists ch, (a_live st) !! q = Some ch /\ chunk_size ch = m) ->
  List.NoDup (map fst X) -> MokInvA.sec_total st <= MokReqA.lsecA X + QSEC_BYTES.
Proof.
  intros X st HK OX HO HI ND. pose proof OX as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  pose proof HK as (Hao & Hwf & Hq & Hcap & Hfr).
  rewrite sec_total_secsum. unfold achunks. rewrite secsum_app.
  rewrite (secsum_live X st S2 S6 HO HI ND).
  pose proof S2 as W. unfold achunks in W. apply Forall_app in W as [_ WQ].
  pose proof S6 as SQ. unfold secms, achunks in SQ. apply Forall_app in SQ as [_ SQ].
  destruct (qmem_state st 1 Hq S1 WQ) as [_ QS].
  pose proof (bsum_batches _ S1) as BB.
  destruct Hq as (Q1 & Q2 & _ & Q4 & Q5). rewrite bb_app in BB.
  assert (BQ : bsum (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= Q_CACHE + Q_MAX) by lia.
  pose proof (secsum_q _ WQ SQ ltac:(unfold Q_CACHE, Q_MAX in BQ; lia)) as SS.
  assert (NQ : nsecs (flat_map b_chunks (a_qloc st ++ a_qglob st)) <= 4177) by (unfold Q_CACHE, Q_MAX in QS; lia).
  unfold QSEC_BYTES. lia.
Qed.

(** OWNX reads X only through its two sums, so a permutation of X keeps it (OWNA_A_perm's new part) *)
Lemma ownx_perm : forall X Y st, Permutation X Y -> OWNX X st -> OWNX Y st.
Proof.
  intros X Y st HP (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  change (prim_sizesA X) with (MokReqA.zsumf prim_bytes X) in S5.
  change (MokReqA.lsecA X) with (MokReqA.zsumf MokReqA.lsec1 X) in S7.
  rewrite (MokReqA.zsumf_perm prim_bytes _ _ HP) in S5. rewrite (MokReqA.zsumf_perm MokReqA.lsec1 _ _ HP) in S7.
  split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|]. split; [exact S5|].
  split; [exact S6| exact S7].
Qed.
