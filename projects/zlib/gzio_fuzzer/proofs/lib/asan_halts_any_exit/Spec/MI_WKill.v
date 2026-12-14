(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Spec/MI_WKill.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Spec Require Import STree Malloc MallocCtrl KInv
  MI_Tree MI_Inv MI_Kit MI_Arith MI_List MI_Geom MI_Ext MI_Ext2 MI_Shadow MI_Read MI_Pres1 MI_Pres2 MI_Pres3 MI_Pres4 MI_WFree.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_MI_WKill () := KReplay.lz_vm "#%0mC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit4Spec6Malloc4aptrC:!ssb8MI_WKill4KILL:stride_posC56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01!uWk:get_!t_%!syfI_Inv2MR!sqk4g_li!wEr2GOI!vy+4Init5Logic3and00!wX>e!w:lm_last_idx!xS@2!sD=8positive01!sKG3C!uh78eq_ind_r!v-29Datatypes6option00!sH<4prod!sF/!u>6!sd>bool00C!sF<andb!wY,N!wY+Nat1N3eqb!sa<3fst!td>N!xY>3leb!sC=su!tC>snd!#4%kUNIT!tU=eq!tr=6modulo!uW>t!uW>divK!y#C2C35stdpp4base6lookupI!s:'gma!s'%00!sN'9decidable;prod_eq_decC4!sD%7n!we%1N6!s?:Z!s?'!sv'countable>!sv$!s5+!sG5;N!sD@Z!sD5!u2$;gmap_!uP%!xBk7s_slots!svk9del_group!#5%72or!}34!s@&eq!},4!#5]%not!#6pq5gslot!tV:x00I!v+j6mstate00!wulupd_ctx!tok4mctx!tmm=set_usage_map!#8VF2!tIk5!tE$!w-lc_!svp5s_ctx!#4sC1!}=p!~7$K!|{;1!|{86!#<p$K!#;f@1K!~;;2!s@83and01C4!#8/%4Bool!s'$=andb_true_iff!#<F;6eqb_eq!#9U<leb_le!sF=!sfDtb_!#F_-!~o2!w^l;slot_start'!t\<7div!#HZ?3ad!#=kk;m_sizeclass!wg+9micromega;ZifyClasses7rew!wm1!tf24of_N!skB5mkrel!z:87iff_sym!t-34Znat3N2Z7inj!tO7!sG+9is_nonneg!tT69SatDivModCZ_mod!sP&!sWJdiv!sW1!|1=list01I!sw5:ZM!v1,!u0$!x#$!#Ee>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!urA1!vY<8B!u#&C!yJ@CZ!sT$Checker_sound!sXA=!sX0C!y><4find!v#I5!u\=prod01!#4d<mul!#5J@mod!xnF7!twI1!#Ce75False!#N%=7add_0_r!#HH&7tactics<f_equal_help!sd<=mod_pos_b!wc$!sM@neg!sM25!u4$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#:a74True!#:c`3Lib9LiaTuning9zify_done!#5\A2K!z^@!#5\/2!xFD5Psatz06!sOK4!}k>3P!#@V0!#U|53!t6K!~X=3nat!sEC1!vBN!sR7!#8:+3!sD@!#5cE4!}5F5!sJF!#6+E!sIF5!#O\q6slot_g!#FZA2!#FZ;1!#Ev;8eqb_refl!yHK5!sOK7!sOK1!sOK3!{{C2!sGC3!xpF:!sJ<!#>#$2!sjF2!#:O'!#Cn'div:!#CC$mult!#6^;8mul_comm!sh;div!sh$!vSD3Op206!t7<2g!#VD8!#6p$!#Wv89False_i!#`#gI_Kit@!#[Z$_!#O['!#J;j1M!spk8m_maplen!~2r;kill_neste!vmiInv5hos!vbh!st$6sstart!vgk:size_!#Nm$!tpj4ge!#gKl7dec_hd!#tQr7!wZ$_K!tud7MI_Geom8!sw%ok!#_1kghdr!#_1l8s!#du$sK!tnp1I!yKj8!tl$_ok00!xYr<K!#4s$_som!#xQk8ish_nes!#gpr7g_!#34o5gbas!ull5known!#ZN<lan!#64k7byte_o!#[d<3pow!}ul;!}u%!vLp!y:$hdr!#P'<>pow_po!#\S'!sN;:pow!sJ'!#9=jcnt_of!#3ej2IB!#oKkshadow!#5Qo!sy%!tpk7cellval!tqm9cell_read!#U~&!#l1%;from_!s2%!#}';2i!#<]l!wC&K!vIs1!#6#q8K!xC&!#[IAul!#4?kg_align!w1k4rd16!ssla!#l2m3rd8!$-0<negb!t8k5guar!$,#lrd3!#xOk9get!#Ai$!#9x<op!$%ok6g_meta!#5Jkoptr_eq!wpmm_mem!stk<get!uf$_rec!#4jktestbi!#M1k7m_avail!svnfreed!#J@karea!$+:marea!#>Qm7s_area!#V;k7a_check!|1lc_secre!yFl3ctx!#;~c5STree5stree02!yAk2ev0!#=jk2ev06!ssk<undef_reason!#fDF6!$3rlet!|Mi!#>]$is_p!#Z7h!#Y<$one5!ssltbit!#cC'5Lists4List2I!#E,,!s>%7ListDef3map!tNk3bl!}nl4cptr!tgk5bslo!wzl6x_p!#^:f!#QL&>!$1U,_eq!tuk9g_presen!#;qls_meta!#W]k8ia!swl!to$6NSLOTS!yMlm!yMo8ia!#;q$!#SIkregion!#QVms_!sy%!xPl;i!yI%ki!$OwmPGSZ!w[lfrontier!tlk8a_n!#p\o4o!#5_h!yI%a_nex!#cUr4K_c!#E#k;c_init_don!$G/k>c_mmap!$R@$!xZm@c_free!#LQ$hea!{Il<c!#KZ$!#P;oB!s{/!v%%!t%kG!t%0are!t-rBc!t$&lloc_shift!x2n!u',!x2o!t#0t!#PomB!w34!#3rk8c_active!~'nunmap_s!#@fg!sz$9c_bounce!uml5c_seq!#=,j8brk!$Ywq5c_br!#H%d8MI_Arith@!#~M+!$>K%!t%gWFree:guard_tru!$Rw<8eqb_spec!$I-;7reflect!#Nwl5g_top!xRk5rkind!xOm6r_kindK!tmq3!}}lround_up_pg!{:lr_le!#k,d!#M[&9!$yD%!$^|e!{2+=!{2$17_arith!{5=lt!{5B8BoolSpec!{6m4g_sc!ssk7in_lis!$:y<?mul_add_distr_l!$<6E1!xIhRead=!#c9%_!#NM$!$&iqK!#<1%!#sg;!#h>&!$<D67and_ind!$c\8or!$<^n=!#l[&_refl!|Gm!$%J$mem!#J4t!%%8e!xs'9u16_byt!#>4e!sy+rd8_!$-j$!syk8!su$_at!$D17?!$Ds$plus_full".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma zsum_perm l l' : Permutation l l' -> zsum l = zsum l'.
Proof. induction 1; unfold zsum in *; cbn in *; lia. Qed.

Lemma round_up_ge_k x : x <= round_up_pg x.
Proof. unfold round_up_pg. pose proof (proj2 (Z.land_nonneg (-x) (PGSZ - 1)) ltac:(right; unfold PGSZ; lia)). lia. Qed.

Definition gterm (st : mstate) (sc : Z) (bh : aptr * ghdr) : Z :=
  match g_meta (snd bh) with
  | Some m => if m_sizeclass (MR st m) =? sc then cnt_of (MR st m) else 0
  | None => 0
  end.
Lemma gcnt_unfold st sc : gcnt st sc = zsum (map (gterm st sc) (map_to_list (s_groups st))).
Proof. reflexivity. Qed.

Lemma gcnt_delete st st' p h sc :
  s_groups st !! p = Some h -> s_groups st' = delete p (s_groups st) -> s_metas st' = s_metas st ->
  gcnt st sc = gterm st sc (p, h) + gcnt st' sc.
Proof.
  intros Hp HG HM. rewrite !gcnt_unfold, HG.
  rewrite <- (zsum_perm _ _ (Permutation_map (gterm st sc) (map_to_list_delete (s_groups st) p h Hp))). cbn. f_equal.
  f_equal. apply map_ext. intros [b hb]. unfold gterm. cbn. unfold MR, get_meta_rec. rewrite HM. reflexivity.
Qed.

Section KILL.
Variables (X : extras) (st st1 : mstate) (L : mled) (BL : list blk) (LS : lhead -> list aptr) (g p : aptr) (ai i : Z).
Hypothesis INV : INVL X st L BL LS.
Hypothesis Hg : s_groups st !! p = Some (mkGhdr (Some g) ai).
Hypothesis HF : x_fresh X = Some g.
Hypothesis NL : m_next (MR st g) = None.
Hypothesis HO : x_orph X = None.
Hypothesis Hi : 0 <= i <= m_last_idx (MR st g).
Hypothesis HP : x_pend X = Some (fst p, sstart (MR st g) i).
Hypothesis ALL : forall j, 0 <= j <= m_last_idx (MR st g) -> j <> i ->
  tbit (m_avail (MR st g)) j = true \/ tbit (m_freed (MR st g)) j = true.
Let sc := m_sizeclass (MR st g).
Let cnt := m_last_idx (MR st g) + 1.

Hypothesis S1 : exists U, st1 = upd_ctx (fun c => set_usage_map U c) st.
Hypothesis U1 : forall sc', 0 <= sc' < 48 -> usage st1 sc' = if sc' =? sc then usage st sc - cnt else usage st sc'.
Hypothesis U2 : forall sc0 v, c_usage (s_ctx st1) !! sc0 = Some v -> 0 <= sc0 < 48.
Let st' := del_slots p (get_stride (MR st g)) cnt (del_group p st1).
Let nested := m_maplen (MR st g) =? 0.
Let X' := mkX (x_idle X) (g :: x_zomb X) (if nested then Some p else None) (if nested then None else Some (fst p)) None.

Let IR := proj1 INV. Let IA := proj1 (proj2 INV). Let IM := proj1 (proj2 (proj2 INV)). Let IL := proj1 (proj2 (proj2 (proj2 INV))).
Let IG := proj1 (proj2 (proj2 (proj2 (proj2 INV)))). Let IS := proj1 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).
Let ISH := proj2 (proj2 (proj2 (proj2 (proj2 (proj2 INV))))).

Lemma g_hosts : hosts st p g. Proof. exists ai. exact Hg. Qed.
Lemma GO : group_ok X st LS g p ai. Proof. exact (ig_ok _ _ _ IG _ _ _ Hg). Qed.
Lemma stride_pos : 0 < get_stride (MR st g).
Proof. pose proof (stride_ge _ _ _ IG _ _ g_hosts) as [H _]. unfold UNIT in H. lia. Qed.
Lemma gbase_p : gbase (MR st g) = p. Proof. exact (hosts_gbase _ _ _ IM _ _ g_hosts). Qed.
Lemma slot_g j : slot_start' (MR st g) j = (fst p, snd p + UNIT + get_stride (MR st g) * j).
Proof. rewrite slot_start'_sstart. unfold sstart. rewrite gbase_p. reflexivity. Qed.

Lemma K_metas : s_metas st' = s_metas st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_MR x : MR st' x = MR st x. Proof. unfold MR, get_meta_rec. rewrite K_metas. reflexivity. Qed.
Lemma K_regions : s_regions st' = s_regions st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_shadow : s_shadow st' = s_shadow st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_areas : s_areas st' = s_areas st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_tick : s_tick st' = s_tick st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_next_rid : s_next_rid st' = s_next_rid st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_secret : s_secret st' = s_secret st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_reserved : s_reserved st' = s_reserved st. Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_groups : s_groups st' = delete p (s_groups st). Proof. destruct S1 as [U ->]. reflexivity. Qed.
Lemma K_ctx : s_ctx st' = s_ctx st1. Proof. reflexivity. Qed.

Lemma K_c (P : mctx -> Prop) : (forall c U, P c -> P (set_usage_map U c)) -> P (s_ctx st) -> P (s_ctx st').
Proof. intros HPU H0. rewrite K_ctx. destruct S1 as [U ->]. cbn. apply HPU. exact H0. Qed.
Lemma K_cf :
  c_secret (s_ctx st') = c_secret (s_ctx st) /\ c_init_done (s_ctx st') = c_init_done (s_ctx st)
  /\ c_mmap_counter (s_ctx st') = c_mmap_counter (s_ctx st) /\ c_free_meta_head (s_ctx st') = c_free_meta_head (s_ctx st)
  /\ c_avail_meta (s_ctx st') = c_avail_meta (s_ctx st) /\ c_avail_meta_count (s_ctx st') = c_avail_meta_count (s_ctx st)
  /\ c_avail_meta_area_count (s_ctx st') = c_avail_meta_area_count (s_ctx st) /\ c_meta_alloc_shift (s_ctx st') = c_meta_alloc_shift (s_ctx st)
  /\ c_meta_area_head (s_ctx st') = c_meta_area_head (s_ctx st) /\ c_meta_area_tail (s_ctx st') = c_meta_area_tail (s_ctx st)
  /\ c_avail_meta_areas (s_ctx st') = c_avail_meta_areas (s_ctx st) /\ c_active (s_ctx st') = c_active (s_ctx st)
  /\ c_unmap_seq (s_ctx st') = c_unmap_seq (s_ctx st) /\ c_bounces (s_ctx st') = c_bounces (s_ctx st)
  /\ c_seq (s_ctx st') = c_seq (s_ctx st) /\ c_brk (s_ctx st') = c_brk (s_ctx st) /\ c_usage (s_ctx st') = c_usage (s_ctx st1).
Proof. destruct S1 as [U E]. rewrite K_ctx, E. cbn. repeat split; reflexivity. Qed.
Lemma K_usage sc' : usage st' sc' = usage st1 sc'.
Proof. reflexivity. Qed.

Lemma K_get_head h : get_head st' h = get_head st h.
Proof. destruct S1 as [U ->]. destruct h; reflexivity. Qed.
Lemma K_frontier rid r : frontier st' rid r = frontier st rid r.
Proof. unfold frontier. rewrite K_ctx. destruct S1 as [U ->]. reflexivity. Qed.

Definition gslot (s : aptr) : Prop := exists j, 0 <= j < cnt /\ s = slot_start' (MR st g) j.
Lemma K_slots s : s_slots st' !! s = s_slots st !! s /\ ~ gslot s \/ s_slots st' !! s = None /\ gslot s.
Proof.
  ltac2:(KReplay.run1z (kr_t_MI_WKill ()) [] "#%w'p%1p%2p%3p%4p%5p%6p'2g0000S10g001=g002WS11g0033S12g003Qg004dp,2stp,1gO2S13O1S14O2S15g005op,1X!sG&2LSp,1gp,1pp,2aig007<O7g008NS16g008iS17Q!t&$9EQ!sr%8O2Q17Q18g00:XS19g00;6S1:Q!s%'g00;[S1;O1O1S1<!s,%=O1S1>O2S1?O2g00<@S1@g00<^S1Ag00=@S1BQ!uR$=`S1CO2S1DO1S1Eg00>>S1FQ!s1%^S1GQ!s%$g00?<S1Hg00?YS1Ig00@6S1JQ1Cf2O3Q1IQ!s3$p,1pO3S1K!tG$@TS1L!uJ%A1S1MQ1Mg00ANS1NQ!sb-N!sb1O!sb$AkS1PO2S1QO2!s7$C8S1Rg00CUS1SQ1QQ14O2Q12!sE&D5S1Tg00DRS1U!sE'p,3cnt!sH'oS1VQ!u`%Wg00EQS1XQ1B!tL%O2S1YQ1Dg00EeS1Z!v>%F9Q1Jg00FWS1[Q1Cg00G0S1\O4S1]g00G!un%[g00GjQ1CQ1\g00HHS1^O6S1_Q1DO4S1`g00HfS1aQ10Q1]Q!s?+bf2g00I?S1cg00JOS1d!y:%3st1O2S1eO1S1fO6n010!s#$20000!wf%KaS1gQ!yT$L;S1hQ1Ef0Q1X!t3$DQ1`Q1bf3Q1c!zC$O1O6O3g00LUS1ig00LnS1jf3O1O1O2Q16Q!sh+WO3Q!sA&2O2i201opB0120p,2S1g00NCS1kQ1Z!uh%Q1^Q1CO4S1lQ1lQ1hg00N]S1m!u=%g00OnS1ng00Q>S1og00RMS1pf1f0O2i211c!t+$1!tu%2S1qO3S1ri221U!s@$2S1sO2Q1k!t,$s!tw$`!uN,Q1fO3S1tf0!sF$rQ1@Q1mQ1nQ1oQ1pf2f0O2!t10!sE$!st%l!st$mf1Q1qO3!t=%O2!uO$6!}3$!sd$S1uQ11f0Q!}:$ScS1vQ!s%,:Q!}8'w!vl$!s1$xO2O2S1y!t-$Cg00THS1zf3f!w4$F!t0$Rf!t`$cO2Q1MQ1z!#34&sc!zz,!s='f1O2!xt1S1{O3pB1000i233sc'pB1123!t%$C!tF$AQ1CO1!y&$!s:%lQ1a!w|3|f1g00UVS1}g00VfS1~f4!u=$6g00X4Q1C!uz$20O3!v4,!vD$1f2Q!u`&21!tY'41v!tW$4i253sc0!s3$5g00XVS22p,1pQ14!uU%Q!{V%f3O2O4!w\$!xI3c!sI'4O2O1O3i263st'pB2126i272U2!t-$7i282U1!s2$8i292S!s2%9i2:3st1!xH$:!xd2!y:,3!y:6!x~3!x9&Q1z!s^,5!s^4S2!xQ&!wc+!w\H|f1Q1}Q1~!t&,6!t&6!w^&Q!wR$!w9'!w4%!w,%Q!w$9Q2!w%'g00YhS25!w-%!sE+!v}%2!vv%!tC$7!s+$8!s+$9!~%%f!~`%p,2U!s'$2O9i2;1H!sJ$;!vK%!~5'<1xn20!zo'12112<!y5$=1e!t4$=Q1tg00ZBS26!xc2`Q1g!#4@'!|;$EQ!#:%&Q1H!#9e'f4O3Q1KO2S27Q1LQ1!|V%M!#9J'!sG%OO2Q1PO2S28O!x;$RQ1SQ28!#99-Q1TQ1U!s;'!#9/+Q1W!wo$Y!#6Q+4f0!#772S29!#6w24!#6w0Q1iQ1j!|f&!#6m+Q29!#6n'4!#6n&>1g!vj$>!uD33!uD/!yP$!v3'!uv'!}_%:!u['f0!uE$S2;!u]$S2<!u`'!s@+=!ub'S2>O2Q1FQ25Q1Ff0O2!tq$F!w@95!w@&!tE&1!vw,f1!vv5!s:&!vu,f0O3!t&$!t0=7!t013O2S2?!t3+3!t3,S2@!t6+!s=%S2A!uL,B!t<'!yi3f1!xK68!w}/!xS3C!xS38!xS88!xS4C!xS+8!xS'?1E!}h$?f1!u|?6!u|1!ue$D!u|+2!ue&E!v#&F!v#+2!w70S2GO2S2Hg00Z^S2IO3g00[>!v/-W!uQ37!uQ/S2J!uT+7O1O1S2K!uW/1W!uW$S2L!sH'2g00[XS2MQ!s:+!yo$EQ1W!y}%1F!sf'FQ1G!#3=$Q2I!#9Z%hQ1Ff!s6%S2N!s6&1!s6&OO2!#5P$S2PQ16Q2O!sG&0!sG$!zx-f!zY$!s]&Q!s[%Q2Q!t1,3!tA%2N!sy'g00\3!t\%f1!#4p/!s-%0i2@2b!#7>$@i2A2b!#9R$AS2R!uM&2P!xH$@!s+$AS2!}=$!xH48!xH1!x6$T!xH+4!{F/UO2S2V!xH&!s@%S2W!xK,Xf1!vU-Q2V!vf&!s4%X!v3+6!z$1!t[-9!t[15!~,-5!tX/Y!wj+!so%!t`$!sH%S2Z!t`,[!sL&jf:O1f0!tF<;!tF17!tF-7!#3M/!tC4!#7O$S2\!tC,]!x:&RQ!w9+!t9->!t91:!#@D$^!t<&:!su&_!u_&`!#Kb$!vq+^!vq0`!vq8!t;-?!t;1;!u:4!tC$;!tC&a!tC$!vQ+@!vQ2!s~-A!s~1=O2S2b!t%7>!t%&c!t%-!v7+!sw-D!sw&S2d!sz&@O2S2e!uu2d!uu0e!uu5!sy-E!tr'!tc/!t%$A!u[-F!u[/!sd-G!sd<D!s;+J!s%$!tJ,!#3C/hQ1J!~U$!#B]%S2f!s;&1f0O3S2g!s^,!~|/h!~|'h!sU&3f2!sj'g00\T!~sAB1m!~f$Bi2C1n!s1$C!tx&2f!~h$B!s+$Cf0!uc,JO3S2iQ1K!w5%h!sT$iQ1KO!#D^'!u\+L!u\07!u2%S2j!u\'kQ17!sI&!sX+!uV/l!sO'mQ2lQ17!uV$!#5K+]4!sc%S2n!uY9!uT%!uO'!s%$2k!uO32fH!#@4$7!s2$O2!u=4R!ws3C!ws%S2o!to'p!s>&!wv$!s^,!uC/q!sR'rQ2q!sU&!wv1]!wv&S2s!uFMp!uF3SfJ!|W&t!}~%!u&&Q!s6$!wl6T!uU01!wl'u!t~'vQ11!wl1T!uO0w!sO'xQ2wQ11!wl2^!wl+y!uLMv!uL3UfL!uL&z!#6<$fC!t|$Q!s6'O2g00^T!uT-6Q!#Ra%!#6m+{O2S2|!u=$0fRg00^nS2}Q13!to%~O3O2i2D1j!t\$DQ1UfM!tE%30Q2M!sz$7Q12Q30O2S31Q11Q3!t-,32!vB&0fQQ!s~$!sO&3O3Q2MQ31Q32g00`B!s}$Q25!tz$!#GX0QO!#Iv-34!sy&CfMQ34O3S35eS36Q35!se%g00`cS37Q18Q19!#U,$2S38!s]'!#Mj%38O3S39eS3:Q39!sa+a@!#`G$3;!sV,2scQ3;O3S3<eS3=Q3<g00bT!~J&!~g+TO3S3>!~W&!#V/%c;S3?Q3>O1S3@Q3?Q1KO1S3AO3S3Bg00cY!sc%!sr%O1!sI$h!#Pj%J!#]O$d>!zn&3?f1!sI$f0O1O3Q2gg00d[!yd%O3i2E1y!wn$E!s+$<Q3>Q3@!vs&3@O2Q1KQ3A!s7'AO2O<f9O4S3CQ!t\$e<S3D!tq&E!xG'AO2S3FQ3D!u`,VO3S3GO1S3H!sL'?Q3G!w/%Ig00e_S3JfSQ14f:O3S3K!sM&!yP%L!s4'SfT!s9$!#D9'3Mg00fPS3N!s@$f!w;$OQ!sX,UfU!sX2P!w/%gAS3Qg00gaS3RO1g00hMS3SQ!s3'mS3TQ1C!~$$3Ug00iKS3V!w/$g00iiS3Wg00jMS3X!s;'k8S3Yg00kWS3ZQ3Zg00l7S3[g00lWS3\Q!sQ&Q3YQ!sG$Q!sB$m;S3]!tc%mfS3^!xL$2O2S3_g00nIS3`g00o0S3!#Zd$;O2S3bO4g00oSS3cO7S3dQ1VQ3ZO1Q3dO8g0103!t<,[O2S3eg010Uf0f2!#OR$Q2I!#4=&g011Gf0f!#>r&dg0!#Wb&2f1O3O4S3fi2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$Hi2I4__x!#GM$I!sr$u!#8o%!vp$g!wU%pB112If0fVf=O2i2J7__arith!sl$Ji2K6__sat5!s6$Ki2L!s6%6!s6$Li2M5cstr0!s5$Mi2N4cstr!s4$Ni2O2E!s@%Oi2P6heq_sc!s6$Pi2Q7heq_cn!t~%Qi2R5heq_d!s5$RQ!~~%!~I%!}x$Q!{Z$Q3EQ3FQ3HQ3IQ3KQ3MQ3OQ!yj$Q3Q!yS$Q!y[&Q3UQ!yG&Q3W!xj7Q!y%9Q!x|$Q3_g012RS3hQ3bO4Q!xW%i!xW,iO8Q3eQ3!wY&!wM%!wD%!w<-1Q!#Uw%3j!s3&1!{r'!wC'Q14fYO2S3k!w<%!w2%!w$%!vw%!vo%!vi%!v_%!vT%!vK%O4f0O4Q1@Q10g0139S3l!#4T&KQ37Q37Q1O!#74%mg013YS3nQ14!#8&%o!#]<$0!#9L&f0O3i2S1a!u=$Sg0146S3p!#8@$!w_~!w_-!w,+g014WS3q!x-Vbg015;S3rQ3_!x-+sO6S3t!x$G3j!#:T%1Q12O3S3ug015bS3v!x++!x2+Q!x%\3!#;a+7Q3oQ1S!#=F%O2O3Q26!x3$SfN!#NV%!#9n$CfO!sU$!x2$1UfO!sX&S3w!#9P&T1z!uA$T!#DO$3O!#Ac$CfN!s`0!s~%O!#OX%!t?'37Q3w!#L2$!t@+Pf0!#eq%Tf0Q3wg016?Q3wO1!t%+OQ3wO3!#r<'!#>U20!#>U0x!t&'!#=$,1O3S3y!#=$$3!#JQ$CQ!#Y_$3S3zQ11Q!#\T,3{!tG&4!uG&2WO!sO$!#AV&6Q!{o3m!sP'Z!vN%}O4S3~O3i2U2DM!x;$Ui2V2E!#fX$Vi2W2E3!s2$Wi2X2E!#io$Xi2Y2E!#ic$Yi2Z1!#4e$ZfT!uq8!tU+f1f0O!#dM/!u{5!sS,2f1!sS%!v,&3zQ3{Q3|!~H$JQ1K!s+$hQ10!sZ,0f7O4!um<1Uf6!#=j$40!yy$4O3i2[2sr!xH$[g016`!s^$0!sj/O3S41Q41f6Q3}!#Cz&!{g&Q41O2!#D6-f6!xT-4!#D~&Cf5Q42O3S43eQ43!#3G0N!s`&9!s`/!#Z'&7Q12Q44O2!#?<-!sW&;!vg/!#?L,!ti&3Jf9Q14f7O3!sc,2_!sL'Q3Nf:Q14f8!sF/1U!#Uy%!sM,p!s8&Q1i!zR&14!zR%45O1S4!{g'<!|j0<!|j+S!s2&S47O!#ME,17=S48!sB&Q15!#Hk+1Sf=!sX&9O2S4:Q11Q49!te0g017dS4;!sP&Q11!td&2S4<!sq$!s7$2c!vc%!#W;%!sd-8KS4=!#WZ%Q45!uP'Uf?!sw&!ty/91S4>!s@'!sS,Sf@!tv&?f@!sU/WS4@g01:3S4A!sJ+BeQ4BQ3p!x+&B!x+2Q!vg'!sF&C!x}/C!vz/Q4C!v{,!s3,!tO'Q48!s;'!vu2!t$&D!t$/D!tl&E!vc%4E!w,0Q4;Q!sI&Q!vv/!sr+E!sr/F!sr&G!w;%4G!w;0Q4=Q!sI&!w7/!so&F!so/H!wJ3Q4>Q!s<'!wF-!sb&G!sb/I!sL&I!sb,@Q4AQ!s?&S4JeQ4Jp-0p-0!sl$!s%9g01;GS4KQ3Rg01;gS4Lg01<SS4M!sD%=<S4N!s1&eS4O!s1%>FS4P!#O+&4Qg01>dS4R!sC%?MS4SQ!s%-g01?lS4TO1O1S4UO1S4VO1S4WO1S4XO2S4YO3Q!t@$Q!sk$Q4WO2S4Z!s:'N!s+$Q!sC'UO2S4[O3!s6'TO2S4\O3O3O3g01@KS4]O2S4^Q!uO$Q4L!so'Y!sx4Z!tH,[Q!sk'Q!sf%_!sf'!so+!s8~!s8~!s8k!#Cj%!vB%!s$]!#DR&g01A7S4`!wC$!s+-!#Oz$6O2f4g01AUS4aQ1CO1O4f2!sO'!s8%f9!sS&9O2S4bO4O4f1!sr67O2S4cf5Q!sp,3!sG08O2S4df9!sG,O4O4!#F@C!#K8V!#Pn$!$-^$!$-[$4eO2S4fQ!#FC/4g!#KK+!svI<!}C%hQ3rg01B3S4i!u~$!s+$3b!sP-!}m&jO3!s;':!s;+kO3S4l!tT&O8!tS,!uyP!u4R!$;{$!v/,m!tZ%n!v10!t[\!#OhAQ3hQ4f!w>+o!#K\,BVS4p!sc7g01C:S4!#Kx7f;O6!tBA4h!tB0!uQ_!#MJ84gO6S4r!wJI4l!yH%C^S4s!#7h$DAS4t!sB$fQ4nO3S4uQ4hO3!y,~!y,94e!xx%v!xx$!{#'4eO1S4wO2S4x!ta~!ta64mO2S4y!zVi!z%,Q!y|9Q!yw:<!ywDv!ywk!y[LxQ3rQ!yV$Q!yQ,yO3S4zQ4v!yQO!t5F!#4N&!sral!sr$u!srhv!y%0!srC!xh-!#X,A!vt-!s+%jQ4kO3Q4z!vq-!s$9!#XL@i2\4__x!$&M$\i2]4__x!#UR$]i2^4__x4!s4$^i2_4__x5!s4$_i2`4__x!$:$$`i2a4__x!$:0$ai2b4__x!$:8$bi2c4__x9!s4$ci2d4__p!#c2$di2e4__p!tL%e!#E|C!#N9%3!#NN%!#Ui&9!#G?%1f2O2f3!#J:,!#V1&1!#xL&!sS$!sF-1!$&k%Q16f<Q11f;f6!#I:,!sY%6!sf%!#[S&!#K~/4f5O2f6O2!#Ky$f7f;O2f<!tR47!tR/;f:!sE28!uI&!#Wt$Cf:!s6&}!tw09!tw%AQ11f=!$&?$!#Ik&}!tm2f=!t_&;f<O2f>!t_4=!u7&8f9O!$'3$3!uO09f:O2f;O2Q3nf<f@!sG,f@!uB&!tb$>O!#UK&!#Rp$7f=!s:$3nf?!s\$2!$BE,!s+e12I!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$ef0!#S|+!#Mw$S4~O2!#PB2I!#My,5!$<w%51O2Q51Q1UQ!s9&Q4~fHQ1U!sp&Q14Q1PQ1OfIf2f3f5f6f8f9f;f<fBfCfEfpO!}2%!#Zh$CfH!#ZO2G!#R;&2O3ei2f3H1!#js$fi2g2H9!s2$gi2h2H8!s2$hi2i2H7!s2$ii2j2H!#kt$ji2k2H!#l8$ki2l2H4!s2$li2m2H3!s2$mi2n2H!$E$$ni2o2H1!s2$oi2p2H!tF%!#n/$;!s+$!#cq%i2q!#m-$!tD%q!s+$!#co08f7f4!#aa%!#]F,7f6O4Q3~O3e!~O$!$PK$V!s+$W!s+$X!s+$Y!sm$Zi2r2s!$R7$!#]I%!#vK$i2s1pn200112s01!$F9$C12Tf9f7f5f3f0O!up%U!s+/Q33g01DdS52Q30O1O6O4O!v4%V!u\-W!s2-X!s2-Y!s2'!tu,!t]%!$Gk0!#~c&212?!sX-!uU%?!sXNV!sXOO4!#f-%!#z?$FQ2Hg01F:S5!#Ri$FZ!$%x&E!$B-2!$?,054Q2JO3S55Q!$?#054!$AX'7O1O2Q2MQ!sK$!$>s%2JO2!$?,&1k!#7U&6Q!$$N'9Q!$$?$!tu$DQ3vf0!sI3;!sI&!$%F%3gQ11f1!$Ia-!sM$<!$$;$f1O!#7<$f0!#[<'f!sd$1f3!s[4?!s[&4!#iq'0!s8&5O2!#ov+A!#ip'Sf0!#e1:!$<l$O4S56Q52f5!#j5'0f@Q56O3!#qU$!se<6!se'7!sL$!#j;'!$E80!#j:$2Q2:O2Q2<O2Q2>O2Q53!#:%&!xl'Zi2t1s!u'$t!#h[257!#hO6!$FI8!t~<7!t~%O3!t_=!$+J-!sa/8O2S58O2!#6N-9!#9$'1Q59O3S5:eQ5:!#gM0Jf!#g:-f4!#g9/S!#iP&5;!#g+2N!$AE'7!#=q%S5<!#fo/!$@E$S5=!sa2!#?N-!#tt2!#VI44O2f2!#VF,1!s>&!$Tt$!#V/'!#D[?!#TF,!#Cb-3bQ4jO3!#Gf&kQ4fO3S5>O3Q3bO3!sC%3rQ5>!#E=&!#Ch?!s+$\!s+$]!s+$^!ua01!#>2+!#=V%0f1!#=V$!$O:$5?O2f0O!$5Z$5?O3!#<t:f0f>!#;J'!#6X%Ji2u!#8|$!#9j$ui2v!s6%!sF%v!s+$!#94/!y2,8O3S5@eQ5@!}g$!$?m$K!$B=%!$QQ2f0Q2?O2Q2@O2Q2B!zW&i2w1b!ul$wf1Q2Ig01G4Q1K!}i+!{q-2IQ2DO2Q2FO2Q2G!{A'1!#4y'kQ2mQ2j!s^'L!$8I$Q2!#eR+2nf0!$8CJm!vT$!$=1/!#}n$C!|J&;O2S5A!sU$u!sa$Z!|u65A!|k1B!|k+4Q5BO3S5CeQ5C!|k37!|3/7!|k2!#n:0!|h,8!s[/!~8$D!|h0!$Hq%5E!sa3p!sy&!#lc'f:!#lP+5EO!#q_$!#l@,!sq&!#l?/2aO2Q11Q2a!tm0Q4;!#qh&!#ky-47!tx%47!#k\2!#q:&!#ol-!#pe&!#kH-!s;'!sN+2cf>!#k+0!$I;&5FeQ5F!|e1!s%4!#dm%!#hR%g01GVS5G!s1%H?S5H!sN$>O2S5IQ!s?$!#j%0S!s%FXO1S5JO1S5KO1S5LO1S5MO1S5NO1S5OO1S5PO1S5QO1O1S5RO1S5SO1O2S5T!t<05RO2!s1'MO2S5UO3O3S5V!sL1NO2S5W!s4'KO2O3S5XO3!#jk'!u>%!uG+5VQ4Z!sp%Y!sH:XQ4\O3S5ZO3S5[!sK9!t>&LO2S5\!v>'VO2S5]O3S5^O3S5_!sa04Y!s}&`!sr'!w5%9!#eY%4!$m/&2S5a!sZ'Z!sZ&bO3S5c!#i'$S5dO!#m0'5e!xD&!s/+!xM-H!yK$!#m~15TO3!#o-25QO2!sz$!tE&\Q!w4'f!uu1V!st4W!#oc'5JO2S5gO3S5h!wD3a!vz-!s>/]Q5\O3!s'$S5iO3S5j!sa6Z!s:6^!xO;4ZQ!sp%kO3S5lQ5cO3S5m!vZ'n!vZ-o!vQ2!sq4!s;%!zV2OO2S5p!v@+qQ!z,@q!z,+rQ!x#0s!x#'s!tT4!w;2qQ!vo$!u10t!xe3!s/,o!t#3!s/,t!ug:!zH/=!zC'u!u|95UQ5g!uH%v!uR&!ss/g01IQ!s-%J:!s}$!#l@$g01J[!su$O!t;';!$d0$;!s9'!#Ci%O2S5wQ5v!vq3w!{r&x!u2=;!$e+%!xx+4!}z$y!{@+5uQ5bO!#r^+!vk%z!v5:!ux1!{Z,UO3S5{!u}$!xL+|!t{35V!u7,x!s~4kO3Q5y!sa%}O3S5~!t\&!tY3!tD&!v@$4P!we%2Q5fO3S60!s}1h!ue%61!s='!#579!{-&PO2S62!#y`%!sP04Y!z0&!s^+!vR&S6!vW/!yl'!v]5!v'5qO3Q!u_$64!u_:!uD+!u6,rQ!t>7!wlA5pQ5{!w^&S65O3Q!vy<!sf9g!sf,O3S66!sfC!wm&!vr%SO2!vY$S67!tP&8!wJ3!tb$!w4267O3Q5lO3S69!zV,6:!u$H62!uh/;O3Q!w&=6!sB>!tx5!sr$!t_/<!t_:IQ!#7^-!#;y'!#;G'`Q!#7#&!sq+=!sq&!s/~!s/=!u6267Q5XO!#9Z368!s:3\!wp%!ur3!sC'!#5d%!s?24Z!#8p%!ux2>!tv=!sA>:!sA=<!$%Mj!s$C!#QK7!s+&df4Q!$%\4!#QP$:O2f6!$$g-!$%Y14b!$%O2c!$%3^s!#x1OwO2S6?Q3rQ4y!#}~c!tIQ<O2S6@!$#Iii!#wqB!$#kC`Q6?!tU&S6A!sVA6?Q!$Q$-!u/_t!#x-Iy!#x-23bQ6@O3Q6?!#~Vd!v;F4yO4S6B!v>&C!t7Dd!xzJ!w@%@!#vJ,!u:Z!tbP6A!t8H!#|`KfQ!$]%%!$dI'6D!w]+!t5a!xg%!#]I94v!$&t,!$1+$6EO3!y9,4jO3S6FO3Q4vO3Q6E!tdL!|V]4j!#^^'!uP@jQ3hQ!$+p+!t`Cg01K<!s?5!tv6g01K`S6G!u:86G!te86GQ!{D&!sE;!~Y,!#4`-!sUC@!u[2g01L@!sW7O5O6!wZ~f!wZIfQ3`!{2'>!#e%$!wbG!#7#-!u2uk!u2Ik!u_0!u&/!#40EF!#40,!$'VV!#fl4!s+$_!s+$`!s+$!$`9$!#dD$ci2x5__x1!#c%$!#nI$!s%>hQ1!#c2$!#~K'6f5!#^S'3uQ4|!#jm&1Q!%Ds&6Q5DQ11f8f3!#_p-{!$$A28!$$A%4f:O2f9!#aH,5DQ5<!#bW%<O2S6H!#b?/!s?%9O2S6I!s3&6O2Q!sL3!$%-%37f9!#5x+!$&s+!#i{/?f@!#i{$7f8O2O2f?O2!$%;&6Q6IQ11f9f?!#sh'!#gn&2bQ1Rf>!#bS%Q1T!$%<&!#gs%!#tW&=O2Q17f=!{E%!$T@$!$&M$!sI+>!sI%>!t4'7Q1!t`$=f>!#et2!s+h!$&9Zxf0!#lb$!$v{%1U!$Ts%Q4?f@Q18p,1ifGQ14!$%M'7f8f:f;fCf=fPfQp,2Hi!$%R+!u_&Q14fFO2O2!%D}$l!s+$m!s+$n!s+$o!s+$!$$1-u!#mk:f4f2O6O!#nC$;!wx&2?!$~D$!#ms$2T!#mk1f0Q!%5e$[!x+&!#m^,f0!#mV12IQ2UO2Q2X!#mN4pQ2rQ2o!sV'R!#mN5s!#mNLr!#mN15;Q12!#mO/=O2S6J!}f+Q!%DK$3S6K!#m]%!sS'!#in'CQ!sB&Tg01Ld!s>'6Jg01MDS6L!s}&O6f6f4!vg5Y!vg/1R!tb%O!#q\/f0Q1TQ5!%Ed+6M!vuC2IQ1TQ40!#}c,!vx2vQ2xQ2u!sY'T!vx6y!vxMx!vx2!%9q&!v{0?O2S6N!sY$1Q!%H',6O!v{3!$^?$S6P!v~$!sE%T!sE%f?!t?${!s:&!#r546NO!#r5-6Q!#3m%Cf8Q6QO3S6ReS6SQ6R!#r82!%9i%6T!#3L%;!#r;$4:!~L/S6UQ3N!$bH&6VQ6H!#r$/>!#pq/!sZ'W!$<L+!#{g8!#Pw$2O2f1!#PX+!#POB!$F2P4!$F2B3bQ3h!#D&+S6X!#<p,6X!#<-Md!$?3,6f2Q11!#{a$O!s1$1f!v>/!#6:0d!$8u&fE!%Hq&fEfA!#{Z&!#4S,K!#4Y4Q1UQ6P!wG$g01Mf!y^$Q!xZ56TQ6UQ6VQ6W!wX7!$v7N!vpCg01NF!#R}/!$uhEg01Nm!$ug$!vF0!$zb$OO2!v'GO3O6Q6NQ!#40$?O2O6f8f6!#4036M!#7q/]!#4$'f0!#3j=2I!$-<%!s\%I!s\$Fp-0f0g01OIQ3vn0112w!%P0&!sm$=Q4@Q53!sn$3vg01OeQ3vf0!uH&!#:$$!$0i$V!s2-W!s2-!$8g$?i2y2E!$rm$!%1R$!$1G%fAf0f:O7i2z2Es!s:$!$wH$zi2{2H!%6n${!$8%>!%ZM'D!sL7!%ZH$!sL%Q2Ke!$8M+!ue&1020101f0O1!u+-w!tl%Q1ff0O6!wF'!$8]02Q1c!%]94eO4!%bL$1PD!sA3f2!{=/!}&&!{4U!#IN:d!#3P:3O6!#HjP!$0l'!#SZ,!#3UG!#3O'6Q1u!%ar$!#@q$7f1!#E_,!#3T4df0Q1?Q18f3!{V&!|=%!|1&!sm%!#9x&ef1O7O6!%XU0!%UI02Q1cp,3st'O1O6S6Y!sG9!%X=22!%X=26Y!$=c'2!u1%ei2|2LI!tf$|i2}2S!tr%}!uw$to").
Qed.
Lemma K_slots_other s : ~ gslot s -> s_slots st' !! s = s_slots st !! s.
Proof. intros NG. destruct (K_slots s) as [[E _]|[_ G]]; [exact E| tauto]. Qed.

Lemma K_slots_some s v : s_slots st' !! s = Some v -> s_slots st !! s = Some v /\ ~ gslot s.
Proof. intros H. destruct (K_slots s) as [[E NG]|[E G]]; [rewrite <- E; auto| congruence]. Qed.

Lemma none_of {A} (o : option A) : (o <> None -> False) -> o = None.
Proof. destruct o; [intros H; exfalso; apply H; discriminate| reflexivity]. Qed.

Lemma g_slot_free j : 0 <= j <= m_last_idx (MR st g) ->
  ~ In (fst p, sstart (MR st g) j) (map bslot BL) /\ s_groups st !! (fst p, sstart (MR st g) j) = None
  /\ (x_pend X = Some (fst p, sstart (MR st g) j) -> j = i).
Proof.
  intros Hj. pose proof (is_part _ _ _ IS _ _ _ j Hg Hj) as P. cbn zeta in P. rewrite (slot_start'_eq _ _ _ IM _ _ _ g_hosts) in P. unfold one5 in P.
  destruct P as (_ & nAB & nAC & nAD & nAE & nBC & nBD & nBE & nCD & nCE & nDE).
  assert (PJ : x_pend X = Some (fst p, sstart (MR st g) j) -> j = i).
  { intros HPj. rewrite HP in HPj. inversion HPj.
    destruct (Z.lt_total j i) as [LT|[E|LT]]; [| exact E|]; exfalso.
    - pose proof (sstart_lt _ _ _ IG _ _ j i g_hosts LT). pose proof stride_pos. lia.
    - pose proof (sstart_lt _ _ _ IG _ _ i j g_hosts LT). pose proof stride_pos. lia. }
  destruct (Z.eq_dec j i) as [->|NE].
  - rewrite HP in *. split; [intros C; apply nCE; auto|]. split; [| auto]. apply none_of. intros Hh. apply nDE. auto.
  - destruct (ALL j Hj NE) as [A|B].
    + split; [intros C; exact (nAC (conj A C))|]. split; [| exact PJ]. apply none_of. intros Hh. exact (nAD (conj A Hh)).
    + split; [intros C; exact (nBC (conj B C))|]. split; [| exact PJ]. apply none_of. intros Hh. exact (nBD (conj B Hh)).
Qed.
Lemma g_slot_free' j : 0 <= j <= m_last_idx (MR st g) ->
  ~ In (slot_start' (MR st g) j) (map bslot BL) /\ s_groups st !! (slot_start' (MR st g) j) = None.
Proof. intros Hj. rewrite (slot_start'_eq _ _ _ IM _ _ _ g_hosts). destruct (g_slot_free j Hj) as (A & B & _). auto. Qed.

Lemma gslot_range s : gslot s -> exists j, 0 <= j <= m_last_idx (MR st g) /\ s = slot_start' (MR st g) j.
Proof. intros (j & Hj & E). exists j. unfold cnt in Hj. split; [lia| exact E]. Qed.

Lemma other_slot_not_g m b j : hosts st b m -> m <> g -> 0 <= j <= m_last_idx (MR st m) -> ~ gslot (slot_start' (MR st m) j).
Proof.
  intros Hm NE Hj G. destruct (gslot_range _ G) as (j' & Hj' & E).
  destruct (slot_key_inj _ _ _ IS _ _ _ _ _ _ Hm g_hosts Hj Hj' E) as [Em _]. exact (NE Em).
Qed.
Lemma entry_not_g s m j : s_slots st !! s = Some (m, j) -> m <> g -> ~ gslot s.
Proof.
  intros Hs NE. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hj & ->). exact (other_slot_not_g m b j Hb NE Hj).
Qed.

Lemma entry_g_gslot s j : s_slots st !! s = Some (g, j) -> gslot s.
Proof.
  intros Hs. destruct (is_valid _ _ _ IS _ _ _ Hs) as (_ & Hj & ->). exists j. unfold cnt. split; [lia| reflexivity].
Qed.

Lemma hosts_K b m : hosts st' b m <-> hosts st b m /\ b <> p.
Proof.
  unfold hosts. rewrite K_groups. split.
  - intros [a H]. apply lookup_delete_Some in H as [NE H]. split; [exists a; exact H| congruence].
  - intros [[a H] NE]. exists a. rewrite lookup_delete_ne by congruence. exact H.
Qed.

Lemma live_K m : live_group st m -> m <> g -> live_group st' m.
Proof.
  intros [b Hb] NE. exists b. apply hosts_K. split; [exact Hb|]. intros ->. exact (NE (hosts_fun _ _ _ _ Hb g_hosts)).
Qed.
Lemma g_unlisted_K h : ~ In g (LS h).
Proof. exact (lists_notin st LS (old_lists _ _ _ _ _ INV) g NL h). Qed.

Lemma p_not_gslot : ~ gslot p.
Proof.
  intros (j & Hj & E). rewrite slot_g in E. pose proof stride_pos.
  assert (snd p = snd p + UNIT + get_stride (MR st g) * j) by (rewrite E at 1; reflexivity). unfold UNIT in *. nia.
Qed.
Lemma slots_pos s m j : s_slots st !! s = Some (m, j) -> 0 < snd s.
Proof.
  intros Hs. destruct (is_valid _ _ _ IS _ _ _ Hs) as ([b Hb] & Hj & ->). rewrite (slot_start'_eq _ _ _ IM _ _ _ Hb). cbn.
  pose proof (sstart0 _ _ _ IM _ _ Hb). pose proof (sstart_mono _ _ _ IG _ _ 0 j Hb ltac:(lia)).
  destruct (hosts_ok _ _ _ IG _ _ Hb) as (a & _ & GOm). pose proof (g_align _ _ _ _ _ _ GOm) as [A _]. unfold UNIT in *. lia.
Qed.

Lemma top_region_empty b h : m_maplen (MR st g) <> 0 -> s_groups st !! b = Some h -> fst b = fst p -> b = p.
Proof.
  intros Hml Hb Hf. destruct (im_hdr _ _ _ IM _ _ Hb) as (m & Em & Hmem & _).
  assert (Hm : hosts st b m) by (destruct h as [hm ha]; cbn in Em; subst hm; exists ha; exact Hb).
  destruct (aptr_eq_dec m g) as [->|NE]; [exact (hosts_inj _ _ _ IM _ _ _ Hm g_hosts)|]. exfalso.
  destruct (Z.eq_dec (m_maplen (MR st m)) 0) as [Hml'|Hml'].
  - destruct (@top_chain _ _ _ _ IM IG IS m b Hm Hml') as (t & j & c & bt & Ha & Ht & Htop & Hft).
    assert (t = g) by (apply (@top_unique _ _ _ IG t g bt p Ht g_hosts Htop Hml); congruence). subst t.
    destruct (@anc_hostslot _ _ _ _ IM IG IS m g j c Ha) as (bp & Hp & Hsl).
    pose proof (hosts_inj _ _ _ IM _ _ _ Hp g_hosts). subst bp.
    destruct (@anc_facts _ _ _ _ IM IG IS m g j c Ha) as (bm' & bp' & _ & _ & _ & Hj & _).
    destruct (g_slot_free j Hj) as (_ & N & _). exact (Hsl N).
  - apply NE. apply (@top_unique _ _ _ IG m g b p Hm g_hosts Hml' Hml Hf).
Qed.

Lemma gcnt_K sc' : gcnt st sc' = (if sc =? sc' then cnt else 0) + gcnt st' sc'.
Proof.
  rewrite (gcnt_delete st st' p _ sc' Hg K_groups K_metas). unfold gterm. cbn. fold sc. fold cnt. reflexivity.
Qed.

Theorem INVL_kill : INVL X' st' L BL LS.
Proof.
  pose proof GO as GOg. pose proof g_hosts as Hgh.
  assert (NGm : forall b m, hosts st b m -> m <> g -> b <> p).
  { intros b m Hm NE ->. exact (NE (hosts_fun _ _ _ _ Hm g_hosts)). }
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  -   destruct IR; constructor; rewrite ?K_regions, ?K_next_rid, ?K_reserved; try assumption.
    + eapply Permutation_trans; [exact ir_metas|]. erewrite map_ext; [apply Permutation_refl|]. intros [rid r]; cbn. rewrite K_frontier. reflexivity.
    + intros rid r H1 H2. rewrite K_frontier. exact (ir_metalen rid r H1 H2).
    + intros rid r H1 H2. rewrite K_frontier. exact (ir_brkfront rid r H1 H2).
    + apply (K_c (fun c => 0 <= c_meta_alloc_shift c /\ (c_meta_alloc_shift c = 0 \/ exists rid r, s_regions st !! rid = Some r /\ r_kind r = RKMeta /\ r_len r = 2 ^ c_meta_alloc_shift c * PGSZ))); [intros c U H; exact H| exact ir_shift].
    + apply (K_c (fun c => match c_brk c with
                           | BrkUntried => ld_brk L = BPUntried /\ forall rid r, s_regions st !! rid = Some r -> r_kind r <> RKBrk
                           | BrkDead => ld_brk L = BPDead
                           | BrkLive rid off => ld_brk L = BPLive /\ exists r, s_regions st !! rid = Some r /\ r_kind r = RKBrk /\ r_len r = off end));
        [intros c U H; exact H| exact ir_brk].
    + apply (K_c (fun c => 0 <= c_avail_meta_area_count c /\
        (0 < c_avail_meta_area_count c -> c_avail_meta_areas c <> None) /\
        (forall rid off, c_avail_meta_areas c = Some (rid, off) -> exists r, s_regions st !! rid = Some r /\ is_metakind r /\ PGSZ <= off /\ off mod PGSZ = 0
           /\ off + c_avail_meta_area_count c * PGSZ = r_len r /\ (0 < c_avail_meta_area_count c -> r_kind r = RKMeta))));
        [intros c U H; exact H| exact ir_cursor].
    + intros rid Ho. unfold X' in Ho. cbn in Ho. unfold nested in Ho. destruct (Z.eqb_spec (m_maplen (MR st g)) 0) as [E|NE]; [discriminate|].
      inversion Ho. subst rid. destruct (g_top _ _ _ _ _ _ GOg NE) as (H0 & r & Hr & Hk & _). exists r. split; [exact Hr|]. split; [exact Hk|].
      intros b Hb. rewrite K_groups. destruct (aptr_eq_dec b p) as [->|NEb]; [apply lookup_delete_eq|]. rewrite lookup_delete_ne by congruence.
      destruct (s_groups st !! b) eqn:Eb; [| reflexivity]. exfalso. exact (NEb (top_region_empty b _ NE Eb Hb)).
  -   destruct K_cf as (cf1 & cf2 & cf3 & cf4 & cf5 & cf6 & cf7 & cf8 & cf9 & cf10 & cf11 & cf12 & cf13 & cf14 & cf15 & cf16 & cf17).
    destruct IA; constructor; rewrite ?K_regions, ?K_areas, ?K_secret, ?K_metas, ?cf1, ?cf2, ?cf3, ?cf4, ?cf5, ?cf6, ?cf7, ?cf8, ?cf9, ?cf10, ?cf11, ?cf12, ?cf13, ?cf14, ?cf15, ?cf16, ?cf17; try assumption.
    + intros a ar Ha. destruct (ia_areas a ar Ha) as ((r & ? & ? & ? & ? & ?) & ? & ? & ?). split; [| auto]. exists r. rewrite K_frontier. auto.
    + intros sc' Hsc'. rewrite K_usage, (U1 sc' Hsc').
      pose proof (gcnt_K sc') as GK. rewrite <- (ia_usage sc' Hsc') in GK. rewrite Z.eqb_sym in GK.
      destruct (Z.eqb_spec sc' sc) as [E|NE]; [rewrite <- E; lia| lia].
  -   destruct IM as [M1 M2 M3 M4 M5] eqn:EIM; constructor; rewrite ?K_MR.
    + intros m Hm. rewrite !K_MR. apply M1. rewrite <- (K_MR m). exact Hm.
    + intros m b Hm. rewrite K_MR in Hm. destruct (aptr_eq_dec m g) as [->|NE]; [right; left; reflexivity|].
      destruct (M2 m b Hm) as [H|H]; [left| right; right; exact H]. apply hosts_K. split; [exact H|]. exact (NGm b m H NE).
    + intros b h Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [NE Hb]. destruct (M3 b h Hb) as (m & ? & ? & ?). exists m. rewrite !K_MR. auto.
    + intros m Hm. rewrite K_metas. exact (M4 m Hm).
    + intros z Hz. rewrite !K_MR, K_groups. cbn in Hz. destruct Hz as [<-|Hz].
      * split; [intros [h Hh]; exact (g_unlisted_K h Hh)|]. split; [exact NL|].
        split; [exact (proj2 (il_link _ _ IL g) NL)|].
        exists p. split; [exact (hosts_mem _ _ _ IM _ _ g_hosts)| apply lookup_delete_eq].
      * destruct (M5 z Hz) as (A1 & A2 & A3 & b & A4 & A5). split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
        exists b. split; [exact A4|]. destruct (aptr_eq_dec b p) as [->|NE]; [apply lookup_delete_eq| rewrite lookup_delete_ne by congruence; exact A5].
  -   destruct IL as [L1 L2 L3 L4 L5 L6 L7 L9] eqn:EIL; constructor; try assumption.
    + intros h. rewrite K_get_head. apply L1.
    + intros h. apply (dll_ext_metas st st' K_metas). apply L2.
    + intros m. rewrite !K_MR. apply L5.
    + intros m Hm. rewrite !K_MR. apply L6. exact Hm.
    + intros sc0 m Hm. destruct (L7 sc0 m Hm) as (A1 & A2 & A3). rewrite K_MR. split; [exact A1|]. split; [| exact A3].
      apply live_K; [exact A2|]. intros ->. exact (g_unlisted_K _ Hm).
  -   destruct IG as [G1 G2 G3 G4 G5] eqn:EIG. constructor.
    + intros m b aim Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [NEb Hb]. pose proof (G1 m b aim Hb) as GOm.
      assert (NEm : m <> g) by (intros ->; apply NEb; symmetry; exact (hosts_inj _ _ _ IM _ _ _ (ex_intro _ aim Hb) g_hosts)).
      assert (NF : x_fresh X <> Some m) by (rewrite HF; congruence).
      destruct GOm; constructor; rewrite ?K_MR, ?K_metas, ?K_regions; try assumption.
      * intros _. exact (g_partial NF).
      * intros _. exact (g_unlisted NF).
      * intros _. exact (g_rest NF).
      * intros _. exact (g_under NF).
      * intros Hml. destruct (g_nest Hml) as (pm & i' & Hs & REST). exists pm, i'. rewrite !K_MR. split; [| exact REST].
        rewrite K_slots_other; [exact Hs|]. apply (entry_not_g _ _ _ Hs). intros ->.
        destruct (is_valid _ _ _ IS _ _ _ Hs) as (_ & Hi' & Eb).
        destruct (g_slot_free' i' Hi') as [_ N]. rewrite <- Eb, Hb in N. discriminate.
    + intros b aim Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [_ Hb]. exact (G2 b aim Hb).
    + intros m1 m2 b1 b2 ai1 ai2 H1 H2. rewrite K_groups in H1, H2. apply lookup_delete_Some in H1 as [_ H1]. apply lookup_delete_Some in H2 as [_ H2].
      rewrite !K_MR. eapply G3; eassumption.
    + intros rid r Hr Hk Ho. rewrite K_regions in Hr. destruct (G4 rid r Hr Hk ltac:(rewrite HO; discriminate)) as (m & Hm & Hml). exists m. rewrite K_MR. split; [| exact Hml].
      apply hosts_K. split; [exact Hm|]. intros E.
      assert (Em : m = g) by (apply (hosts_fun st p); [rewrite <- E; exact Hm| exact g_hosts]). subst m.
      unfold X' in Ho. cbn in Ho. unfold nested in Ho. rewrite (proj2 (Z.eqb_neq _ _) Hml) in Ho. apply Ho. rewrite <- E. reflexivity.
    + intros b h Hb. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [_ Hb]. rewrite K_regions. exact (G5 b h Hb).
  -   destruct IS as [S1' S2 S3 S4 S5 S6] eqn:EIS. constructor.
    + intros s m j Hs. destruct (K_slots_some _ _ Hs) as [Hs0 NG]. destruct (S1' s m j Hs0) as (Hl & Hj & Es). rewrite !K_MR.
      assert (NEm : m <> g) by (intros ->; exact (NG (entry_g_gslot _ _ Hs0))).
      split; [exact (live_K m Hl NEm)|]. auto.
    + intros b m j Hb Hj. rewrite K_MR in Hj |- *. apply hosts_K in Hb as [Hb NEb].
      assert (NEm : m <> g) by (intros ->; exact (NEb (hosts_inj _ _ _ IM _ _ _ Hb g_hosts))).
      rewrite K_slots_other; [exact (S2 b m j Hb Hj)|]. exact (other_slot_not_g m b j Hb NEm Hj).
    + intros b m aim j Hb Hj. rewrite K_groups in Hb. apply lookup_delete_Some in Hb as [NEb Hb]. rewrite K_MR in Hj. rewrite !K_MR, K_groups. unfold X'. cbn [x_pend].
      assert (Hbm : hosts st b m) by (exists aim; exact Hb).
      assert (NEm : m <> g) by (intros ->; apply NEb; symmetry; exact (hosts_inj _ _ _ IM _ _ _ Hbm g_hosts)).
      pose proof (S3 b m aim j Hb Hj) as P. cbn zeta in P |- *.
      set (s := slot_start' (MR st m) j) in *.
      assert (OP : ~ (x_pend X = Some s)).
      { rewrite HP. intros E. apply (other_slot_not_g m b j Hbm NEm Hj). exists i. split; [unfold cnt; lia|].
        rewrite (slot_start'_eq _ _ _ IM _ _ _ g_hosts). apply (inj Some) in E. rewrite E. reflexivity. }
      unfold one5 in P |- *.
      destruct P as (P0 & nAB & nAC & nAD & nAE & nBC & nBD & nBE & nCD & nCE & nDE).
      destruct (aptr_eq_dec s p) as [Esp|NEsp].
      * assert (Hn : nested = true).
        { unfold nested. apply Z.eqb_eq. destruct (Z.eq_dec (m_maplen (MR st g)) 0) as [E|NE]; [exact E|]. exfalso.
          destruct (g_top _ _ _ _ _ _ GOg NE) as [H0 _]. pose proof (slots_pos s m j (S2 b m j Hbm Hj)) as SP. rewrite Esp in SP. lia. }
        rewrite Hn. rewrite Esp in *. rewrite lookup_delete_eq.
        assert (D : s_groups st !! p <> None) by (rewrite Hg; discriminate).
        assert (nA : ~ tbit (m_avail (MR st m)) j = true) by (intros A; exact (nAD (conj A D))).
        assert (nB : ~ tbit (m_freed (MR st m)) j = true) by (intros B; exact (nBD (conj B D))).
        assert (nC : ~ In p (map bslot BL)) by (intros C; exact (nCD (conj C D))).
        clear - nA nB nC. assert (NN : ~ (@None ghdr <> None)) by (intros H; apply H; reflexivity). tauto.
      * rewrite lookup_delete_ne by congruence.
        assert (NP' : ~ ((if nested then Some p else None) = Some s)) by (destruct nested; [intros E; inversion E; congruence| discriminate]).
        revert P0 nAB nAC nAD nAE nBC nBD nBE nCD nCE nDE OP NP'. clear.
        generalize (tbit (m_avail (MR st m)) j = true) (tbit (m_freed (MR st m)) j = true) (In s (map bslot BL)) (s_groups st !! s <> None).
        generalize ((if nested then Some p else None) = Some s) (x_pend X = Some s). intros. tauto.
    + intros s Hs. unfold X' in Hs. cbn [x_pend] in Hs. unfold nested in Hs. destruct (Z.eqb_spec (m_maplen (MR st g)) 0) as [Hml|Hml]; [| discriminate]. inversion Hs. subst s.
      destruct (g_nest _ _ _ _ _ _ GOg Hml) as (pm & ip & Hs0 & _). rewrite K_slots_other; [rewrite Hs0; discriminate| exact p_not_gslot].
    + exact S5.
    + intros k Hk. destruct (S6 k Hk) as (m & j & Hs & REST). exists m, j. rewrite K_MR. split; [| exact REST].
      rewrite K_slots_other; [exact Hs|]. intros G. destruct (gslot_range _ G) as (j' & Hj' & E).
      destruct (g_slot_free' j' Hj') as [NB _]. apply NB. rewrite <- E. apply in_map_iff. exists k. auto.
  -   destruct ISH as [D1 D2 D3 D4 D5 D6] eqn:EISH.
    assert (KN : forall q v, known st q v -> known st' q v).
    { intros q v. unfold known, SHd, get_shadow. rewrite K_shadow. exact (fun H => H). }
    assert (UN : forall q, unknown st q -> unknown st' q).
    { intros q. unfold unknown, SHd, get_shadow. rewrite K_shadow. exact (fun H => H). }
    constructor.
    + intros rid sh Hsh. rewrite K_shadow in Hsh. rewrite K_regions. exact (D1 rid sh Hsh).
    + intros rid sh Hsh. rewrite K_shadow in Hsh. rewrite K_tick. exact (D2 rid sh Hsh).
    + intros b m j Hb Hj. apply hosts_K in Hb as [Hb _]. rewrite K_MR in Hj |- *. apply KN. exact (D3 b m j Hb Hj).
    + intros b m o Hb Ho. apply hosts_K in Hb as [Hb _]. apply UN. exact (D4 b m o Hb Ho).
    + intros b m pm j Hb Hml Hs. apply hosts_K in Hb as [Hb _]. rewrite K_MR in Hml. destruct (K_slots_some _ _ Hs) as [Hs0 _]. rewrite !K_MR.
      destruct (D5 b m pm j Hb Hml Hs0) as ((v3 & K3 & E3 & R3) & K2 & K1 & Q). cbn zeta.
      split; [exists v3; auto|]. auto.
    + intros k m j Hk Hs. destruct (K_slots_some _ _ Hs) as [Hs0 _]. rewrite !K_MR. pose proof (D6 k m j Hk Hs0) as B. cbn zeta in B |- *.
      destruct B as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
      split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|]. split; [exact A5|]. split.
      * intros Hres. destruct (A6 Hres) as (B1 & B2 & B3 & B4 & B5 & B6). repeat split; auto.
      * split; [intros Hres; apply KN; apply A7; exact Hres|]. intros a Ha. apply UN. apply A8. exact Ha.
Qed.

Lemma kill_top : m_maplen (MR st g) <> 0 ->
  exists r, snd p = 0 /\ s_regions st' !! (fst p) = Some r /\ r_kind r = RKGroup
    /\ m_maplen (MR st g) * 4096 = round_up_pg (r_len r) /\ 0 < m_maplen (MR st g) * 4096.
Proof.
  intros Hml. destruct (g_top _ _ _ _ _ _ GO Hml) as (H0 & r & Hr & Hk & E & _). exists r. rewrite K_regions.
  pose proof (ir_shape _ _ _ IR _ _ Hr) as (_ & _ & L0 & _). pose proof (round_up_ge_k (r_len r)). repeat split; auto. lia.
Qed.

Lemma kill_nested : m_maplen (MR st g) = 0 ->
  exists pm ip bpm, s_slots st' !! p = Some (pm, ip) /\ hosts st' bpm pm /\ fst bpm = fst p
    /\ 0 <= ip <= m_last_idx (MR st pm) /\ p = (fst bpm, sstart (MR st pm) ip)
    /\ m_sizeclass (MR st g) < m_sizeclass (MR st pm) < 48
    /\ get_stride (MR st pm) = UNIT * size_class (m_sizeclass (MR st pm))
    /\ gend (MR st g) <= sstart (MR st pm) ip + get_stride (MR st pm).
Proof.
  intros Hml. destruct (g_nest _ _ _ _ _ _ GO Hml) as (pm & ip & Hs & Hf & He & Hsc & Hstr).
  destruct (is_valid _ _ _ IS _ _ _ Hs) as ([bpm Hpm] & Hip & Ep).
  exists pm, ip, bpm.
  assert (NE : pm <> g) by (intros ->; lia).
  split; [rewrite K_slots_other; [exact Hs| exact p_not_gslot]|].
  split; [apply hosts_K; split; [exact Hpm|]; intros ->; exact (NE (hosts_fun _ _ _ _ Hpm g_hosts))|].
  rewrite (slot_start'_eq _ _ _ IM _ _ _ Hpm) in Ep.
  split; [rewrite Ep; reflexivity|]. repeat split; auto; lia.
Qed.

Lemma dec_hdr_eq {T} (k : aptr -> Z -> M T) bail :
  m_maplen (MR st g) = 0 ->
  exists pm ip bpm, dec_hdr st' p k bail = k pm ip
    /\ s_slots st' !! p = Some (pm, ip) /\ hosts st' bpm pm /\ fst bpm = fst p
    /\ 0 <= ip <= m_last_idx (MR st pm) /\ p = (fst bpm, sstart (MR st pm) ip)
    /\ m_sizeclass (MR st g) < m_sizeclass (MR st pm) < 48.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_MI_WKill ()) [] "#0gSp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3p200g0000S10g00=`S11g01Q]S12f2O1pB1000!s+%Q12f1O1g00L;S13Q!sP$RgS14g004dS15p,2stp,1gO2S16O1S17g0033S18O3S19g01T8f0!sj$NCS1:Q10!s%$:Q11!s%$!s8&g008NS1;Q13g00<^S1<g00=@S1=!sG$1O2S1>O1S1?g00EQS1@!s>$>g00EeS1A!sj%F9g00@6S1Bg00FWS1C!u'$0G0S1DO4S1Eg00GIQ1BQ1Cg00GjS1F!tV$Dg00HHS1GO6S1HQ1>O4S1Ig00HfS1J!t:$EQ!s?+Kp,1pg00I?S1Lp,3st'O1O6S1Mg00X4S1N!ti$139S1O!u7%f2f1O4O2O3S1PQ1;g01USS1Q!sd%f0f!s@$RQ!uz$Q!u7$?YS1S!tz$1f0O3S1TQ!s6'p,1pO3S1UO3S1V!s[$;g008iS1WQ18f!vN$XQ1Wf1g009ES1YQ!wu&f2O2S1ZO1O!s/$[!t@'0p,1pQ1O!t/%Q1Tg01VaS1\Q1Z!sv%]O4O3S1^!t=+2WS1_g00a@S1`Q!xo%aQ1`Q1ZO1S1bO2Q1_Q1bg00:XS1cg00ScS1dQ!s%'g00;6S1eg00;[S1fO1O1S1gO1S1hO1!s4%i!tv%j!tv'1g003QS1k!t4&lg013YS1mg00AkS1ng01X0S1oQ1b!u[$3Q1Wg01YCS1p!ts&qg00`cS1rQ1]Q1lO2!s$3i203bpmpB0120O2i212ip!s4$!v$$si222!sE&2S1tO2!{0'tQ!{K=!u8'2f8O1g01ZPS1uf8!xp%p,1pf7f6O5f7!yB$!u/$;Q!yC$Q!y/&!xX%!wy%^Q1j!u#,S1vO2!t}'!tw'!tn%O2f!tL%s!ta=?Q1MQ!zt$Q!zo+3!zo'!sK$!zg,3!s8&!z5&Q!y~&Q!yy-3O2S1w!yy%!yv<Q1\Q1w!yq%xO4!s|&;!yI$!y\%wO1S1y!y\&yQ!xy%!xv+Q1k!sI&zQ1mQ1nQ1oQ1y!xb+Q1qQ1rQ1xQ1z!xP5!vJ1!w|H<O1Q1uf<!ww-;f:O5f;!ww,!wLB!w@I5!w@:5!w@E5O2S1{!w@G{!w@%|!w@8{O1S1}!w@&}!w@8!sI$~!w@-}!w@4|Q1~!w@=!v%H6f2!v%86!v%3WQ18f2O2S20Q1Wf2!v3/6O2S21!v3F21!si%2!v3721O1S23!v3%23!v37!sI%4!v3,23!v3322Q24!v3;!zEH@!zE%@!zE-?f>O5f?!zEL!w9@8f4!w988!w984O2S25Q1Wf4!w9/8O2S26!w9G6!si%7!w986O1S28!w9&8!w98!sI$9!w9-8!w947Q29!w95!uz?9f5!uz61f9!s8&3!u:$!#=3&1O3S2:Q1UO3S2;!v=05O2S2<Q1Wf5!v=/9O2S2=!v=@2:!v=$=!si%>!v=8=O1S2?!v=&?!v=8!sI$@!v=-?!v=4>Q2@!v;5!zHFD!zH%D!zH-CfBO5fC!zHL!wF:;f7!wF64f<!wF84O3S2A!wF$!wC0!zC$BQ1Wf8!wC/<O2S2C!wCAA!wC$C!si%D!wC8CO1S2E!wC&E!wC8!sI$F!wC-E!wC4DQ2FO!zX7!uk'5f=!uk85O3S2G!uk59O2Q1Wf9!uh/=O2S2H!uhAG!uh$H!zY%I!uh8HO1S2J!uh&J!uh8!sI$K!uh-J!uh4IQ2KO!z'UH!z'%H!z'-GfFO5fG!z'L!vq'7f?!vq88O3S2L!vq5!yG$MQ1Wf<!vt/@O2S2N!vtAL!vt$N!si%O!vt8NO1S2P!vt&P!vt8!sI$Q!vt-P!vt4OQ2Q!y\6!uW19O3S2R!uW5=!yJ%=!uT/AO2S2S!uTAR!uT$S!yv%T!uT8SO1S2U!uT&U!uT8!sI$V!uT-U!uT4TQ2V!yHTL!yH%L!yH-KfJO5fK!#4MN!v]-;O3!vZ5!xt$WQ1Wf@!v]/DO2S2X!#;G@!s~'<O3!vg$X!ss%Y!vg8XO1S2Z!vg&Z!vg8!sI$[!vg-Z!vg4YQ2[!y;4!uA'A!xu%A!u>/EO2S2\!u>I=!u>&\!yS%]!u>8\O1S2^!u>&^!u>8!sI$_!u>-^!u>4]Q2_!x}RP!x}%P!x}-OfNO5fO!x}L!vG'CO2S2`Q1WfC!vJ/GO2!vGI@!vG%!s^'HO2S2a!yI%b!vS8aO1S2c!vS&c!vS8!sI$d!vS-c!vS4bQ2dO!~~4!ts;A!ts1IO2S2e!x~%f!ts8eO1S2g!ts&g!ts8!sI$h!ts-g!ts4fQ2h!xFPT!xF%T!xF-SfRO5fS!~EO!u|;CO3S2i!v#/KO2!xX$!#MN6!sI&LO2S2jO1S2k!v,&k!v,8!sI$l!v,-k!v,31\Q2jfHO2Q2lO!}j2!tD3MO2S2mO1S2n!tD&n!tD8!sI$o!tD-n!tD7mfIO2Q2o!wPNX!wP%X!wP-WfVO5fW!|pO!uM3OO2O1S2p!uJ&p!#QD7!sR&PO2S2qO1S2r!#QP,`Q2qO1!u[7qfLO2Q2r!{x1!sy0QO2S2sO1S2t!sy1s!sy9sfMO2Q2t!vTL\!vT%\!vT-[fZO5S2uf[!{%O!u,0SO2S2vO1!u&1v!u&8!sZ'TO2S2wfPO2!y>$!#Z_%g00^TS2x!u@E_!u@%_!u@-^f]O5f^!u=FfUQ2x!t%<^!t%%^!t%-]f\O5f]fW!#^k,!#Jm9W!#YG9W!s8&!#YG=WO2S2y!#7}@!#R#$y!tV$!~t'!#5l'yO1S2z!z{&z!z{&!s$/!v,1fQQ!w1,!ut']!ut%]!ut-\f[O5f\fVfR!utCVfR!ut8V!ut3WQ18fRO2Q1WfR!u{/VO2S2!#\DF2{!t]$!u{4{O1S2|!u{&|!u{<fMg00[XS2}!|&-!{m$UfQ!u]CUfQ!#k#%2~!u`0MfUO3S3!vn+!#CX,MO3S31!#Th$3!#AC0QO2S33Q1WfQ!v%/UO2S34O1O2S35O2S36!v/:31Q1\Q34!u/$4O3S37!v2034O1S38O2S39Q1_Q3!#X,$S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2fEQ30!y4-!#W@+0!xM,2st!|~$3g00LUS3@!tm%f2p,1pO3O!}%$1000S3A!sZ/!sk%!sU+1!sU,!t7,!s~$S3B!#s$%3B!sg/3f2!sg/3!t>3g01[`!t5$2f1n20010!s#$12!s-%0i231!#jt$3i241b!s1$4!uf&3ApB1123!s+$4f0fO!~6$!um0O!~1$!tP+O!u9/!sL,PfX!sL/P!sL'!z3&`!||%`!||-_f^O5f_fYfUO2O3!#P[%2stfRfZ!sr/S!sr'g01]7p,1X!sM$p,2LSp,2IGfTf\f1O7!#6F,!yU%<g01^IS3CO1Q!#u4$3CQ1A!us$EQ1HQ3CO4S3DQ!#t=-!s:%EfUg01_XS3F!t<$O1O6Q1NQ3Cg01`iS3G!|:$0f]O2f0!}#$3g01b8S3H!tq1f]fUf0O6O2i252ai!wG$5!#:g%!t|0Q!tw13DQ3EfVQ!tP4Q!tK+^!tK,Q!tF4^fV!tF%!t@%!wP&e!wP%e!wP-dfcO5fdf^fZ!wP'!tcBX!tc?`!tc?`fX!tc%!t/AY!t/?aO!#;A$!t/8afYf!sZ$!ud$i!ud%i!ud-hfgO5fhfbf^!ud'!tU<[!tU?cO2f3!tU;df\f4O6g01cK!#4s'0Q11fefaO4S3IfY!#6z/!#|k%Q1IQ!#{R$Q1L!tI+S3J!#7A%3IO2O3S3KQ3@g00Ln!|'$1O1S3L!vs,?Q!sW+!tF+ffb!#:Q%3L!sK<gfc!sK%!#b#'!sJ5hfd!so+f1i262_H!yy$6i271!s1%7!#4A$n21!#4?$1012!#4H%i281apB2128Q3Kg01dg!vV'BLp,3ISHp,1pp,1gfffbg01f8fjf0O:g00DRS3Mg00A1S3NQ3Ng00ANS3!#8o%!#3/$S3PQ!s8'g01gOS3Q!#9b'fO2O1O3O2Q1n!s'+!{T%!}E,g01h]S3R!sY$!#<~,UQ3NQ3PQ1cQ1eQ!#|J%3SO2S3TO4S3Uf0O3S3V!wM'1g01ikS3Wf0!sZ'!s%+!sc&XO1S3YO1S3ZO1S3[O2S3\fd!y1&WQ18f0O2S3]Q1_!sl&d!s%:!sx&^O1S3_O1S3`!#~-$O1S3aO1S3bO2O2S3cO2O2i292v3!wr$9O2S3dQ1;Q!uhA!t1,eO2S3fO4S3gg01jIS3hf0Q18!#?5&!snAf!#>$$iO4S3jQ!sa%!s='!sf&!ud%g01kYQ3eQ1cQ3`O1S3kO2S3!#Ns'S3mO2i2:1q!ye$:g00ZBS3n!}y$!xa,gO2O1!#=t&!#6r,!wn-Q3\feO3Q!v:%!v4'!uA/3gQ3hQ3M!u>$!uA$!yy'!xb%o!yh/S3p!v+6!uc$Q3p!ud3!xT$Q3!#NK%3pQ!uX,!tZ&8f0f_g01l6S3q!#;G4Mf_fgf<O7O6!t>$d!u/J_!{n1S3r!u+=r!u+:r!u+&r!u+0!t>9`!}-C!wY3f!wY53m!#8$%q!#8$$q!#8$,pfoO5fpfj!~D$3f1!t&?h!x]6!sT=i!sT2!w$4f4!vZ;f4!vY325Q1_f4!vP-!uJ&u!uJ%u!uJ-tfsO5ftfnfjO2O3!#C{$!#=8'!tt2k!tt+!tT0U!#CY'!sO%Wf1Q3[O2fl!s=&XQ1_f1Q!#3#$!{^6f8!uS<8!uS4BQ1_f8!uS5y!uS%y!uS-xfwO5fxfrfn!uS0!u0-3!u024!u0$S3sfo!vk2!u3-!sT+5!u^%p!sQ&<Q1_f5!sQ&!u\5<!u\<<!u\4MQ1_f<!u\5}!u\%}!u\-|f{O5f|fvfr!x11!tt'7!tt%r!v_2!tt:?!tt<?!}Z8f!#zk$f?!t{0!s|3@!s|<@!ur4WQ1_f@!su+!up%p+01B!us$!s0$!uv,p+01Ap+01@O5!s2$fzfv!}V$0!tR2B!tR<C!tR4`Q1_fC!tR-!sY3D!v'9D!v'%D!s`&!u2,F!u2+F!u21Ep+01D!u2%Ef~fz!u23!t=$F!t=9G!t=%G!t=&g01mK!s]$!#@|,fy!vP$f}fVg00YhS3t!y/$!#6A6yO3S3uO!#7\/v!u=&1fHQ3vO3S3weQ3wQ!sm%1rQ1Y!$<R$3x!#<n-y!s]'p,3cntQ3!t&$zeS3{Q3z!sd'a!sL,2scQ1aO3S3|eS3}Q3|g00bTS3~!sH$!#UY,|O3S40!#r6%!#A>$0c;S41Q40O1S42Q41Q1UO1S43O3S44g00cYS45!#>m&3Q!yb$4!s1%1O1!s?$Bg00d>!|F&41f1!sI$f0O1!t6&B!#Sv$g00d[!#EW$O3i2;1ypB012;i2<1x!s1$<S46Q40Q42!u^&4!xz$UQ43!s7'3O2S47O<fpO4Q!tp$e<S48!u,&9!#;F%!sM%:Q48!ut,~O3S4;O1!sI'1Q4;O1S4<O2g00fPS4=!xH5!|/%3S4>!xF'4?!xS&!sl%?!s1+!sD%@!#<p&M!ss9BO3S4A!ss+B!s-$!#V4&!#V:'n\Q3eQ3kO2S4CQ1_!sx$e!t9+!s?%D!s?'l!sf1S4E!sN'eO2S4Fg01OIS4Gg01oD!t#%f1O3pB!#In$=2Ha!wE$=S4HQ4FQ4G!sf'!t$/!sF$I!#<y$g00gAS4Jg00gaS4KO1g00hMS4LQ!s3%1A7S4M!sP%hmS4NQ1!$9#$4Of!sE$US4P!yY$O4S4Qg00iKS4R!s8$g00iiS4Sg00jMS4T!s;'k8S4Ug00kWS4VQ4Vg00l7S4Wg01BVS4XQ!sQ&Q4UQ!sG$Q4Wg00lWS4Y!sB:m;S4Z!tt%mfS4[!uT$8O2S4\g00nIS4]g00o0S4^!sA$fO2S4_O4g00oSS4`O7S4aQ!t,9Q!t$$Q4_Q4]Q!sf&!#Hz%2S4bO4Q!sf%cO7S4dg00DoS4eQ4VO1Q!uC9Q!t:Hg01C^S4f!s7$bQ!uK&!#3g'4gO3S4h!tM&O7O8g0103!s|,WO2S4ig010Uf0f2Q3tg00>>S4jg00Z^S4!z;$lQ13Q4jg011Gf0f2O2Q4kO3dg012!~g$18f1O3O4S4mi2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!zR$Ai2B4__x!#Cg$!#45$!#BB$]Q1Wf0f!uJ$!|Z$oQ1!#iN,rf2!ul/p!|t012!#_H$Bf0!#cx,p+01LO2S4qO!}b$HfsO3i2C7__arith!tm$Ci2D6__sat4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G5cstr0!s5$Gi2H4cstr!s4$Hi2I3Hf!sA%Ii2J6heq_sc!s6$Ji2K7heq_cn!v8%Ki2L5heq_!#Mo$L!#:n+}!~y$f}g01oh!uE/BO2S4rO1O2O2eO8!#;d'!#xL4yO3Q3NQ1\Q4rf}O2g0217S4sO2O4Q18O3!#Ve$g00<@S4tQ1A!s_$CQ1Fg022BS4uO4S4vg023SS4w!t6$O1Q4vQ13g024dS4xg0266S4yg027HS4zQ4uQ4ug027cS4{Q4uO1g028?S4|Q1@Q1B!sG$vQ1J!t;+Q!t6%}!u0,2O3S4~Q!tA+O6O5!#=1+2O3!uC$9OS50f1!#:3&4xQ4yQ!tP'Q!tK&Q!tF2!t5/3O3f!t&23O3O2Q50f2O1!#Dp&i2M1g!zk$M!t6P2:!u8;1!t4'0O1O3f0!#Zh$!sT$3st'!vQ$:aO6!xK'!#iT&R!#i?-!#8i%51ei2N1v!sj$N!#Q|$!xG%Q51!{y$N!s+$8Q4t!s>$!y>4{O!$%b-!#Bc$2S52!#;p$2S53O4S5!#i@$!~g%mQ1n!#;V,o!uP,|O3S55!#Am-O2!sV$k!t-/EO2S56O1S57p+01AO2S58O3i2O1!$Vg$O!t{%f{!tC<1rQ1rQ3o!#<d$59Q58O2Q!tI458O!#Yr$!uu%!#yH052O1O1S5:O!#S%$!t6+m!sG'6!sG%;!tt+<!t>&=!tU055!s=&>Q1mf0!sT&!t^/O3i2P1z!tY$PQ!#D#%}Q3|Q!#C[4}O3S5?!#C[,Q41Q5?O1S5@Q43O3S5AQ!#CI>46Q5?Q5@!#B@%5@!#BQ'47O<fqO4Q5AQ49Q!#B-0!#AP&5B!#B1-5BO1O2Q!#B%:AO3S5C!#A4&5D!#B%-5DO2Q!#AvCCO3S5E!w~1!$e`/4CQ4EQ4HQ!#@:&!s%&4JQ4KO1Q!#@1%Q4M!s<$!s+%NQ11f4O2f2Q!#?}+5Ff!sA'3O2S5GO4Q!#@1%!#<u?g01DAS5H!vl$!s+$4_Q4bO3S5I!#>G&!#bH%2S5JO3g015;S5Kg01B3S5L!s_$!s+$!#=\%!s+%!s`$3^O2S5MQ5JO3Q!t2/5JQ4_O3!t7$O3Q5MO3!sK$!#>#%Q4iQ4m!#<p$!#<d$!#<[$!#<S$!#<K$i2Q4__x!{i%Qi2R4__x4!s4$R!vj0!{b-!#<p%5Nf2O2!{M/f3f!~+'mf2!#u_$O2!#kb$f2!#Sx%!#<v'!s+$Q!s+$Rf0!x`0EO3Q1np+01I!|w&!~z-MO2S5OO!ww$!#=5$!#='$!#<y$!#<o$!#<f$!#<^$!#<W$!#<M$!#<B$Q1k!~9$S5Pf_!#n_%!~6'5:!#5+%!z+%!#3R/O!#5f+S5Q!zM&mQ5P!#5_'RO2Q5Q!~1+Q3n!wn$=!v`1nQ3Mf0!#5S;FO2S5S!#?v$B!vT%!~s$!#4N-5;O2S5T!s~5!#4M0S!#4M$U!sq&!#6s1!#47$!t155<!s~03kf0O2S5!$E[$mQ3kQ5UO2!sb3!#4b74;!#4U/<!#4M%W!#4MB4;Q4<!#Og&<!#4M0rO4S5XQ5W!#4P8AO3S5YO1S5Z!#4S,Y!}1%[Q4=Q!#NA%S5\!sG'B!#46FDO3S5]!#46<S5^!#495!#433Q!#3XG!#3M&[Q11!#Oc$5_Q5IO3Q5K!~c1_!~c$S5`!~f%!~ZMQ!~823kQ5N!{9&V!$3=$!#G^0p+01J!}G5NO2!$67$!}DZ!zs%5<!u]$!s'$g02<9!s8%!ym0!xd/5ZQ5[Q5\Q!w<2!w64!#8'$!w;'g014W!w=9!wT@_Q5KQ4\!#MZ&6!w#;!vm&3kQ18!#85$bS5a!#bH&!v@YO3!#4S/!~E$5=!#3F,5T!{_%2O3eQ57f`O6!#4h+5>!#A11f0O!#Kn$7Q3QQ52O1Q!#o28{!{\$fX!#o5$!#BC653!#5E+!t^'5RO3e!sU9!|\'Q54O!s`;p,1pfg!t?1fJ!sD&g02<Z!ty2+01Ef|fTfOO7!#M5'!ud&3!#L,$CUS5b!#Bc&!w_$O2!sQ,!#7~'}O3S5cO2S5d!tL&5bQ5c!s\,!s<$2!{Z%!#c&&N!#c&0Mp+01L!#c&$!s2$Gp+01C!#c0%!#3u%>!tj'!t/$C!t/-4t!t/&QO1g02=j!s2$!t1%g02?7S5!v@$g01>FS5f!#xZ,5gO2S5h!uh$2@DS5ip+01!#J0%Q!s]%Q5f!#{9,5jO2S5k!tV$!sS$S!sS43^O1S5lO2S5mQ11Q4j!tn&U!tn$APS5ng00C8S5o!#yo&1S5pg02AnS5qp+01TQ!#zR%e!su&r!tL%sQ5of!un$2g02C<S5t!sU$!tS5_!#7c$u!tx$!sz$U!sz$eQ!sr'vg00D5S5w!s>&!s%A3ZO1S5x!#}'&!#}1%5y!s1'!#;6$z!$,b$!ug&V!ug$DIS5{!to13Ng02E[S5|!zk&0!#{+$!{:$O2S5}Q1<Q10!sn&W!sn$F8S5~f0O!uF'W!u--!x@+60!s,%1g02GGS62g02HXS63g02IfS64!#OT%0O2S65O1S66!$/7$!ti,Q!td+2!td-S67!s,%8!tM0hO1S69g00@TS6:Q3sQ1YQ!t#%;O2S6<!t{3g!tn%=Q5ng02K;S6>g02LKS6?!s^&@Q3s!y%$6A!sc0dQ3X!sc%BQ5nQ!s^$M[S6C!s^&D!s^+E!s^/3YO1S6FQ1<g02NkS6G!zP$@Q10Q6G!$8_/6GO4S6H!$8_/!s:%Ig02P:S6J!%0J$2QJS6K!#S_&O6Q5og02RZS6L!sG&SjS6Mg02U;!sL+1S6NO2S6Og01F:S6Pi2S2arn10112S00021012800S6Q!u7+3kQ4jQ4jQ5wQ1`!u`&R!$@g$6Sg00>^S6TQ6:!#CH%6RO1S6U!v%$f2O2Q5wf2Q1mQ6UQ1r!wf$!#oP'!#q2$5oQ6RQ1cQ5xO1S6VO2S6Wn!$?0&20000S6X!x52!|m$1S6Y!tl'nQ5oQ14!to&Z!~4'6[Q6:f!#G:$M!tU$Z!~8'!s%'3a!|^-6\!#8-'!#_{'6]O2Q4k!ta3^!|p$f0!ua$!#3e$5!s,Mg02VGS6_g02WVS6`!#C6%Vg02XcS6ag02Z0S6bO1!s@&U!#i~$O5S6c!wy%<!wy$112300Q6_Q!sk+UQ6aQ!sa-T!sa,di2T2gh!sg2T00p+01SO5i2U8offset3!#cQ$UO4S6ep+01RO5!#3c/UO1Q!#3^'67O2!#39/VO1Q!#34/VQ61Q62Q!~N?4!#44/O2!sa,9Q6:Q3Wf3!#}W$6fQ!~=%g!sI,=!}K%Q6@Q6f!xk%h!sD,!}i&Q6D!sD+i!sD,FQ!{Y+V!{Y,6SQ!{A+6U!s^$S6jf4!{<%4!{<,6f!{</S6k!u3$!{+3!t=,!zt'!z\%4Q!yx8!w&$f0!tE&l!x7$!yU%!s,IQ6d!y>BT!y>2S!y>,m!y85!tl-101i2V2b!#S{$VO4i2W2b!#Mk$WO4i2X!y[&16!s:$XO4S6n!#>d+!#?z+RO1!#Hr$Qp+01Kp+01GO2S6o!#Na%3S6p!#?G/!#>4%Q!#:n'Q5h!}b/q!#>X+!#?,'!#>l6!#>X3Q5p!wg&TQ5sQ5oQ1rQ3hfS!#px$6rQ1mQ3bf!xO$sO2S6t!s@$Q!|+F!{Q5Q6t!{R0!|Jd!t|&U!tb%!ty%4O2S6uO2S6v!|g?!|R0!|B1!|2N6jQ6v!|$$Q6vQ!{i71!{i<!sX$!{j4100Q!{^m!{8D!{2'!{+,Y2b!s<%YS6wO4S6xQ!zLBk!z<6!z$1T!z$/S!z$0R!x&-!s6&!#;q-S6y!sG%!#EI$!{0+!#E8,TQ5vQ!#D21!zG$}!yvG8!y+0<!y+0A!y+0E!y+=!#=@'!xR$!#;k$U!#;k,!x9zp!}9%!#:Q&p!we$!}H1T!}HCy!#ED/z!}K2U!vS3U!}KLT!xG2T!xG3{!}U9U!}U0U!}U0U!}U0U!wO0U!}U:{!}U&{!}UBU!}U4{!}U9!vu$!#:A%p!#?#$!s,M!x65!#:>2S!#:>1R!#:>+|!~+QS6}O4S6~!}vC!}b1S!}b/R!}b0Q!xA2Q!xA270!}b/R!}b6S!}b6T!}b5!z5:8!y90:Q3WfN!#AQ$71!#AQ$7!y\-!#AQ,71O2O1S73!y^/!#AQ'!sD'4!ynL!#A:$71O2S75!#Ig571!#AQ/76O!#AQ=U!#3:+Tf0!s|&7p!ypj|!#3=8Q!#3=0P!#3=1S!#3=A70!#=_<T!x'3T!#3:H!#?S&!#?f%!yp18!#338T!xx,M!xx&9!xx&:!sI,!xx/9!xZ%;!sD,!xx/!sD&<!sD,!xx-T!xx=9O2S7=Q7!{d$wQ78!xz-9!xz1>!#43>T!#43278!#43<Sf0!tH&?p!#8X%!s,L!y/5!#462R!#461Q!#46'7@!#46HS7AO4S7B!#4-3!#3r'RO1!#Q{&!$L]%!yJ'Q!#4#/P!#Ee$7C!y8,!$W~-7D!vy%E!#4,-Q!#4,5R!#4,5S!#4,4!{$:8!z3/!yv1!yf1!yVN7=!#3E+!y170!y116^Q!x[l!x57S7Fp!~m%!~|/O!~|2R!~|CE!~|=S!vz3S!~|36z!~?-S!~?,L!~?&G!~?$!sF,!~</G!yY-S!~91!sA2!w^-S!~6=GO2Q6y!#?$%y!~3-G!#Zp3!~0:S!#?=3y!~0=Rf0!tB$p!#7H%!s,L!x;5!~,3Q!~,2P!~,'!~&CS7H!}w'1fPQ1!#Q~0Q7FQ!#Qn'P!$3_:p!$GC%7I!$3e1JO2S7Jp!#|:%7KO4S7LQ!$2H%0Q5ef0!#Xz/Q!yo+S7M!vF%C!tK&!$3/%!t9$!sh,!tY4!tk9CO3S7!#q;$!%SJ$!#}~/KO2S7OO1S7Pp!#TZ$O2O4S7QO3!$#U-Q!s7$7MO2!|E%!th'8Q1=!tB'!%$E'!s~%3Q2!$|d74~Q1\Q5Op+01I!%#p&!$z=&p+01N!$wT-4p!$xH-!$pe85!$pe=!x~$O2f!%?1$!$ph4!yV$f6!#t\$!$?K;7!$?K'!vY-RO2S7R!u$%2Q!$?X/!#r10!#rI%!#pz&!s>+9O3!#r51!xCHf:!wb%!$+<-:!sq+!xO3UO2S7!$'O%Q!xL'T!xL3T!uW%!zK+[!#5<-4f:O3i2Z3A16pB112Zi2[2A!$Eg$[i2\2K4!s2$\i2]4GOpm!s4$]i2^4Hg!s4&^i2_3NEb!s3$_i2`3H!s@&`i2a2Ep!s2$ai2b2Hf!s2$bi2c4Hpm'!s4$c!{d&!z&0!v;+f1f0!zX%N!$Tk&!v`5!%qW%3!$+<+!%>Q9!sX,3f!z_&!xh0PO2S7Up!$HE%7V!{&/!sb,4f3!#Qo&!{7,!sE,5f4O!{DF!sW,6f5O4!{QBSO2fb!{Q>T!su,7f6O4fc!{^?!sS,8f!%`L$!{k%7!|E%!{\@!sb,9f8O4!{i9!sK,:f9!vd%!{v'g016`!sI$!vR-;O3S7WQ7W!{f&1rf:!{^:XO2S7X!{^%TO2S7Y!$5`$!{I+^!#6n,ZO2f:!$]:&!$=$&7WO2!$2o7f=!$@E0f=O1!$2r$7[!$2rAf=!sV'!$2u%!s3$O!$2y/:O4Q7[!$2v'f?O!$@7+f?!sT$!$,B,g00e_S7\fAQ1nf8O3!$2b+5bf!$ZF0!te$!s%,g01;GS7]Q4Kg01;gS7^g01<SS7_!sD%=<!s-&e!w~$f!#>T%g01>dS7`!sC%?MS7ag01?lS7b!#F2$cO3S7dQ!sH$Q7bO2S7e!x@$@KS7fO2!$/F&O3S7g!$@h1!$@L$!$@m,5O2f3!$@m+!$@[-S!$/jU!$4@$b!$?}%60O2O3S7h!$4@,JQ5MO3S7i!$45'!$X+&!$Wj?f!s+4!$At$Q7iO3!$AN$g02[G!v2$hO2!$A$'KQ4_!$1I&8!$5JF!s+$Q!s+$Ri2d4__x!#FR$dQ!xO1!z`&1mf1f4!|3$f2f3O2S7j!z}+!|W+1!$A-%f3f4O2!|;-f2f5O2O!sF$O!$NS,!$A>:!s+$df0fgp+01]!}N2aO2S7k!}0$fCfL!$1|%Ci2e7__sat17!s7$ei2f!s7&8!s7$fi2g!s7&9!s7$g!$3vA8!#<@L!#3g,f:O4S7l!#<P3Q!s:%nO2Q7Y!#<3$m!#<32mO3Q7ZO2O4!sT$e!wZ$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$!$cS$!%;X$ci2h2bo!s2$hi2i2br!s2$i!$hV$i2j1nn200112O!%/4$12j12Pfyfufmf^f]fUfTf!%/^$:Q3QQ7J!$5y:p+01Bp+01Jf^!$5|'0Q5eQ7L!#60/P!#60,n!$Ar&!$5C%m!s^-p,1pQ!sH-!#F<+C!#F<&!#MF'!#fO:f0!#f,Rf!#e@3!#^p0!#^`0!#^PM75fT!#Q~$TQ!#^,E!#xX-T!#xX8Q!#^BNS7o!s0&!#^EPRp+01Lp+01HO2S7p!#I$+:!~|-!#?Z7p+01DQ3!$th%O1O6S7q!#?T5L!%<I+!t&$5!xJA7q!x@Qp!#MR$O2Q!uyVQ7pO3fz!u^DF!u^0!u[6N!%>~,4t!sp,!sO4O!$P9$S7r!zy%!sM%!v/'W!v/2XO1f0!v-0Y!v-3Y!v-6J!{K-Y!#V?+R!#V?%s!#V?-Y!#V?0s!#U|,Y!#V?0!sA2!{w-Y!#V?<sO2fX!|#%X!#V=,s!#V=@!|<,Y!|<3X!$%n<Xf0!t?$!vh%5!s,M!#V#/X!#V#1W!#V#9!#V_2W!s^2V!#af+t!}39Vp+01Pp!#J@&uO3i2k1!#7v$k!#Vo$p+01K!z]'!y9+!v9%W!xh'3Q!$;g&p!#K>&v!z;%!x}%!~9$w!x`+W!y$%!$m4$7vO1!s@/!xz+?!sA$!$=y%!sE+!x~+C!sE8FQ1<Q!$:I16HQ6IQ6J!tj%1Q!$9x/6OQ6P!v<%!$9B/7x!s{+!$9B17vO1S7!&7l$Q!$9:-7yO1S7zf0O2fV!z0%VQ1mQ7zQ1r!%=F/!#8R%oQ7yQ6VO2!z78WQ!$8u4!tJ%{!#f$&6:fV!$8r+7{Q!$8V5!zi:!xi%f0!$8RUQ7u!#\],g02[jS7|!#At-OO2S7}Q7|!yLAf0O1Q!y-5p+01LQ1Yf0!y0;f0!#MH$L!y2;!sG:FQ!xE<!tZ$!xA4!s>%O1S7~!su&!xH1~Q1r!t}&!xK5!s{&!xOO!tT%!xK7!sB&!xOIQ7up!xD]!$M1,V!v\+V!wb,K!}m$}O1O2S8!$0&,!}p/}!wF%K!wF-V!}s1!sH9!}vCO!}vK8!s{,!}v3}O1S82!x[582O1S83!td&fU!xW%UQ1mQ83!xW&K!#o[,84!xZ,82!xV=V!~#7!tS$5!xZ-U!xZ,85!~#NU!v5$!u'&S86p+!$-^CS87!s0+8!xX-!}c/f0!y#-S89!y&187Q89g02]9!#Hx-BLp,2ISp!$T9&Of^!tf$fZfvO:g00^nS8:Q7}!t|&Q10g02^IS8;Q!%$~%2_VS8<!yY$U!}y+Q4kO3S8=!sK%Q8<!yW$!sF4>g02`cS8?Q10f0g02a:g02aVg02bbg02co!tr$O4S8@O3S8A!#^,&!#f-80!#][/4e!sK$O3O1S8B!s]&1!$K{$e=S8Cp,1X!#;:&f0O2S8DO3S8EO5i2l1spB212lQ!%M~$8:Q!#`#'!s6$;!uQ-?!#6H-QO2S8F!u`%M!u`+G!v$0!sF5HQ8AQ8BQ8E!#sM%8f!#m&9HO3Q7VO4S8Ig02fL!#N79P!sR$!u$$fdO8O6Q8;Q8=Q8>Q!w5$Q8IQ8@!#aw+!#aZ88I!vq;!vn-Q!vi1Q8IO2O3O5!#o@>I!#d&$8F!u}&O4!vt67R!vE%N!vE&!yd1!sC3!v_5p,1pft!uq&GQ8H!uq%p,1p!ur$S8J!uu@!#wK$!uv,S8K!yl1L!u|=p,1pO2O3S8M!v$&!#IV8,1gO2p,2aiO2O2S8N!sO+!th0f0!tH/!#Cu%!u/-8N!sF,S8O!zt$!sA,!tJ+<Q3Cp-0f0Q4GQ5a!#7+$k!#7+$!s#$i2m1!#V^$mg019W!s|'f0O6Q5ag01OeS8PQ5a!#V,$n2H!$f6$n!s[$7Q3@Q8OO1eQ8Kp,2HgO6Q8L!#49+Z!#91'Z!#9S/!|O-SO2S8QO1S8Rp!#@$$O1S8S!s],!#9hBS!#9hI!sx+!#9e1!tK%T!#9e5TO1S8!#7e$O2fY!#9e$YQ1mQ8U!#9e%O!#?>68T!#9b<Z!#9b5!tP%V!#9b,Y!#9b,V!#9bMY!v/$!u$&p+01X!#9J$!s,,S8W!s0+X!wl-!#9Q'[!$MP&Zp+01Tp!#JN$!#9_+Y!xL18WQ8Yg02gd!#m<4!s'$Kfbf]O7!{F,7|!}0+7|!$]=/7|O4S8Z!$]=/!s:%[!su$g02i6S8\!#4P/7|!#4P&!sy'8ZQ!sW%TQ!sR/!tI'3t!s1'!#[c$!tc6!sh+U!sh/!%v8$<!#G\&!s[<W!s[4!ur0f1!u,1!w?'`!|:+`!{[EY!{[Q`!{[3!}7-YO2S8]O1S8^!{j6^O1S8_!v&$!#{E$Q5wf_!zW$_!{j&U!{j8^!{j=`!{j7!tP$`!{j-_!{j-`!{jN!t{$Y!u$&S8ap+01^!{f%!s,,Q8aO3S8bi2o2PrpB112oi2p2E!#yB$pf1!xUDX!yt1NQ7|f0!#v0$!{Q1!s@$1O2!xe/g02jF!|<'IAp+01Zf2f1O5!&2$/6GQ6G!%vQ56G!ta+!y/'f2!y#$!t^-6Gf1O2S8cO3S8d!sc$!%hS,2kWS8e!#9|$f!s}$!v\$]g02lfS8g!%-3$S8hO3O2O2i2q1k!~b$q!%ad%S!%fE&O2!u&B!tK%!t4/^Q!s~'!sy9!{|,c!{|+c!{|E\!{|Qc!{|>\O2S8iO1S8j!{|6jO1S8k!xt$!#{p$Q5wfb!zi$k!{|&X!{|8j!{|=c!{|7!tP$l!{|-b!{|-l!{|Nb!uK$!u$&S8mp+01a!{u%!s,,Q8m!$wA$!x7L`!x7<!z}S3!z}08cO3!t:3aQ8gf3!|r%!t@5!yI,g!yI+g!yIE`!yIQg!yI>`O2S8nO1S8o!yI6oO1S8p!wL$O2ff!yI%f!x6$p!yI&\!yI8o!yI=g!yI7!tP$q!yI-f!yI-q!yINf!uK$!u$&S8!tq$e!yB%!s,,Q8r!yI$!xVL5!xVDcQ8gf5!xV5!t/J6!#5^5!#k=$!t62dQ8gf6!t63!y^,k!y^+k!y^Ed!y^Qk!y^>dO2S8sO1S8t!y^6tO1S8u!wa$O2fj!y^%j!xK$u!y^&`!y^8t!y^=k!y^7!tP$v!y^-j!y^-v!y^Nj!uK$!u$&S8wp+01i!yW%!s,,Q8w!&0r3!xL78!xL64!xL7fQ8gf8!xL,!s}A9!s}65!s}'1!%sS+!#;x$!t4,gQ8gf9!%8/$O!%k>,o!yR+o!yREh!yRQo!yR>hO2S8xO1S8!#iv58yO1S8z!wU$O2fn!yR%n!x?$z!yR&d!yR8!#i|=o!yR7!tP$!#i|-n!yR-!#i|Nn!uK$!u$&S8|p+01m!yK%!s,,Q8|!&4`,!xM7;!xM67!xM-!%vm&!xM3jQ8gf<!yw%!yY&!%vo+!sS3kQ8gf=!yM'!xx&23!xx'23!xxEl!xxP23!xx>lO2S8}O1S8~!xx6~O1S90!yH&fr!xx%rQ1mQ90!xx&h!xx8~!xx<23!xx7}O1S9!#jQ-r!xx,91!xxM2!|e$l!u$&S9!vz$1!xq$!s,-Q9!%8j%!%`h&7O2Q1_f7!ws4nQ8gf@f8O2O3g02n4!#H[+fA!x4$5!sl$:g02oES93Q93!#3I+9!#Q#&B!s=$!%`Z+Q93O4S94!%_Y/!s:%5!$G`+BO3S96g030VS97!zW093f0O2S9!&{J$g031hS99!#n5$!%~A&!$I3-!sq$:g033<S9;O!$I;&!uv$9;Q9:O!%Uw$rQ9:Q9;O2g034IS9<!tD$Q96f0!#5v$!s$%i2r1!$2A$r!#61+1Q6Lf=O1Q6Mg00VfS9=!u&'1S9>O!v7+1g035ZS9?!sT$8eO!$5P$3g036kS9@g0388S9Af>O1Q8D!#MA-!}l71!}l04e!sK$O3O1S9!&J5%i2s2a!$Hg$s!zc&!w{$Q!wv@94Q95Q2iQ!wB/!w8&Q!w3?CO3S9CQ!w-7C!w-,!sG&!w%'2i!w%1!v|8>O1Q!vh0Q9?!vD%!vc+Q9@Q9Af?!vY'!uz'!ut,!#3{+8!#3{'8!#3{C21!#3{P8!#3{<21O2S9DO1S9E!#3{49EO1S9F!#7[$2fw!#3{$w!~h$F!#3{%m!#3{69E!#3{<8!#3{5!tP%G!#3{,w!#3{,G!#3{M7!uK$!u$&S9Hp+026!#3t$!s,,Q9H!#3{$!z5H!~c+EO3S9I!zBT!s]$J!zB8J!zB,J!zB19I!zB;!u&QFO3S9K!u&T!s]$L!u&8L!u&,L!u&2K!u&7!|D0B!|D7B!|D7C!|DG<!|D+<!|DE5!|DQ<!|D>5O2S9MO1S9N!|D6NO1S9O!|l&f!$|Z$f{!{1$O!|D%21!|D8N!|D=<!|D7!tP$P!|D-{!|D-P!|DN;!uK$!u$&S9Qp+02:!|=%!s,,Q9QO!&8D+!z@LHO3S9R!z@T!s]$S!z@8S!z@,S!z@2R!z@1!tqJIO3S9TQ!#=o4!v+$U!t{+1!t{;!sg$V!t{8V!t{,V!t{2T!%u@$!ty1!|5$F!|57F!|57G!|5G@!|5+@!|5E9!|5Q@!|5>9O2S9WO1S9X!|56XO1S9Y!|]&p!%hF%5w!s0$!{$$Y!|;&5!|;8X!|;=@!|;7!tV$Z!|;,!t6%!|>,Z!|>N?!uT$!u1&S9[p+02>!|7%!s,,Q9[O!&A\0!zEBKO3!zB63O2S9\!zB+4!zB;LO3S9]!zB8]!zB,]!zB1!tJ+LO3f4!zL199f5!t;;MO3S9^!t;8^!t;,^!t;131f5!t1'!{U0J!{U7J!{U7K!{UGD!{U+D!{UE=!{UQD!{U>=O2S9_O1S9`!{U6`O1S9a!{}&p!&#,$!{U&D!z?$a!{U&9!{U8`!{U=D!{U7!tV$b!{U1D!{U-b!{UNC!uT$!u1&S9cp+02B!{N%!s,,Q9c!#8m-9f7!yS;PO3S9d!yS8d!yS,d!zh:PO3!$p#$!y]1!t//QO3S9e!t/8e!t/,e!t/:!sd$ff9!#\t0!zg$N!zg7N!zg7O!zgGH!zg+H!zgEA!zgQH!zg>AO2S9gO1S9h!zg6hO1S9i!{7&p!$JJ$!zg&H!yQ$i!zg&=!zg8h!zg=H!zg7!tV$j!zg1H!zg-j!zgNG!uT$!u1&S9kp+02F!z`%!s,,Q9k!#7>1!yT1SO3!yQ7!sF+TO3S9l!y^,l!y^:TO3f<!y[-!sl1UO3S9m!sl,m!sl:UO3f=!#]b'!zG'R!zG7R!zG7S!zGGL!zG+L!zGEE!zGQL!zG>EO2S9nO1S9!#q759oO1S9p!zo&p!$=2%!zG%L!y1$!#q=%2A!zG8!#q=<2L!zG7!tV$q!zG1L!zG-!#q@M2K!uT$!u1&S9!tt$J!z@%!s,,Q9r!zG/!y61W!xb%W!$gP-fX!zY'!y=4XO3f@!y=4U!y=7U!y=7V!y=?!sx-V!sx7V!sx7W!sx;!z5,P!z5+P!z5EI!z5QP!z5>IO2S9sO1S9!#qf59tO1S9u!z]&p!$5d$!z5&P!xw$!#ql%2E!z58!#ql<2P!z57!tV$v!z51P!z5-!#qoM2O!uT$!u1&S9wp+02N!z-%!s,,Q9w!#kC'!xB$X!xB7Y!xB7Z!xB=!sa-Z!sa7[!sa9!x{,T!x{+T!x{EM!x{QT!x{>MO2S9xO1S9!#q759yO1S9z!yK&p!$~Q$!x{&T!we$!#q=%2I!x{8!#q=<2T!x{7!tV${!x{1T!x{-!#q@M2S!uT$!u1&S9|p+02!%@N$!s,-Q9!#q@+!x'$\!x'7^!x'9g039G!~}-MQ9=!wZ+1S9}!ym$S9~!sJ+g03:[S:0!sO0Q!s6&!#ho%!zG-g03;oS:1!sU21!sU89@g03=FS:2!sU22!sU=>_S:3!sU23!t[=@4S:4!sU24!sU=AOS:5!sU25!sU=BoS:6!sU26!u2=DJS:7!sU27!sU=EcS:8!sU28!sU=G<S:9!sU29!u29AQ11Q1DQ1GQ10O4g03HWS::!sc2:!scE1O4S:;g03IhS:<!sf2<!sf8!sU$K<S:=!sU2=!w-=LNS:>!sU2>!sU7g03M\g03NoS:?!sW2?!sW3!tZ%0UVS:@!sR2!s6+1!sS%!#3%&!s$9S:A!#6O$9~Q:AQ!#5w'Y!#5w'Y!#5wDR!#5wPY!#5w=RO2S:BO1S:C!#5w4:CO1S:Dp+02N!#5w$Y!#5w'YQ1mQ:D!#5w%N!#5w6:C!#5w<Y!#5w5!tV%E!#5w0!$MR,:E!#5wMX!uT$!u1&S:Fp+02!$r_$!s,-Q:FO3f0!wS&!$Lx&2\!wS+\!vY>UO2S:GO1S:H!vY6HO1S:Ip+02Q!vY%\!vY+\!uC$I!vY&Q!vY8H!vY=\!vY7!tV$J!vY1\!vY-J!vYN[!uT$!u1,2Z!vO%ZO5S:K!vB-!z|+]!$Pt%2\p+02Vp!yo'L!$Pw&g03P=!v3$!}3$WQ18Q:HO2Q1_Q!v]&!#?N%W!tm'Q!&B+22VO2S:MO1S:NO1S:O!#Gi$:OQ1cQ5yO1S:PO!%:4+!x<+]!x<+]!vX7!sw$!%f#$S:R!v[+]!v[-Q!v[JS:SQ:L!va$O5S:T!tO-!vI+^!vI']p+02Wp+02S!$T?,:U!u/1:LQ:UQ3!s91O2Q:Tg03QXS:V!uO+!tK,g03R!u,$18O2g03SOS:W!#5x$!s<&3Q:R!z$%14!w%/WO2S:XO!$+P$Q4jQ!s^+!sN1XO2S:Y!sN%!$`h&!vw'f1!vc+a!vc,!sf1ZO2S:ZO!$,H9S:[!vz4Q4k!'/T$!t\6YO2S:\!t\&S:]Q!&kW&!x[,4kO1Q!s};!$^r%f0!$`G$:]O1g03T2!$XR32Zp!#3\%!$;M$ef0O8!#9t'!#O1'!sK$O3!v;&!#wzO!x~%3!#p`713g03U@S:^g03VPS:_f0!tx$W_S:`O3S:a!tZ,!w94[O2S:b!w9&S:cg03XoS:dg03ZCS:e!$vx%:fO!%HC$pQ!sT$:c!#4F&!#zD&!#J/-!uh/S!uh]TO3S:g!uk8!uJ@!u@$h!uJ+iQ!u4/hO1Q:i!u43!y/&!z^%c!z^&:i!~;7!#Gb,!u^/U!u^]WO3S:j!u^U_O2S:k!u^+l!u^0!{@$l!u^5!tlTX!z6:!ti@`O2S:m!ti+n!ti0mO1Q:n!ti1!wG0g!wG'n!wG<!u8OZO3S:o!u;UbO2S:p!u;+q!u;0pO1Q:q!u;'!t[M[!vm3!'xP&3Q:^Q:_f1O1Q:`!s;+!tg7cO2S:r!tg+sQ:dQ:ef!#EA%!tp'rO1Q:!$60'!v}-k!#6~:dO2S:tO!$=H<!$B`,!u^C]O3S:u!ua1\!ua24!uaEfO2S:v!ua+w!ua&4!ua1vO1Q:w!wQ0!t0%5!t0EgO2S:x!t0+y!t0&5!t01xO1Q:y!vi4o!vi;h!#BP$!vfB!ts%7!tsEjO2S:z!ts+{!ts&8!ts1zO1Q:{!zN/!sq6kO2S:|!sq+}!sq&9!sq1|O1Q:}!ud123!ud;l!udH!t\7m!s`,!tV%;!tV0!sP-nO2S:~O!sj'!s1$6\!uc%!$V/,!t{$!%L$$!$yW%!'s5%S;!%Yc&1Wf!$m,'!sU%!sG$!sU$!sI%S;1Q;0!sF,3!''C'!sF%g00]4!'bY%0!'bY6!#C>$!s+$jS;!tp';!&y5$!&a\$jS;3!#Cz$7!vu:30O2S;4!wq';5!v{2Q!'OV'!sK$1!&X}$!%kB73!uw$6O!';[&!s1%!#B:,;7O!%]o$4!sB%!t@%8!$f&&f!~2$h!%O;;2h!t~$p+02E!%O>$!%^u&!#;j-hO!%g`/!u+%!t^%4!t^1O2Q;5!uX&!#<V0iO!y_%!t-&f0!sx/!ug-!uK$9O1S;:!t2'9!t24!ug&9!ya+!ud$Pf0!+&u$!u=-!'9s%Q!vF$;!#Gg$[Q!v'5G!}d$!tO$p+02G!&_I+nQ;:!z2%!#t'$;!%b+&!&_D/n!u=23O2O1S;;!s`0;!s`,Q1Wp+02;!yY;4!}P=!#n?$!t@45O2!ys$!t=+!sE16!sw$!tN+g03\d!sI27O2S;<O1!u6$!&#y$p+02>!wK$<O1!w:$<O1!&}L@!zt%3S;!%d01Q;=O1S;>!%d4$;?!&p$B;=Q;>!%d1%;>O!%d,-p+02eO4S;@Q;?!&p'73!t2$AO1S;B!vL$8!tP$AO!|^$C!&jg/7\!zg/36O!&w:&fO3S;D!%dZ-!sO07!{|&!#QZ&S;E!sr21RO3S;FQ9;O2S;!'>x&;FO!&~V&!s?%H!t-81T!#sH%O!&q30;IQ!&p|6NQ11!#6,$J!%d'`!'=&$!%bL&S;K!%cb';K!%bZB!~@&!&vG%;L!s3&1O!'9U/f0!z72AO2S;MO1S;Nf!v0$O!%a#$!%`t$!%`i$!%`^$i2t!%`o$2!%-i$t!%`o@!zh0!yD/;BQ!xt2;DQ;EQ;GQ;!'&:,!%hH34Of1Q5GO4S;P!w,a`!%gt+4bQ5JO3S;Q!%gtO!si%!%gn$;Q!&u|,\O3S;R!&uy'!%gWN!uq,!#3M%V!%g@$2O2S;S!~++!&{s$!z+$TQ1rQ7j!s9%!#Yn$;UO2!%g#<f0p+03=Q;Np+02Hp+01m!'$o/!x_0!xT~!|T6!|JE!{u-!%lYE;R!wT$Q4]!'-s&_!'EK+3^O1S;VO2O3S;W!wsJ!s|$L!#:~%;!&Th%3Nf1Q!sp$!|v0Q!|V=!vu~!&z6A!vUB\Q4]!&yu+!&ys<W!&;9&!&yb/!uZTS;XQ;X!#3,_!'%->!~w:d!yZ,d!}TI!t:'!'I>-!}K%YO!'I1;!#6Q$Z!|}$!#Ba%!vJ_!#6Kb!|{4!#6@`!%vE/\Q5_!'8C'4_Q4hO3S;[!}1&!'8S'!}1$6\!}%%\!%wbU5_Q!s|'!sf+!#6^Y!#Ex,3kO2Q1mf0Q1rf!#Fj4f2!#MG'!$3&$kQ1mf1Q!'Nw$Q1mf3!#G,'!#6r:Q14!x~$Q;ZQ;Nf?!#6p`O>!uE$6i2u3S!&f-%u!'|-&!#Ml,!s/&!s[$7i2v2G!'+6$v!s+%!zN&7!sf$vi2w3_H!#IA$w!ss?0!ss$x3_H!%Gd$x!sS+1!sS;y3_H!s3%y!sSC!uP%!sL7!%fA$!sy'z2B!s2%z!sx=i2{2a!uu%{Q!#i:16P!#i:>i2|2NM!t-$|f0O1n10212412r00!%gl$m1112j!t&$4i2}2!'SK%}O6O6!#p0'!#uF-:!$]W$S;]!#u2+:Op!#r<$p+01]!#u&']!sB%!#u&%!&b21!#u&%!$]X6S;^Q:Tp!#pA$Q!#o4&3kQ!s>,g03^<!tZ'g03^^S;_Q1_!s9'!{J$iQ:NO2Q;]O3!#wP%!#o,$i!#o,$!sW%1`Q:YO1S;`!s_/;`O2!w1/f1!#wp/1`Q:ZO1S;aO1S;bp!#t7$p!&#[$!ut&aQ1mQ;b!ut&V!ut7;a!#wx6!#o;&!tj%\O1S;!+Sl$!#Rn%1k!tK$Q!#B='1m!#K1%b!~_&p!#ql$!%f`&p+01!+fw&;bO2S;dp+026O6!sg3a!sg$Q!sF%VO2O3!#NdC2UO3S;e!#Nd2eO1S;f!#Nd%g!#NdCeQ;f!#Nd&f!#Nd3IO4Q;g!#Na+:jO!'M$,:jO1S;hO2!#NN=2ZO3S;i!u]&J!&4&0!sO0[!#NN1!so/fuO3S;j!$Ic%!#NE$jO2Q!#N:6fwO3S;k!#N:5!#7d+7]Q4KQ7^Q7_!s5$cg01GV!&4[$H?Q!'?q%Q7eO3S;lO3Q7fO2!s\4dQ!sB,!&4]'O3!#;hj!#K&-!#J<+b!'Lk%S;m!#;GP_Q5KQ!#Kj'!#JtcQ;T!#@P$n!z='f1Q7j!#JWA2a!$#04eO2O1!%\0$lf:!#Jja!tX$!}I$!#38,b!t-&!}R%g03_B!#\121gp,1pp,2aig007<O7g00KaS;!#C9$!$%]&1aO2S;p!+I7&iO2S;qO2S;r!sG$7Q3!~E$sO2S;t!#g4,aQ6VO3S;u!s:,3x!#\8%;Q3@Q19O1Q3@g03`O!ta+!#[Y$O2S;vO2S;wO2Q;oQ;tQ;wQ;pf0Q!t2%;rQ;s!s7&r!s7$pQ;q!s:%!wT%f0!s:,!#3^CaO3S;x!#3^2xO1S;y!#3^%z!#3^CxQ;y!#3^&y!#3^3UO4Q;z!#[A72cO3S;{!#3n-;{O1!#3k@f!#[;'V!#3h=g!#3h54A!#3[-4A!#3[15]!#3N9!#Q1T4a!}_,a!#P6F3]Q1X!#Yo2af<O2!|0_!#A|$!#A\$i2~2G!#A<$~!#C8An!sFD0O1Q;w!z=$uQ;v!zN&!s1$!z18:u!yy2:uO1S;|!yy&}!yyC:uQ;|!yy'|!yy4QO4Q;}!yy9_O3S;~!yy0~!yyCb!yy+R!yy>c!yy65c!yy%5d!yq04>!yq:!#]L,!#aCa!#8B$!#MM%VO2O4S<0!#9&1!zIH!#8-$0Q6VO3!zS8;!zS'i30!#`p$64pB2130i31!s7&5!s7$1i32!s7&6!s7$2i33!s7&7!s7$3!{#F6i343G63pB0134!zZG!sD-21100!#Id$!sy$kQ;!&`p%!#9&+!#:>,]!#:>$S<!xP$YO!'jB&4j!#Eq2!s[-^!s['!$<b%2f0O2Q5wf0Q1mQ<2!#Et%Z!#Et3!#uD$012:f7!|G:j!|G/;h!|?%<3!|?DjQ;h!|?'h!|?4KO4Q<3!|?9YO3S<4!|?/<4!|?C\!|?+L!|?>]!|?6!#CC%!#Co&k!#Co2u!#Cb<!#C%2!&Pm$a!s%'b!wZ%5!u2$!sI/<5!#Cu%!#CV3!#gh2!#^M$f!s632Q4O!&Q0c!#^}%!'j+$XO2S<6!#Cj3!s}:X!t<U<6g012RS<7!#mF+!#3VC<7!#d0&iO2S<8!#m~&<9!ts/!+'j;<9O7O8!#^sO1XQ1;Q1_!$#5%<:!%OT$!tN%!y=$;Q20!sG$!$EQ%!y-/!#_=2aQ1`Q:xO1f:p+02G!#Y?a!$G$'!}|%Q<1!zv%<1Q!$F>$!#R#%!$%[+T!$%[/!s=&f!s6'!s3$1!s3$S<<O2S<=!{F';Q<<!sG&!#Qa$!#S/'6T!$&$4<>Q<=!sF,!$&$5\3!$&$>i352b2pB013!%}[$!$H:&<>pB1!s;$112Yf0!#TJ0k!|o%?p!$@2%<@Q<@O2S<AQ5wQ<@Q1mQ<?!#5S%[!#5S0S<BQ!+lb$4jQ<A!v0-Q<B!s4%;2Q;3!#6A$!t?&m!t?%C!#3x$2S<DQ<D!#669o!#?W2oO1S<E!#6>%F!#6>CoQ<E!#6>%<E!#6>3NO4S<GQ<F!#6A8\O3S<HO1S<I!#6D,HO!{:$J!#6G>_!#6G'OO3S<K!#6J;`!#6J1S<L!#SK/zO3S<M!#zT$<N!sj&<M!#Fq25!#zU6<O!}E&!'lV[IQ4]Q5IO!'l#TWQ5NQ5N!t`$!'km02f!xv'z!xv%P!#GC`!#cX%n!tH'!}l'5w!}l/<:!}J'_!$4@/5w!}>6QQ<:!sF,!}>6^!$4@K!td&<!&_'$!$4=%f0Q<D!|e$C!|e&!%hy/S<R!#@i&r!sO-!$87,1!#^0$!#@R5a!#TG'2!+mJ%!tV$!'uY0!{Y/<IQ!{12<KQ<LQ<NQ<Op-0!yYF!#:}l4g!$%@/g01C:S<!t-8f4O6S<T!#}PKIQ<7!#mh&I!#nt,gO3!#}MQi364__p1pB0136!vA,!#9L/!y4$!wq$_Q;SQ1r!s+$m!#n%2!#;74pB1136!$37$<PQ:P!$[H$fQ<Pf<!#Y_a<Rg03a_Q!#6y%!tY+3O6!|T'O4!s0'i372SBpB2137p+01df1!&fT%~i382Eq!sA$8i392H!s2%9!v>$7!%Dd$!#g@$c!&pz9Q:g!#8#2gO1S<U!#8#%V!#8#CgQ<U!#8#&U!#8#3HO4Q<V!#7|8VO3S<W!#G?/W!#G?BY!#7v'I!#G?1;i!#d0<tO3S<X!#G?-<X!#d0:v!$3A7!yt&!#W`U!#Dt?8!|u0!#F#Y!}N:3O6S<YQ<9O7S<Z!t&'g01K<!sV6!tu5g01K`S<[Q!#RU%g03bH!s`5<[O5O6!#EnH!}\,WQ1i!#8L$;f2Q!#Ea$!#86$of!&KX$!#87,!}S3!}M%!,+5&:tO1S<\O2Q<\!#Eo$D!}Ua!|L,n200212400001!#RY-i3:2b0!|{$:!s[$4O6!}K%37!$hk+!$n|BUO!$n|HS<]Q:Kp!$hG$!#sa%!t,$!s>,Q4t!t%$!%b6&Q6H!vo&!tQAV!&@b%!$pF:!#SX'M!&FE%8gfgf_O2S<^!$|&%!t2@!&UR$!%ct,!t7D2!t7%fg!t,Df0!t$Q!+B\$!%ei&NQ6GfcO2!s8,!t:0f0!swEkQ!#@y2o!#Kg/3Q!'/;%3S<_!#A,&!#l\$!&;z$!{X+!#A03`Q<_!sF,!$NJ6T!#A0JS<a!tv&<`!#A3-S<bf0Q6LfdO1Q6N!#@x%9>!#8:&1Q6Lfe!y6$!#w9%f;Q9}f2!#w$'!sb+O3e!#:L%7!wj3g!wj/f[O6Q6JQ<^O1g03blfgf_fCfWO4O6!{x$fVO6!{z-g03dCO6!|k%!#]Q$;3cf!#>1$;!$#c11!$&T1{!sY'<3Hns!sY$<!sY?0127i3=3Hck!sS$=!sSE>3Hfr!sS$>i3?3Hpg!s3$?!#_;1!s`6@3Hal!sS$@!sSEA3Hm!tb%A!sSEB2H!ta%B!sRC!s+$r!u\7!$'u-!sF'1!w+:i3C3E!tm&Ci3D3Hka!s3$D!tNH=!uHEE2!sx&E!tzC!s+$S!sLH8!sL?212!,;L$!&mi$pi3F2m!vt%F!#B5$3Q!&A8<VQ!&HZ7!&A61!s>&!sF,S<c!&HU/!s@+2Q<cQ8PQ8b!u&$1O2i3G3He!#Ct$G!tw/!#4]$k!#:L$12301!+_+$!uI$!+^V$k!s+$oQ8X!#9A$!&Q9$8SQ!&Lp%g03eZS<dQ!&Q/'Q4jQ3tQ4jf0O2S<e!#4G%<d!&Qi1TO2S<f!#z+$PO2f0O!#6Q$!sT9VO2S<g!sT%R!sT&!#5H%!$v8$4kO3S<hi3H1EpB113Hf1!ss0!'An,S<i!#6s$8P!sk+Q4k!sl+jg03f;S<k!#Cx$p,!#^A$lQ1Wp,1iQ3xO2S<mQ5aQ<lQ<mQ!sP+!uN'n!$Vu$1TQ1YQ7X!#Vz$o!sW$!sA'UQ1Y!&I#$<pO2S<q!sl$!,ST1!w8$O2O1S<rO2S<sQ1_Q<r!#_z%t!sw$s!$/n%!sY-!'Cx%!sK$u!tl+f\O2S<vQ1_f\!#|,$<w!sh$!s9$]!s9&x!sV,dO2S<yQ1_fdQ3lO2S<z!sV$!s9$e!s9&{Q<kQ;o!w2-?Q8n!w2%\!#:#%S<|!sI1C!sI6}Q;oQ8J!s+$LQ8MO2S<~O2S=0O2O2S=1!#}W&;Q<|Q<}!uZ%!s9-8J!s95L!s95M!s92}!s_5}!s_5}!s_48J!sL&S=2!s<1!sO$S=3!s9'L!s9+4O2S=5O2S=6!#PY$!s$'S=7Q5aQ!u[/!vo/7k!vL%]!vL'=8!{C1!sF49!t{1=8!u\4=8!u\4=8!u\4=9!s_59!s_59!s_'!uO5:Q<k!uI6!zm-bO2S=;!u8%^!u8+<!uX0!sF5=!vq%>!tT-<!tz5<!tz5<!u[5=!s_5=!s_5=!u[9S=?!x&$!tX-!u_:cO2S=@!u?%_!u?+A!tK5A!tK5A!u+4!v=0!s|4B!s|5B!s|5B!uI;C!w|98s!t6%`!t6+D!t6&S=E!s~-D!t95D!u7@!t#5F!u75F!s|5F!u77S=G!wX$EQ!wXCeO2S=H!tI%a!tI+I!t65I!wEA!si4J!u45J!s|5J!u49K!|ADfO2S=L!tC%b!tC+M!#4@'N!t3-M!u1A!sl4O!u15O!u15O!u15S=P!w=$NQ!w=CgO2S=Q!tG%c!tG&!ttA!sS2S=R!tt5R!tt5R!tt7S!{B:x!t2%d!t_1S=T!tb9!sV3S=U!tb5U!tb5U!tb3S=V!vV$!t6:!vV-iO2!tB%e!tB+W!tB5W!tB5W!tB5X!u|7!t<0j!t<'f!t<+Y!~L+Z!t+-Y!t?5Y!t?1S=[!uY$Z!uYDk!tC'g!tC+\!t,5\!t,3]!uD98!'&_%h!ss+^!|2+_!sv-^!sv/S=`!t{$_!t{Dm!t{'i!{'2!sm%a!w%Dn!sg'j!z33bQ=6!tT$!s/$<kQ=2Q=5!s8$!s/$<kQ=3Q=4!s8$3Q=4g03fXS=c!}&:24O2S=d!t<$2!#Vu&S=e!#Bw2!sI3Q=0O2S=f!t6$ep+02;p,1gO!#Ws$2p!%x>$!#W1%=gf0!&w?$!sB-!t_;7!ur&23!t\+h!vF:28O2S=i!sU%4!sU+jfF!#zg,!t-$9W!sK%5!sK+k!sz0!sF5lf1f0O4O1i3I3H2!#V,$Ii3J2H9!s2$JS=mQ=hQ=jQ!+^w&S=n!s/'of0f3O1Q=nf0fSO1Q5a!ug;:O2S=p!tN%6!tN+qQ8JfG!u>3!s]-<O2S=r!s]%8!s]+sQ8J!u0'!u%'K3H1!s3%KS=tQ!t%$!u&-u!s/'vf0f6O1Q=uQ=sQ8L!tM@>O2S=w!tM%:!tM+xQ8L!tM1S=y!tI%!sz%!tF-z!s/'{f0f8O1Q=zf0f[!vJ@?O2S=|!tD%;!tD+}Q8MfH!xb4!#P#$2=!sN+~Q8M!v;3L3H1!$&F$LQ!so$!tp,>!#g\%f0f;O1Q>0!yI1!t,3>1Q8J!tU3!zm0CO2S>!{D&?!s]+3!wy4!t]&>1Q!wc'f0f\!w`%>3Q8L!t459!#MO$2A!s}+4!wQ4!s}'3Q!wB'f0f^!w?'b!w?3!u10F!}L'B!t/+5Q8MfI!ue>H!sZ'D!#4t+!wE3M3H15!s3$MS>6Q>5Q!w<'S>7f0fa!w?%8JQ8L!t;%!s1%!sm$S>8!uR0MQ8J!uR+S>9!#N5$!vK%!s1%!s]&:!tO,N3H17!s3$NS>;Q8J!tO-<!#Nc$!sg&L!sg-=!{E+>>i3O3H18!s6$OQ8L!sg-?f0fh!u8&PQ5afBO2S>@i3P3H!$|1$3P!s+$O!s+$N!s+$Mi3Q3H1!#ly$Q!s9%!s+$L!s2/i3R3H1!$C'$R!s9'S3H13!s3$S!sX-K!s2/i3T3H1!tJ%T!sE-J!s2/i3U2X1!s2$Ui3V2X!sV%Vi3W3H1!#5V$WQ=fQ!#9N/CQ9M!x_%!#hY&S>AQ=0Q5aQ>Ap+02<!#8r2>!#8r'>B!#8r2>!#8r1!#873>CQ=l!#4S$=q!tV0!#6M3>D!{q6WS>EQ!sk$!~R-F!s/'GQ=kQ8J!#9B4!{H-;O2S>!#I[$27!t:+I!~/4S>J!s/$KQ=k!~2+S>KQ=qQ8LfE!u9$s!}g9TQ=q!{;+Q>IQ8MfD!#5B3_!tS%9!tS+L!|{4!s+$LQ>I!z_+!vR1!#9B2>MQ8JfC!~?3!#8C3>N!#4o8SQ>M!#4o-W!#4o%NQ8L!s}5!vt-@O2S>O!t4%<!t4+P!v=9SQ>N!#4~-Y!#4~&]!#4~$>1!vO+>3!v29MQ>1Q!#8;,\!#3z-DQ!#3k+S>Q!sW'!#3b&CQ!#3S+!s+$NS>RQ!#3@'CQ!#31+!s+$OS>SQ!~v$c!~v/6O2S>!}E%!~o6!s+$!~h/S!s24R!s2-!~H%!~;/W!s+$U!s+$V!tV$JQ=0Q=cQ8JQ<~Q5aQ8!&<R$!}W3?!}W,U!}W3?O1Q=kQ>D!#5w$>I!x?0!{~5V!wB6JS>W!sk%!}:-!$QW%S>YQ=tQ=v!{\$L!}@%>L!#?I4>Z!s/$TQ>I!#8M,[!|a$M!|l&x!{v;=s!{v9!|a5\Q8J!}13CQ!#?u2!{s<\!{s/X!{s$!#A/%5aQ!{E%E!{|>BO2S>]!t:%>!tb+^!v+6_!s/$RQ>P!v+-`!#B:%!|&$_!tC&!{w$!vu%4!|&:S>!sN$!#:r+b!#>s%!|0+FQ!#<u2S>cQ>9f0f?!t?'d!t?%!|B%G!|B6dQ><f0fB!t#&LQ>>!sA%Q!#<34!$_$%!|8&!|2%!|>5!|J;R!s24!|PG!#;e$!|P/WQ<~!|P$L!#Dc$Q8L!wa$!|P3@!|P,e!|P3@O1Q=qQ>V!#@i$=sQ>M!#:G8f!sN%!|3-g!s/'h!|,$!#EP%>L!#9s5i!s/$KS>j!|0$!#9v'kQ=sQ!#Hn%TS>lQ={!sg$!y&&!#G~$!|B6S>mQ>!#@v-nQ!#8S$!z~$>P!{i:S>oQ>N!tN-p!#7V&uQ>PQ!zv&SS>qQ!zm9aQ!z</!y{$!yi&E!yi4!#7&+E!#7&3!yj%e!sm&!#6u~!#6u48M!y</!y%9>fQ>hQ>jQ>kQ!w\&mQ>nQ>oQ!vR0!vFHf0f=!}4,LfG!}e3QS>r!vh,F!}S6s!vk,F!#:o5t!vn%f!t='B!t=&!}c$8!}c&!vx%!w+5!v~/!w2r!,2_$013W!s0+!s:/C!s0&P!u>%f0!'Qe$3W!um%!s6+O!vD%!s6+N!s+$M!s6+!#>R$R!s6+M!s+$S!s6+R!s+$L!s6+S!s+$T!s6+L!s+$K!s6+T!s+$Jf>O5i3X2H!#Jx$Xi3Y2H!#Kp$YfLO5i3Z2H!u8%Zi3[2H!sd%[fSO5i3\2H4!s6$\i3]2H!$e?$]fyO5i3^2!%1]$3^i3_2!%1<$3_p!,p?%B0!'PQ'p,2HiO5!$JV$3!$7t&<iQ6PO3Q4!$,R$Hn01!$:>$20100f0O!#JW$!$:t$4!s[&8SQ4kO3e!%/E+1Z!'c|/8QO1S>up!'Pv'>vQ8Xp!'L~$!$#L+=Q!s>,Q<dQ!sX+!th$!$#=-?Q!$#-??Q!#~w2<h!#~`5?!#~`/>w!#=y%PQ<jQ<k!#~#%!#~0-<nQ!#}i'!#}T$<sQ!#}&'!#|f$<vQ!#|R'!#|H$<yQ!#|4'!#|&$=1Q!#xK'!#v'$=>Q!#sY'!#q?$=EQ!#o9'!#m4$=NQ!#k4'!#iG$=TQ!#gn'!#f[$=ZQ!#eM'!#dO$=_Q!#cb'!#b|$!#bFTQ=cQ=eQ!#aH6!#a58=mQ=of0fRO1Q=nQ=kQ!#M;%JQ>Kf0fT!#5;%IQ!#Ce%JQ>[f0fV!#5D&Z!#3m$!#C`$!#]A3!#J_4!#D0<x!#It-Y!#8e%P!#_g'>^!#Z@;P!#:l'Q>1!#Ez+3!#Kr8RQ>1!#O1,^!#Et'!#Cy9D!#Y7&@!u;+y!#C,9Q>^!#FE+8JQ!#Kp%QQ>9Q!#KW$!#K>79O2S>z!}f$!#7A@R!#6u,!#7%-J!s24T!s2-!#Ar<!#V:$!#Uu9!#Ub8>EQ>G!#d|%>Ff0f4!#;5%jQ>k!y/'u!#J?%H!#@O&!wN7KQ>L!#PB-X!yi'\!sx&!yA$I!yi4!#HL1!yf;>!yf0[!yf&!y[$!sz$>y!yf<^!#JB-=!uG&yQ!#^:&>5!#Ie5{!sc'y!#Ie,|!#HL-c!#`i?G!y|'C!y|+}Q8MfJ!zX39!#|{$2E!uv@MQ>}!uv/B!#JJ-J!#JJ3!#?`+I!#CJ=I!#?],S>~!s/$!#CM%i!v~&@!yv$!#CMFL!s24!{D;K!s24!#?Y4!#ShY!#SU8>WQ>Y!#5S%>XQ>IQ!#I3%J!{J/!#kn%!#5S%!y2'!#kB5?0!s/$TQ=x!y2,?1!#Xu5!#j:$J!{Y4!#h|1!#J/:?2Q=~!#J/+?3!#Y=+!#iV$J!#Ps&!{_8S?4Q>3!#J8+?5Q>yQ!{@&RS?6Q>|!#QY%!#LT$!#K`9MS?7Q>4!tW-8Q>r!#QB$@!uh'e!~C&;!#Q%$CO!#Q%'~!z5'!yn-!#5~$?!#Q%AQ!s24!#65@T!s24!#6;N!#Q/?!#Jq=f0fUO1Q>gQ!#s-$!#Q'$x!w[9WS?9Q=s!w[-:!#`S+=xQ!yr&WS?;Q!yi8?2Q!xv/?4Q?5Q!x9%?7Q!w`'Q!#J|$!#Jc0Q!#:2_W!s24T!s2-!#NYe!vf,?9Q!v5/!v%I!#sV%5a!#8X%K!#8%&!#\#9y!#?K,4!#6D$!{j&!#?K94!#?K,6Q>7!#6{%H!#O`3!wF$d!#6e+G!#S19g!u-'C!#OA-;!#OAM!#N{4!wxf!#OG~!#OG~!#OG+!s0$X!s+$YfL!s6&!#Fm$[fS!s6&\!s+$]fy!s6&^!s+$!#NoL>w!#NoU>v!#No+i3`1D!sJ$`i3a1!xX%a!s+/Q88!#Nb%VQ69Q80Q!+/M%!$~1&p!+9N%Q7U!%yxE1JO3S?<!$m,1?<O1S?=!$m,$?>!$m,B?<Q?=!$m,%?=!$m,/f}O4Q?>!,jw8LO3S?!+_8-Q??!$m&A1OO3Q1nf>!%5@<1P!$}t1!$vNu<TQ4c!$l2-c!%OML36S?@!$to-f2Q4nO2Q;Y!t~&!$tG3S?A!&$[%8p!'r1$Q<pp!+5m&A!$ixA!$}[B7!#V%,!,FK'3!+7c$?BQ!+F^'GO2S?CO2S?DQ8!$S2%5!zK,1Q!s>,Q4tQ9@Q?CQ9@!{M&62f0!+A=$4!$e%'g03g4Q?CO1Q?Bg03hJ!+1P9!+6g%cO!tz$O6Q15!$al$!y%%2g03i]!s2%1!$c8%2p!+=p2!+I<6OO2S?EO1Q?CO!,R01p!+>C&?E!zS$!sC+!#YB,?E!#WY$!+>@<!sH:FQ!+=Q<?EO1S?F!&Xl4?FO1S?Gp!+=Q5?GQ!+=?-?F!&XW;!+=?7!tA%HQ!'A,+!+=?,?H!&:X;!t/2!+=-G!s,1Q86O3eQ3WfO!-RI$G!x-3!,cr1Q5~Q7r!vj+!+H6'6!+H25Q3WfP!+T<$?I!+T<-!+H6-@Q?I!wc-!+H0-D!sA4!+T<,!+H&,!+T<1?I!+Gh1!+T<$?!&ov4!+T<9!+GZ,!+T<$V!+T<<Vf0!t?$p!+G1S!,]A7!wU%!$cm$!+Z9-G!+Z9/f0O6i3b3Hg'pB013bi3c3ai!s3%cf1!$fc4!t5%!xH,RO!+Yy0!,=`-p!,oG$Q!,=DOp!-7L$O!,<a/!,5TlS!x=%S!,5TF!x$/S!+bT:!,5u~Q6oO3e!+f|'M!,wI$i3d5EbasepB213dQ7Eg03k1fPf8O2!}+/QO1Q7Hp!+AH&Jp!,/^%?JO3eQ7Bg03lDS?K!sR$!wy%Q5mQ18Q7Ag03mWS?!/I<%Q7IQ3NQ7KQ4sO2S?MQ1!#>A+Q5mO3!#=P'!s4$f6!+A1+7IQ?MO4!'cG$!+i-%Q!,1++!&A++!,15$5lO2S?N!+{^+Op!#:R&O!+{a$!#9k$O!#AJDDO3S?P!#AJ2PO1S?Q!#AJ%R!#AJCPQ?Q!#AJ&Q!#AJ0wO4S?SQ?R!#AM8FO3S?TO1S?U!#AP,TO1O2S?V!#AS>IO3S?W!+yr%S?X!#AY;J!%@O2?YQ!%-pA!&#IE!&1&&5lO2!+vK$!&0}'!%XHI!&F/$5l!&0z$0!&0z$!$za$Af0Q1\Q8Qp!#nw&!#A'X!t7+Q7K!t8%?M!-#F+!yj-Q7L!u@'!sH$!+pi'!zH3!,-\,!z>$7N!z%,tQ1BQ7IO2!sd'O9O6O6Q6~Q!|N2kfJQ6}Q!|H+1UQ3TfJ!|<-k!|<0kO3S?Zf6Q3UfJfF!%tv1!yu/?UQ!yM2?XQ!x_qj!x_'!&6|13SO2!-2aI!xr3j!xr'!sj%!xr+3!}>$[!xk`?ZQ3TO3e!wf&1UO2S?\!wa'x!wa26qQ7DQ6w!wb1iQ7D!wc,6q!wc/6qO3S?]f6Q3jQ7Df9!wd~!wd=!wj2gO2O3S?^Q4g!wr3g!wjV!wm&gO2S?_!#@g+!wz%!#@v+!x#&Q!wxc]Q3iO3eQ!wm+!,[c1h!uZ$!,f[/!,n,-!,eg'!,g',T!#:Y,!,OS,VO!,\G,U!,OF'f3Q6sO2S?!+B=$!,N|%U!sj'!,N|,V!,N|5WO!,N|3X!#@`2X!,N|/X!,fg/X!,fg/X!,fg/X!#@N/XQ!,fg-XQ!,ZS'W!,fg,V!#?;$!s,IQ!+pg3300!#Dl4!+p|%T!#Xw%!,NR%S!,NR1VO!,NR@?`O2O!,NR9W!vP3W!,ZPGf5Q6uO2S?a!t%0!#JK1g!s4,!,fH,W!,fH/!#IwD6jQ?!&/G$Q?a!,fHA!#I\2!sX$!,N1:V!,fH,!#I]e!,l&3!,q$C!s-$Y!s-%3:S?bO4!#:a2hQ7CQ?b!#5~0fQ7C!#:c,h!#:c/hO3S?cf6Q3gQ7Cf=!#5~~!#5~4?^!#:Q6e!#:QU?_!#:J%e!#5ImcQ3f!#5I/!#Ho/6nQ!#H^$!yc%!'/6$dQ!-7I%?dQ5oQ5bQ3P!-H{$?e!&PB$?fQ6!%]y%!#ZZ&QQ?dQ!s>,Q<aQ<bf0Q!sY$Q!+bo17NQ?OO4S?g!#HW+5bQ3o!&B;%!-]T&!,RE,C!sP0!&eV-!-i['!|5$!sg1!-^=67O!uS%hO2S?i!wE,!s}%1rQ5]!#WL%!-PY%!t#7P!#IwDEO3S?j!#Iw2jO1S?k!#Iw%l!#IwCjQ?k!#Iw&k!#Iw0xO4Q?l!#It8GO3S?m!#dC/mO1O2!#Ib2HO3Q3k!#M1$D!#I\+?W!ue$!%R8'!|?/!#bO%!&J@@!#C}G!%Z$%!s5%gQ;QO3Q5_!,A9'!#?f05_O3Q;m!-OqO!s+$!&4~3!&iE$m!x[$!%lv%;S!xO&O2!#?{'!x^$;nO!-Z~7!y/%P!yh&<fO1O!&j_/1LO3O3!}p`1rQ5E!tv21mQ?hp!,Z4&!u$0Q5E!&K`&Q!&Z|$?h!#87$!,Z`$!-ZT&!{F&!s}3!u?%4q!|%%n!{]+S?!}J%O2S?p!vb,5b!v@'!{x-!|y%!&0U$!sB%!sU&f0!sM-f2!yx$p!-Rq%3niQ5]Q!t5%3O6!}:,!uD2n!'cz'!-OR/!}r3E!}r'Q?i!vH1!tR$eQ7PffO6Q3Q!~g$!,A7<Cp+01Kf_!-P5,5bQ?O!sr/!#4h+!#50&?g!|`$!sH'p,1pfn!%_J'7!#7$4!-N,$!#;D%p!-N,%Pp!#6Z%?J!,Dd1!#^T1!&Nu3pB2139i3e2K!#w|$!z7%\i3f1!#uo$fi3g2K!#y+$g!su?!%G0$h2K!#tM$h!sREi2R!$EP$ii3j2E!s2%j!#`W6!s^1k2K!sR%k!sRC!s+$9!sL+!%J^H!vC3:i3l2N!#zo$l!s+%i3m2Hs!s2$!%HT$!,Ha%!ujEn4ai!0IL$3n!tf20!%IV7!,IW%!x7B`!x=,2`Q2}Q2~Q3?!$+1$30Q3>!$?0$32Q3=fA!s1$6Q3<!s/$3Q35!#:=@fOO3S?q!#::2qO1S?r!#::%s!#::CqQ?r!#::&r!#::0CO4S?tQ?s!#:=+9fO1S?u!#:0+9f!#\{$v!%cp\!&$G<Y!&5KO!x,$!%a`';Q3]f1O2!&5Q1!%a>+WfW!/gE-[O2S?wO1S?xO2fWfC!#8H/!&`0H!vK/?uQ?vQ?@Q!#wW+fWO2Q?x!t'$4!t'GO4!xy$7Q3;f9!s1$9Q3:!tAA!%rQ~!%rQ7!&,v$!/2_'?yQ!%r4/?y!#{VN!%qD0_!-r,$!%q>%!&eU$!#{_:!%fY%`Q!x3%!/qf$Q?z!&;0$4!x:e!{G\!%jc+Q<9!{'Rf1!u|$!'N^&<;!{29_Q1aQ?z!ug$f;!zxIO4!s$5i3o4Hend!tT$oi3p4Hst!%Wf$p!#8PDq3Hsc!sS$q!#8QGa!#8Q6!sy1r3H!0Yu$3r!sSC!s+$b!sLHc!tGEs3Hs!#tr$s!#:#1!sy90!#:mB!s+$1!sLH2!sL?212mi3t3Hm!$2x$ti3u4bai!s4%u!sg$qi3v1!$4`$vo").
Qed.
End KILL.

Lemma fg_st1 X st L BL LS g p ai (INV : INVL X st L BL LS) (Hg : s_groups st !! p = Some (mkGhdr (Some g) ai)) :
  let sc := m_sizeclass (MR st g) in
  let cnt := m_last_idx (MR st g) + 1 in
  let st1 := if sc <? 48 then set_usage sc (usage st sc - cnt) st else st in
  (exists U, st1 = upd_ctx (fun c => set_usage_map U c) st)
  /\ (forall sc', 0 <= sc' < 48 -> usage st1 sc' = if sc' =? sc then usage st sc - cnt else usage st sc')
  /\ (forall sc0 v, c_usage (s_ctx st1) !! sc0 = Some v -> 0 <= sc0 < 48).
Proof.
  cbn zeta. pose proof (ia_usage_keys _ (proj1 (proj2 INV))) as UK.
  pose proof (g_sc _ _ _ _ _ _ (ig_ok _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 INV))))) _ _ _ Hg)) as SC.
  destruct (Z.ltb_spec (m_sizeclass (MR st g)) 48) as [LT|GE].
  - split; [eexists; reflexivity|]. split.
    + intros sc' Hsc'. apply usage_set_usage.
    + intros sc0 v. cbn. destruct (Z.eq_dec sc0 (m_sizeclass (MR st g))) as [->|NE].
      * intros _. destruct SC as [[A _]|(A & _)]; lia.
      * rewrite lookup_insert_ne by congruence. apply UK.
  - split; [| split; [| exact UK]].
    + exists (c_usage (s_ctx st)). destruct st as [c ? ? ? ? ? ? ? ? ? ?]; destruct c; reflexivity.
    + intros sc' Hsc'. destruct (Z.eqb_spec sc' (m_sizeclass (MR st g))); [lia| reflexivity].
Qed.
