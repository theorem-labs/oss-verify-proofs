(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of mmap proved from the NULL hint, and the vDSO reservations). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_sys_grant.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 61 of its 247 lines of code are new or changed and 241 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes RzCPS NodesA NodesA_mm ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanAcct BackingAlgebra.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require AsanPlanCore AsanTablesB AsanPlanSound AsanPlanImagesB AsanNodesMmLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Unforced.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import R_sizeclass. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_state RT_usage RT_rep RT_init RT_sys_stmt RT_sys_fixed RT_sys_munmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO.P04 Require Import Mmap.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.FO.P04 Require Import MmapComplete.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RT_sys_grant () := KReplay.lz_vm "#$cJI99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1B8RT_state4rtsA00I4ELinuxProcessSemantics?!s<25State5Model00I47Corelib7Numbers7BinNums1Z00C!tvo5rt_wf!syg6RT_rep6ARTM_AC56Stdlib6ZArith6BinInt1Z2ltK!uU?1!us,4Init5Logic2eq00!sz<6modulo!s~@2!sD=8positive!sKI3!uR>e!sB<3pow!uQ83and00I4!s^&7Sorting;Permutation!s2/!y4/!sl$9Datatypes4pro!sq$5stdpp9bitvector;definitions2bv00!vH>N02C!tZ'5Lists4List6filter!z:p4vposC!|0P7vm_map!s\R8m_vm!s]$!u5o7rt!tZ$!zo:x!wp?list00!u<Q;vm_reservedC!t$;3app!s}K3RunAsegments!t%,!vBd3Lib6ImageA5bseg!v@-!yh%7ListDef6Forall00C!zq@;bv_unsign!uo?sn!sC>fst!xjkiface8SEGTOP!#5>=3add!#3TF!#5F3Peano2le00!uE<6lengthK!ue<nat!#4z-!sE71!z;Q:live_bytes!~}74incl!sxQ=vdso!{7-!~/Rkerne!tAR8!tA$top!#;6m8iv_apart!#3bpVMLIMIT!uVSm_limi!tZf2AS8AsanAcct:eager_us!~{g!u[-6E0_MAX!szp8rt_!t}$!xQoartm_sys!#7v<bool!#Bxf2AS8RefNodes?grant_ok_na_pin!#5{@7Z_to_bvK!trA1!trh>BackingAlgebra<model_ivs!#Dzp>lazy_in_maps_AI!#4#5>!#99$OrdPairs!#<BR:vm_init_sp!#G}pl_sp!#Hxp3lay!vzn9confined0!s{n;shadow_laz!tzo;!xn$zboun!#@,i;!|p$A_madv<noaccess_po!#DPp9layout_ok!#8kpreg!|xk!s{,live!s{s6sec!twtquar!s{s5f!vot9budge!#Sdj<R_depot_defs8!s1%!ymr3de!#5[sDNB!sysSS!syq7l_ACEIL!wlt3d_n!s{t5d_to!#EBqdep_inv!s{p8rt_coun!tyh<RT_sys_grant<rt_wf_!|l%!t+e!#Fg-7A!#LP%!v$o2aw!wuqCREDIT0!vwt:!vw%nsec!#_P<of_nat!#dYo5secst!#c^q3sec!w=qSEC!#Ktj!{61maps0_bound!#]7ql_!t&$!u%t=secmaps!#Uf&!#Z|83ma!#9Fp6!tE%!#V~63rev!#IpP<sp_window_lo!sa\hi!#[G<sub!uup5l!#Waj!#7L+!#Pq&!twsPR!#=;p4l_S!#?0sPA!syq3l_T!trsTCX!sysDTV!sysF!wcsapart!#jw8or!#8yq4l_f0!}`ti!#Q`e!#@&-4A!#Lbsl_al!uoq7AL!#`au!#;g$!#4Sq>pairwise!#f<u>startup!#;t$s!#~CP6VmMaps!#lm3!{e%8eq_ind_rC:!ytf=AsanPlanSound3APS9sum_siz!#=m-!tM-6!tM%!#<q'9micromega;ZifyClasses7rew_iff!sMB5mkrelI!#ne?!#~334Znat5Nat2Z6inj_leK!#3,7eq01!sb>9is_nonneg!#=W;>pow_po!sN'!#4<74True!$$$=:pow!t6'!v'59SatDivModCZ_mod!sP&!t?9!v7,:comparison!tI>7!sL%e!#g7<list02I!tf5:ZM!wv,!s|$!yw$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!ulB1!sr66VarMap1t03!sD@2!sD@1I!sD?!v`75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!#no<uni!t\?4kind!vD8!t|34K!t|L!su77EnvRing5PExpr!yLF3Op203K!uOA!xm=6option!t78!tZ27!sIE1!t}I5!spE3!x8<8B!v^&!sH6!{e-CZ!sT$Checker_sou!#7M7!sX-=!sX0C!zu<4fi!#k=f!#PR1?!$#7+_app'!t/~s_perm!t/tF!t/-!$54$_v!#mXg2AS?!#=/&ImagesB5ASEGS!t%x>!sS$res!#>5%!vEf7RT_initD!v@-!#?>:3Nat3add!#@^y:res_len!#Dmg2AS;AsanTablesB6ASAN_B!uG,7!#@g%9MorphismsBsubrelation_proper!sU?:respectful!#B]73iff!#>/;AP!t-$_instance_!#Dp,7Program6Basics4flip!sD=impl!tu?F!uL/!u%7!sY5@!sY1f!sS@5flip2!sH?Iiff_flip_impl_!t'-!y^h8!y^'2AP5!uY$!uR@reflexive!xQFI!sS,!s]0xy!s\?J!sR,eq_dom!sc,!s]5?R!v&'!s6%<eq_R!sU+!yU'5!yT$8PeanoNa!}>$6add_wd!tW??eq!u[&!u'&!#4Av<!#4A'len!#:7'!$FX6B!s2-_!$:t$!#aU6:!sA%_app!sE?!#b;9!sE'rev!#L@A;!#Lg%!sQ%!}w68!sC%fl!#M1D!tz/!sK96!sK$2!x@?3add!#Lt=7inj_ad!#O6B9and_morph!sOB3inj!sI68ZifyInst7Inj_Z_Z!#E-E5!sJF!$M`<3mul!#BSD4!sIE5!#ChH!$ADQ9alloc_top!s^Rpage_size!#5=d4Spec8Unforced3LMmBtask_unmapped_base!utD!#NZ%5!sOK7!sOK!wb?3Pol!#IZ-!$T]53!t6K3!t6C3!zGF!$;\e!wU1:gap_weight!t%s@!t%,!#Cxj!u26exist!t%t6gap_at!$RVQregion_free!t_e3Lib:!$8L$mmFODpin!uc&_of!#ru%!#]$9x01C6!$SaISys2Mm4Mmap8gap_fits!scW!~28!#E06and01".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma live_bytes_app' : forall l1 l2, live_bytes (l1 ++ l2) = live_bytes l1 + live_bytes l2.
Proof. induction l1 as [|[a s] l1 IH]; intros l2; cbn [app live_bytes]; [lia| rewrite IH; lia]. Qed.

Lemma live_bytes_perm : forall l l', Permutation l l' -> live_bytes l = live_bytes l'.
Proof.
  intros l l' H. induction H as [|[a s] l l' _ IH|[a s] [b t] l|l l' l'' _ IH1 _ IH2]; cbn [live_bytes]; lia.
Qed.

Lemma live_bytes_filter_vpos : forall l, live_bytes (List.filter vpos l) = live_bytes l.
Proof.
  induction l as [|[a s] l IH]; [reflexivity|]. cbn [List.filter]. destruct (vpos (a, s)) eqn:E; cbn [live_bytes]; rewrite IH; [lia|].
  unfold vpos in E. cbn [snd] in E. apply Z.ltb_ge in E. pose proof (bv_unsigned_in_range _ s) as R. unfold bv_modulus in R. lia.
Qed.

Lemma sum_cls_nonneg : forall f k, (forall c, 1 <= c <= Z.of_nat k -> 0 <= f c) -> 0 <= sum_cls f k.
Proof.
  intros f k. induction k as [|k IH]; intros H; cbn [sum_cls]; [lia|].
  pose proof (H (Z.of_nat (Datatypes.S k)) ltac:(lia)). specialize (IH ltac:(intros c Hc; apply H; lia)). lia.
Qed.

Lemma secmaps_bytes : forall Σ, rt_wf Σ -> live_bytes (map secmap (rev (sec Σ))) <= rt_eager Σ.
Proof.
  intros Σ HW. pose proof HW as (_ & (R1 & _) & _ & (S1 & S2 & _ & S4 & _) & _).
  assert (Hcls : 0 <= sum_cls (fun c => r_muser (pr Σ c) + r_mfa (pr Σ c)) 31).
  { apply sum_cls_nonneg. intros c Hc. destruct (R1 c ltac:(lia)) as ((M1 & _) & _ & _ & _ & (F1 & _) & _). lia. }
  assert (Hnres : 0 <= sec_nres Σ) by (destruct S2 as [E|E]; rewrite E; lia).
  unfold rt_eager.
  assert (H : live_bytes (map secmap (rev (sec Σ))) <= fold_right (fun s acc => smsz (s_n s) + acc) 0 (sec Σ)).
  { assert (HF : Forall (fun s => 0 <= smsz (s_n s)) (sec Σ)).
    { apply Forall_forall. intros s Hs. unfold smsz, pg_up, needed, rounded, rz_size.
      assert (X1 : 0 <= (Z.max (Z.max (s_n s) 1) 8 + 7) / 8) by (apply Z.div_pos; lia).
      assert (X2 : 0 <= 2 ^ rz_log (s_n s)) by (apply Z.pow_nonneg; lia).
      assert (X3 : 0 <= (8 * ((Z.max (Z.max (s_n s) 1) 8 + 7) / 8) + 16 * 2 ^ rz_log (s_n s) + 4095) / 4096) by (apply Z.div_pos; lia).
      lia. }
    clear -HF. rewrite map_rev.
    assert (E : forall l, live_bytes (rev l) = live_bytes l)
      by (intros l; apply live_bytes_perm; apply Permutation_sym, Permutation_rev).
    rewrite E. induction (sec Σ) as [|s ss IH]; cbn [map live_bytes fold_right secmap fst snd]; [lia|].
    inversion HF as [|? ? Hs Hss]; subst. specialize (IH Hss).
    rewrite Z_to_bv_unsigned. unfold bv_wrap. pose proof (Z.mod_le (smsz (s_n s)) (bv_modulus 64) Hs ltac:(unfold bv_modulus; lia)). lia. }
  lia.
Qed.

Lemma rt_wf_budget : forall Σ, rt_wf Σ -> A_bytes (aw Σ) <= CREDIT0 /\ rt_eager Σ <= 2 ^ 38.
Proof.
  intros Σ HW. pose proof HW as (_ & HR & _ & HS & _ & _ & HB & _).
  pose proof (aw_credit0 Σ HR HS HB) as (_ & Haw).
  pose proof HB as (_ & HAw & _). pose proof (A_bytes_nonneg (aw Σ) HAw) as Hnn.
  pose proof (rt_wf0_eager Σ (proj1 (proj1 (rt_wf_split Σ) HW))) as HE.
  unfold EAGER_MAX, MCOST_PRIM in HE. split; [exact Haw | lia].
Qed.

Lemma rt_wf_nsec : forall Σ, rt_wf Σ -> Z.of_nat (length (sec Σ)) <= SEC_MAX.
Proof. intros Σ HW. pose proof HW as (_ & _ & _ & (S1 & _) & _). exact S1. Qed.

Lemma maps0_bounds : forall L, layout_ok L -> Z.of_nat (length (l_maps0 L)) <= 64 /\ live_bytes (l_maps0 L) <= 2 ^ 45.
Proof.
  intros L HL. unfold layout_ok in HL.
  destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & _ & _ & _ & _ & _ & (_ & H1 & H2 & _) & _). lia.
Qed.

Lemma ledger_gap : forall Σ mo len, rt_wf Σ -> ARTM_A Σ mo -> 0 < len -> len mod 4096 = 0 -> len <= 2 ^ 32 ->
  vm_gap_available (m_vmmaps mo) len = true.
Proof.
  (* the live-bytes
     bound is 0x600000 here (compress 1.4 asan_res_sizes = 0x5ea040; a22: 0x5f9700 over 0x5ec040); the replay spelled
     1.3.1's 6199808 *)
  intros Σ mo len HW HA Hlen Hal Hsz.
  pose proof HA as (Hperm & (rx & Eres & _ & Hrxn & Hrxb & _) & _ & _ & (_ & _ & _ & Hisp & _ & _ & Hzb)).
  unfold maps_zbound in Hzb.
  pose proof HW as (HL & _). pose proof (rt_wf_budget _ HW) as (_ & Heg). pose proof (rt_wf_nsec _ HW) as Hns.
  pose proof (maps0_bounds _ HL) as (Hn0 & Hb0). pose proof (secmaps_bytes _ HW) as Hsb.
  pose proof HL as HL'. unfold layout_ok in HL'. destruct HL' as ((Hsp1 & Hsp2) & _).
  set (h := m_vmmaps mo) in *. set (L := vm_reserved h ++ vm_maps h).
  assert (HLb : live_bytes L <= 0x617000 + 81920 + 2 ^ 38 + 2 ^ 45).
  { unfold L. rewrite live_bytes_app', Eres, live_bytes_app', (RT_init.live_bytes_sum_sizes (segments_reserved bsegs)),
      AsanPlanImagesB.asan_res_sizes.
    rewrite <- (live_bytes_filter_vpos (vm_maps h)).
    rewrite (live_bytes_perm _ _ Hperm). unfold rt_maps. rewrite live_bytes_app'. lia. }
  assert (HLn : Z.of_nat (length L) <= 4 + 2 + SEC_MAX + 64 + 1).
  { unfold L. rewrite length_app, Eres, length_app, AsanPlanImagesB.asan_res_len. cbn [AsanPlanCore.APC.n_res AsanTablesB.ASAN_B].
    rewrite (Permutation_length Hperm) in Hzb. unfold rt_maps in Hzb.
    rewrite length_app, length_map, length_rev in Hzb. lia. }
  assert (Htop : alloc_top h = l_sp0 (lay Σ) - 2 ^ 23) by (unfold alloc_top, stack_max_size; rewrite Hisp; lia).
  unfold sp_window_lo, sp_window_hi, SEC_MAX in *.
  destruct (Unforced.gap_exists L len 4096 (alloc_top h) ltac:(lia) ltac:(lia) ltac:(rewrite Htop; lia)
              ltac:(reflexivity) ltac:(rewrite Unforced.gap_weight_sizes; nia))
    as (g & Hgal & HgF & Hgtop & Hgfree).
  apply (proj2 (vm_gap_available_iff h len)). exists (Z_to_bv 64 g).
  rewrite unsigned_lit by (rewrite Htop in Hgtop; lia).
  split; [exact Hgal|]. split; [lia|]. split; [exact Hgtop|]. exact Hgfree.
Qed.
Lemma ledger_place : forall Σ mo len, rt_wf Σ -> ARTM_A Σ mo -> 0 < len -> len mod 4096 = 0 -> len <= 2 ^ 32 ->
  exists a, RefNodes.grant_ok_na_pin (Z_to_bv 64 0) mo a len = true.
Proof.
  ltac2:(KReplay.run1z (kr_t_RT_sys_grant ()) [] "#''np%1p%2p%3p%4p%5p%6p%7p'2p'3g0000g001Dg002:S10g002XS11f2O1g003kS12f3f2O2g005=S13g005YS14!s:&67S15Q!s_$6QS16f3g0071S17g007OS18Q!s%Cg0084S19O1O1S1:O1S1;O1S1<O1S1=O1S1>O1!s$%S1?!s,%@O1S1AO2Q14O3g008YS1Bf4g0095S1CQ17!t&$!sz&D!s6$!sq$EO2S1FO2f3Q12f7f6!u<$9RS1Gg009mS1Hg00:Xg00;8g00;[S1IQ1>O1S1JO1S1KQ1KO2S1Lg00<9S1MQ!s1%TS1Ng00=fS1Og00>\S1Pf7!u,$3g00?SS1Qf8O1O3Q!t9$@hS1Rg00ABS1SQ1LO1S1TQ1TQ1GQ15Q1Tg00AbS1UQ1P!s^$1S1Vg00B\S1W!tB%C9S1Xg00D7S1YO1f0O3S1Z!t/'EJS1[Q1L!s%$GQ13Q14g00EkS1\Q1Jg00FUQ!uE$f0O3O2S1]O2!tL'0Q16Q!sN'G2!sN1^Q!wA+!sV1]!s?2Bg00GOQ1^!t#&Bg00HeS1_!wf'!s%Kg00IBS1`Q!s%Q8Q!y?%a!yV'!s$[!uN&!u>$BQ1_Q1^Q!vM%CQ!yt&!tF2!z8&bO1S1cO1S1d!sp$2!s$/i202ivpB0120S1e!x-%f!x+%IgS1gg00JAS1hQ1Lf0O2S1ig00JaS1jQ1jg00K@S1k!t7%lO2S1m!w++K_S1nf0O1!w0R!t~$oO1S1p!up%S1q!v/7S1rO2S1s!t{%LXS1t!zR%M1S1ug00MmS1vf8O1g00NdS1w!{,+O2Q1VO3Q!z[,[!sa%O[S1x!u&%!{[$!va$O3!v>%Q1O!sh,3!vb/12rx!sJ$1!y|-PoS1yg00RDS1zQ!}@+!sG,S;S1{f7O1Q1_g00TTS1|g00UhS1}!t4$!#55$W>S1~f8f7!t>'Q1R!{s%Q15g00XRS20g00Y2S21g00ZPS22Q1JQ14O2S23f9f0f8O4g00[6S24O3i221a!t~$2O2f0Q1H!uz$M!s+$N!u]&!uq&Q1Qf:!#39%!tG$!#3#/!vE&;!wV$25Q!~Y&Q!yY$Q!x{&s!s+$t!t+$uQ1vf;O1Q!wT%;!v1&25!wT4Q!wO0<!t0%6!wR2;!wR3!wL1Q1yQ!wB%:!wB/Q1{f:!w=$Q1|Q1}!sm$!vw$~f;f:!w-,!uh726!u\J<!u\+<!u\'6!u\B=!z,6<!uYK;!uY3;!uY/<!uY,<f;!y_5Q20Q21Q23f=f0f<O4Q24!tX&!y;&!xj:>!w`%7!v4J>!v4+>!v4'7!v4B!#<^$28!v72>!v7=!w{58!tmJ?!tm+?!tm'8!tmB@!w{6?!tj9!wy3?!wy3?!wy/@!wy,@f?!wy?Af0f@!wy2pB1000f0!wy6A!vo%9!v2JA!v2+A!v2'9!v2BB!t0%:!v52A!v53!wh-:Q1W!sn$XQ1YO1f1O3!tk&!t,%ef!#43&gQ!#:,$1O2S2;Q1l!v`,nf1O1Q1r!s8&!u;-B!u;+B!u;':!u;BC!xG6B!u81!x?3C!x?3C!x?/D!x?,DfC!x??Ef0fD!x?<!x9-DO!ug$!vX03!vX44!vX24O2!vU24!vU:E!vU+E!uQ'U!s4,!v^AF!xs%<!va2E!va6!tw'5!tw25!tw45!tw:F!tw+F!xN'<!tnBG!xN6F!tk/!xL3G!xL3G!xL/H!xL,HfG!xL?If0fH!xL<!v&'7!v&28O2S2=!v,28!v,:I!v,+I!w~0I!w~FJ!w~%>!v92I!v94!th'9!wl49!te:J!te+J!wl'>!t\BK!wl6J!tY,!wj3K!wj3K!wj/L!wj,LfK!wj?Mf0fL!wj<!up';!up4<!up:M!up+M!wW0M!wWFN!wW%?!u|2M!u|5nf=!tN:N!tN+N!w@'?!tEBO!w@6N!tB'!w>3O!w>3O!w>/P!w>,PfO!w>?Qf0fP!w><!uY$?!uY:Q!uY+Q!w%0Q!w%FR!ub6Q!ub;R!ub3R!ub/S!ub,SfR!#3P8S!sh3S!sh/T!sh,TfS!vJ=Uf0fT!#C05!t7-U!t73V!t7/W!t7,WfV!tw/{fW!sO/X!sO,XfW!t^;Yf0fX!t^9{fY!sv/Z!sv,[fZ!tE$g00[VS2@f[O1!s5%]7S2A!s5,^QS2B!x#%!wg&[!xG'!#UW'!#V+%_6S2C!sH,2g00_oS2Dg00aBS2Ef\!s`+g00bSS2Ff\f[!tV'chS2G!tG,e?S2Hf[O1g00fVS2I!s}$!#@R'!v+;]f0f\!v+52@f]!t$$Q2Af^!s0&!uN1^!uN8Q!uI%^!}u'DQ2Ef_!sQ,2Ff_f!#X5%2G!t%+H!s0$2I!s_$!u'0!tP$_!tP8_!tP?_!tP0`!tP0`f_!tP+!t%'H!s0$2I!s_$!vSBaf0f`!vS6Afa!tw8b!tw?b!tw0c!tw0cfb!tw+b!tw+b!tw%b!tw1!tD4c!tD?c!tD0d!tD0dfc!tD+c!tD+c!tD%c!tD,!v;9ef0fd!v;6!tk1e!tk?f!tk0g!tk0gff!tk+f!tk+f!tk%f!tk/!t$7g!t$0h!t$0hfg!t$+g!t$+g!t$%g!t$'!uk9if0fh!#3[5!tO4i!tO0j!tO0kfj!tO+j!tO+j!tO%j!tO,!sS$lfk!sS+k!sS+k!sS%k!sS%!tz9mf0fl!wg6Ffnfm!sz+n!sz+n!sz%n!sz'!sE$o!sE+o!sE%o!uM$!t?8qf0fp!t?6Gfq!sl+r!sl%rO1O2fqQ11ft!#50&h5S2JQ2EfuO1!s:'iLS2Kfu!s5'jaS2L!s5,l6S2M!s5,mJS2N!s5,n_S2O!s5+102S2P!s5,1IS2Qg012cS2RfuO1g0144S2S!tP+g015GS2T!s7/6ZS2U!s7+O4!z<$3Q1_g017oS2VQ!ss%O1Q1DO!#d=-<O1S2WO2S2X!zs&!s]&9DS2Y!s]-7!#f:9!#^A$1O1S2ZO1S2[!s2%\O1S2!#eP0pO1O2S2!#6|$g01:[S2_!t0+g01<0S2`!s4$2!s$5!xJ9vf0fu!xJ6!ww$w!ww&Q2Kfx!s0&L!s0+M!s0+N!s0+O!s0+P!s0+QQ2R!s3$!wJ%x!s{$!wE%!s2&U!s2+!w@-Q!w;%x!w;,!w$0Q!v{%!sh&]O2Q!v7&Q!v2%!s?&`!s/$!v,6g01=Ffyfv!sz&Bg01>dS2ag01@:S2bfy!vt&AJS2cO!#j/$}fyO1!wY-8!x4':O1S2d!x%%eO1S2fO2S2gO!#@|+2aQ2bfz!te%!sv,zO1Q2g!we;{f0fz!#@{7!su%|!su3}!su&g01B_f~f{!s@$g01D;S2hQ1hg01D[S2ig01F0S2jf~!v>$1g01GAS2k!sa$HVQ2Ep+01@O1f7!u9,h!#KX$g01J4S2l!sK,O1S2mO2!{N&>O1S2n!tb&nQ2m!vR0!#mN$cO1S2oO1S2pO1S2qO2S2r!vM/!t:&Q!t5+!#\?%s!t5$!t,/sO1Q2r!va:p+01Bf0!sg%!vg8!t74!#YV%!t42!sD'D!sD$!t@%g01KIp+01!s@$B!sS'g01LhS2tQ2i!vL%MDS2ug01NXS2vQ2iQ2j!s\$!t5$4O1Q1}!s6+f=!}4%p+01F!}7'!z`'O0S2w!#9s$p+01G!v1%x!tG%2xg01OkS2yO!#</06Q2xQ2WO!#t`,!sv&PfS2zQ2x!w_$qO1S2{O2S2|g01QCS2}!t61~O2Q13Q2~!}6$|Q1A!#3a&!t9/~!#us/g01RVS30!sp,g01SlS31!t&032!#qwK`!s2:!s%/!#u_%S33O!#6\&34!s1'!s$?S35!#@d/6g01U?S36!t|17!#4;%!vm/Q32Q3!|;$BQ37Q1_Q3!#4b$!vA'!u{2VQS38!s}19!u{0!u$'S3:O1S3;!t:%!sl2WdS3<!sl1=Q1A!sR8Y5S3>!sR1?Q17Q33O1S3@!sZ8ZHS3A!sZ/!t';[[S3B!t'1C!xBU!x?-2oO1!s$IS3D!ta5!#9e$!t\-E!ua$4O1S3F!sU7T!sU1GQ!w8&g01\nS3H!xN$5Q39Q3;!#:F$!s:,!w9$!s:2?Q3@!s:3CQ3D!s:3EQ3F!s:3G!t20=Q1A!sv3!s:%!sv1?Q3@!s:39Q3;!s:-g01^AS3I!{F%g01^[S3J!up1KQ1!vn$!{h$3K!#7[&!#~$$3L!#WS'!#Ts$7!s@$g01_mS3M!sp1N!#37$3N!#8M+2ZO1O2S3O!{|&g01a@S3Pg01bSS3Q!sg1R!#5U%BQ2aQ3R!t6$cfS3S!|`&H!v]%!vO-g01e;S3!x;0g01fQS3Ug01gmS3V!sB/!#>\8!s$I!#9g;H!#9g$G!#9g5!uC%!#7j,I!u`%W!#3?%WQ!#7e,!sP1!#da$3X!sP&X!sP$Q!#6z/!sQ'K!sQ%Y!#8D5Q2zQ3YQ2{O2S3ZQ!#82'!sY&[!wy&[Q1_Q3Z!#8283[!$/#0!|W+KO1Q!#8$'!sx&\Q!#6R2Q!#6M'!sI&]!#6M7\Q3]!ub&]!t\$\!#6M8!tC$8!sx1^Q!#6-3!sM$<!sM1_!#4|4!sM$>!sM1`Q!#5t3!sM$A!sM/!sq:B!sq1aQ!#4[3K!#4[-!sM&bQ!#4S3K!#4S-!sM&c!u],H!vO$5Q!uq%4!s:1_!#4N/!s:%`!#3V/!s:%a!#3B/!s:%b!#4N/!s:%c!t20_Q1A!sv3!s:%!sv1`Q3@!s:3^Q3;!s:0!#4I%Q!#4D'!ua&d!#4D/dQ!#479Q!#42'!s^&e!{7&eQ!#3z'Q3PQ!#3p'!sM&f!#3p/fO1Q!#3k-bQ3F!ul0!wN0Q3UQ!#3\'!#m2$!#3\vL!#3\$K!#i/=!#35-L!tU%!s=$!s:'M!t}$!#3><!#ls$3g!#3>:g!#3>%h!#3>+!sY&i!w,&i!}`$h!#3>9i!#3>9N!#3>-!sx&j!#3>=!sI&k!#3>7jQ3k!#3>%k!t\$j!#3>8N!#3>-!sx&l!#3>4N!#3>-!sM&m!~K5N!#3>-!sM&n!#3>4N!#3>-!sM$!sq:B!sq1o!#3>4N!#3>-!sM&p!#3>4N!#3>-!sM&q!#3>/j!~2$l!~20!s:%m!#3>/!s:%n!~F0!s:%o!~20!s:%p!#3>/!s:%q!t20mQ1A!sv3!s:%!sv1nQ3@!s:3lQ3;!s:0!#3>3!ua&r!#3>/r!#3>D!s^&s!{7&s!#3>9!sM&t!#3>/t!#3>1pQ3F!ul0!wN0!#3>/!#uK$!#3>_P!sn&g01iI!$'6&U!#t/$Of0!#c1$Tg01j@S3u!|b$_Q1nQ1Uf!tJ$!s2$O!s2%S3vO2!sI$Bf!sN%!s%%!#IGL!$Ci'`!sA4!#^2'!s$IS3w!#w2$2gO2Q2rO2S3xO2i231zpB0123Q3uQ1T!$,y1~O3S3y!s>$!$Eb$!$Co%!u[$2!t#%zO2Q!sr%41l!sr$4Q!v90!sr%O1S3{Q1n!#X|$!v5%Q1_f0Q!sh+!tW-0g01j^S3|!se,!sY+!s\%1np!#Y/%2!sh3S3}!tP&3wQ3}g01l?S3~!sg$n!$A6-!wn$3S40O1S4!t/0Q3w!t0/f0!t/142!uY'nQ1Qp+01Q!uX$43Q!sA,!ut$!#Wi&Q2uQ!#W_-Q!#W_$S44!vn%!#Xk'!so&5!uO$42g01l[S46!$$Z+~O2S47!$$]%BQ2hQ47O1S48Q1DO2S49g01mBS4:g01mgS4;!t[$gQ2h!#WW$nFS4<Q47Q48g01nhS4=Q10Q48O2Q1lQ1DQ!s7%!st%>O<frO4Q!s}$oBS4?!#[22!#|T%S4@O1!v^$4!tb$!w`%!sU%!ul+S!sP%A!sP0A!sP-1Lp!#[M$S4B!sK0BO1O2g01ogS4CQ1DQ2qO2S4D!$P{$!t{&E!sW'q!#4$$14!{Q$!#=u$S4F!s/'!#4d$!s\'Hg020OS4Ig020kS4J!t,%f!$#N$000i252H!$Go$5S4KQ4HQ4I!t9'!t--LpB1!sI$MQ!tr&fO2S4NQ!tg,f!tg,g!s_,O!s/'P!t&&!tR&f!tR,!tL'Q!tL1!sk+!tI'R!tI&1EO2S4S!tI,1E!tI+1F!tI,T!s/'U!tI01E!tI5V!tI0!sk,!tI'Wg021OS4Xp+01Y!#@5%BQ14!s6$!s3'!s>$S4Y!s4'6p+01!#L{$!sw-000f2Q4=g022@g022f!wv'O2Q4EeS4ZO1S4[Q4Tf5Q!s3%\Q4Of8!s3&]Q4F!{+$!s%,g023GS4^g023gS4_g024SS4`g025?S4a!sI%5hS4b!sW$j!s%'lO1S4cO1S4dO1S4eO2S4fQ!sW$Q!sR%4dO2S4g!s:1cO2S4h!s:01lO2S4i!s4'kO2S4jO3!s$%g026QS4kO2g027=S4lQ4_!#4O$mQ1S!s3$g027]S4n!sy$!s+,g028;S4oQ10f5O2S4pf4g028YS4qQ10O1O4S4rf2Q!s5+f1Q!sU%3O2S4sO4g0297S4t!sF$g029US4ug02:9S4v!s;':dS4wg02;CS4xQ4xg02;cS4yg02<CS4zQ!sQ&Q4wQ!sG$Q!sB%gS4{!tu%=RS4|!us$!$W`%2S4}g02>5S4~Q!sA&;O2S50!tb$>\S51O7g02?<S52Q4xO1Q4u!t77Q!tN9Q!tI$!t%'!#<%%2S53Q4~g02?^S54!tj%@AS5!#GN$DO2S56Q1IQ2p!wH$57O4Q51O7Q!tR_50Q4~Q!t=$Q!t,&e!t,%8!t,g!uY&9O2S59!t8$!uD%rO2S5:!u7h!sw%4O2S5;g02@dS5<!tF':O2S5=!t5&S5>!t8,!sy>g02AKS5?!t+$?!t2,3wO2S5@Q59O3!s?&4}Q5!$Fr$4~Q!sX0!s+%@Q5:O3Q58O3Q57O3S5A!t[&O8!s$'g02An!t\,yO2S5Bg02BPf!#3w$Q20Q24O2!#PH$g02CBf0f2O2Q24O3dg02C!},$14f1O3O4S5Ci264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1pB0129i2:4__x!#??$:i2;4__x!#QO$;i2<4__x4!s4$<i2=4__x5!s4$!#=8$!s%/Bf1!$If$Bf3!#r&%Bf6!#uo%Bf3!$<9%3Q14f7O2S5D!#@{-!$HP$_f6!$\m$!#@z%!#73+!s+8129!s+$:!s+$;!s+$<!s+$=f0!#qG%`O1p+01^!#@r/!$3R$1!#AV>`O!#r7'n!#Hb%fJfKfQf!s}$[O:i2>7__arith!vw$>i2?6__sat9!s6$?i2@!s6%7!s6$@i2A!s6%5!s6$Ai2B!s6%3!s6$Bi2C!s6%4!s6$C!sL'D!s<%6!s6$D!sr'E!s<%8!s6$E!t@'F5cstr1!s5$Fi2G!s5$0!s5$Gi2H4cstr!s4$Hi2I5Hrxn!sC%IQ1n!#HJ%44Q45O3O1g02DMS5E!s8&2O6!#Eu1!#Gq%43!ww&eQ41g02EnQ40!#Em+p+01FO3O6Q3vg02GO!#Kg'O6Q3|Q1Xg02I7S5FO1!tC$JRO6Q3{g02L6!#HM+O6Q1nQ3yO1Q5E!#J?,!te$Uf1O1fz!sJ%!#ML'!xQ$!#H3%!s]&!s;0!uH'!#Js$3xO2S5GeQ5GQ3uQ4;g02MWS5H!#EG%1Uf2!#JY$!s5%!#KG$2S5IO2Q4;Q1BQ2h!#Ke$_!#N+0:O1S5J!#7|%KQ2kO2!#z6%7!#8\'LO2i2J1n!|l$J!#L{6p+01@O3S5M!#L~%2hQ5HQ1i!t_,3!sr%NO2O1Q5L!#JM%4!uE%Q!u@,!vr&2S5O!#Fs+@O2S5P!uB-Q5Hf0Q!st3Jg02MnQ5Fg02OPS5QO2g02Ph!~f%p-0i2K1y!}<$Ki2L1x!s1$Lg02QWS5R!sM+!}|%!#U'$O1Q!s@$p-!s7+g02R>S5SO4S5TO4Q1Bg02RWQ!sh112K!sh?SBp-!sP$-0g02S`S5UO4S5VO4S5WO4Q51g02T>S5X!s{;!sr,U!#N^$!s6%O2S5YQ5TQ5WQ!sc$!tF-!t_,YQ5SQ5Vg02U^p-0Q5S!tZ%Q5Uf0f1!vo&K!s+$Lg02V@O4O8O8!xH&5HQ!wf/AO2S5ZO2S5[!w[$S5\O1!sQ+g02W6S5]Q5QO1Q!sN%^!sN&!#C>$XM!xH$!uX%JQ5R!s5%Q15Q4;!u,,O4S5`g02Y:!sU1`g02Z0!sZ,!v5&Zg!s\&O3!tZ$\Q5_g02[VS5aQ5[Q5^Q5aQ5OQ!ti&f0Q5ZQ5Zg02\9S5b!zW$Z!}A$5N!s%$!s9%NO2O6O7Q5L!s%$bQ10!zB$O=i2M5lemm!#M#$Mg02\eQ3~!th$!{E%!#Sg,2!#@m$c!{=&G!{@'NO1S5dQ1_!}j+!}A,eO2Q2Ip!#Pi%!{\&fM!t+'Q!s@+S5fg02^GQ1LQ5c!s@,p!#s?$O6!t?-I!~v%2hQ5f!t=/!t:+QO1O2!u>1!~\$!#:?:!$Oe$4S5g!#:v+SO1O1S5hO3!uf2!#3$'4!s\$1S5iQ!u^-S!u^-0!#3-+5g!#5D'5hO2O2S5jg02_7S5k!sF%Q!t:$!u^'!vo'Q5j!uY8R!uY4!uS;T!v}%lO4!u?;5!u?'m!tB'Hf0Q!#Uq1!$QL%S5n!$4G'!t`1T!uo0!#V$$5lO2S5og02_V!tl,!tZ$!u_+i!tC+Q5o!tD3T!tD%!tA:S!u{12i!uo0U!sR&!uj86!uC%pO1S5q!um>V!um'r!tR:U!um6!tN-S5sg02`5!te3!uu+!w:,Q5sQ!v|Ag02`!#:M,5HQ4d!#5'+DO2S5tO2S5uQ5pO2S5vO1S5w!~J$!#?U+5J!se$tO1S5xO2S5yQ5qO2S5z!sO%4:!#E]'Q10f!#V1$L!s4%!#I[$a?S5{!#E|$0O2O1!#6y-S5|Q5wQ5zg02a]S5}!#5<&!s%$2h!wK$!s|-!s1,4;!#]C%!#3L$!vs&LS5~Q5v!sw%bBS60!sO$;!s}/g02bhS61!t,&2hQ1_g02cHS62Q5uQ5yQ!s]7Q!sX1Q62Q4dQ5J!tU&5JO2Q5tQ5x!s7'xO2S63OBQ5pQ5q!s<'qO2OBO<!#6\%!s;&LO2O<Q4!xT+!yy,!y90V!y9$64Q5rO2S65O1S66!#6>,67O2S68!z%/!sx0!s{%64O1S69!t-$rO1S6:O2S6;!zk;S6<g02ckQ!t#/!x\25qO1S6=!t2$!s<,6;O1S6>!to/?!t&/!yR>5|Q5qQ6=!v?&6=!#NU$!v_$Q6=O3eQ67Q6?Q6!#Lw-!s%+_!yK:!s1/_!sS&!t0$g02dTQ!y5'e7Q1_!zm&4O2i2N1m!s]$N!}p%Q66Q6>Q!zlN5~Q65Q6;!ypK64Q69!us'9O2Q5rQ6:!s7':!yZ&!#q4&!s-'!#f<%!x6+!y~${!x;-1O6f0O4Q6!z'%g!~l,EO2S6@!#h%-6@O1S6A!#Gb$6BQ4!#?|%!#gw'Q4<Q6@Q6A!te'AO!#gm'>O<fxO4S6CQ6BQ!#g`4X!#5~%6DO1S6!#dR'hQ6D!s>%F!s[,1Of!yT&GO!#g>,6GO!#h55!$57$6H!sP0HO!#h52IO2S6I!sK0I!sK%DQ4GQ4KQ4MQ4NQ4PQ4QQ4RQ4SQ4UQ4VQ4WQ!#cm$`!#cm1`O2S6JQ!#ce1b!#ce5p-!zs7!#`x+!#`m-!#`9%4O2f2!s8'pf6!#`\+!#`^$!s?%!s:%f3!sa06O2!sV/S6KO4O4Q!#`}%!#[RX!#\Q$6!#\FHg02e[!#]iU}!#[32!#\[%oO2S6L!s4'cO2S6MO3!#]7&!#3r+NO3!to&g02f?!t97f8!#Fh$!#^V]6M!#_U+2nO2S6O!#_Uf6L!s}$3!srJ!#_YIQ!#_T45JO2S6P!#_T$4}!#_I;!s+$6PQ56O3S6QQ53O3Q6OO3Q!w/-!#_T+Q5BQ5!#Y>$!#Y4$!#Z$$8pB0129!s+$:!s+$;!s+$<!s+$=i2O4__x6!s4$Oi2P4__p!#>o$P!|D9!#|O$D!#;/&f2!#;-$f5f6!#U<-O2!$SP$Bf7!$Pf&f7f5O2Q!#^K-5Jf5O2!s`%!#VD&5K!s`$!#V30!#^``!s+$O!s+$Pf0!#7E%c!#P`$!#5~1!%Bn&!sB'!#5>'d!s=%!#3i$2kQ!#F'-D!sY0!#5G$RO2O1f<f=fPfTp+01_O<!wX$>!#^@$!#^6-!#^+-!#]z0Q5cstr2!s5$Q!#^$$!#]w$!#]o$!#]f$i2R4Hzb!#]t$RO4i2S3Hzb!s5$S!s+5Q!#Ew-!#SL'PO2Q5I!#XN'e!#L}+MO2Q!#Ls$!#Z<0!#\{$2O1f{O6!v''!#\~&2O1!#QJ'!sf,!s>26!tY&2;!tD&S6ReQ6R!#}l%!$7N'!#OR$6S!z>$!~W%zf0g02fcS6TQ6T!y?$;O1S6U!s1$?O1S6VO2Q6VO2O2S6WQ2z!sv,T!#d@$!$ZB'dO1S6XO2S6YO2!$9a%3!#=G%5Z!#=:-5ZO1S6Z!#=:%[!#=:85ZQ6Z!#=:&Z!#=:0tO4Q6[!#;a'f3O2S6\!#;^/\!#<'&5n!s>/5n!s>'64!s>+69!s9&!#~O+6A!#<DO\!#<D1\O2!#<A2^!#<A5!#{A%!vT%]!#{A+6XO!#{A&6Y!#{A'6^!s/'_!#{A/6X!#{A36`!#{A/!sk,!}u$5S6af1!#yn$6bQ6^Q4\Q4TQ4]Q4Of;!s?&c!#z/%!#w|%!#=}+oQ10f1O2S6d!#<~+!#p@@g@S6eQ10Q59g02gcS6f!xF$!s+$!#7x$6UO2!s1'VO2S6gO3Q6g!#y^%hFS6hQ!sj'!#t@/1dO1O3S6iO3S6j!#9p'!#7o>!{i,!{:$f0Q!zr'1129f!|C-!$tE$!#j=$>i2T7__sat1!s7%T!#3g$!s+$!#3y$!t@%!#4EIU!ss&!#3y$U!sy-!#4S;!$s^'!#f8$fWO6!u?%g02hmS6kf3O1Q2zQ6S!uI&S6leQ6lp+01N!uj&!zN%Rg02ieS6mO!$AC$S6neQ6n!#H\&4!#L%'16g02j]S6oQ6mO2S6p!sV&qeQ6q!~?'t!~?+5x!~7&r!~7:tQ5xQ63!~//wO4Q6r!~/,6O2S6s!~/0sO1S6tO2Q6EQ!#H6'!#9O'!#hl$6u!sY0u!#Gg3HO2S6v!sK0v!#GgQ_!~I2_!~I5a!~I8!#HM%!w7$6J!}P'!vp$w!se0b!s<$!se4Q!wG+x!sc'oO2Q!sc+6p!sY1S6yQ6]Q6_Q6`Q6aQ!~H$f7!~<&zQ4Tf:!s3&{Q4Of=!s3&|Q4F!~S5!#HW$!~NHQ5;Q5<!#FX,!$>;L8!s+^!$a1K!s$AS6}O2S6~!#3OA!#7E&}O2f!}w%>i2V!~0&!#wF$V!~0-!#3'$!~}N!s+$!~r&i2W!t#&!#@R$W!t,-!#31=3!y:'S70eQ70!$==-f6O1Q6TQ6tQ1_p+01!#>1$!$y[,2\!v0+7!s'$!$Da'!$>s,6}p+01V!$>n%6k!%Z|$!#>9%!#SL1!#k+-8!#@`$S73!}B/73!}g'2=O1S74!sA,2=!~?$75!#TD5Z!tu$2S76O1S77!sv-!#d-$78!#TD/;!s;%9!tH09O!#TD5\!sP%:!sP0:!#3[3KO2S7;!sK0;!#3[Qb!#3[1bO2S7<!#3^2d!#3^<c!#3^$!sg+c!~x/!sd%e!#3]66xQ!#3,1!#Ks44^Q4_Q4`Q!$9$&lDS7!#\m%lmS7>!~FO!s%~!s%'!$Jf-!s8+>O1!s$~!s$12S7?Q!v@$!vQ+mV!s-%n?S7@!s1&!$7@&!$;c&jQ4eO1S7AO2O3Q4hO3S7B!sC,1k!t%%C!$2p$!wp$!t3%!t<'g02o>!s-&g!s?$@!wa'!t7%19!s9'4!#aZ$Q4f!st5!x>/!$NO4`!w,18!sG4!wH2!s2;8!sG=8!sG4!t@1!#4I+!s$/S7D!s=7!sE,E!sE?!s$@2S7F!x?'!$Aa07!%#H$7G!sL%HQ7B!vo>!vB5!v358!s5C!vW2!s8/!s;5!vx;!sD/!sn8!t75!s};!s+$!wBA!s$~!s$A2!wI'H!{P8F!sE-g!{oA!s%~!s%U`!s;:!x\8`!sA:`Q!{x^!s$}2!|w07GO2S7IQ4i!we~!wem!|>5`!s%:!sV/!|q5!sq/!x=8!sJ-!%=T$!s$~!s$q2S7J!x0'IQ!$Os$!xF1!sE'4f!sE8!#<I'gQ!#;R6!}k~!}kd!xu>!s;5!s>%=!vqF!s$~!s$+!}M+i!w<'!wU27CQ!$U0+!s$3Q4kO2!#Pc&O3!#s98r!#s2'6K!#s24s!#r\E!#rsV;!#rsP30H!s?7O5!#o0I!t=%7!#n8,!$QV`;!#q#O!#TeE!$WS'2!#ks$!t#g=Q!#`K+0Q6iO!t~i!#rS96Q!#Vz,aO1S7KO2!#rU5!$Vy`!#x6$A!u?h!#XxO!s%\!#3i,7!~OE!s$JS7LO2!v%$0!v%h9!$[w21=O1O!{Fn59!sr&S7M!#ytT6~!$Z?1!#i9%!s8'59!x<&72O2!#5T+~Q!$[n'!#yc+!#yk`!#yc$Q1!#T]4HQ4L!#U5%1BQ14f3!#y#%5Q10f6Q2zf7!#gD%!$Y%$!#y+,Q7K!#y,5!sM%3!%Ij%7Lf:!s:%7Q1F!#nh&f8O!$<-,6}!%v;$_f:Q6Tf;Q1_f9Q!#\2&O2f<!#z'E!s+;!#zCCf0Q6o!#l3+jO1O1Q6kfJ!#yU,fIO2S7NO1S7OQ1nfI!#w9$hf:f@fCfFfGfHfMp+01cp+01eO!#_y$!#yo$!#`EG!s+$!#`:%i2X!#`Q%!$Yb$Xi2Y!s7&!$Z;$Yi2Z5cstr!sF%Zi2[!s5$!#b%$[!s+$!#`z;g030lp+01Uf6O2S7Pg032G!s7+!$Y>-6o!s=$O2Q7P!#`A$7!#Bs$QeQ7Qg033hf7p+01VQ6o!#``%!$642FO2S7R!#wx-7RO1S7S!#lg$7T!#lg87RQ7S!#mv%7SO!#wx/yO4S7UQ7TQ74Q75Q77Q!#`E'!#_v'[!tx%VO1S7W!#_T,!$>_$7X!#_|/JO2S7YO1S7Z!sQ-!#m>$7[!#`&M!#l<$S7\!#_D+a!#lb4c!#`&5S7]!#`n'6mO2S7^Q7<!#_~2d!#_~5S7_!#`%5!#wR$6zQ4TQ6{Q4OQ!#ks$!#wK5!#wA-!#6%8!#5TK!#?H$!#64&!#4]B!xc$!~n$0O2S7`!#41%1!#yw/9!%9L$k!}#$O!#iK$!|g%!#jRk!s+$!#jGGf1!$%`&!$$k,X!#39$Y!#if%3f0!$$x%2nO2S7a!#i['!zs57WQ7XQ7ZQ!y|J7\Q7]Q7^Q!xb84!tD+!$|C,n!#6s&Q!tX%!yI%b!#8C%!$|@/n!#~Z2!#~W/!se,!#~W$Q6bQ7bf4Q4ZO1!z'${!z'$|Q4Of@!s<%!z/[!#>6F!#A?r3:O1!s$SS7c!#Fu5!u3?6jQ5<!#@C,J!$8h,!|<FBf0Q7c!xA%2zf!z5&!wa2!$#|-20O1O1fR!|H0Y!{R-!{d%!|0%!|NkX!s+$!t4%!#s{<!#9#$f4O6f2f0O9Q1!$dm%g035CS7df8p+01W!#9S%9O1f0O5i2\1g!v0$\O2!sY+Q7df9!}C$!sT&:!sT%!sO%!%F1;Z!#3c$Y!%Rg5!sy$;!sK$!sy&<!sy%Q1!%Cx+f1Q!$%K'!$PV%6of1O!$Pc&1_f1!#:+$2Q6kf=!#jx$!$v;$36ZS7ef<Q22Q1J!s[$!s0$!sV&O3!ta$!#B1$!u5:^!u5%]!%xh;6f3!to74!to/4!sp$!to%@!to,Q7ef?!tj&4!tj/^!tj2!s{'5!s{/5p!$$}%6kfA!s{1@!s{&5!s{/_!s{-!ue<b!ue%a!%jF76o!%lx,1_!yR%b!tP%D!tP1C!tP&8!tP/b!tP0!sl'!yj$c!sl%E!sl1D!sl&9!sl/c!sl+!u<<f!u<%e!&2B8_!z2%e!tA%G!tA1G!tA&<!tA/f!tA+g037T!t4&hp+01g!#Bl2WO2S7f!#Bl/fO1S7g!#Bl%h!#Bl9fQ7g!#Bl&gO!#Bl-p!%OX%7hQ4?Q7N!#zy'7O!#{A,!#|o+kO1!#B5$i!#{K/iO!#|B5l!sP%j!sP0jO!#|B2[O2S7k!sK0kO!#|BO22!#|B022!#C;324!#|?;23!#|?023!#|?325!#|?H4XfM!ss-fM!sp1fO!$1e7[Q6^Q4]Q4TQ6cQ4Of>!#<l`!#Cu,7M!#:5F7`!#CN%!#CA62=p+02:!#9w/X!#9%,!#9;$!#9_$!#9qj!#CG<Dg039:!#9^'9!$zf'U!%Kf%iO!$|s$!s5/!|i$:QQ6k!s</!|u$!#9[+f=g03;XS7l!#6|+=!#6|6=O2S7m!#3j+=!}a$!~O%I!{Y%n!~R,H!~R&=!~R/g!~R+S7oO2S7pO2f9Q7lQ7mQ7pf5!s1$nQ7of1f0O4!s$&6i2]6Hgfree!u&$]i2^5Hgtop!s5$^!$`_$n200100001012!s/$00i2_1H!sK$_i2`3HgF!s3$`!sX=!sS'a4Hga!%L%$a!sTC!vg&!sL612L!tT$b1e!x7$bi2c6Hslack!s6$ci2d5HFpos!s5$di2e4HFal!s4$ei2f4HnA!s4%f!#7@;T!#7@$S!#7@1ei2g4H!vC$212gi2h3HLn!s3$hi2i3HL!$Nx$ii2j1L!s1$ji2k1!%0H$ki2l2_!vZ%li2m4Hsp!#J/$mi2n4Hs!$Tl%n!v;C!sF+1!wc5o3HL'!t=$oi2p3Hs!t`%pi2q3Hb!sg%qi2r3Hn!s3%r!t<?2!x#$s3Hn!vl%si2t3He!#BT$t!u@%!sfC!uf'u2HL!s2$u!u6=!sX-Si2v3_H7!s3$v!ytEw3_H!$XZ$w!sSEx4His!{Q%x!sTEy3_H!~9%y!sSEz3_H!%9A$z!u^?!sS%{3_H!yt%{!sSE|3_H!yF%|!tUE}3_H!ye%}!sSE~3_H!s3%~i304HrxbpB0130!tcD314Hrxn!sT$1!sTC!s+$!yF+1!sz<24Eres!sz$2!sTC!s+$!tH8!#3/$!sL%!sl+!uy;335Hperm!tC$3!tC?!{y$343Hsz!sS$4i353H!#5-$35i364Hle!v/%6i372HA!s2$7i382HW!s2$8i393!sK'9i3:2mo!s2$:i3;2Σ!s2$;o").
Qed.

Lemma region_free_apart : forall l (lo n : word) e, region_free l lo n = true -> In e l ->
  apart (bv_unsigned lo) (bv_unsigned n) (bv_unsigned (fst e)) (bv_unsigned (snd e)).
Proof.
  intros l lo n [b s] H Hin. pose proof (region_free_In _ _ _ _ _ H Hin) as X. unfold iv_overlap in X. cbn [fst snd].
  unfold apart. apply andb_false_iff in X as [X|X]; apply Z.ltb_ge in X; lia.
Qed.

Lemma maps0_e3 : forall L, layout_ok L -> In (Z_to_bv 64 0x8fff7000, Z_to_bv 64 0x20000000000) (l_maps0 L).
Proof.
  intros L HL. unfold layout_ok in HL.
  destruct HL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & _ & _ & _ & _ & _ & (HM & _ & _) & _).
  exact (proj1 (Forall_forall _ _) HM (0x8fff7000, 0x20000000000) ltac:(apply in_or_app; right; right; left; reflexivity)).
Qed.

Section Placement.
Variables (Σ : rtsA) (mo : Model) (len : Z) (a : word).
Hypothesis HW : rt_wf Σ.
Hypothesis HA : ARTM_A Σ mo.
Hypothesis Hlen : 0 < len < 2 ^ 64.
Hypothesis Hg : (bv_unsigned a mod page_size = 0) /\ (0 < bv_unsigned a) /\ (bv_unsigned a + len <= alloc_top (m_vmmaps mo))
  /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 len) = true.

Lemma grant_apart_maps : forall e, In e (vm_maps (m_vmmaps mo)) -> apart (bv_unsigned a) len (bv_unsigned (fst e)) (bv_unsigned (snd e)).
Proof using Hlen Hg.
  intros e He. destruct Hg as (_ & _ & _ & Hf). pose proof (region_free_apart _ _ _ e Hf ltac:(apply in_or_app; right; exact He)) as X.
  rewrite unsigned_lit in X by lia. exact X.
Qed.

Lemma grant_placement : sgrant_ok Σ (bv_unsigned a) len.
Proof using HW HA Hlen Hg.
  pose proof HW as (HL & _). pose proof HA as (Hperm & (rx & Eres & _) & _ & _ & (_ & _ & _ & Hisp & _)).
  destruct Hg as (G1 & G2 & G3 & G4).
  pose proof (maps0_shadow _ HL) as (HE2 & HE4). pose proof (maps0_e3 _ HL) as HE3.
  assert (Hin : forall e, In e (l_maps0 (lay Σ)) -> In e (vm_maps (m_vmmaps mo)))
    by (intros e He; exact (artm_in_maps Σ mo e HA (l_maps0_in_rt_maps Σ e He))).
  pose proof (grant_apart_maps _ (Hin _ HE2)) as D2. pose proof (grant_apart_maps _ (Hin _ HE3)) as D3.
  pose proof (grant_apart_maps _ (Hin _ HE4)) as D4.
  cbn [fst snd] in D2, D3, D4. rewrite !unsigned_lit in D2, D3, D4 by lia. unfold apart in D2, D3, D4.
  split.
  - unfold grant_ok. split; [exact G2|]. split; [unfold page_size in G1; exact G1|].
    split; [unfold l_ACEIL, STACK_WIN; unfold alloc_top, stack_max_size in G3; rewrite Hisp in G3; lia|].
    split; [unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi; lia|].

    destruct (Z_le_gt_dec (bv_unsigned a + len) 0x10000) as [X|X]; [left; exact X|].
    destruct (Z_le_gt_dec SEGTOP_A (bv_unsigned a)) as [Y|Y]; [right; exact Y|]. exfalso.
    pose proof AsanPlanImagesB.asan_hull_cover as (_ & HC).
    cbn [AsanPlanCore.APC.img_lo AsanPlanCore.APC.img_hi AsanTablesB.ASAN_B] in HC. unfold SEGTOP_A in Y.
    destruct (HC (Z.max (bv_unsigned a) 0x10000) ltac:(lia)) as (iv & Hiv & Z1 & Z2).
    pose proof (region_free_apart _ _ _ iv G4 ltac:(apply in_or_app; left; exact (artm_res_segs mo rx Eres iv Hiv))) as D.
    rewrite unsigned_lit in D by lia. unfold apart in D. lia.
  - apply Forall_forall. intros e He. exact (grant_apart_maps e (artm_in_maps Σ mo e HA He)).
Qed.
End Placement.

Theorem grant_node_ok : grant_node.
Proof.
  intros Σ Σ' PMc Pm K len HPMc _ HW Hlen Hlal Hsz Heg HΣ' Hm.
  pose proof HW as (HL & _). pose proof (rt_wf_budget _ HW) as (Haw & Heg38).
  pose proof HL as HL'. unfold layout_ok in HL'. destruct HL' as ((Hsp1 & Hsp2) & _).
  unfold sp_window_lo, sp_window_hi in *.
  assert (Hrd : page_round_up_Z len = len) by (apply AllocSim.page_round_up_Z_aligned; [lia| unfold page_size; exact Hlal]).
  pose proof (A_bytes_rtA_allow Σ HL Haw) as HAB. unfold CREDIT0 in HAB.
  assert (EA : forall P, rtA_allow (Σ' P) = rtA_allow Σ).
  { intros P. destruct (HΣ' P) as (EL & Eaw & _). unfold rtA_allow. rewrite Eaw, EL. reflexivity. }
  unfold ASTA. cbn [rt_allow ARTM RTA].
  eapply (cps_conseq bsegs).
  - apply (ast_mmap_anon_rw bsegs SEGTOP_A asegs_wx asegs_below (rtA_allow Σ) Pm (fun mo => ARTM_A Σ mo /\ PMc mo)
             (fun a => sgrant_ok Σ (bv_unsigned a) len) (fun a => K (bv_unsigned a))
             (fun a mo => ARTM_A (Σ' (bv_unsigned a)) mo /\ PMc mo) len).
    + lia.
    + intros ms HPm. destruct (Hm ms HPm) as (S1 & S0 & S2 & S3 & S4 & S5 & S6). repeat (split; [assumption|]).
      intros a Ha. rewrite Hrd. pose proof (S6 (bv_unsigned a) Ha) as X. rewrite Z_to_bv_bv_unsigned in X. exact X.
    + intros mo (HA & HPc). pose proof HA as (Hperm & Eres & Elim & Heu & (Hwf & Hlz & Hsep & Hisp & Hcf & Hsl & Hzb & Hnp)).
      rewrite Hrd.
      split; [exact Hwf|]. split; [exact Hlz|]. split; [exact (ledger_gap Σ mo len HW HA Hlen Hlal Hsz)|].
      split; [pose proof (usage_node Σ (rt_eager Σ + len) HL ltac:(lia)) as HU; lia|].
      intros a Ha. destruct Ha as (G1 & G2 & G3 & G4 & G5).
      assert (Hg : (bv_unsigned a mod page_size = 0) /\ (0 < bv_unsigned a) /\ (bv_unsigned a + len <= alloc_top (m_vmmaps mo))
                   /\ region_free (vm_reserved (m_vmmaps mo) ++ vm_maps (m_vmmaps mo)) a (Z_to_bv 64 len) = true)
        by (repeat split; assumption).
      split; [exact (grant_placement Σ mo len a HW HA ltac:(lia) Hg)|].
      destruct (HΣ' (bv_unsigned a)) as (EL & Eaw & Hperm' & Heg1 & Heg2).
      assert (Eul : bv_unsigned (Z_to_bv 64 len) = len) by (apply unsigned_lit; lia).
      assert (Han : bv_unsigned a + bv_unsigned (Z_to_bv 64 len) <= 2 ^ 64).
      { rewrite Eul. unfold alloc_top, stack_max_size in G3. rewrite Hisp in G3. lia. }
      split.
      *
        split.
        { rewrite mdl_mmap_rw_vmmaps. cbn [vm_maps]. rewrite filter_cons_pos by (cbn [snd]; rewrite Eul; lia).
          apply (Permutation_trans (l' := (a, Z_to_bv 64 len) :: rt_maps Σ)).
          - constructor. exact Hperm.
          - apply Permutation_sym. rewrite Z_to_bv_bv_unsigned in Hperm'. exact Hperm'. }
        split.
        { (* (F2) + (M1): the reserved conjunct is kept: the grant leaves the reserved list,
             the kernel build, the mmap base and the initial sp; the new map is free of the reserved ranges (G4), and
             the old maps are apart from them already *)
          apply (artm_res_keep mo); [reflexivity|reflexivity|reflexivity|reflexivity| |exact Eres].
          rewrite mdl_mmap_rw_vmmaps. cbn [vm_maps]. constructor; [|exact (artm_res_mres mo Eres)].
          cbv beta. apply Forall_forall. intros r Hr.
          pose proof (region_free_apart _ _ _ r G4 ltac:(apply in_or_app; left; exact Hr)) as D.
          unfold apart in D. unfold iv_apart. cbn [fst snd]. exact D. }
        split; [rewrite mdl_mmap_rw_vmmaps; cbn [vm_limit]; exact Elim|].
        split.
        { pose proof (eager_used_mmap_rw_le mo a (Z_to_bv 64 len) (proj1 Hwf) Han) as Hle. rewrite Eul in Hle. lia. }
        split; [exact (model_ivs_wf_mmap_rw mo a _ Hwf Han)|].
        split; [exact (lazy_in_maps_mmap_rw mo a _ Hlz)|].
        split.
        { rewrite mdl_mmap_rw_vmmaps. cbn [vm_maps]. constructor; [|exact Hsep].
          apply Forall_forall. intros e He. pose proof (grant_apart_maps mo len a ltac:(lia) Hg e He) as D.
          unfold apart in D. unfold iv_apart. cbn [fst snd]. rewrite Eul. lia. }
        split; [rewrite mdl_mmap_rw_vmmaps; cbn [vm_init_sp]; rewrite EL; exact Hisp|].
        split.
        { intros z Hz. rewrite EL. apply Hcf. rewrite mdl_mmap_rw_vmmaps, mdl_mmap_rw_lazy in Hz. cbn [vm_noaccess] in Hz. exact Hz. }

        split.
        { intros x Hx. rewrite mdl_mmap_rw_lazy, mdl_mmap_rw_vmmaps. cbn [vm_noaccess]. exact (Hsl x Hx). }

        split; [|apply NodesA_madv.noaccess_pos_mmap_rw; exact Hnp].
        unfold maps_zbound in Hzb |- *. rewrite mdl_mmap_rw_vmmaps. cbn [vm_maps].
        rewrite filter_cons_pos by (cbn [snd]; rewrite Eul; lia). cbn [length]. rewrite !Nat2Z.inj_succ. clear - Hzb. lia.
      * apply (HPMc mo); [apply mdl_mmap_rw_fds| apply mdl_mmap_rw_fs| exact HPc].
    + intros mo (HA & _). pose proof HA as (_ & _ & _ & _ & (_ & _ & _ & Hisp & _)). unfold alloc_top, stack_max_size. rewrite Hisp. lia.
    + (* In the linux-process-semantics model, the NULL hint is never declined (Lib.Nodes.place_declined_b_null), and Linux's
         placement exists (ledger_place) *)
      intros ms mo HPm (HA & _). destruct (Hm ms HPm) as (_ & S0 & _). rewrite S0, Hrd.
      split; [apply place_declined_b_null|].
      exact (ledger_place Σ mo len HW HA Hlen Hlal Hsz).
  - intros c Hc. exact Hc.
  - intros c (a & Ha & Hc). exists (bv_unsigned a). split; [exact Ha|]. rewrite (EA (bv_unsigned a)). exact Hc.
Qed.
