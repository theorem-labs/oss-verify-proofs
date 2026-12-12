(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateOverlay RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA Z_defl_iface Z_trees_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Z_slowA_defs Z_slowA_kit2 Z_slowA_ledger Zg_defl_ifaceA Zg_slowA_ledger Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAA Require Import DAA_Model DAA_HfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfKit DAB_HfPro DAB_HfFill DAB_HfLit DAB_HfFe DAB_FbKit
  DAB_HfFbA DAB_HfTail DAB_HfFbC DAB_HfFbD DAB_HfEpi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_DAB_HfTop () := KReplay.lz_vm "#&i/I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t/gRefDeflFastMCfw_rest_fill_windowI47Corelib4Init5Logic2eq00!s@29Datatypes4prod!sF/7Numbers7BinNums1Z!u3i6ZIface3arr!t[=list!vJv7!vJ&!t#g9!xT&Lz;!w@-C!w@77f_equalK!wCA1C!z;s9ds!z6$us!t%t>ds_pending_buf!t-tC!t-1_size!u;~g_out!t-t:!t-,!t&t7ds_wrap!yKxgzhead!v-xgzindex!u,xmetho!u,u=ds_last_flush!u0xw!{Gy!t%%bits!t%zmask!}Mx!#6M$!v4y<ds_hash!t+~ash!w=y!t++!w@x=!v8+hif!#5ft?ds_match_length!u6xprev!t4%!t,tB!u6+availabl!#:2yrev!vA{C!u:$x_chain!t3{A!t3&lazy!wRz8ds_level!t$t;ds_strategy!z`xgood!v4z=ds_nice!t,z?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4zl!#4/$ode!t,xd!t,}>!v;%!t-|;!t-%coun!#<lt7ds_he!#JPu;!t#&_len!t'}ma!#JSt8ds_dep!#;Hu>ds_lit_buf!#E<w;ds_sym_nex!#Qnxsym_en!#Ojxopt!yBx=!#X>%ic!t,x:!#D,&e!#Mexbi!#YAw;!t%%vali!x=u8cs_inpu!#4]xstrm!x5ucs_out_rev!t&t<cs!#J:$!#\>w<cs_tota!t+y6cs_msg!u+xdata_typ!#5_e2AS8ShapeAlg4TSe!v#gB8RT_iface3rts!#lseP=Zg_slow_frame5SCFGg!#iHt68flush_okK!#l#>1!#o=f=!tF&SafeFB8fb_entry00!vMg:Z!vL%kit3Box!#ng35Peano2l!#pPhP<Z!wc-3OUT!w_g!#m$+@!w\%block_onlyC!#lh:6!#T/$I45stdpp9bitvector;definitions2bv00!xO>N02!sD=8positive!sKI3!y_@!siH1C56Stdlib6ZArith6BinInt1Z2l!#_Uxlooka!#i$iB?!}p&A_ledger7!s,%W!t&w4ret!t#f5GzDAB9DAB_HfKit6HKBret!#t;73not!t@u3HKB!s|k:!s|%Defs7HB_HEAD!u@88eq_ind_r!z-<3divK!#{R:1!x?w;!yC&_low!te=ad!zhh>Zg_defl!#:X$A4za_W!tC<>pow_pos_nonneg!}Z>t!u/=p!$#B94True00!s_<:pow!tG'4!sJ&9micromega9SatDivModCZ_mod!sP&!txC6modulo!swCdiv!sw1!$#];:comparison!uB>7!sL%eK!$$L@2I!tf5:ZM!s1';!s|%!xh$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol01!#9q?3!vBN1!wbB!u&76VarMap1t!t88!sD,!sbA!xd7!sD,!xV75Tauto8GFormula08I!vnC7!sQ'0C!su;5eKind!$0-<uni!t\?4kind!u`8!t|34K!t|L1!xn>5PExpr!w@8!sI2!{eE3Op2!#@U-!ur8!y8=6option!t7K!uLF1!wm<8B!v;&!sH6!{B-CZ!sT$Checker_sou!xJ?bool!#D]-!sF81!t@A=!t@0C!{:<4fi!#[iu;!#SK'in!#=;v:!#=;&ai!t,w6AI_fbo!u0~W_ma!#AI75proj2!uKxLA!uK$!#>Y;sub!{qE4!tiw5W!th$:!#FRoTop4HUFG7HKSB_za!u/g:Zlib!#C3$7za_same!u+z;cred!$3u$B!#C773and!#SQgB=Z_trees!uN%<ZA_TRFB_COS!#S[f!#Z7+9rt_credi!#L+rFbA4HKSB!s}u8hufB_fbA!v#f!#\?2g_lbs!s~u4g_w!s}v6g_aout!{Tz8room_!#Zdh!#O8<r!#bHh>Z!t,0CSE_!#[t2I4ELinuxProcessSemantics?!s<25State5Model00C!s\:5Riscv7Prelude5bvmapI!#A4B!#`cg6Z_drep4dlay!#3sh!~l,fdfs!#_A$!s}d3Lib5RzCPS:mat_stableC!#_x?7Z_to_b!#mVf!vD'5dl_A!}1gB6D_defs4TP_!#4$fA7ZG!x6%DREP!tog7Z_dimgA3haI!x,i6ImageA5bsegs!ujo3d!#EYgP<Z!#ZH,7din_tie!wcpdout!}kfB6ZA_env5denvA00!{nA;bv_unsigned!#<-oIface;ZA_HR_STACK!t+u=ZA_HUFF_COSTG!wRo:dlay_belowI!s}n7dio_sep!$_-o7z!$CI%!#_L;of_nat!$aI8or!#7~h!#G@,8in_chunk!#8~o7rt_live!#7WqNI!utr6in_stk!tusO!|MjA9DAA_Model9huff_safe!}Qk8!#G_%e7!t%$!t#v6hbs_o!$RUg:!#WW%Blk7lz_fuel!#x3;3fs!#7Af!$gY-!#D[$!$m&m!uF-<!$n1&huf!$3Te3Lib2FP4frm0!sti!#C3$3cps!#3&o4ASTA!#HJJ>Riscv!sE+=machin!$q]n!tg,8entry_s!#RXpIface?ZA_DEFLATE_HUFF!u-g!#?$%6dpost!#EXfB!#At/6slow!#u?=3m!#alh!#v\18za_wpost!t&v;!#5G$orc!#A}f!#ED2bs!$K3$!#4M;s!#fBg!#GZ,z!#HRpDST!}MK3Run6confi!$6+g!#3t+2rz!|&n:denvA_geo!$@,f!#So,_S!svn5dl_Aw!swsp!swsh!swsb!#7do3ART!zHi3Mem7mem_inv!{BjFrame3!#EHh!ui,6rt_sp!#[8qSTACK_WIN!s}p:U!s~%TOP!s~p7rt_ceil!#v:'5Lists4List2In!#5vn7dchunks!#4Njkit5shome!x-qrt!#g2$!tvo3zsh!#:v13Nat3ad!#{g<3nat!#Qls9ZA_FRAMES!z\q!sz%_MAX!vThL_libA5LIB_A!#Zx@D!#Zx,_in_rang!#dCA:bv_modulus!#z;76eq_sym!#4hh6MStateC!#e_%_!#\wo!|j,6st_lay!syo3dsB!#[]n8dlay_okA!{;h!s}+<dlayA!xf%!#CUo6di_top!$,'5;ZifyClasses7rew_iff!sMB5mkrel!#J&24Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8PeanoNa!#3Z'!t6>7inj_!sIA9i!$AsC3mu!$pAe!#ZI$;DAA_HfModel>!#ZK'_open!%E<g!$VE,13DWF!z=g!#\S2<!u-$loop!#ZUg!v75:htail!#]]x8h!u/$!t$x!u+$feK!x7e!$\X81!#7h;!$7Wg!wO58!xX$r!#3qf!t'5@!#]h-_res!vVg!$\a21!#3D>8le_tran!uUx8OUT_h!vZm!$&>&Pro!$-A$pro!#@eo@af_client_cons!%:Ef3Lib4Exec3ev!#nk9ex!#Uij!#?c%2MS!w8k!$WZ,5hufR!$3Te6Common8PropExec7seg_ro!#B^i!#PH$5mun!%2Ef!sx-wmono!x~jStep8rw_cells!wqwFRMHB!uuo3mkR!svjRzCPS<cps_realiz!#N7iI_lift9asta_evt'!s{h!$-0$;ASTA_unpac!#W6g!#P3%:shad!#FG$!$QHE5!$NvH5!sqF!$QEE7!u^fA6Shadow3S!zJg!su+4sh!$j/h6Layout@K_HIGH_SHADOW_h!$MRf!#Js'5io_!#3=f!yK+<ART_of_!#57i!s~,w!#;?,K!$&3:!$h&g!#<]'=!tA&!%-Y$!t%p7in!$&6j!#[q,in_ffra!#\pq@!s}+_s!{H$!xEn;!xE'nil!{>o=zs_call!#:a$K!$NI;!yGq:rt_pres_f!#kse!#E%/Kit4FR!#4Vg!#h=0vshK!x=j!$:\+!$z$<7div_mod!sG<=mod_pos_boun!sMBneg!sM25omega8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!$`/?!$ie/3!#:jE7!#:jD5!#HE75Fals!$%Hi!|{&9zsh!#7?%!#Zu@;!#\3%_rev!sQB9and_morp!szC8or!sN'!ud68!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#^=Dapp!x,F6!sJF!#3Je!#FG+=disjoint_f!#K:g!}Q+>LIB_A!#=1o!#9o/!#cwkB:D_lib!#4P$LIB_FP!u}n<!sx%!#k^%!u{o8SEGTO!$Obg!x},7outsid!txq7a!#<c$!$nj;!$}#-2!#<'7!%#_$!{`j9LiaTuning9zify_don!$Nbo9DST_agre!s|p?ag!$\&$s_!#T|m4Step>!#T&&!#:}%!ygiCells:!s~%!%R:iA8ZG_dview!u%,!w/l!t&,!sy$_iv!#:[G6eq!#og$!#zf:appI!vpn4cell00K!syt!&,-t:cs_next_in!t}u2!syu5!uxt;!%NH'i!$+zpmsg_ptr!szo:di_zcalloc!#5do!s}$f!}[i!%VS4adler!~]p8!~]'!v{qout!#4Zk!#o;-5unbox!#5Wpbytes_a!u#n!$<f%3zb8!$\q<eq_dec!#Ke16Specif7sum!%-q$!#:=h3Mem2wa!xRo;d!sY$ll_of!$+hp!s~&!$+hp5fi_n!#`lo6io_l!#ZNg!ts0io!z@n5apart!tqts!sxt!veup!sxth!sxtb!sxt!$M@n:zb8!&/2k!#_W25HINV!%,uj!$0k3trip_ok!$2qf!$az,8!$1j$ut!$b|sA!$+:/body!v8k!$6/4!$4#%_S!$6/gFillWin!t-$5fw_wf!$61v7hu_fil!&&Xt@set!&<+/!$9<r68!zJ$inv!yKi!t&06st_l!%8Jf!%2@4<!%2@&init!%B5<!%[vxza_W!$?<&!t-wwpre_budge!$d#v7za_wpre!u1wA!$<l$orced!#_Mk!#48<loo!&/@t:set_inser!$hEw!v@-!#:UqTop:huffB!v6%!#q=;le!#k4$!tLqEpi9hufB_epi!{}x8ret_cost!#VjiFcsr05fcsr0!#l5lcsr03fcv!v{pI!yP$!{`0cpsA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** W of the huff walk's steps (as in the ASan proof, image-free) *)
Lemma W_hu_fillB : forall X fl, za_W (fst (hu_fill X fl)) = za_W X /\ ds_match_available (fst (hu_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold hu_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ =? 0); [| split; reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; (split; [unfold za_W; rewrite K8, K14; lia| exact K14]).
Qed.

Lemma AI_hu_fillB : forall X fl, (ds_lookahead X = 0 -> fw_wf 32768 32768 X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (hu_fill X fl))).
Proof.
  intros X fl FW A0. unfold hu_fill. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) ltac:(rewrite Hl; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
  cbv zeta in F. destruct F as (HW' & _). pose proof (wf_ai _ _ _ HW') as AI.
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; lia.
Qed.

Lemma W_tlit1B : forall X, za_W (tlit1 X) = za_W X.
Proof.
  intros X. assert (E : ds_sym_next (tlit1 X) = ds_sym_next X + 3) by reflexivity.
  rewrite (za_W_sym3 X _ E).
  assert (E2 : ds_lookahead (tlit1 X) = ds_lookahead X - 1) by reflexivity.
  assert (E3 : cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X)) by reflexivity.
  assert (E4 : ds_match_available (tlit1 X) = ds_match_available X) by reflexivity.
  rewrite E2, E3, E4. lia.
Qed.

(** [ds_wrap] through deflate_huff's loop (as in the ASan proof, image-free) *)
Lemma hwrapB_SF : forall s s', SF s' = SF s -> ds_wrap s' = ds_wrap s.
Proof. intros s s' E. unfold SF in E. congruence. Qed.

Lemma hwrapB_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof. intros X last. pose proof (RefDeflSafeLF.PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & Ew) & _). exact Ew. Qed.

Lemma hwrapB_fill_window : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. ltac2:(KReplay.run1z (kr_t_DAB_HfTop ()) [] "##[Cp%1p%2p'2g0000g001Qf0O1g0036g003PS10Q!s%dg0040S11g004NS12O2S13Q11O2S14!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!u^V!s%C1!t&&H!s-&I!s-&J!s-&K!s-&LQ!vB%M!s-&N!s-&O!s-&P!s-&Q!s-&R!s^&S!s-&T!s-&U!sF&V!s-&W!s>&X!s-&Y!s>&Z!s6&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&bO2S1c!ue42g005]S1dQ11O!sO$e!sW&f!s-&g!s-&h!s-&iO2S1jg006=S1kg007VS1lf0O1O1Q1k!s/$3g0090S1mQ!y:$!s+$0Q!yN$Q11f0f0i201pn2001120000!s+%000i211tpB0121g009MS1n!s_'nQ!z@$!s/$4!s/'3!s/'1!uC%9mS1oQ1lf1O1!|3$;HS1p!s7+O4g00<hS1q!s91>MS1r!s91?mS1s!s91AIS1t!s9-S1uQ!tnOQ1of!vE$p!sh$4Q1q!s/'r!s/'s!s/'t!s/%S1vQ1mQ18!vd$8!vg$!vs&f0f1!vb7!v]%!tD$!sP%ug00BbS1w!u20x!sH-vQ1w!t>'y!t>$9!t;$9!t>$8!sJ$8!t>F!sP%xg00D=S1z!t>0{!sH-yQ1z!t>'|!t>$:!t;$:!t>$9!sJ$9!t>F!sP%{g00EYS1}!t>0~!sH-|Q1}!t>&20!t>$;!t;$;!t>$:!sJ$:!t>F!sP%~g00G4S21!t>/22!sH,20Q21!t>'3!t>$<!t;$<!t>$;!sl$;!t>F!sP$22g00HSS24!t>05!sH-3Q24!t>'6!t>$=!t;$=!t>$<!t>$<!t>F!sP$25g00InS27!t>08!sH-6Q27!t>'9!t>$>!t;$>!t>$=!t>$=!t>F!sP$28g00KIS2:!t>0;!sH-9Q2:!t>'<!t>$?!t;$?!t>$>!t>$>!t>F!sP$2;g00LdS2=!t>0>!sH-<Q2=!t>'?!t>$@!t;$@!t>$?!t>$?!t>F!sP$2>g00NDS2@!t>0A!sH-?Q2@!t>'B!t>$A!t;$A!t>$@!t>$@!t>F!sP$2Ag00ObS2C!t>0D!sH-BQ2C!t>'E!t>$B!t;$B!t>$A!t>$A!t>F!sP$2Dg00Q@S2F!t>0G!sH-EQ2F!t>'H!t>$C!t;$C!t>$B!t>$B!t>F!sP$2Gg00R^S2I!t>0J!sH-HQ2I!t>'K!t>$D!t;$D!t>$C!t>$C!t>F!sP$2Jg00T=S2L!t>0M!sH-KQ2L!t>'N!t>$E!t;$E!t>$D!t>$D!t>F!sP$2Mg00U^S2O!t>0P!sH-NQ2O!t>'Q!t>$F!t;$F!t>$E!t>$E!t>F!sP$2Pg00W=S2R!t>0S!sH-QQ2R!t>'T!t>$G!t;$!#Ba$F!t>$F!t>F!sP$2Sg00XaS2U!t>0V!sH-TQ2U!t>'W!t>$c!t;$!#@P$GQ1bQ1G!t>%11!t>$1!t>8!sP$!t$&a!tt$nQ1`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'YQ1!#89$X!s8'W!s/'V!sA'U!s/'T!sA'S!s/'R!s/'Q!sJ'P!s/'O!s/'N!s/'M!s/'L!s/'K!se'J!s/'I!s/'H!s/'1Q11g00ZAS2X!w%+g00[fS2Y!w:-g00]IS2Z!s91^cS2[!s91`@S2\!s91a_S2]!s91c>S2^!s91d_S2_!s91f@S2`!s91gaS2a!s91iBS2b!s91jaS2c!s91l@S2d!s91m_S2e!s91o>S2f!s9010^S2g!s912;S2h!s913TS2i!s9151S2j!s916NS2k!s917hS2l!s919HS2m!s91:eS2n!s91<AS2o!s91=]S2!#F?01?<S2!#F?01@XS2!#F?01B3S2!#F?-O4S2t!y6$!{|%W!s2$!{|~!{|~!{|[Q2Xf1O1Q2Y!v4$4Q2Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/'f!s/'g!s/'h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'!#Jo&2!#Jo&2!#Jo&2!#Jo%O4S2uQ1mQ1jQ1c!s+$0!s/$iQ1c!#6H%0!#6H=!sP$!yV&h!vq'g!s/'f!s/'e!s/'2Q!#Pc%g01CPS2vg01DjS2!#KJ+S2x!sD$FCS2yQ2xO!zu%G_S2z!s5,I=S2{!s5,J[S2|!s5,L3S2}!s5&O4!tw-u!twUQ2vQ2!#Lt$1Q2y!s2+O4Q2z!s40{!s40|!s40}!s4-O4f0O6!s$Gi221RpB2122i231s!w?$3o").
Qed.

Lemma hwrapB_hu_fill : forall X flush, ds_wrap (fst (hu_fill X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold hu_fill. destruct (ds_lookahead X =? 0); [|reflexivity]. cbv zeta.
  destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; apply hwrapB_fill_window.
Qed.

Lemma hwrapB_hbody : forall X flush, ds_wrap (fst (deflate_huff_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite <- (hwrapB_hu_fill X flush). rewrite huff_body_eq.
  destruct (snd (hu_fill X flush)); cbn [fst]; [reflexivity|]. set (X1 := fst (hu_fill X flush)). clearbody X1.
  rewrite st_bflush_fst.
  pose proof (hwrapB_SF _ _ (SF_st_lit (set_match_length X1 0))) as E7.
  destruct (snd (st_lit (set_match_length X1 0))); [rewrite hwrapB_fbo|]; exact E7.
Qed.

Lemma hwrapB_break_rng : forall ws hs X flush, (ds_lookahead X = 0 -> fw_wf ws hs X) ->
  snd (deflate_huff_body X flush) = LBreak -> 0 <= ds_wrap X <= 2.
Proof.
  intros ws hs X flush FW B. destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [exact (wf_wrap _ _ _ (FW E))|].
  exfalso. revert B. rewrite huff_body_eq. unfold hu_fill.
  replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; exact NE).
  cbn [fst snd]. destruct (snd (st_lit (set_match_length X 0))).
  - rewrite hf_bflush_true. cbn [snd]. destruct (_ =? 0); discriminate.
  - unfold st_bflush. cbn [snd]. discriminate.
Qed.

(** zlib 1.4's FLUSH_BLOCK(s, 1) answer with wrap <> 0: the model's *)
Lemma hfin_codeB_wrap : forall Y, 0 < ds_wrap Y <= 2 -> fin_codeB Y = if cs_avail_out (ds_strm Y) =? 0 then 2 else 3.
Proof.
  intros Y W. unfold fin_codeB. destruct (cs_avail_out (ds_strm Y) =? 0); [|reflexivity].
  replace (ds_wrap Y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite orb_true_r. reflexivity.
Qed.

Section HUFG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (BUD BW FO : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_HR_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis CR0 : BUD <= rt_credit RT Σ0.
Hypothesis CB : BW + 49149 * FO <= 16383 * BUD.
Hypothesis FO0 : 0 <= FO.

Local Notation HKB' := (HKB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKBret' := (HKBret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKBk' := (HKBk RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKSB' := (HKSB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation HKDB' := (HKDB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac hinvb_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (HINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me SPH ONO _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVHB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation HOW W SINV :=
  (HINVB_of_WINVHB RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

(** the post "the continuation at this state" *)
Definition KQ (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz bsegs c T.

Lemma KQ_close : forall T Σc ms0 c, evt bsegs (KQ T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz bsegs c T.
Proof.
  intros T Σc ms0 c W Hc. walk_cps W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma HKB_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> HKB' T Σc k pc X) -> HKB' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold HKB.
  intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma HKSB_za : forall T Σc k X, (za_same RT Σ0 Σc k -> HKSB' T Σc k X) -> HKSB' T Σc k X.
Proof.
  intros T Σc k X H. unfold HKSB.
  intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma HKDB_za : forall T Σc k X, (za_same RT Σ0 Σc k -> HKDB' T Σc k X) -> HKDB' T Σc k X.
Proof.
  intros T Σc k X H. unfold HKDB.
  intros x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flushB : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW BW k X -> 16383 <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + 16383 <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [lia| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

(** ** the stages: each walk piece closed at the continuation of each of its exits *)

Lemma stage_litB : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> HKB' T Σc k HB_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> HKSB' T Σc k (tlit1 (set_match_length X 0))) ->
  HKB' T Σc k HB_LIT X.
Proof.
  intros T Σc k X SV LA1 WS LBS KH KA.
  unfold HKB. intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. hinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (hufB_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m X x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV LA1 WS LBS).
  - intros NE. unfold EHB. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KH NE y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
  - intros EQ. unfold EHBa. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KA EQ y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
Qed.

Lemma stage_tailB : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> HKB' T Σc k HB_FBC (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> HKBret' T Σc k 1 (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> HKDB' T Σc k (set_insert X1 0)) ->
  HKBk' T Σc k X1.
Proof.
  intros T Σc k X1 RSN KC KR KD.
  unfold HKBk. intros x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. hinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (hufB_tail RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m X1 x1 x5 x6 x7 x10 x11 x12 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RSN ltac:(lia)).
  - intros F4. unfold EHB. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KC F4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
  - intros F4 S0. unfold EHBe.
    intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KR F4 S0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1
             (HOW W1 SINV) Hc1).
  - intros F4 S1. unfold EHBd. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KD F4 S1 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (HOW W1 SINV) Hc1).
Qed.

(** ** the loop *)

Lemma huffB_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = 49149 -> 0 <= ds_lookahead X7 ->
  ledgerW BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retW BW FO k' (flush_block_only X7 0) -> HKBret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerW BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> HKB' T Σ' k' HB_HEAD (flush_block_only X7 0)) ->
  HKSB' T Σc k X7.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_HfTop ()) [] "##^8p%1p%2p'2g01MQg01NdS10p,2RTO1g0040S11g0000g01P5p,3inpf0O2g01QOf1g01RiS12!s7$SGf2Q!s2&Tdg01V9g01VSg01WhS13f3!sD$O1g01YGg01Ygg01ZJg01ZhS14Q!s%$g01[MS15O1O1O1S16O1O1p,5rest0O!sf&036S17Q11g019HS18f4!s}$\2S19g01\PS1:!sv$:!s%F4Q!t=,;!s,%<!s6%!s$3S1=O3g01]5S1>Q12g01]QS1?f5O1!un$^oS1@p,2BWf7f6O3Q!vl+Q11Q!u%'G_S1Ag01DjS1BQ13f9!v8&O1Q12!t0$`K!sl$p,2FOf1Q13f:!sJ$S1CO4g01ad!s~$p,3Σ0p,3PMcp,1Lp,5flush!wp%!vU'p,2lop,3sp_p,2gpp,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,2mef>f3!xb$Q13f;!tn&DOMpB1000!s+%i202k'pB1120i213Σ!s3%1!v90g01c=S1E!vA%Q1AQ1BQ1C!v0+O1Q!vv'1Q1DO3!vj+:eS1FQ13f<!tN&GO1Q1Ff<O1!vg$cV!vG~!vGL@f4f3g01dlQ13f=!ty&H!vI1!s++12!s+%1g01fGS1I!v2$=!yY/feS1Jf0Q19!{%$!z~$S1KO2!s8'!s%G5!{L9!{R'LO3i221zpB0122g01gBS1M!tT$LO2Q18f9O1f4O6!w|'J!s:&Q!tW%L!wG$g\!w~%;f:f3O4Q1>g01i<S1N!sW&:!sW+?f:!|V&iYS1O!s4+k1!uL$!}^'S1P!s6$<O1S1QO2S1Rg01kYS1S!zJ$PO2S1TQ!}X$Q1QO2Q!s?$g01l5Q1P!s9$S1UO2!w7%S1V!s/'W!s['!si$Xg01lRS1Yg01ln!s`%f1O3pB0!{?$32Ha!v:$3S1ZQ1XQ1Y!sf'!t'+!x6$3S1[g01mR!yq%!uC'6!uC%\O2S1]!s`%!sG%O2!sn'\!s1'g01nC!se'\O2!t--!u0$^g01ncS1_Q18f>!vp+!sl%!s8$!s5,KO2S1`!s4'!wJ$@!sX&!s}1f3Q1Mg01oTg020:!v8'O2Q1TeO1S1aQ1V!xh$!s%&g020[g021;S1bg021gg022SS1c!sC%3<S1d!s1&eS1eQ!s%'g024DS1f!v0%gO1S1h!u%%!s`&4!s-&5L!s-&m!x{%2Q!sw$Q1hO2O3!sU%!s9'g!sD,fO2O3O3O3g026KO2g0277S1iQ1b!#3-$05]S1j!s5$g027WS1k!s_$!s+,g0285S1lQ11O1f4g028SS1mQ11f3O2O4f4Q!sC&O4f!s`0!s>'f4Q!sV%4!sV'!sD%!s:$2O2!sh/O4O4g0291S1n!s9$g029OS1og02:3S1p!s;':^S1qg02;=S1rQ1rg02;]S1sg02<=S1tQ!sQ&Q1qQ!sG$Q!sB%aS1u!uL%=LS1v!s1&oS1w!tb$!#<+'!}$&xO1O2S1yQ!sF&4Q!s9'z!vs$>RS1{!sC'5O2S1|!u7$?9S1}O7g02?YS1~Q1rO1Q1o!td7Q!t{9Q!tv$Q1yg02@;S20g02@bS2!z1%LO2S22O4Q1}O7Q!t/_!sw&!{D${Q1z!szg!v-&;O2Q20!t0'=O!t~5!tg@!t_%|!s[&O8!s$%g02AE!s],sO2S23g02Agf0f2!}o$2BYS24g02C9S25O2Q17Q!s6%Yf0f2O2Q25O3dg02DE!us%f1O3O4S26i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:!tD$!s%+>Q1Nf3!{q$0!t|%1!|C$LO3!#4\$f4!s=/=!s=&Lf4!#4f0!#<=37!s+$8!s+$9!s+$:f0!#5Q%A!#9u,!s2$!s9&OfAO1f6f7f;f<O8i2;7__arith!ui$;i2<7__sat15!s7$<i2=!s7&2!s7$=i2>!s7&3!s7$>i2?!s7&4!s7$?!s_'@1H!s1$@!uF%Q!#;B&Q1I!}O%DdS27Q1Bf;O!x\$!vK%!vE$!#=4$S28g02FA!#<Z$<f;f4O4Q!sZ$Q1D!}z$29g02G`!#C/%O6!#8O%29!t6,0W=S2:f<O1Q!sv$I;!sv%=f<f5O4Q2:Q1GO1S2;g02JZ!#>6&?!s<$Q1?!#BT$!s=&2;Q!sr%O3g02K5!#C$%O3!tI,;!uY-LPS2<Q1Of=O!#?1&=!wa&S2=O2!y8,0!#?f%O!#:u$!uw%!sn%!v[$!sN&Q!su%>O1!yd%!sZ7RQ1WQ1ZQ1[Q1]Q1^Q!#</$!#;U&!#</+@!wU%!#;|0BO!#;|6Q!#;]+!#9V$Q!#9O%!#88%!so$!#7{$!#3DA!#7<%Lm!s4$|Q22O3!s'%!~o/Q23Q26!}_%!}S%!}J%!}B%!v,/!vX+L!|p%!|&%f0Q1OfCO1O1!{@%!zT%!{&%!zw%!zl/Q2=f!x1$OQ1HO1S2>g02MP!#FS%!xJ&NQ2>!w8+=!#CM$2NjfAf@f?f>g02PI!#Hf,f@f?O4g02Q`!sI%Q13f?!#GL$2?f0f8f4f3f2f1O:g02SCS!|9$g02S^S2Ag02U=S2B!sx$fA!#@0$!#JM$Q1Nf@Q2AO2Q2?O3O2Q!|s%2AQ!sV'B!sV3A!sV%13f@!zp&g02VT!#Jf~!#JfJDfCfBfAOLf0!u<2D!u<3D!u<+C!u<,Wk!u<&2AFp,6TRFBLKp,3FLP!uP~!uPFp,3FDOp,3MSTp,2LOp,3LOSp,3SPHp,3LAYp,3BELp,2IOp,2ALp,3INOp,3ONOfGfFfEfDfBfAg02YF!#WQ%DfC!un$Z^!s72\5!s72]NQ13fD!vI$f@O2f!#QW/!#QL-3fE!#T]0S2Cf>f1Q1NfG!w;$S2Df0g02^n!#Ts+Q2DQ13fF!t/%2p,3FO0O6O4i2A2A0!}c$A!s+$!tG0EQ2CO1f=f1Q2Df0f2g02`N!sm&O5!s]/Oci2B4LED'!s6$Bi2C4CRED!s4$Cf1f0O2n20010!s#$12!s/&i2D1a!~:$Di2E4SAME!sY$EO5i2F2EY!sB$Fi2G2M!s2%Gi2H2A!s2%Hi2I2WX!s2$Ii2J2S!#;3$Ji2K2K!#>O$Ki2L2K!uZ%Li2M3L!td&Mi2N2L!u6%Ni2O2SN!s2$Oi2P2RM!s2$Pi2Q2F!ta%Qi2R3FOK!s3$Ri2S1C!s1$Si2T2X7!s2$Ti2U1k!s1$Ui2V3Σc!s3$Vi2W1T!s1$Wo").
Qed.

Lemma huffB_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> huff_trip_ok 32768 32768 X flush -> ROOM (fst (deflate_huff_body X flush)) ->
  ledgerW BW k X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> htrip_fe X flush ->
  (forall Σ' k', snd (deflate_huff_body X flush) = LCont -> ledgerW BW k' (fst (deflate_huff_body X flush)) ->
                 ds_sym_end (fst (deflate_huff_body X flush)) = 49149 -> HKB' T Σ' k' HB_HEAD (fst (deflate_huff_body X flush))) ->
  (forall Σ' k', snd (deflate_huff_body X flush) = LBreak -> ledgerW BW k' (fst (deflate_huff_body X flush)) ->
                 ds_sym_end (fst (deflate_huff_body X flush)) = 49149 -> HKBk' T Σ' k' (fst (deflate_huff_body X flush))) ->
  (forall Σ' k' bs, snd (deflate_huff_body X flush) = LRet bs -> retW BW FO k' (fst (deflate_huff_body X flush)) ->
                    HKBret' T Σ' k' (bs_code bs) (fst (deflate_huff_body X flush))) ->
  HKB' T Σc k HB_HEAD X.
Proof.
  intros T Σc k X C SYE TOK RM LED RBS TFE KC KB KR. pose proof TOK as (RLA & FW & RLA1 & HOK).
  destruct (hu_fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_hu_fill X flush) as [F1 F2].
  assert (LED1 : ledgerW BW k (fst (hu_fill X flush))).
  { destruct (W_hu_fillB X flush) as [WF MF]. apply (ledgerW_step _ _ _ _ LED).
    - exact (AI_hu_fillB X flush FW (ledgerW_ai _ _ _ LED)).
    - rewrite MF. exact (ledgerW_ma _ _ _ LED).
    - rewrite WF. lia. }
  apply HKB_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED ltac:(lia)). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  apply (hufB_fill RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL
           T Σc k X RLA FW RLA1 Cain Ctie CRc RBS).
  -
    intros Σ' X1 EF.
    assert (ES : deflate_huff_body X flush = (X1, LRet need_more)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KR. rewrite hf_fst, hf_snd in KR. rewrite EF, hf_fst in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerW_ret _ _ _ _ LED1 FO0)).
  -
    intros Σ' X1 EF.
    assert (ES : deflate_huff_body X flush = (X1, LBreak)) by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in KB. rewrite hf_fst, hf_snd in KB. rewrite EF in F1, F2, LED1. rewrite hf_fst in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  -
    intros Σ' X1 EF.
    assert (ES : deflate_huff_body X flush = st_bflush (fst (st_lit (set_match_length X1 0))) (snd (st_lit (set_match_length X1 0))))
      by (rewrite huff_body_eq, EF; reflexivity).
    rewrite ES in RM, KC, KR. clear ES KB.
    unfold htrip_fe in TFE. rewrite EF in TFE. cbn [fst snd] in TFE. specialize (TFE eq_refl). unfold hlit_fe in TFE.
    rewrite (tally_lit_eq (set_match_length X1 0)) in TFE. cbn [fst snd] in TFE.
    rewrite EF in HOK, CF1, F1, F2, LED1. cbn [fst snd] in HOK, CF1, F1, F2, LED1. specialize (HOK eq_refl). cbv zeta in HOK.
    destruct HOK as (SV1 & RLA1' & FOK).
    change (ds_lookahead (set_match_length X1 0)) with (ds_lookahead X1) in RLA1'.
    pose proof SV1 as [_ _ _ _ _ _ _ _ _ _ Rsn _ _ _ _ _ _].
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in Rsn.
    change (ds_lit_bufsize (set_match_length X1 0)) with (ds_lit_bufsize X1) in Rsn. rewrite (g_lbs _ _ CF1) in Rsn.
    pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) (SCFGg_set_ml inp X1 0 CF1)) as C7.
    (* the literal's state stays a variable Y7 (= tlit1 (set_match_length X1 0)) from here on *)
    pose proof (tally_lit_eq (set_match_length X1 0)) as EL.
    remember (st_lit (set_match_length X1 0)) as P7 eqn:EP. destruct P7 as [Y7 b7]. injection EL as E7 Eb. subst b7. clear EP.
    cbn [fst snd] in RM, KC, KR, FOK. rewrite <- E7 in C7, TFE.
    assert (SN7 : ds_sym_next Y7 = ds_sym_next X1 + 3) by (rewrite E7; reflexivity).
    assert (SE7 : ds_sym_end Y7 = ds_sym_end X1) by (rewrite E7; reflexivity).
    assert (LA7 : ds_lookahead Y7 = ds_lookahead X1 - 1) by (rewrite E7; reflexivity).
    assert (LED7 : ledgerW BW k Y7).
    { apply (ledgerW_step _ _ _ _ LED1).
      - rewrite E7. exact (ledgerW_ai _ _ _ LED1).
      - rewrite E7. exact (ledgerW_ma _ _ _ LED1).
      - rewrite E7, W_tlit1B. apply Z.eq_le_incl. apply za_W_same; reflexivity. }
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in RM, KC, KR, FOK, TFE.
    change (ds_sym_end (set_match_length X1 0)) with (ds_sym_end X1) in RM, KC, KR, FOK, TFE.
    apply (stage_litB T Σ' k X1 SV1 ltac:(lia) (g_ws _ _ CF1) (g_lbs _ _ CF1)).
    + intros NE. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
      rewrite st_bflush_false, hf_fst, hf_snd in KC.
      apply (KC Σ' k eq_refl).
      * exact LED7.
      * rewrite SE7, F2. exact SYE.
    + intros EQ. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with true in RM, KC, KR, FOK, TFE by (symmetry; apply Z.eqb_eq; exact EQ).
      specialize (FOK eq_refl). specialize (TFE eq_refl).
      rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
      apply (huffB_siteA T Σ' k Y7 C7 FOK TFE RM); [lia| lia| exact LED7| |].
      * intros Σ'' k' A0 LK. rewrite A0 in KR. exact (KR Σ'' k' need_more eq_refl LK).
      * intros Σ'' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only Y7 0)) =? 0) with false in KC
          by (symmetry; apply Z.eqb_neq; exact A0).
        apply (KC Σ'' k' eq_refl LED'). rewrite SE', SE7, F2. exact SYE.
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma huffB_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGg inp X1 -> 0 < ds_wrap X1 <= 2 ->
  ds_sym_end X1 = 49149 -> hr_tail_ok 32768 X1 flush -> htail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  ledgerW BW k X1 -> tail_forced (set_insert X1 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (huff_tailres X1 flush)) -> HKBret' T Σ' k' (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush))) ->
  HKBk' T Σc k X1.
Proof.
  intros T Σc k X1 C WR SYE (RSS & RSN & FOK & FOKD) (FEC & FED) RM LED TF KR.
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  assert (WI : za_W (set_insert X1 0) = za_W X1) by (apply za_W_same; reflexivity).
  assert (WT : forall last, za_W (flush_block_only (set_insert X1 0) last) <= za_W X1).
  { intros last. rewrite W_fbo, WI. change (ds_sym_next (set_insert X1 0)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  assert (WRT : - 2 <= ds_wrap (set_insert X1 0) <= 2) by (change (ds_wrap (set_insert X1 0)) with (ds_wrap X1); lia).
  unfold huff_tailres in RM, KR.
  apply (stage_tailB T Σc k X1 RSN).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply HKB_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (hufB_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOK FEC (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) WRT (room_OUT _ RM) CRED).
    intros Σ'. rewrite (hfin_codeB_wrap (flush_block_only (set_insert X1 0) 1) ltac:(rewrite hwrapB_fbo; exact WR)).
    destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 1)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
  -
    intros NF S0.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with true in RM, KR by (symmetry; apply Z.eqb_eq; cbn [ds_sym_next set_insert]; exact S0). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR. cbn [bs_code] in KR.
    apply KR. apply ledgerW_ret; [| exact FO0].
    apply (ledgerW_step _ _ _ _ LED); [exact (ledgerW_ai _ _ _ LED)| exact (ledgerW_ma _ _ _ LED)| rewrite WI; lia].
  -
    intros NF S1. specialize (FOKD NF S1). specialize (FED NF S1).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_intror ltac:(cbn [ds_sym_next set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 0)) as (KB & RT1).
    apply HKDB_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (hufB_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOKD FED (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma huffB_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_wrap X <> 0 ->
  ds_sym_end X = 49149 -> huff_loop_ok 32768 32768 f X flush -> htail_safe flush f X ->
  hloop_fe f X flush -> htail_fe flush f X -> hbs_ok f X flush -> ROOM (fst (huff_res flush f X)) ->
  ledgerW BW k X -> loop_forced (deflate_huff_loop f X flush) (fun s => set_insert s 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (huff_res flush f X)) -> HKBret' T Σ' k' (bs_code (snd (huff_res flush f X))) (fst (huff_res flush f X))) ->
  HKB' T Σc k HB_HEAD X.
Proof.
  induction f as [|f IH]; intros T Σc k X C CW SYE LOK TS LFE TFE HBS RM LED TF HRET; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_S in TS.
  rewrite hloop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite htail_fe_S in TFE. rewrite hbs_ok_S in HBS. destruct HBS as [RBS HBS].
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM, HRET. rewrite hf_loop_step in TF.
  remember (snd (deflate_huff_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (huffB_trip T Σc k X C SYE TOK); [| exact LED| exact RBS| exact TRFE| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'.
      assert (CW' : ds_wrap (fst (deflate_huff_body X flush)) <> 0) by (rewrite hwrapB_hbody; exact CW).
      exact (IH T Σ' k' _ C' CW' SYE' LOK TS LFE TFE HBS RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (huffB_trip T Σc k X C SYE TOK); [| exact LED| exact RBS| exact TRFE| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'.
      assert (WR : 0 < ds_wrap (fst (deflate_huff_body X flush)) <= 2)
        by (rewrite hwrapB_hbody; pose proof (hwrapB_break_rng _ _ X flush (proj1 (proj2 TOK)) ES); lia).
      exact (huffB_tailall T Σ' k' _ C' WR SYE' TS TFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd in HRET. rewrite hf_fst in RM.
    apply (huffB_trip T Σc k X C SYE TOK RM LED RBS TRFE).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End HUFG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_huff_proofA : deflate_huff_cpsA RT.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_HfTop ()) [] "#4}Op%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3p'4p'5g01NdS10p,2RTO1g02b5p-0pB1000g01YgS11g01ZJS12g01ZhS13Q!s%1g01[MS14O1O1S15O1S16O1S17O1S18O1S19O1S1:O1S1;Q!s%|g02bkQ!tt$\PS1<!tk$!tc&=O1Q1;O2Q11Q12Q18O1!s8$g02cWS1>!s>'6!sU%?O1S1@!u{%S1Ag02d9g0!s3$Bg0040S1Cg005]S1DQ1CO1Q1DQ!s\%EQ1Cg02eKfX!vm$fbfYO1g0036S1FQ1;fPg02h9S1GQ1:g02h_S1Hf7O1O2O3g01fGS1I!uH$GQ1:Q1Hf8O1O2!s8$!sf$Q!s@%f7O2S1JO3!s=&YQ!sx'j0O2S1KO3S1Lg02k@S1Mg02lQS1Ng02maS1Of<f;f:O5S1Pg02o4S1QQ1Of=f<f9O4S1Rg030DS1Sf:f<O2S1Tg031]S1UQ1Of?f>f:g01DjS1Vf=O1O5S1Wg032nS1X!yb$fcf@f?g034AS1YQ1:f`O2S1Zf:O6S1[g01]5S1\g01i<S1]f;g034kS1^O2Q!sV%aO2O2S1_Q1\g036IS1`f@f?O2g02U=S1a!t6%e!sM%bg037iS1cfBf=!sh&cO2S1dO3S1eg039@S1fQ1NfCg03:VS1gQ1Cf@O2g03;iS1hg01YGS1iQ1?f?O2O1f>!so&dO2S1jO6S1kg03<IS1l!w<$!xk%fAg0277S1m!s5$O3Q1lg03<cS1ng03>;S1o!tz%h!t;$?PS1pfDO1Q!tQ%AO2S1qO3g03@aS1r!sR&!tJ&eO2Q!sU'qO5!ud%sQ!tP&EfAQ1m!z:&tO3Q1nQ!t<'i!t<$B7S1ufEO1Q1hQ!uS%AO2O1O3O2S1vg03CHS1wfEfDO2S1xg03DdS1yfFfEO2S1zg03F=S1{g03GUS1|fGO1fGfFO3S1}g02SCS1~!wk$1RiS20fGO2Q1\fGg01\2S21Q1=O1S22!u1$23g01c=S24!u6$Cg00AIS25fIO1Q20O3O1S26!sB+HSS27fJO1Q21Q!#4$3!s%-9O1!}r$2!~9$!s1%9O1S2:O1S2;O1S2<O3S2=!t%+NDS2>fKO1Q!s@%?!s@'17hS2@fL!tC%!sg%AO3S2B!sH+:eS2CfM!te&!#3q$<!s%C!u|$DO1S2EO1S2F!tw'!s$1S2GO3S2HQ1\Q20g019HS2IfNO1O2S2J!s='0W=S2KfO!s=%LQ!wI$!s@$2DdS2MQ1VfP!sv%NO2g01kYS2OQ2Ng01l5S2P!vo'!#5x$2Q!u@'!s%+!s?&R!s,%SO1S2TO2S2U!x6%V!tA-1G_S2WQ1VfQ!sT%XO2Q2OQ2XQ!sU'Yg01V9S2Z!zB$Cg01FCS2[Q1Vg03HlS2\Q1Bg03IIS2]g03JeS2^fRfQO2O3!v8$2!z|&O!sw%_g03LAS2`fVO1g03MOS2aQ1Og03N_S2b!{j%yfxQ1Fg03P1S2cg03Q8S2dfwfvfuftfsfrfqfpfofLfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWg03RNS2efVOSO2O4g03T0S2f!tD+!t1+pfo!ss8Pg03UBS2gfUfQfP!~L&vO2O4S2hg03VZS2ig03W7S2jfTQ!v@$Q2]Q2^fTfS!#8}$3XSS2k!s6'Q1`!s1&2S2lfVQ1;Q1A!wo$FQ1;f1!#8r&3Z2S2mg03[KS2n!s~,VfUO2S2o!w9$!sw$~Q1MQ1NQ1Of0fW!tS-oO3S2pO5Q!#8a$0fWfSQ1VQ2pO1!#4U$i202m'pB0120i211v!s1$1S2qOHS2rO3!#<O$!s+~!s+ji222a0!u4$2!vh&P!#<s%6!vD%!#=G$J!s+$LQ1PQ1RQ1TQ1WQ1[Q1_Q1bQ1eQ1kQ1sQ1vQ1xQ1zQ1}Q23Q26Q2=Q2?Q2BQ2HQ2JQ2LQ2VQ2YQ2_Q!{E%Q!{@$Q!{;1Q2cQ!{17!#>w+U!~{%sfK!{AOQ!{<,Q!wl~!wlni232a1!wf$!#AD&XQ1K!w_,K!s+$!w\~!w\:J!w\-2s!yI&SO2S2t!wX\!#3i3J!#3i<Q2hQ!~f$2qOH!x8~!x8fi242tp!x2$4!#3y+;f:f9O5Q1~g03[hS2u!s?&<f;Q1Vf:O1O5g03]8S2v!sA,f:O5!x[~!x[8Q1K!x\1!xRnQ1K!xS~!xS~!xS+f0Q!x&+>f=Q1Vf<O1O5Q!w}+?f>f=O5Q!#KO$@f?f<O4Q1Sf=f?O2!#9\%BfA!sc%@!sc$!#K2&ffCfBQ1df=O6Q1\Q1]f>Q!#Ji$jO2!s8$`fCfBO2Q!#JU&hO2O2Q1cfEf@!#<j%f!#7r$fQ1NfF!#Hj%CO2!#G^+BO2O1fA!sU&gO2O6Q!#J$0DQ!#I{-!#H[-k!#I=$G!#Il'DO2S2wO3Q!#Ig&k!s~&h!sP,2w!#<8$!#Id+DQ!#I\2lO2Q1ufH!#IW-D!#IW&Q1wfH!#H_$yfIfHO2Q1{Q1|fJO1fJfI!#=x%\Q20fJ!#I,$JQ!#Hx$Q!#Hp&Q25!#G2$0O3O1!s:'7!#F|$<!#Q6%CQ2>fN!s82@fOO1Q2A!s8,CfPO1Q2GO3!tC%Q2IfQ!#Cb$!s5%KfR!s5%!td&Q!#FH$S!#E,$x!#E,%x!#E,%!sM-WQ1VfT!sM%y!sM&y!sM'!#EL&Q2[Q1V!#B$/UfT!#E83R!s[%`!#Th$1MQg03^HS2z!~]+~f}!~],|f{fzQ1K!#C{+!#<q+Z!s}%GQ1:fXO2!#EC%n!#ECFQ2ef[OSO2f0O5Q2z!~u'p+01Ap+01@f~f}f|Q1K!tF$!sy7WQ2gf\fXfW!ys&}O2S2{O4Q2iQ2jf[!v&0[fZ!{i$2k!s1+1`!s1&2f]!#D|9Q2mQ!#Dr-]f\O2S2|!#Dr9^!tA-|O3S2}!#Dr,^fZ!wg$}!#Dr&!#Dl$!#Dg$f0OIg03_=S2~Q1Of1f4!#5E&i252c'pB1125g03`L!vH%,2AF!vM$!vn%{fWfIO8!yL'!#P_@!s%M!#OV:!#OzB2SO!#Od430O1S3!s>4!s$US32fW!|1+1]g03abS33f\!#SS42RO1S34!sa,5O!sc1Q1H!s^7!u\,3Q2E!tR76O!tT4c2S37!st-2;O1S38O1S39!sT5dCS3:!sT$!sD7eTS3;!sD<feS3<!sD2!uD$2{!tJ$7O1S3=O2Q2PQ!#R_$2FO1S3>O2S3?O2!s$1!t$&32fX!v8/33f]O1Q!vQ$X!vQ2!s?$6!s?337!s?%9!s?4:!s?;;!s?;<!s?2!tH%!~I$~O2Q!uT$!uA3Q!|M%4f5O3f0!uJ&Z!uJ2`!uJ'[!uJ2`!uJ'[!uJ2`!tW'!s?1:!s?;;!s?;<!s?2!uJ,p+01B!uM<!u5/a!u5'\!u52a!u5'\!u52a!tB'!s?1:!s?;;!s?;<!s?2!u51C!u59!wZ&8f9!wZ'!u>%c!u>'^!u>2d!u>'_!u>2d!tK'!s?1:!s?;;!s?;<!s?2!u>1F!u>:!tr/e!tr'`!tr2e!t#'!s?1:!s?;;!s?;<!s?2!tr1G!tr7!w0&<f=!w0-1Hfg!t{'b!t{2h!t0'c!t{2!s?:;!s?;<!s?2!t{1J!t{8!tW/i!sd'd!tW2!s?:;!s?;<!s?2!tW1K!tW5!vR&@fA!z\/7fk!sm'f!t`2l!s?'g!t`2!s?:<!s?2!t`1N!t`6!t</m!sb'h!t<2!s?:<!s?2!t<1O!t<3!ut&DfE!ut/:fo!sk'j!tE2p!s?'k!tE2!s?1!tE1R!tE4!sy/q!s`'l!sy2!s?1!sy1S!sy1!u>&HfI!u>/;fs!si'n!t&2t!s?'o!t&5V!t&2!s^/u!s^'p!s^5W!s^/!t`&LfM!t`/<fw!sg'r!sg5Z!sg/ff!#Oj&p+01^fzfy!sP,[O2ftO6!sH/_!#Hy$!sH'\O2fu!tS&QfRO3f0g03h6S3@!sY+kp+01HO3g03iGS3AQ1Op+01IO2g03jYS3B!s8&Jp+01D!t',jO2O4Q1\g02LPS3Cg03kiS3D!t$+n!si$m=O2p+01E!ua5l!ua&g03nTS3!sH$!#n?%nCS3F!sP,m!v3'20!#Mq$!s@+!t3%olS3G!tG'21O2O2g003PS3HQ1CQ1CO2S3Ig041AS3JQ3If0g041XS3Kp!{y$1O3Q!s?%1!#Q0&p+024O2!#HQ+61cpB1126g042l!sM/3O2g044=S3L!s:/Q!t++Q33!t6'4g045T!vr&Q!s?&PO1g023eS3MQ!s%Ig024DS3N!#E]$OO1S3PO1S3QO1S3RO1S3!#HL%S3TO1S3U!#F2+VO4Q2Zg046cS3WQ1iQ!vD$g047:S3XO2S3YQ!u@-5!vm%47YS3Z!s0$92S3[!s0$:!y+$SO1f!|-&p+01NQ!#{,+!vd'2g04;[!s7&5!|_+20!sM,5O2S3\!#R:$3\g04<NQ1:O1S3]!}9%!sO'6O2!t~%=7!$#/'f0O2S3^p+027g04=S!s0$O1O!#U<$;!s5$Q3^!#dc+!s\$1O2S3_Q1;!#RY&p+02<p+02;!#R_'p+02:f0p+028Q1K!tP$!t~$!uR$!xZ$p+022!#Rt'p+01X!#Rw+p!#3U$p+01o!zq$!{8$!{g$p!}7'jp+01ip+01hp+01gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+0!w?%\p+01[p+01ZQ2!s`$YOSO2fm!#Sg22>p+02=!uc$f2!uW$!uP&!uK+!tfVUQ2!sG$Zp+01V!s8$f4!#T:&!t\$!#T=-!s7$p!vI$!#TC$!s72!uX%!s7+!v^$[!#TRHp!u}+O2S3`!#TX8p+01\!t_,3`O3S3a!#T[+p!vo'XQ1VQ3a!#Ta:!#6^%1fq!#b{,125!s>&ofpO3i272Hk!s>$7i282H!#3P$8i292s!#g<$9!z@/;!wY&!z@-9Q3_p!{'$!wo2!z<&p+021!zA0W!zA1U!va%!z<~!z<,p!x[%!se$X!zA$l!zA4!z<%!ud$!}C&3!tp$29!uX&!uS+!tnVT!zI&!yU$U!s8$f3!zI/X!zI3Xp!#=T$!zI+!s7-!ue%!s7+!vf$Z!zIM!v,%O2S3b!zI=!#]A,3bO3S3c!zI1!vw$W!zI$c!zIDp!zI1g04?4g04@G!t@%!tc,!uN+JO7g04AWQ1N!t|&g04Bn!s5&Zf0!u&&~Q2OQ20!yy&Z!#cS'FQ1CQ3F!s>,!#=F1]!s@/6!#D52!s|'37!s|9!s>+!s|4!s@-9!s|<:!s|::!s|<:!s|F;!s|:;!s|<;!s|F<!s|:<!s|<<!s|<!sy&3!sy:!s>'Q21Q16O1S3d!t%+!#Fm'!sK+35!#FT&1\g04DGS3eQ1N!#@k'!t/$!s$3Q!yJ5[!yJ:[!yJ<[!yJF[!yJ:[!yJ<[!yJF[!yJ:[!yJ<[!yJF[!yJ:[!yJ<[!yJF[!yJ:[!yJ<[!yJC[!yJ:!s_$!yB;[!yB2Q!y=1[!y=5!#4e%qfr!#M=$!yF1]!yF:]!yF<]!yFF^!yF:^!yF<^!yFF^!yF:^!yF<^!yFF^!yF:^!yF<^!yFF^!yF:^!yF<^!yFC^!yF:^!yF?^!yFA^!yF6!x=5_!x=:_!x=<_!x=F_!x=:_!x=<_!x=F_!x=:_!x=<_!x=F_!x=:_!x=<_!x=C_!x=:_!x=?_!x=A_!x=3!~[&ufv!~[1!wl%a!xF:a!xF<a!xFFb!xF:b!xF<b!xFFb!xF:b!xF<b!xFFb!xF:b!xF<b!xFCb!xF:b!xF?b!xFAb!xF4!w=5c!w=:c!w=<c!w=Fc!w=:c!w=<c!w=Fc!w=:c!w=<c!w=Cc!w=:c!w=?c!w=Ac!w=1!|[&yfz!|[2!vl$e!wF:e!wF<e!wFFf!wF:f!wF<f!wFFf!wF:f!wF<f!wFCf!wF:f!wF?f!wFAf!wF2!v=5g!v=:g!v=<g!v=Fg!v=:g!v=<g!v=Cg!v=:g!v=?g!v=Ag!v=/!z[&}f~!z[2!ul$i!vF:i!vF<i!vFFj!vF:j!vF<j!vFCj!vF:j!vF?j!vFAj!vF0!u=5k!u=:k!u=<k!u=Ck!u=:k!u=?k!u=Ak!u=,!x[%p+01Bp+01C!xa2!tr$m!uL:m!uL<m!uLCn!uL:n!uL?n!uLAn!uL,g04EZS3fQ2ZQ!#jY%!#jI/!$VY$3gQ3ZO2S3hQ3!$'h,hQ3gO1S3i!s1$ZO1O2S3j!s3$[!s3%kg04FAS3lQ3XQ1CQ2ZQ1h!#Su$FfS3mQ3hQ3jg04GHS3nQ3X!s%&1C!s%%g04GnS3o!s\$!s%%]g04HNS3pQ3gQ3ig01gBS3q!v;$iO2Q3Z!t\'Q!s<%!tj-rOBQ3[!to'!sF-!t}&sO<fMO4Q3kQ!v1%!$?'9p!#ip'!$?1+S3t!$?4$p!#rg$S3u!vH&hQ3tO1S3v!s1$uO1S3wO2S3xQ!v64Q3mQ3tQ3v!tj&3vO2Q3uQ3w!s7'wO2O!yP$IO4Q3xg04I1S3y!uG%!#n>%!uG,zQ3y!v&%!sA,!v&&{Q3y!x^5W!x^%|!sX0|!zB$!sU%!v,:!#f2%!v,/}!sj0}!sj/?p!#u'$S3~!sK0~O1O2g01mRS4!#S4%26!|J'!sM&!s;'!s8+3=O2S4!sm'!#ST&28!s^&O2!$K]-Q4!#HW%27!s~1!s;+O2Q!ss/!s>%9!ss8g01k1S42Q2QQ3>O2S43!}r&2QO2S44!sm'>O2!~3'?!si'S45!s/'6!sN&!s\%7g01lRS48g01lnS49!t,%f1O3pB0000i2:2HapB012:S4:Q47Q48!t9'?O2S4;!#dZ,:S4<!ul$!wh$:!#3=&!sU&!s;'!s8,dO2S4=!uw-!sI$<!s^&!vl4fU!vd-fU!v\1fW!wI;<!s{+!wI-!s;'!wI3!s>$>!x>:!wD$2TO2S4>Q!w9+2T!w9+2U!w9,?!s/'@!vT&!v|%2T!v|,!vv'A!vv02UO2S4B!vv1C!uA$;p+02?!uA2!s;'!uA3!s>$A!zY=:p+02@!ss2!s;'!ss3!s>$B!ss8f3Q3qg01oTS4Dg020:S4E!yz'O2Q44eS4FO1S4GQ4?f9Q!s3%HQ45!#6{&mg021;S4I!${4$4IO1g027WS4J!${9$8SS4KQ1Cf2O2S4Lf1g0285S4M!$Ro$4S4Ng0291S4O!s8$g029OS4Pg02:3S4Q!s;':^S4Rg02;=S4SQ4Sg02;]S4Tg02<=S4UQ!sQ&Q4RQ!sG$Q!sB%aS4V!tX%=LS4W!s1&oS4!#96$4O2S4YQ!s?'@bS4ZQ1C!$I}B!$oo'4[!s,%\!$Fa14]O2Q!sq%39O2S4^O3S4_O3g02>RS4`Q!tO&!$pz%2S4aO4g02?9S4bO7g02?YS4cQ4SO1Q!uU9Q!uP$!u2%Q4YQ!u0+28O1S4dO2O3Q4`Q4aO4Q4bO7O8g02AE!sr,!{w$eg02Agf0f2!x|$2BYS4fg02C9S4gO2Q1FQ!s6%Yf0f!y,$gO3dg02DE!t>$0f1O3O4S4hi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!$ey$>i2?4__x!#r<$?!yv'\Q1]f0Q1]Q4]!vh&iO2f!#49%1]f1Q4dO2f!{@/12>!s+$?f0f^!|q$f`O3i2@7__arith!tM$@i2A7__sat20!s7$Ai2B!s7%15!s7$Bi2C!s7&2!s7$Ci2D!s7&3!s7$Di2E!s7&4!s7$E!s_'F!s=&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$I!tb'J!ts&1!s7$Ji2K!s7&!tb%Ki2L5cstr!t`%Li2M!s5$!sD%Mi2N!s5$!sd%Ni2O!s5$!uh%Oi2P4cstr!s4$Pi2Q5ROOM!sC%Qi2R4FRS!s4%R!w5%p+01j!w8%I!#x_'cp+020p+01kfJ!#E>'39!#@r%!#EN+!#<b$1O!#hv$!sE4!#<4$!sE$9!sE7:!sE&g04IVS4jQ2QQ2<O2S4k!sU7;!st'!sE9<!t;A3!sE+5!sE-\!s0$fK!#G@&O!#Il1H!#BS$!$MW&9!#D,%!uy34!uy-o!uy54!td-o!uy54!uJ-o!ui5!sE=<!t'A3!sE+5!sE-!ui$ofN!ui2!uH25!uH,20!uH55!tC,!sE2:!sE'!u%&!sE2;!sEA<!t'A3!sE+5!sE-\!s0$!$~p$!x15Lp+01!$?`-!uW%7!uW-2!uW58!tR-3!uW58!u8-3!uW5!sE=<!t'A3!sE+5!sE-!uW$3!$c7$!ww5!#F',!sz&4!u#59!t`-4!u#5!sE=<!t'A3!sE+5!sE-!u#$4!%$1$!wV3Pp+01Q!$K$/p+02;!t1-6!u65<!to-7!u65!sE=!#EJ+9!sE7!#Ff+5!sE-!u6$7fV!w58!t^$=!t?-8!t^5!sE=<!sE'!t^'8!t^5=!t^-8!t^+8fW!vl5Tp+01U!$Kx/p!#Ep%!tN':!tm5@!sE-;!tm5@!tm-;!tm5@!tm-;!tm+;!$gg$!vK2!#Fy'!t='<!t=5A!t=-<!t=5A!t=-<!t=+<f[!v&3Xp+01Y!$Ld/p+02C!tL->!tL5D!tL-?!tL5D!tL-?!tL+?f^!ua4!st$E!st-@!st5E!st-@!st+@f_!u@1\p+01]!$MD/p+02G!t'-B!t'5H!t'-C!t'+Cfb!tw2!sS$I!sS-D!sS+Dfc!tV/`p+01a!tV/!sb$K!sb-F!sb+GffO2g04J!sJ$L!sO$p!$:Z&!$<^$!$}z%4KVS4l!sL$O1!s8%LmS4mQ2<Q2<Q1|!sA&!sn,O5g04NLS4n!s5$!sI2O3!uX'!s|%M!s|$Q!sw2M!sT%M!sY%5Q!sr%L!sD2O3!uw/ep+01f!uw$!t%%O!t%8P!sc%P!sH%!t%'O!sD2!$wQ$!sc4Q!sE%Q!sJ%!sc'P!sD2O3!td,ip+01j!td%!sr1S!sT%Sp+02R!sr+S!sD&T!sD%TO3!w;%OkS4o!sB&U!sB%U!sG&g04QES4p!s5$!sI2!tY/m!xK$O!xa$;Q!st+W!sQ%Wp+02VO3Q!so%W!sD&X!sD%X!t5$R_!sP+Yp!$C{'p+029g02JZQ!#T:%MQ1V!sK$!#NN$q!#UA$4q!#UA$+025!tT%4p!{D$8g01P5!t%,!zY$T9S4rQ3H!#][$O2S4s!#]`%Z!sK&Q4s!#a9:f0!$y70!u9%2O2i2S1!$F<$!w>$4g04TUS4t!sy$!ui&Z!ui%ZO3S4ug04V2S4v!tG/O6!#bY;4u!tG5W!{X$4rQ!u8+[!t-%!u8%!$E9-3Bp+03Ap+03@!$E9%xO2S4wp+03>!$E<$39p+038p+02op+02!yM$mp+02!{\$kp+02jp+02ip+02hp+02gp+02f!u4$!$E<$!vg/fx!$E<,2]!vb,1!$E/&2]p+02\!$E/+!s7,!x<$_!$E/Ef3!$Dw;2`!tB,3O3S4x!$Dv/2!t@$\Q1VQ4x!$DvBp+026!$Dy0!x\%fsQ!xT%Z!xT&[!xT%[O3Q!xL%!w['O6!wZ2!wU%p+03?!wZ&w!un$3=!wW&8p+0!#AP$!wRPep+02X!wW&!vp$!|c$Xfw!wW/!$OW,!u7%[!u7&\!u7%\O!vR$y!wq&\!sI$!wq-!s7+!wq$^!$IzF!t6%]!t6&^!t6%^O3S4z!x3=_!tv-zO3S4{!x41_!u2&VQ4{!x4G5!$J/3WWS4|!}02!v#&!#Zd$}!}&,YO2S4~O2S50g04XlQ4}g01VSQ4yO1Q4~g04YQp!{j'!vq3f2f8O6f!tt$g01TdS51Q50O1g04Z!xR$!|N$!vy$Yfx!}S-2_f^!#<2'Uf!vg$H!yV+<p+03;p+03:!~#035p+034p+033p+03!yt$1p+03!vY$!~EU!yq$dp+02cp+02bp+02ap!|Z&1Ep+01Fg04\I!{K%!%&t%3Bp!wo&1GO5O[g04]gS52Q1OQ2cg04_6S53!yU$AQ53!%`3$!s/~!s/Y!{A%2cfBg04_PS54g04``S55!vt'1Lf!wU$QQ1K!%:D$!%?I$f9f8f7f6f5f4f3f2f1f0OE!wa$!|4%g01dlO2S56!wq$Q4cQ1;O1S57fAg04b9S58Q1OO1O7!#=N&cSS59g020[S5:Q3Ig009MS5;!#_K$!x='1LO4Q1mQ3IO1S5<O!xt%fA!sl'deS5=!#=]$!s=+Q3AQ1OfAO2S5>!s6$B!s6$!sz$!#[v%Lg025mS5?!#dq2!#dj$!#da'5@O2S5AO4g04f7S5!sp%Q5Ag04gKS5C!vY'!zJ$!zw%!{%$!{3$!{=$=p+03>p+03?p!{V'Ap!#:q&Kp+03Lp+03SO?O4!#KD&O2i2T3y3!#bf$TO2i2U3y3!~q%UO2i2V3y29!s5$VO2i2W3y28!s5$WO2i2X3y26!s5$XO2i2Y3y17!s5$YO2i2Z3y1!sD%ZO2i2[3y1!#8\$[O2i2\3y14!s5$\O2i2]3y13!s5$]O2i2^3y1!#4N$^O2i2_3y1!ts%_O2i2`3y1!ts%`O2i2a2y!tE%aO2i2b2y!tD%bO2i2c2y!tC%cO2i2d2y!sm%dO2i2e2m!s4%eO2i2f2ms!s4$fQ!zr$hdS5D!vj$Q!#>?0!#3M7!$_/-2!$FU%!$_/%2\!#:N$!#3l~+02bOOp+02a!#9H&eO2S5Ep+02`Q57p+02_Q!|-/2c!}_%Q54Q!u_%B!#<N%z!t~%@!uf&!yl$=!up2!uf0`!uf1^!sf%7p+036!up}!uf%cQ!u[%b!u[&a!u[,S5Ff0O3S5GQ4r!u`0C!u`&{!tx%A!u`&?!ue7!u`0a!u`1_!sf%8!ue~+02e!u`%d!u`&c!u`&b!u`,!uS$!#8w%Q5!#8r~!#8rq!wY$5!vS'1P!#8h$U!#8hK8Q!#8[$7Q57fA!{F01~Q59Q5:Q3IQ!#8?,!wK$1PO4Q!#87&6!#7x&!#82'!s8,!#8$130!#8$%PQ!#7Z$HO4Q!#7U'HQ!#7P$5!xi+!#7<@!sS$!zN$!uB$Fp+03!tN$Pp+03W!#7P0pB!#7I$!s-$U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]O!#6['!s-$_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&fS5If0O!#7_$f!w_&6i2g1H!s9$g!s?%!zT$G!z`~!z`~!z`,4p+01O!z`%T!z`L7!z`&6!z`L2o!t7$!z`-5!z`45!z`;2o!z`&O!z`&J!z`/J!z`&4p!#4F&!#>{E!ze2Np!ze'V!z`~!z`nK!$-;$!#L;'fg04j4!%\k,!uV+C!#;X&FO2S5LO4!sH6!z}~!z}~!#4?%1N!z}%S!z}L6!z}&5!z}Mn!t7$!z}-4!z}44!z}<n!%+A'!z}%M!z}/M!z}&!s|$1p!#G#M!{&,Mp!{&'U!z}~!z}nNO4p+027p+026g04kM!#PD0!zV&5LQ5Np+02Yf0O8fxQ!%YT+p!}q'DQ5Kf0O5g04l!sA,!sl$EQ5I!#7d$Q53Q2cQ2cQ1~!{T~!{T~p!#Bg%1Q!{T%V!{TL9!{T&8!#?5L1!t7$!{T-7!{T47!#?5;1!{T&Q!{T&O!{T/O!{T&!t`$4p!#?0RGp!#?0&Qp+03X!{T~!{TfS5P!s1$ff0O1!zw/!u=$F!xO&0O2S5Qf2O5!s`&fO2Q!zn/5P!sb/H!sg$Q5Qf3!sX,!#]|%!#kN$O3f0!sa'!{N~!{N}8p+01S!{N%X!{NL;!{N&:!{NM3!t7$!{N-9!{N49!{N<3!{N&S!{N&R!{N/R!{N&8p!{S'!{DK!xN$Ip+03Rp+03Sp+03Z!{N~!{Nf!z]/J!u5$Q5Qf5O!%@0%5!zC~!zCrC!zC,9p+01T!zC%Y!zCL<!zC&;!zCM4!t7$!zC-:!zC4:!zC<4!zC&T!zC&S!zC/S!zC&9p!#Ty&!z>P!x9$!z>$!xH$[!zC~!zCrK!u5$!xB&1O2S5Tf6O!%?3&7p+02?O3f0!xp$!zY~!zYoE!zY,;p+01V!zY%[!zYL>!zY&=!zYM6!t7$!zY-<!zY4<!zY<6!zY&V!zY&U!zY/U!zY&;p!z^'!zOK!#fu+Up+03Vp+03]!zY~!zYg5!y}~!y}rF!y},<p+01W!y}%\!y}L?!y}&>!y}M7!t7$!y}-=!y}4=!y}<7!y}&W!y}&V!y}/V!y}&<p!#iP&!yxPMp!yx'Wp+03^!y}~!y}d!#5V-!vQ$N!x@&5O2f:!#5S'!$:r%!#V:%f0!zT~!zTnH!zT,>p+01Y!zT%^!zTLA!zT&@!zTM9!t7$!zT-?!zT4?!zT<9!zT&Y!zT&W!zT/W!zT&>p!zY'!zJK!#]>+Xp+03Yp+03`!zT~!zT^!yc~!ycY!s/+!yl+I!yl,?p+01Z!yl%_!ylLB!yl&AQ57fB!ylH:!t7$!yl-@fB!yl2!s8+!#||$!$C1%!ys%B!sj$!ys&Z!ys&X!ys+BQ5X!ys&?p!#\/&!ynPPp!yn'Zp+03a!ys~!ys\!#5A-Sp+03R!x?&9O2f>!#5A'?p+02G!#5A-!zJ~!zJcK!zJ,Ap+01\!zJ%a!zJLD!zJ&CQ57fD!zJH<!t7$!zJ-BfD!zJ2!s8+!zJ%D!zJ/D!sj$!zJ&\!zJ&Y!zJ+DQ5Y!zJ&Ap!zO'!z@KQp!#R_&[p+03\p+03c!zJ~!zJV!yb~!ybbL!yb,Bp+01]!#:2$b!ybLE!yb&DQ57fE!ybH=!t7$!yb-CfE!yb2!s8+!yb%E!yb/!tE$=!yb&]!yb&Z!yb+EQ5Z!yb&Bp!#YC&!y]PSp!y]']p+03d!yb~!ybT!#4~-Wp!#f[$!x7$=O2fB!#4~'Cp+02K!#4~~!#4~[!z9+N!z9,Dp+01_!u+$3d!z9LG!z9&FQ57fG!z9H?!t7$!z9-EfG!z92!s8+!z9%G!z9/G!sj$!z9&_!z9&[!z9+GQ5[!z9&!$2o$p!z/N!xA$Up+03^p+03_p+03f!z9~!z9N!yQ~!yQYO!yQ,Ep+01`!#9W$eQ1Kf@!yQGH!yQ&GQ57fH!yQH@!t7$!yQ-FfH!yQ2!s8+!yQ%H!yQ/!$Gm$!yQ&`!yQ&\!yQ+HQ5\!yQ&!to$!s0$!yLPVp!yL'`p+03g!yQ~!yQL!#4\-[p+03Z!x/&AO2fF!#4\'Gp+02O!#4\~!#4\R!z$+Q!z$,Gp+01bfF!v|$Q1KfB!z$GJ!z$&IQ57fJ!z$HB!t7$!z$-H!${c&!z$+!s8+!z$%J!z$/J!sj$!z$&b!z$&]!z$+JQ5]!z$&Gp!z,'!yvKWp!#P^&ap+03bp+03i!z$~!z$F!y@~!y@PR!y@,Hp+01c!#8|$hQ1KfCf?!y@EK!y@&JQ57fK!y@HC!t7$!y@-IfK!y@2!s8+!y@%K!y@/K!sj$!y@&c!y@&^!y@+KQ5^!y@&Hp!#Vx&!y;PYp!y;'cp+03j!y@~!y@D!#4:-_p!#[X$!#jL$O2fJ!#4:'Kp+02S!#4:~!#4:I!yo+T!yo,Jp+01efI!vk$Q1KfEfA!yoEM!yo&LQ57fM!yoHE!t7$!yo-KfM!yo2!s8+!yo%M!yo/M!sj$!yo&e!yo&_!yo+MQ5_!yo&Jp!yt'!yeKZp!#9C&dp+03ep+03l!yo~!yo>!y/~!y/GU!y/,Kp+01f!#8I$kQ1KfFfBf>!y/CN!y/&MQ57fN!y/HF!t7$!y/-LfN!y/2!s8+!y/%N!y//N!sj$!y/&f!y/&`!y/+NQ5`!y/&Kp!#UY&!y&P\p!y&'fp+03m!y/~!y/<!#3p-cp!#ST$!#a{$O2fN!#3p'Op+02W!#3p~!#3p@!y^+W!y^,Mp+01hfL!vZ$Q1KfHfDf@!y^CP!y^&OQ57fP!y^HH!t7$!y^-NfP!y^2!s8+!y^%P!y^/P!sj$!y^&h!y^&a!y^+PQ5a!y^&Mp!yc'!yTK]p!#NB&gp+03hp+03o!y^~!y^6!xv~!xv>X!xv,Np+01i!#7n$nQ1KfI!#9a%!xv@Q!xv&PQ57fQ!xvHI!t7$!xv-OfQ!xv2!s8+!xv%Q!xv/Q!sj$!xv&i!xv&b!xv+QQ5b!xv&Np!#T:&!xqP_p!xq'ip+040!xv~!xv4!#3N-!zI$f!wo&MO2fR!#3N'Sp!$xW$!#3N~!#3N5!yM+Z!yM,Pp+01kfO!vI$Q1KfKfGfCf?!yMAS!yM&RQ57fS!yMHK!t7$!yM-QfS!yM2!s8+!yM%S!yM/S!sj$!yM&k!yM&c!yM+SQ5c!yM&Pp!yR'!yCK`p!#M4&jp+03kp+042!yM~!yM-!xe~!xe5[!xe,Qp+01lfPp+041Q1KfL!#9-'!xe>T!xe&SQ57fT!xeHL!t7$!xe-RfT!xe2!s8+!xe%T!xe/!|X$L!xe&l!xe&d!xe+TQ5d!xe&Qp!#Rs&!x`Pbp!x`&3lp+043!xe~!xe+!#3+-!tI$j!#Wa&O2fV!#3+'Wp+02_!#3+~!#3+-!y<+]!y<,Sp+01nfR!v8$Q1KfNfJ!#E~%!y<>V!y<&UQ57fV!y<HN!t7$!y<-TfV!y<2!s8+!y<%V!y</V!sj$!y<&n!y<&e!y<+VQ5e!y<&Sp!yA'!y2Kcp!#K~&mp+03np+045!y<~]!~s~!xT-^!xT,Tp+01ofSp+044Q1KfO!#8S,!xT<W!xT&VQ57fW!xTHO!t7$!xT-UfW!xT2!s8+!xT%W!xT/W!sj$!xT&o!xT&f!xT+WQ5f!xT&!|h$Rp!xOSep!xO&3op+046!xT~]!~b/o!tF$!#P1&O2fZ!~b+[p+02c!~b~Q!y'/`!y',Vp+021fU!v#$Q1KfQfM!#E%'!y'<Y!y'&XQ57fY!y'HQ!t7$!y'-WfY!y'2!s8+!y'%Y!y'/Y!sj$!y'%21!y'&g!y'+YQ5g!y'&Vp!y0'!xyKfp!#CM%40p+041p+048!y'y!xC~a!xC,Wp+022fVp+047Q1KfR!#7x/!xC:Z!xC&YQ57fZ!xCHR!t7$!xC-XfZ!xC2!s8+!xC%Z!xC/Z!sj$!xC&2!xC&h!xC+ZQ5h!xC&!~r$Up!x>R3h!x>+2p+049!xCw!~@-43!t9$!wW&YO2f^!~@+_p+02g!~@y!xr+c!xr,Yp+024fX!un$Q1KfTfP!#D+,!xr:\!xr&[Q57f\!xrHT!t7$!xr-Zf\!xr2!s8+!xr%\!xr/\!sj$!xr&4!xr&i!xr+\Q5i!xr&!~a$!xw$!xhJ3ip!#Ib%!w_%4p+04;!xrq!x2ud!x2,Zp+025fYp+04:Q1KfU!#7E1!x28]!x2&\Q57f]!x2HU!t7$!x2-[f]!x22!s8+!x2%]!x2/]!sj$!x2&5!x2&j!x2+]Q5j!x2&!~P$Xp!x,R!#Ni$!x,$5p+04<!x2o!}v/7p!#;M$!#GG$O2fb!}v+cp+02k!}vp!xa+f!xa,\p+027f[!u]$Q1KfWfS!#C//!xa8_!xa&^Q57f_!xaHW!t7$!xa-]f_!xa2!s8+!xa%_!xa/_!sj$!xa&7!xa&k!xa+_Q5k!xa&!~?$!xf$!xWJ3lp!#HT%46!w[+>!xai!wylg!wy,!uy$8f\p+04=Q1KfX!#6j3!wy6`!wy&_Q57f`!wyHX!t7$!wy-^f`!wy2!s8+!wy%`!wy/`!sj$!wy&8!wy&l!wy+`Q5l!wy&!~-$[p!wtR!#MJ$!wt$8p+04?!wyg!}T/;!#5^%!#@}$O2ff!}T+gp+02o!}Tg!xP+i!xP,_p+02:f^!uL$Q1KfZfV!#B21!xP6b!xP&aQ57fb!xPHZ!t7$!xP-`fb!xP2!s8+!xP%b!xP/b!sj$!xP&:!xP&m!xP+bQ5m!xP&!}u$!xU$!xFJ!#MA$0p+049!wM$p+04A!xPa!whcj!wh,`p+02;f_p+04@Q1Kf[!#675!wh4c!wh&bQ57fc!whH[!t7$!wh-afc!wh2!s8+!wh%c!wh/c!sj$!wh&;!wh&n!wh+cQ5n!wh&!}d$^p!wcS1!wc+!|<$B!wh_!}2/?p+04>!w?&eO2fj!}2+!t_$3!}2^!x?+l!x?,bp+02=fa!u;$Q1Kf]fY!#A53!x?4e!x?&dQ57fe!x?H!wP$=!x?-cfe!x?2!s8+!x?%e!x?/e!sj$!x?&=!x?&o!x?+eQ5o!x?&!}S$`!x5O2p!#F8&<p+04=p+04D!x?Y!wWZm!wW,cp+02>fbp+04CQ1Kf^!#5\7!wW2f!wW&eQ57ff!wWH^!t7$!wW-dff!wW2!s8+!wW%f!wW/f!sj$!wW&>!wW&p!wW+fQ5p!wW&!}B$a!wRT4!wR+>p+04E!wWW!|h/Cp!{I%!#9k$O2fn!|h+op+037!|hU!x-+o!x-,ep+02@fd!u&$Q1Kf`f\!#@85!x-2h!x-&gQ57fh!x-H`!t7$!x--ffh!x-2!s8+!x-%h!x-/h!sj$!x-&@!x-&q!x-+hQ5q!x-&e!x3+!w|K5p!#E&&?p+04@p+04G!x-Q!wFQp!wF,fp+02Afep+04FQ1Kfa!#5%9!wF0i!wF&hQ57fi!wFHa!t7$!wF-gfi!wF2!s8+!wF%i!wF/i!sj$!wF&A!wF&r!wF+iQ5r!wF&!|x$d!wAT7!wA+Ap+04H!wFO!|F/G!vh&!#4W$O2fr!|F+sp+03;!|FL!wu+r!wu,hp+02Cfg!tq$Q1Kfcf_!#?;7!wu0k!wu&jQ57fk!wuHc!t7$!wu-ifk!wu2!s8+!wu%k!wu/k!sj$!wu&C!wu&s!wu+kQ5s!wu&h!wz'!wkL8p!#Ct&Bp!#4W&J!wuI!w5Hs!w5,ip+02D!~[$4IQ1Kfd!#4N;!w5-l!w5&kQ57fl!w5Hd!t7$!w5-jfl!w52!s8+!w5%l!w5/l!sj$!w5&D!w5&t!w5+lQ5t!w5&!|V$g!w0T:!w0+Dp+04K!w5G!{|/K!wk$!w#&qO2fv!{|+wp+03?!{|C!wd+u!wd,kp+02Ffj!t/$Q1Kfffb!#>>9!wd-n!wd&mQ57fn!wdHf!t7$!wd-lfn!wd2!s8+!wd%n!wd/n!sj$!wd&F!wd&u!wd+nQ5u!wd&k!wi'!wZL;p!#Bf&Ep+04Fp+04M!wdA!v|?v!v|,lp+02G!~$$4LQ1Kfg!#3s=!v|+o!v|&nQ57fo!v|Hg!t7$!v|-mfo!v|2!s8+!v|%o!v|/o!sj$!v|&G!v|&v!v|+oQ5v!v|&!|4$j!vwT=!vw+Gp+04N!v|?!{Z/O!sT$!zu'O2fz!{Z+{p+03C!{Z:!wS+x!wS,np+02Ifm!sy&Kfife!#=A;!wS'41!wS%40Q57fq!wSHi!t7$!wS-ofq!wS2!s8+!wS%q!wS/q!sj$!wS&I!wS&w!wS+qQ5w!wS&n!wX'!wIL>p!#AX&Hp+04Ip+04P!wS9!vk6y!vk,op+02J!}M$4OQ1Kfj!#3@?!vk&2!vk&1Q57fr!vkHj!t7$!vk,40fr!vk1!s8,!vk%r!vk/r!sj$!vk&J!vk&x!vk+rQ5x!vk&!{j$!y3$!vfP@p!vf'Jp+04Q!vk7!{8/Sp+04!%$^&yO2f~!{8'p+01@p+03!%$a1!wE+{!wE+41p+02Lfp!tA$Q1Kflfh!#<G=!wE&4!wE&3Q57ft!wEHl!t7$!wE-2ft!wE2!s8+!wE%t!wE/t!sj$!wE&L!wE&y!wE+tQ5y!wE%!uH$!#E?$!w;KAp!#@M&Kp+04Lp+04!&'p1!vZ,|!vZ,2p+02M!|u$4RQ1Kfm!~hA!vZ%5!vZ&4Q57fu!vZHm!t7$!vZ-3fu!vZ2!s8+!vZ%u!vZ/u!sj$!vZ&M!vZ&z!vZ+uQ5z!vZ&2p!#D%&!vUP!sb$!vU$Mp+04T!vZ/!zq/Wp+04!$zQ&}O2p+01C!zt/Dp+03!$zW/!sQ$~!w:,4p+02!#I4$4TQ1Kfofk!#;S>!w:%!%sM%46Q57fw!w:1I!&$j&!t-$5p+02P!z,$4UQ1Kfp!{xA!t-%!%|7%47Q57fx!t-,!%^[&!xC6!}0%!%d%,47fyO3S5{!xF0!s;$!xF,y!xF/y!sm$!xF&!%d3&|!xF+yQ5|!xF&6!vY'!x2BDp!#@J/Gp+04Pp+04Qp+04!%d3,S5}!xI1[p+04ZQ5Tp!&</$!xB,Hp+03OO3S5~!xE%!s+%i2h3ms!&2`$h!vC<0!wU$!vC-6fx!{`2!s8+!v@%x!v@/x!sj$!v@&!&#\%60!v@+xQ60!v@&!xk$!t0$!{QF!vE2!tU$!vE$!&#\/!tt${Q5}!vF6!{>$!z4,7p+02Rfv!sj$Q1Kfrfn!#;O>!z4%:!z4&9Q57fz!{<-2!wK'!w9'f0!v}93p+02!%bu,49f{!v}2:f|!v}/|!v}/|p!$=}$!v}$!%[_%61!v}+|Q61!v}&9!u\'!z0G!#?8+Jp!#;/&!v[%!v},!tr0;f}!tr/}!tr/}p+045!tr&U!tr&2!tr+}Q62!tr&:p!#=D&!tmPK!tm+Up+04\!tr'!xd/_p+04^!xd3;p+02Vfzp+04[Q1Kfv!xfA!xd%!%YT%4=Q57f~!xd3K!}1/!&?Z%!#6M+!vP+=p+01@!vS-p+01A!vV-p!+NU%48!vY&X!vY&3!vY'!sH$Q63!v\&=!uH'!vMG!#8z+Np!#8f&Xp+04_!v\+!tg/B!tg2!wf$!%Lg%2!%Lg%64!tg/BQ64!tg&!~%$<!tbTO!tb+Yp+04!%Lj%!xC/cp+04b!xC3?p+02Zf~p+04_Q1Kfz!xEA!xC%!%IV%4A!&9T$1C!xF3O!xF/!&4P%!xF,!vH+D!vH2!t'$!%Ap%2!%Ap%65!vH/EQ65!vH&A!u6'!v9G!#8e+Rp!#5-&\p+04!%As%!tU0!w@$!%<c%2!%<c%66!tU/FQ66!tU&!xL$@!tPTS!tP+]p+04dO?!&,X/4gp+04f!wu3Cp!&R/%!#5g$cQ1Kf~!wzA!wx%F!wx&E!wx&G!wx3S!wx/Tp+03!$`4-!v9+!zI$!%8c%2!%8c$!v6/!$cd%2!%2R$!v@&E!u0'!v1G!#4I+Vp!#49&`p+04g!v@3jp+04i!v@3Fp!&SF%!x4%f!&C4$1Bf}fyfufq!#Ft8!vC%I!vC&H!vC&J!vC3VO5g04n9!&kw$4GO1Q!'H};4kO2O2S67!'H}$68!'H}167O1S69!'D5,6:!'D],6;!'Eh868Q6:Q!'Hn6Q!'Hi0Q3pQ67Q69!'F+%69!'H_1!'HO2sO<p+02fO4Q6;!'HB>4t!w/$!&Z#$4GO1!s,%3!'EE'6<!&Z|'4DO2S6!'<-%1hQ6<O1S6>!s1$=O1S6?O2S6@!ub:<Q6>!u5'>O2Q6=Q6?!s7'?!'HL&]O4Q6@Q!'HG&!'H7$!u0>H!u0&I!u0%I!u0/A!'G&-6AO!'GO%!vP%!'Hu750!xV%B!s`0BO!'H114IO2S6C!sK0C!'?,$!'Go%4NO!'H+44NO!'?Q2!s>%PO!'Gy?4OO!'Gy44OO!'Gy74Q!ss:3Q46Q4:Q!'F4,4RO!'F444!+g^$!'F%34TO!'F%9p+02n!to-!s6$!tj1p+030!'F2>!t+%!'F214TO!'F274V!uZ:>Q4@Q4AQ!'Dp,4WO!'Dp44WO!'Dp74YO!'Dp?4XO!'Dp44XO!'Dp74Z!ss:GQ4?Q4HQ45p-0p-0!~Q$mQ!'D?-Q!'D/$!{,$DQ!'Cn%Q4P!'C984oOS6E!'@~8!'A=?!'A4$0O2S6Fg0503S6GQ4Y!'A2%S6HQ!s}9g050ZS6I!sB7f3O6S6JQ!t_X!'Bv035O2O3S6KQ4`g051>S6L!u--QO2S6MQ12Q2FO1O3S6N!u0+OQ!tl:4O6S6PO7O7O7Q!'D[&!tzW6FQ4`!vK/Q!uRBYQ6GQ!tq+O7O8Q4eQ4!'B9$;!s+$<!s+$=pB!'Cd$i4__p!#Q^$ii2j4__p!#_t$j!yO-!']m%f!x4$RQ1~f1Q1!'$W%f0!vb$S6S!'Qw$6Tf!#\D-\!'E`$2S6UQ2Of1!'^k%!zl+!'DD&i!s+$jf!'=8$!'^1-4\!&Xf$!'_&/4\O!'_&-!s:+p+02^O!'C|$@i2k!'Bs$4!'Ad$ki2l!s7%3!'Dy$li2m!s7&!'Bw$mi2n!s7&!'C?$ni2o!s7&!s{%o!s_'p!s=&!'Dy$pi2q!s7&!'Dy$qi2r!s7&!'Dy$ri2s!s7&!'Dy$s!tb't!ts&!'D;$ti2u!s7&!tb%u!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!w:'g051ag0530S6V!#?c+O1S6W!&}G$6Wg054@O2O2g055\!+;a$4H!+{6$p+04EO2Q6?p!#Ds&cp+041O7!x{+Q1u!sX$!wc%!xX&Q6?!#@B+!sF'!s;$!so$!y-%g056n!#;U$!&E>%4mp!#G6%1M!#Tv5Dp+02d!#Tv,Dp!&Pq%2of@f<g058F!sO,Q5<!+R-,4mO2S6X!#BH-!s8$Y!sW$!{E&1\!ui$f0!v<$!&u+$e!tz&9^!sH,Ff1!sH%1Q3E!#=^$ZQ1lg05:8f1O1!s2%;S!tN/o!'M/&lg05<h!tW/oO2S6[f1!t6$>?Q!s2%!|L&!#DX16[O2S6\!#DL%]!#DL2\O1S6^!#DL-_!#DL-`!#Ah9]Q6_!#DLK\Q6^!#B+&^!#DLHjO4Q6`!#DLDJ!#BB%K!#BB$K!#BB-a!#AK+HO2S6b!#DL+aO1S6c!s1$bO1S6dO2S6e!ub:aQ6c!u5'cO2Q6bQ6d!s7'd!#DL&aO4Q6e!#DLL!'4$%4!'4$$4M!u0/f!#CE/f!#DLF4!yl%g!s`0g!#DL3MO2S6h!sK0h!#DL0RO!#DL5R!#DL9TO!#DL@SO!#DL5S!#DL9UO!#DLLVO!#DL5V!#DL9XO!#DL<32!#DL032!#DL44!#DL?!#BV2!s;'!#DL7!#BV:!#DL6[O!#DL5[!#DL9]O!#DL@\O!#DL5\!#DL9^O!#DLH!s%2!~c,!s%55:Q4Ig021gS6ig022SS6j!'`4$3<S6kQ1CQ3TO2Q!s<$Q!s7&MQ3!,R2$6l!s9'N!#BV$mO3g026KS6nO2!#Ey&O3S6o!#E~+JQ1C!s+7KQ1Cf4O2S6pf9Q!'cB+6qf3!sJ08O2S6r!sJ1sO4f2!sv66O2S6t!sR/!s^1uO4f1!t\<5O2S6v!sd3!sG-9O2S6w!sG/O4S6x!sL,!sR-7O2S6y!tY=zO4O4!#I0A!#GJXY!'c#/S6{!sVBaQ6G!'di&!uy$|!#EY'!#G#'!tnn6F!t>-7O2!tv+}!#Ha:;O6S6~!t\~!t\'!,03$=O1S70O1!ti,71!ti;<O6S72!ti~!ti'3Q!ta23!ta;=O6S74!vL~!vL-<Q15O1S7!s'$6!tl-7!tl;>O6S78!vO~!vO-5!vO09!ta;?O6S7:!vO~!vO-6!ta0;!ta;@O6S7<!ta|4`Q!~C+!tQ;AO6S7=!tQE!#T^E6|!#T^&=O2S7>!'pQ%!'rsF!s%d38!'5g-!s$WS7?O2S7@!vN'!#UjA!#6mH!su+O7O8!s$3!#UM@!s+$?i2v4__x!&|O$vi2w4__x!'5M$wi2x4__x!'4M$xi2y4__x!'4i$yi2z4__x!'5,$zi2{4__x!'6x${i2|4__x!'7=$|!#VU$!#VM$i2}4__p!t<%}i2~4__p!t<%~i304__p!t<$30i314__p!t<$31i324__p!t<$32!#@>S1~Q1\f!#W%$7AQ2Of1!#WF$S7B!#X#+4O2S7Cf!'_J%!s:%:O2S7Df!']a%7Df>!s0+@!s0+B!s0+!#tJ%1\Q20f9O2S7EfF!#Na&f:!#C;$7!']1'f9!t/%FQ2Of:!s?$!#C+0!s+P!'vZ'!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!#Yl-!s+$}!s+$~pB113!sz$31!s+$2f0Q2Op+03;Q3!%$C%!#Z''!#J]$`!#Ek&!+;&,!s@-!+]T+!sb0!#JL$!sb7!s@-9!sb::!sb<:!sbD;!sb<;!sbD<!sb<<!sbD3!sH+!+=S9!sC%!+=S;4`O!#Uu%!t</!u&,!up,!v^+!wL-!sh'!x8$fFp+04[fEp!'Iz&cp!'7~&kp!'CS&3p!&M/&EO!'{@$@!#]K$!s+$l!s+$m!s+$n!s+$o!s>-!+#C$q!s+$!'zh$s!sb-!+#R$!#]qMQ6ZeO3i332Hx!~i$3i341!s1%4g05?]Q6XQ!#Zt%O3O8O<Q!,27+4mp!'sE$Q53Q1EQ1E!s/:!$Pz$!#z=%4O!vT&NO1g05A4S7G!#^g%N!'Po$4MO1!$]V'7O4i354resv!te$5O2i362!#5I$36O2i372!#e4$37O2i382!#eP$38!#|9+[p+03b!#]}$<!tvK!,0H%4PO1Q!tq+P!tq&O!tq1!ti'!tc'!t]'!t7HR!t7&Q!t7/Q!t7&PO1!$\K'!t7<!u`,_p+03!'ek$!tCAT!tC&S!tC/S!tC&RO1!$Y&'!tC6!s~?U!#s{,!s~+T!s~&SO1!$V+'!s~4!u;,cp+03j!u;/!t21W!#X6,!t2+V!t2&UO1!$Rc'!t2-!sm6X!sm&W!sm/W!sm&VO1!$Oe'!sm+!tq,gp+03n!tq%!sy-Z!sy&Y!sy/Y!sy&XO1!$LA'7O4g05BNS7Hg02PI!#]A'>!s'$Q20O4Q1~!,<h,!s@$1^!t4%1]p!'1Y$@O2S7I!un%6S7JQ1~g05Bi!#dZ,5>O2S7K!#^N-!s8$L!si%2g!sy$p!$'s&U!s=$O4p!$0p%1^O6S7MQ!$;C-!s>&3S7N!s>$!$,P&^Q7Ig05DA!sy+Xp+05<p+055p+05!s|$kp!$+g'p+04hp!$08'p+04ep+04dp!$5C'O?O4S7OQ1~!,i`'!v#,p!w2$5S7P!tV2!wM%Z!wM/Z!wM&YO1!$M4'7S7QO4S7R!w2$U!t&4V!sZ,O5S7S!t4$1!'^R4!sG$1O!'hS+4VO2S7TO2S7UO1S7V!,k\$!t+1WO4S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7]O2S7^O2Q7HQ1FQ1D!'WY$7_Q7KQ7!&07%!s?&YO1S7`Q7LQ7LO3S7a!#;o,D!xj1bQ7bO3S7c!sI'Eg05EX!sK1dQ7dO3S7eQ1\Q3C!,lg&!sF+fQ20O2Q7fO2S7gO2S7hO2S7iO2Q3qQ!tq$!u/%7aQ7i!s:$`Q7L!s:&cQ7h!#gN%7b!s:&eQ7g!s:$EQ7d!#kt47LO2S7j!#kt$7k!#kt17jO1S7l!#kt,7m!#kt,7n!#i887kQ7m!#ktJ7jQ7l!u+'l!#ktG39O4S7oQ7n!#kwD!'ox%4!'ox$4Z!#im,7p!yr,!yI$q!ur&hQ7pO1S7r!s1$qO1S7sO2S7t!ue:pQ7r!u8'rO2Q7qQ7s!s7's!#kw%20O4S7uQ7t!#kzL!'fS%!#y#%4\!u3/vO1S7wQ!#jv'7v!s>%x!#l$BC!#Jt$yO1S7z!sf-!s7${O2S7|!#l1/!|C$}O1S7~!sT-}O1S80O2S81!#l:+!+s#&S8!#l=0aO!#l=8!+lF&!#Jp0S83!#l@+!+q$&S8!+Q`'!s>'!#lC7d!sy:5!#lF8e!#Fd%S8!+R?&!s>+!#lI7!+en&!t,37!#lL%A!t{&!+NR%!s9$!#lO4C!tq89!#lR+!+gx&S8:!s_'!s>'!#lU7i!ul:;!#lX8!+e_&S8<!sp'!s>'!#l[7l!t,:=!#l^+!+dC&S8>!sd'!s>'!#la7m!sy:?!#ld-Q1!$2+4!$1z-!#V{=g02LmS8@Q!#gM$6F!#Z$%!$,z&!#Vw@!tG$\Q3Cf0Q20O2f0!tv$12>f0!#7[-SO2O!$%E$!#K7~!#K7?O4!s$%Q7HQ7JQ7^g05Fl!#@q7!#@d%f@fI!&_#$@Q!#6D$!#4E37wQ!#3O07zQ7|Q7~Q81Q82Q83Q84Q!|c286Q87Q88Q89Q8:Q!z;28<Q8=Q8>Q!xQQ!#_p[4YQ!#_e&!$3/'Q!+R0N!$6>05@O2S8AO3S8B!t#+!#]q+8!yfH!$3L$=!#S>,1]!+PT$!t,%!~v%Q7?!{|-!z2$p!&A\&fO!$0;$!#R>~!#R>@!u'%7I!u>&EO2eg05H?S8D!s<+!-'+'3=Q20O3S8EO1S8F!s<&!#H9$6!uk&GQ1]Q4jQ3=g01feS8HQ8G!~z&Q3F!s3,!$N6&g05H`S8I!s@'!+c=&=O2S8J!#WQ%!#9]%!t8$!%Vs%8K!sJ&L!sZ%8L!#40/g05IGS8MQ!sN&Q2O!u6&2S8NQ!#_V$3=!s},!%Rw%8O!s}&P!xA%8P!sZ$!s}/nS8QQ!sN&Q8E!u}&8!&:Z%39!so&R!tF&0!u`-JTS8SQ!sA'!sb+!tS+!%Nz%8T!sG&T!sb'Q8HQ!s<'!sW/!%Ji$!s>+8!&qL%!sd%!wh&p!&j{%!w]%Q8H!s7%!wZ+!s5/!t>,I!s=,Q!wN1p+03>!vD&U!wC&U!wC0Q8M!sK,Q!w51p+03?!sd&V!w&&V!w&0Q8Q!sK,!w#/p+03@!vt3Q8S!s>-!vq-p!#=W'!s0$!vh-!s@,!sP,B!s6'f5Q3qQ4DQ!+cD$!vD&8JeS8WO!$?#&!$?<%8XQ2O!~c&O2f=Q!sI18!$6t$8!sk'1!$$c75K:S8YQ!$$^&4cS8Z!s1%5L!sM$?!+`d&8[!$$U&RO2O3!$${0PO2S8\!s:1OO2S8]Q!sv$Q8[Q6lO3!s$%Q!t@'!sQ'S!$%s'!sT+8\!t2+8]!sb+Q6iQ6mQ6nO!$Ae%!$%s&!$%p76pf2!#~{,8^!$$T'6vf3!$#u-!#8sC!$IY95KfS8_!#9NT7>g02@;S8`Q6F!#8G&6S8a!#9MI!#up'!wb&bQ8`!+fy&5LJS8c!t4%!sP'!{W$dO3Q4aO3!#9_,!#u~W!$GyH7>!$%FK!s=:!v+LW!y<$bQ8AO3!v#+Q!uz+6|O3Q4Y!uoN!#t9B!w}/!trJY!s[0S8e!#teN!s+$!-Uu$w!s+$xQ!~,28Eg05LmS8f!#F|&g!#4:$f3!#6{'f5!+h,$!#4;'1~Q!$K%'!#3p%g!#<F'f!#]V$!sd,6O2f3!sd/!t,$4!#=+%hQ8h!#HM-!s+2!#qd=f0f4f;p+03Ff3f:f9f1!',W$OO!$Il$@i392H0pB2139i3:2H5!s2$:i3;2!+g#$3;i3<2q!s2%<i3=2H8!s2$=i3>2H7!s2$>i3?2H6!s2$?!sh'@2H4!s2$@i3A1r!s1$Ai3B1q!s1$Bi3C2H3!s2$Ci3D2H2!s2$Di3E2H1!s2$E!th%!tz$g!#G,~!#G,M!$Wa5N!$5MC{!{2I8B!+qB1!{%G!td&7AQ1\Q8C!+oM:Q!,wm+5S!#<'$Jp+03RO!$Pk$!#F'~!#F'?p!+,W'g05MJQ1O!$N45!#et&Q5<O3S8ip!#ed'!#cy,!&2J$:fQg05N_S8jQ1~Q1l!#G4%!$Q3'ZO1O1S8kQ1hQ3VO1S8lO2S8m!t6$O2S8n!$Mw$35Q8kO2S8oO2S8pQ4!+_=&!sx'8kQ21Q34O1S8qO2S8r!si+sQ!s\%t!s\$g05OJS8uQ!sl$Q!s<$g05P3S8vQ8nQ8oQ!sX$Q3l!yz'\Q1Cf0pB0134!s4%!#9y$P[S8wQ1\f1f0O2O1i3F1y!sM$F!sS%S8xQ8mQ8rQ3n!#4z21CQ1]!t#0!s19]!sS&3q!tC%Q9S8y!tQ+Q\S8zQ1]!tQ&4O2i3G1m!sc$Gi3H1n!s1$HS8{Q8kQ8k!#_L%8kO2Q8lQ8qg05R@S8|!#bT/!#bN%!t`83X!sj&1hf0O1!#pI%4S8}Q3VQ8q!t0'qO2O<OB!yH'4U!s?%!w]&O<Q8wQ8oO1O6Q8wQ48!s0$!#3^~!#3^G!$,^7!$,dD!$El?6qf9Q!$E-%!$DU/6xf3Q!$C4$S8~!$C7Y6~!#@7F!$5hY<!s%Q29O1!s$aS90!$:c'!$:B[6}Q72O7S91!sgZ71Q74O7S92!sg[3Q78O7S93!sg[7Q7:O7S94!sg[9Q7<O7S95!sg[;Q7=O7S96!sgZ!$>hE8b!$>hABO6S97O7S9!#FMa!$>b$2O2S99!#=o/!s}+!u<9g05ReS9:!tAV!#^N08q!,1V3!uk;CO6S9;O7g05S!sH8O5S9<!$=tZp!#H53!s+$y!s+$z!s+${!s+$!$=</!s+$}!s+$~pB01!+N-$!+NC$32i3I4__p8!s4$Ii3J4__p9!s4$J!#6PY1~f9!#UQ$!~p$!$<<$Cf;O2S9=!s3$Df=O2S9>!s3&?O2S9?!s3&AO2S9@!s3&CO2S9A!s3&EO2S9B!s3$EfGO2S9!#i0$2f9!#?90f9!wz$f:O2fJO2Q48O!$<v~!$<v]!s+$I!s+$Jf0!#Ag%J!#BC+o!#6W$DO2!$=F%J!$=F:oO!$=F:!s@$!$=F?!sb7!s@-!$=F?!sb'S9E!$=I4!se@;!se1F!$=L4!se@<!u0<<!sbD!vz'!$=L<!sC$!$=L<o!$=L'1!-bgU<Q!-aWFQ!xe$!uD-!v2,!v{,!wl+!xZ-!tp'!#Kc&4jQ9D!&[G$!s:$2p!+%o&:p!'dY&Bp!&m|%4?OKpB!#rD~!#rDDg05SmS9GQ8iQ8kQ8lO3eO9p+039g05UGp!#K}+8ip+038fQ!#G{$Vag05X8f0O2g05YN!#H'$!xK&39!$rI'g05Zf!x-$!%6{;5AO2O2S9H!$+_$9I!$+_19HO1S9JQ!$+_+9KQ!$+_+9L!$%x89IQ9K!$+_J9HQ9J!#Hd%9J!$+_H<O4S9MQ9L!$+_D\!$&R%]!$&R$]!$&R,9N!$%L+!uu$O!ur&hQ9NO1S9P!s1$OO1S9QO2S9R!ue:NQ9P!u8'PO2Q9OQ9Q!s7'Q!$+_&3O4S9SQ9R!$+_L^!u3&_!u3%_!u3/TO1S9U!}R$0!tv$!s7$VO2S9W!$+bBF!xe%XO1S9Y!si-X!t%%Z!$+_/_O2S9[O1S9\!sQ-!s7$]O2S9^!$+_+!$'4&S9_!sQ'!s>'!$+_7!,m_&!#~t19`!$+_+!,o~&S9a!sd'!s>'!$+_7g!sy:b!$+_8h!#5w%S9c!sp'!s>'!$+_7!,h/&!t,3d!$+_%D!t{&e!s_%!s9$!$+_4F!tq8f!$+_+!$'X'9g!s_'!s>'!$+_7!$'X99h!$+_8!$'4&S9i!sp'!s>'!t,/9F!sv3j!$+P+n!sj+k!sj'!s>'!$+P650!sV+lO2S9m!t#1n!#RDp!#Qe|a!#QeT!#Q8'!s5'!,TN2!s$;S9o!#P|M!#P]D!#P>D!#OwD!#OXD!#O9D!#NrD!#Mfa!#M[%Y!#M[HQ!#sD9!$cm<9;O7O6Q!#LT~!#LTT!s+$Ip!#LDf1Q!z8$2Q9=Q9>Q9?Q9@Q9AQ9BQ!#KV'!#ci&~Q7FfJO2Q!#o]&!#KQ~!#KQp2!'f<%M!#KA'MQ3]O2S9p!#KD452O!#KD9!s@%!#KD+S9q!#KG4!se+S9r!#KJ3!sC%!#I@+S9s!#KM4!sh-t!#KM3!sh5u!#KP4!u98!s@-!se/v!#KP4!se9<!se8w!#KS4!sK%!#KS9!sC%!#KS;52!#KS&S9x!sD$9fG!#JX&!sb%!u=,!v-,!vz+!wn-!su'!x]$!xn$4m!$;E$4p!+n#&9p!+%3&Ap+!+ez,4B!#JW~!#JWFg05\<S9y!#o_5Xp+03!&`s&S9zf2O2ei3K2RxpB213K!~y$!$`d$4O6OBQ7HQ7MQ7]Q1;g05]P!$Wy-?O2!#D`-!%@Y$36!-f?$!#l<$Q9y!$X&%\!tN'4Wp+037O4!sN&!w{$fTf2Q!#H}$!#F~39UQ!#F,09YQ9ZQ9\Q9^Q9_Q9`Q9aQ!#CD19cQ9dQ9eQ9fQ9gQ!#@t19iQ9jQ9kQ9nQ8D!#Tq1!$5&'!#?|,!$5/,!#@:1O2Q9l!$5&/!sG0!$2F$g05^eO2S9{Q8JeS9!%ph%9mQ2OQ9l!so&g05_KS9}g05_gS9~!so&1!t8&S:0eQ:0!u#$!}a1!u#,!s>$3!u#3!s<+3!$;i'!s:1S:1!u92!sE-Q!t}'!#C4$:!#PK$Q:!uv,}Q9~!sY&4!sx+2eQ:2!t{$!}7$5!t{5!s>$6!t{3!s<+!t{-!s:0S:3!t{2!sE-!t{33O2S:4!t~$3!t~2!s\$!,{v&S:5eQ:5!$:{%S!ty1p!&y<%!$:{/T!to,!s5,S:6!$:~3T!te66!vb&6!tb0p+03!$;'$S:7eQ:7!v]$3p+05;O!#5o&!$A_'dQ2!/gN$:8!s9'!sQ$<!vp,d!vp$!s<+!#K\$!#6l+!s:'S:9!vp2!sE-Q9{!$Ae&dO2eS::!u@09!u@&9!t+'!v|&!sh$=!t/+;eQ:;!uE$7p+05>!x|5!s>$?!x|3!s<+!x|-!s:0S:<!u22!sE-!w=3<!t{&<!xy2!sY$!,z>&S:=eQ:=Q8D!#8b%A!t{4!s>%B!t{2!s<,!t{,!s:1S:>!t{1!sE/!t{3!-&=%:>!t{1!sY%C!sx+?eQ:?f0Q48Q47fI!$~O$i3L1apB013LS:!,~T$BpB1!s5$AfJ!,{^$:BQ4?f3!s`&Q!s`%!s['C!s[$;!s['DfR!s[&E!#N<$Q!#D@+!$-@2!#y/$Lf!%_-&!}:$FO4S:G!#N1Y!#HLS!#N_E!#qp'O7O6S:H!#o2:5O6S:I!#J@D:H!#Ic%!#ISQi!vk1~Q7B!#GN'f!,j[&~!$''$2!#`F$!$7G$!#Gu:!#GE6if!-=+$!$o5$\!}U&KO1Q1Z!y}%1Z!#BG+!,^=&!s$$1!s_0!z<%!s_5!s>,36!s_8!|r%!t@6!s>+39!s_9:!s_:!s>+!%r~$!s_5;!s_:;!s_C<!s_:<!tyB1u!v;:!s>,h!#^s'5GO!#F0'O1!x1$!s$/p!&P|$Zp+05Ff^O!%_}$!#E'-si3M2z!z#$3!#DA$!#D}$o!s8%!th/p+05?!#BN%YO2S:J!#3b%Jp+03_!tQ-ei3N3H!,}i$3Ni3O3H!,~/$3Oi3P3H!,~M$3Pi3Q3H!,~k$3Qi3R3H!-#j$3Ri3S3H!-#D$3Si3T3H!-#b$3Ti3U3H!-$$$3Ui3V3H1!$<H$Vi3W3H1!$=m$Wi3X2H!tO%X!s+$=!s+$>!s+$!$=g%!s+$!v'$3C!s+$D!s+$!$=9/!s+$!$X2~!$X2-9yQ9!/6P%!%6C$eO2i3Y2HopB013Y!~I$:!#6[$Q7MeQ7HQ7NQ7\fM!s1$OQ7[fDQ7O!s@%PQ7Zg05aA!$vj'!#lX%p!$vo'p+04Kg05bWQ1NQ!$9{-!sJ'31fQ!$3V~!$3VK!#8w:N!$`Ch!$%Q%6!$$,3S:K!#7\B!$%N9:KQ6PO7!#7xR!#7r-\!$`J%6!%ck&!#}/,!/H1%2!$H9$!#7e>i!#{U,!#u2'!%gZ$j!s7,p+047!%lJ&!{--!$`v~!$`v4!#tX$!tc%!yl$6O3e!z?~!z?~!z?R^!z74L!z7[L!z7YS:M!z:69!z:%S:N!z=39!z=JS:O!z@-!#|V'!z@'!s7+p+043!z@~!z@O!tc%!ym$9!z@~!z@~!z@-!y`\!zyI!$Y4$6M!#nn&<O2O3!$7L3!zPYP!un,!z?44k!z?LQ!z?/:!z?3:!z?,3o!z?~!z?P:!z?'4k!z?~!z?MQ:PQ!vf1;!vf3;!vf-k!vf~!vfP;!vf~!vfYMQ!#5g0<!vf3<!vf-g!vf~!vfP<!#5g/O<O8Q7HQ7RQ7Yg05d3!#E9&!$$P%ZO1Q7Qf0O5Q!#W5'!s@+!$1s'!sR,1hg05eMS:RQ7QO1!sJ$!/mb'19O1S:SO2S:TO!#cl$fd!t?&\p+01_!sp&[!%=~-!%=%&ZO1!&l1&O7S:U!&0,'!ta+!$3-$:V!td0[!#N&$!/S,K!s%~!s%~!s%kV!$#LB!s$~!s$lS:WO1S:XO2Q!z#+h@S:Y!#on5!#nA'5<O3S:Zp!&Oc%1`!yV&\O1!yc,\O1Q:XO2S:[fSQ3f!z@3\!z@%\Q1\Q:[!tL$S:!$E5%!s<%!sq035O2S:^!sN&_O2S:`Q8uQ:\Q:]!sW7!$\i-5O1S:aO2S:b!sg$g05i\!sa$\Q3qp-0Q:\O2Q1F!s1%Q:\O3eO3!$`Z=8x!u'$b!$`0_8{!uW/!s0,qQ!#he&!vD'cQ:XQ:aQ!$_VM8}Q:WQ35!su'5O2O<S:dOBQ:TQ:T!s>&!vn%e!#ey%!s@$!#5C$6f0O4S:fQ:`!#sj~9h!-eM%!#5C$g!-eM+:S!#Ye$20!ts$!#@y$S:!$pW%S:i!-eM/:S!-eM3:j!-eM/!u`%k!#Ai,:S:l!$7-8!$J8':mQ!$7--oO!%<g7!#st'!$7=1:n!$7='!$6e+:oQ!$7=,50!$8%1t!sj3p!#<:$f6!#gq%qQ:hf<!s3&r!#GO,!%7DS!#g0:HQ6J!#f9-Q!#F@GiS:s!tY'~Q6Rf1O2Q6U!#Ey3iS:t!#e/$!$$U15O!#o^&u!$v6$:v!#aY&]!sI/!$$[<5!|<%wO2O2!s9,p!'HA&!#?;'!#>K$!#>o$!#?Aei3Z!&AX%!#`B$Zi3[!s7&!#``$[!sN$!#?cGi3\3ZB!#`c$\Q8jQ:]Q:_!#48D^!#48v!#3~$35Q:dOBS:x!#3@%:eO<Q!~x~!~x+:gQ:iQ:jQ!}^2:mQ:nQ:oQ!|''Q!{|$Q!{u'!$6O,!{{l!&OD;6P!s@<OQ:I!&N51!$cd@KQ4`Q!&OW$6MQ1:O3S:y!$yAN!$:/0!v$0!&M;$f2!}T$T!#os$!#Em&f!#<O&z!#6j,!}j/!s+$!$7k%f0Q:wQ:vQ!/,2,!}1%!}&3!#kE-!}&rp!|w$p!|lR!sV$\O4Q!$yO1!{c-CQ:[!#<k0{O2S:|p!%V|%:}!#L6%7!sL1~O2S;0!$yX4!t%1^!s[0;!s'$2!t%';3Q!sm%4!sm%8uQ!sx$Q!s7$Q8vQ:}Q:~Q!sN$!~qB|Q;2!~q{{Q;1!t&93C!t&E3!sS+!$x?$!$z4%Q8zQ3C!$z/+!sT$G!s+$H!#58%:x!ta:OB!$y#$W!s'$!$y#+W!$y#&:~!$y#1!#4l~!#4lb!vm'!#eNp!#3b$!$n~J!#^^a@!t@'Y!#^Vi!#e}/6S!#m26CQ:z!$:v%!#m9OP!#4p-p+050!#4u/4A!#W6/!#4u~!#4uT9GQ:Z!{q/{O3eO9i3]2ZB!|J$]Q1~Q!#U>8:Rg05jBS;5g05j_S;6Q5:Q;6g05l2S;7!-7s&]Q1p!s]&g05mES;8!#Vf+O!#|{$1!sa+naS;9!-<F&M!sO2!sM+604S;:Q3Qf>O2!s;%Q!t@'g061GS;;!sb9Q!tg0u!uF-!%nV1!s^+!to/Q!tj,W!t-;!te$:!te61I=S;<!s]41mQ;6O1!%HO&!%HW'!uL42dS;=Q1Ng01J[S;>!vd;!uY-H!uV&!sC6g0648Q1N!sC%S;?!sF55O!sF-@!t'320!s?%A!v92g01L3S;B!v>@6!w}76eS;C!w}<f!vK>O!$do'!#W-'68?S;D!{C-!#U50hQ:RQ;5Q!zt'Q!zo5\O1Q!zj+[!w+5!ze4!/0t$;E!ud4?!ud4Q!z^+[!z^D\!z^8[!z^J[!wF8;!t`6<!sX4!zYIQ!zT$Q!zO+[!zOC\!t_1!z8+!yy+!yi3Q!yd+!uD97!uD6C!v~<f3!y_Gp!#]5'O4pB113]e!#5b>Q:U!z?0Q!z:C!#eL'\!tw,!'FF'7!tR<f0O1O!$2-$]Q7HQ7SQ7Xg069U!$-18!%|v,p+04Hg06:lQ7Up!0<h%:Y!$-E/!z1&Z!u&%!s3-hQ7TO1O2S;F!$-_~!$-_JQ:sQ!#U^'\Q!$n{$!$oA'kO2S;GO1S;HO2S;I!wy&!uE%oO1Q;H!#mR%!#L2$!s>'fV!%FI~!%FIF!vx~Q8;!#E&;!#]P'!$n/&Q!#]M-lO!#]M7!$mA'!#\a0!$ma+m!ss2!s;'!#]G/E!sd3!#T?;!$czQ!%_-%Q6i!%]g0U!%]g+]Q6mO3O3Q!&`<0!&`9>!%]-$f:!%AB&rf:!%]C-!&_j16t!sE/!s\+!$H1$:O2!sc1!&_q96v!sk04!s='w!tI23!s\1y!tI3!t7/!#WmY72!s@<4!$1-JaO3S;J!%<6/S;K!%An]7;Q!&Y6~!&Y6,2DO1!$qp'Q!&Xp]71Q!&Ws]73Q!&W-F!sd;7Q9!w3^9Q9;!w3|4`Q8d!%?NADO6!tNE!zJF8bQ4_!#Pl$!tB,!s}fd!%z/Z!{{%!#`?'S;L!$t34!$t5ri3^5__x!-fa$3^pB!$tD~!$tD2CQ1~f:Q1~f;!#T6%!&X#$;Mf2O2S;N!#=4$!&Wh&5O2f=!s7/;O2S;O!1&A$~Q;OfA!s0+C!s0+E!s0+!,Z=%1\!&X]%fI!#cF':Q4iO2f;!s7+!%v$%!%}V+f:!sD$!#ce/!s+Y!$u`Y3^pB!$ufY9pQ9qQ9sQ9uQ9vQ9wQ!$p{$!#Al1n!#O6$P!#v6'!$Ra$2O1!$qHep+04mQ;P!s{,!+kH$!$qSD!+}2$iO!#Ap$!#Y=~!#Y=Q!%[=~!%[=Q!|`-!#a,1!$`M[:I!#nV;!#7>86O6S;QQ!#=a1!#aV|;J!#aV,!#?1,R!to;7O6S;S!#atTv!#5l5!w?6~f3Q1~f4Q!#4f+!#b>01]!$aD$S;T!#bG%3O2S;Uf6!#bJ@v!~W5!$Po-!#L'&O2Q;I!}p/!$;%-;H!#LT/!'='$!$Q+~!$Q+G!#Pm'3CQ;F!s6,O2O3eO9O9Q7HQ7VQ7Wp+01mg06<A!#RE/!#ZH%ZO1g06=]S;Vp!&VU$p!'6C$IQ3X!#Y/$p!#p3&WQ3XQ;D!#bs+!#c$/!%gE++!$;0&!&W%%Hg06>l!'>O+!ss$XQ20O2g06?LS;Y!$#x%!s<%3S;ZQ24Q;!$<m$!sD+!sg+XO!%%h$S;[!sN$[O1!tf,\!tf/!s3$!s]'YO2S;\!#Ur0f!%x@%Q;\!sy&]Q1IQ1C!xz$C!s},^!s}/^O1f0!so%_p!,a}$i3_1z!ue$_!{:%!z~$!sT/!%X'$!sj/!#a?$2O!%Jn,7y!%JW$;^!%JW-7{Q!%JO+;!'<~-;!'<~9;^Q;!'<~K7yQ7{!&Me&{O!%JOG>O4Q;!'<~&9TQ7}!t|%9VQ80O2S;a!%IQ9TQ9V!%I@&VO2Q7}Q80!#tA&0!%IQ&5O4Q;a!#8j-!%IN@`!%IN%a!{#%aO3S;bO3S;c!#[V$S;dO1!#=P+;!%Gf$3!%IK@HO2O2S;e!s`0e!s`'!#><'aO2S;!'=8/;fO1S;gO!'<4,f!#U$0!s;+O!%I<6h!#Uu<!%Ha/!s^'!s;'O!%I66!&L%8!%I38!01d'!sj&!s;'O!%I06lO!'<4=F!to-!s6$O!%I&3H!uZ;<p!#YF5!s;'O!%H|6!#YF:!#xK?!$WSB!#Wc52!s6;!#V7$D!&6X-!s2/!#X/0!ssH4L!ss?S;hO!'7Xx!'-p'6!|F%iQ!/t{+<!s<+j!#N^'!#NV?jQ6G!#?d%;iQ6F!&3t+!#@v,P!#z-Y~Q!&}^%!$a5$!#6K&f3!#>L9i!#8;%@p+028g06?lS;kfFO1O1p+055Q!s4'O3fF!#7M$54O1fE!$R7~!$R7F!uq$!$p]&!#:1']!#:1-]!#9E%p+04^p!'KE$e!#;B+ZO2S;lf0O6i3`2Z!#QG$`!-i=$4Q;]O1g06A9!#jw%]Q;l!#LO/Y!#LO$mp!%;\'p+04F!$'NQ!#7i&p+04`O2S;n!#63/n!#6X3!sK$o!sK0oO1S;p!#6X-e!#6X6e!#6X9g!#6XAf!#6X6f!#6X9h!#6XMi!#6X6i!#6X9k!#6X>E!#6X1E!#6X4G!#6X?k!#6X6k!#6X9m!#6XD!#iy'nO!#iy5!%Wd5;p!%>P/!tt4!%?F0!s^&!$d9+!%XY5!%>3';qO2S;r!sy0!%@A&!tA+!%@A21O!%@A6!$J9+Q;q!%@A6!sG%!%46';rQ2OQ;q!s['!%6'%!#U@+!tn$seQ;s!%?{+3!ta5;!#3}%Q!%?{44!ta,!vf+!%?%';t!%?{64!ts1!vV%;t!#WP$;t!t{2!sY$!%?b&S;ueQ;u!%?{+6!t{5!%>T'!%?{47!t{1!s:0S;v!%?{67!t{8vO2S;w!t~$v!t~2!s\$!0=;&S;xeQ;x!%?{%T!ty1p!,5,%!%?{/U!to,!s5,S;y!%?{3U!te6!1[v%;y!tb0p+03V!sn&zeQ;z!%?{+!%>~&Q!%?h1=O!%?h6!%>K&!%?h-!%>_';{!%?h6!sE%Q!%?Y0;{!tv&{!%?Y6>!sx+|eQ;|!%?Y+?!xZ5!%>5'!%?Y4@!xZ1!%>_0;}!%?Y6@!xZ8}!t{&}!xW2!sY$!%?@&S;~eQ;~!%?Y+B!t{4!%>5+!%?Y4C!t{0!s:1S<0!%?Y6C!t{7<!#O;$Q<0!t{1!sY%D!sx+1eQ<1!%?Y$:@Q:AQ!%?0,:CQ:DQ:E!&f#[6Q!#k@B!%>L98eO!%ak+6H!#j?DQ1CQ8X!v~%f!1fW$!%<A+!#g}$2!#fa3!&l?%h!#>7'5IO2O1fXf_!#~o5spB!%7D9!#Z;%!sn-B!$18$e!sG$N!s+$O!s+$P!s+$Q!s+$!$<_$S!s+$T!s+$U!s+$V!s+$W!s+$!%64~!%64Ei3a5cstr!$Vo$a!s;$!#[QH!v2%;lO2eO8g06BQ!#CE-!#C3-O6g06Ch!sE&^!#DE+[O2S<2Q9Qp!%5z%39f0!'qR/!#WR&O!#lp+Q<!#`3&\!#Wu0!s>$3?O2g06E:S<3!t<%<2!t+,!+E-&g06FM!t^&_!t^,\O2S<4!#EQ/!tq$5O1S<6p!$0i%3:f1O7g06G_S<7!tO&_O1Q<4!#^H%!s3$6O4g06I0!t5&`!t5,]O2S<8Q80p!#^N%3;f2O7Q!ss+`O1Q<8!#Db%`O1Q3!ss%JB!ss&a!ss,^O2S<9!u&0!t-$:!#W1$\p+03<f3!t,/aO1Q<9!#Dt%!0qQ%4g06KT!t,&b!t,,_O2S<;!t,0^O!#m2$4]p+03=f4!t&/bO1Q<;!#Af%bO1Q4k!t&$Lf!t&&c!t&,`O2S<<Q9]p!#JT%3>f5!ss/cO1Q<<!#CP%c!ss,N8!ss&d!ss,aO2S<=Q;!wT%p+03?f6!ss/dO1Q<=!#E-%d!ul,OJ!ss&!#Kv,bO2S<>Q;g!tu$p+03@f7!ss/eO1Q<>!#GV%eO1Q35O4f!zx4f!zx1!t-+cO2S<?!{,5fO1Q!s>$3?O2Q!{$%fQ<!#[-$p+03A!+M0'!$py7bp+03B!$py&<@p!'8;%1k!t/&g!#Ns-!s3$!ta'dO2O2S<Af^!&,5=K!sK%B!#a\$<CQ!&,50<BO1S<DQ!#ad+<EQ!#ad+<F!#_{8<CQ<E!#adJ<BQ<D!#`?%<D!#adHFO4S<GQ<F!&,5Df!#`X%g!{I%g!$>V+S<H!{j,dO2S<!#y}&hQ<HO1S<J!s1$IO1S<KO2S<!&/t9<HQ<!&/G&<JO2Q<IQ<K!s7'K!#bb&=O4S<MQ<L!#beLh!u3&i!u3%i!u3/NO1S<O!zG'hQ<!'o/$<P!#beBP!xb%QO1S<R!sf-Q!sf%S!#S9/iO2S<TO1S<!&-H,<!$?#$<V!#S<+!&#S'<W!sN'!s>'!#S?6!#Nm9S<X!#SB+!$q2'<!&/$&!s>+!#SE6!$q2:<Z!#SH7!#MZ$!xe$[!sp'!s>'!#SK6!#Lh$!&,/4<\!#SN%N!t{&]!s_%!s9$!#SQ4P!tq8^!#ST'!#N>+<!&0p&!s>+!st%:4!sb1`!#SC75!0b%2!s;'!#SC7!0b%8!#SC'!#M%'!s^'!s;'!#SC7:!u8+aO2S<b!sy0!#SC'!tA'!#SC2:!#SC7!sz'O2Q<a!#SC6!sG%!#Gx'<bQ2OQ<a!#Gp0!sQ%;!tn+ceQ<c!#SC+<!ta5!s>$=!#SC7=!ta,!vf+!s:'S<d!#SC6=!ts1!vV%<d!#Im%d!t{2!sY$!%f%&S<eeQ<e!#SC+!#Mg5!s>$@!#SC7!#Mg1!s:0S<f!#SC6!#Mg7<f!t{&f!t{2!sY$!#Mg'<geQ<g!#S@%]!tv1p!,Bc%!#S@/^!tl,!s5,S<h!#S@3^!tb6h!tb&h!tb0p+03_!sn&ieQ<i!#S@+EO!#S@8F!#S@7FO!#S@4!s:'S<j!#S@6!sE%!#S@1<j!tv&j!#S@6G!sx+keQ<k!#S@+H!xW5!s>$I!#S@7I!xW1!s:0S<l!#S@6I!xW8l!t{&l!xW2!sY$J!sx+meQ<m!#S@+K!t{4!s>%L!#S@7L!t{0!s:1S<n!#S@6L!t{8n!t{&n!t{1!sY%M!sx+oeQ<o!#S@D!#qzC!#po%1Q!#pD]!+J>;!$B9F!#p>+!+H]$!#TbY!#p{B!'%o0!#U4+Q!$@MO!#pr06R!s+$U!%`6$!#UU%2!#UU1!xE$!#UU8!#q72!#H>/5U!#G$,5RO2S<p!#HK/5UQ<!sO$Pp+040O4O2Q<p!sc,fffh!%fk6pB!%fe:!z?$!sf%N!#V?~!#V?~!#V?/!s+$!#V0H!#HQ$!#FR3<OQ!#E\0<RQ<SQ<UQ<VQ<WQ<XQ<YQ!#Bv1<[Q<\Q<]Q<^Q<_Q<`!$X1C!#?%+!#@q-9!#@q9!#>4&!#@q::!ss2!s;'!#@q7!#>h&S<qO2S<!#m69;!#7`4!sd+!#@q4<!#5c+<!#m67<!#5Q0<rQ2OQ<!#m67!#?n+seQ<!#m6,!%~85!s>$?!#@q7!%~81!s:0S<!#m67!%~87<!#m6%<!#m67!#?n+ueQ<!#m6,!%~84!s>%B!#@q7!%~80!s:1S<!#m67!%~87<v!t{&!#m37!#fW+weQ<w!#@q%_!tv1p!,WN%!#@q/`!tl,!s5,S<x!#@q3`!tb6!2JR%<x!tb0p+03!#Fa$S<yeQ<y!#@q+!#?5&!#@q2H!#@q7HO!#@q4!s:'S<z!#@q6!sE%!#@q2z!tv&z!#@q6I!sx+{eQ<{!#@q+J!xW5!s>$K!#@q7K!xW1!s:0S<|!#@q6K!xW8|!t{&|!xW2!sY$!#?n+}eQ<}!#@q+M!t{4!s>%N!#@q7N!t{0!s:1S<~!#@q6N!t{8~!t{&~!t{1!sY%!+i[&S=0eQ=0!#@q947fN!&,=-Q47Q:kpB113LfOQ4FO1Q:hf6!sR&V!sR0:DfW!sI%!$Kt5!'4tT!#AK9P!$L3T!$Z$E!$Z]+;Q!%<51;L!#@XO!$JX>!%;Y$f!w{';MQ3?O2f!,-x'\Q;T!%;\8?!$J67!#@?$Z!#@^+WO2S=1p+05Up+045O!%LP&=1!y3%!#?p'!$F$$=1!s5,fkO!+`_$!$S}-tpB!#@e'!#>T$p!s8-!#@w3!#BD'P!#BD-M!uT$:T!#A1~!#A1~!#A11!$V<U!#A=P!$3|-jO2S=2O!$3W,=!$ZC%!#_i,!sK$3!sK03!#?~$!#_K&!$-Z1!s;+!#_`7!#^e8!#_]'!$-T+!s^&!s;'!ss/9rO!$3jD!$,c$!$3j153!#_E0:uO!$3[6O!tQ-!s6$!#_04Q!u<;<p!&F/-!sY&!s;'!sn%;w!s\1!#E46!#^22!s;'!#E47:!vs=!#^+0!s^&!s;'!#E47!#]7'=4O2S=5!sy0!#E4':!#9~3!sd,!#E44!#F}+Q=4!#E46;!#9l0=5Q2OQ=4!#9d0!#F|1=6eQ=6!#E4+=!ta5!#EL'!#E44!1A3+!vf,!#^,'=7!#E46>!ts1!#5T%7!#5T$=7!t{2!#F-0=8eQ=8!#E4+@!t{5!#EL'!#E44A!t{1!#^,0=9!#E46A!t{8!&H@%=9!t{2!#F-0=:eQ=:!#E4%^!tv1!#EG$!#E41_!tl,!#^7,=;!#E43_!tb6;!tb&;!tb0!#E|,=<eQ=<!#E4+!#^=&!#E42G!#E47!#Eb&!#E4-!#^,'==!#E46!sE%!#E41==!tv&=!#E46!#F-'=>eQ=>!#E4+I!xW5!#EL'!#E44J!xW1!#^,0=?!#E46J!xW8?!t{&?!xW2!#F-0=@eQ=@!#E4+L!t{4!#EL+!#E44M!t{0!#^,1=A!#E46M!t{8A!t{&A!t{1!#F-1=BeQ=B!#_#G!$s;6!#_378^f1Q:F!#_-[;Q!s@<S!$inQ8O6!$iE:;K!#_}A|!&nN/S=C!#E>$!$j^[;RQ=C!$iXZw!#F+E!#F2&4Q1~f5Q1~f6Q1lQ;NQ1\f3f!$Qs%!xz$1~!s@$UQ1\f4!$ig$!$i\Dw!#FR7!#Dt-VO!%@\+p!'|J&S=DO!$wT+20Q!s6$!#FZ-VO!$fS%1p+05QQ=D!s?,fgO!,#{$!#`KI!%YU,!sj%OO!$lO%!s6-!tr/L!$84$!sD,O2!%OR$!2yn$p!,gS$!sC/!&Hf$!t?$!#G@~!#G@~!#G@&!$8[N!vy4!$RI$CQ<A!s6,O2S=E!x;%b!v^+B!sF/!v^'Q9GQ<@!sp-=E!%QW%b4NI0'!tn$bi3c5SEPi!vi%ci3d!s5$b!s5$di3e!s5$!&N2$ei3f!s5$!#La$fi3g!s5$w!s5$gi3h!s5$!yS%hi3i!s5$!yP%ii3j3NI!%j{$ji3k3IO!tQ%ki3l2NZpB013lf0O1i3m1si3n1en200113m00021113n1113H!s\$m!$Y;+!%BN&!s3,hQ;W!{Y'!+C{%4e!#J<$Q!$p4'O2g06P\!s4'6O7Q7We!++Y&!s$,g06R2!++Z/!+DR+!,e~%p!'^a'p!+Dfbp!u%&5>!#I=$4Y!u6$!+D%'N!+<Z+!$2F%4of!sO$!u@$[!10h&4\f!$9V$O3Q1{f!$\C'!s7$!$1u@^f3p!'5o0!$m1$!1$}/5Fp+05Ep+05D!%JT$p+03!'xe$5B!,Lh$5=!v,+3p+05!sB$1p+05!u#$op+04np!,1i&lp!vK0]!&pU%b!u0,!t0%!1%'+4a!$mZ3f5!s>$O3!1,k&4ap!$;l%=FO!1${%!s:-G!y;%cQ1!1$~I4bf7!sX$O3S=H!1$v;4d!ti,=HO3S=I!1$v/!xa%`Q1VQ=I!1$vE4:!#?}&pB112!17m%!uf-!18E'f6p!vT'aO5!#8`$g01]QS=J!u/%1O2S=Ki3o3LOKpB113oi3p5TSAFE!s5$p!t2$7i3q4ROOM!s:$qi3r3HBS!s3$ri3s3T!sT&si3t3L!s3&tf0Q4oQ!&xg$!,f@$!zP+[!s=&\!zQ$!s3&]!s8'!zRA]!sU&^!zS-<5!zS4!zN%p+05C!zS,<!zS%!0pK%!zN%;!zNT!}s$\!zS&a!u1,!t0%!zS-`!u23_!u2&`!zT-!zE$_O2S=L!zT+!s:'!#8+%!zQMa!t/&bO3S=M!zR=c!zR-MO3S=N!zR1c!t|%1VQ=N!zRG9!zR8!ue-!1?r+!s9%!}-&5Q8fQ=Kf0n010!s#%pB013!&\$$!1;~$!+lR$q!s+$r!s+$s!s+$t!#5I$Q3Mf0!$Gh+!yX$!y|%]Q3Mf!$l}$4^!z$&Mf!$H<%_!s<'!z+A_Q3Mf3!sY%`!z0/:!z04Gp!#5b'!z0,>O2S=O!zE&!z3$>p!#5e&4p!#5eR^!z3&c!u8,!t3%4S=P!z6,b!u<3aQ3Mf!%jg%b!z:-!~z&2S=Q!z:+!s:,R!z=%d!z=McQ3Mf7!t6%dO3S=S!zA=e!zA-SO3S=T!zA1e!u/%1VQ=T!zAG;!zA8!up2!zE-Mf6!s=%!+ZD%5Q4rp-0!sH0!uA'!sM$O5p-0f0i3u1P!z?$uf0Q1~g06SJS=U!s\%!sU-4g06TiS=Vp-0!vG&=Vg06VCS=W!sN-2S=X!#7\-7!v7&=VQ=X!+fq$cO5Q48Q48i3v2bsn01134000301001013vO2S=Yg06Wd!sl'!u//O6Q=YQ1~Q!tu/!#?V$O4Q!tp1Q!tk%!sD&2S=Z!tk/8!tk-Z!tk%d!tk'!te6!#KM&Jp!$N}&f0!tS0!#A5$!+aa%~!sU0!'JB$1\!s5,!&ns%!zH'C!s@-20O3g06YGS=[!t+,i!#Tp'!t,1!u;&1>Q=VO1g06Z`S=\p!#Br'O2S=]O3O1S=^!tR&^!tK+F!s^'!vQ&!s4'=]O3Q4c!s3$!t[$\:S=_!t91Q!t4%!#D,$!{~$!1c+$B!y_%]\f0O1!t{-1Q14O1Q=J!%6L$!v+%!sJ$!t\,4f!tW&4fg06_8S=`!sT$3Q4gO3g01QO!tS&4fQ=`f1!sB$20!#Q9&O2O2S=ai3w2s!&nR$w!s?,!y39!u6'S=!|b/f<!y3-!+nk%h!y3Kj!#?s$c!tI%!$3b$=c!xm,j!xm<k!xm&Q!xh/l!xhH!wU&!#=q$O2S=d!xc%e!w1&e!xcEd!xc/Q!x^:!#7h$!x^0=a!w1I!sa'S=f!w1/?!w1-f!w1%k!w1?!$W'<R!xn%!276%=h!$W'1=gO1S=!276-=!276-=k!$TD8=hQ=j!$W'J=gQ=i!$T`%=!26p2!$W'9MO4Q=k!$W$DmQ3MfA!#7n$n!$Tp,=lQ;!3sl$!u\$lO1S=mQ;HO2S=!+e?9=lQ=m!tu'mO2Q;GQ;H!s7&;HO2O<f=O4Q=n!$Vb1!$Uf>V!wE%!%%N/=!#t+$!#tu-oO2S=p!sK0p!sK/!ut952Q3MfF!%/8$!%qK,S=q!sq0qO!#uh-!#r]2!s;+!#uh7!$xh+!#<m'!#uh/!26l1!s;+O!$VD6!26a:!#uw69O!#uw5!#rt%!$V>3!'8R&!#v-7!23w-!s6$!#v-4!23}?!$9b+!sY&!s;'!uZ3!s>$=!uZ:!#vE6>!t#2!s;'!#vE7@!wP=:p!$Qk-!s^&!s;'!#vE7!23X:!%;s4!&BzkQ!&KwX!tV'~Q8X!&Kt;!#dl$=Jp!#s-%4kO2!s5,fGO!%t_~!%t_Ei3x3_H!#Lk$xi3y2_H!s2$yi3z2LA!s2$z!&<E$n2011000010121!#MK+2g!sF'1!sF%0!sF/2!#Mk&!#MqGi3{2!&>%%{f0O1n0113H010201!#_`$+!3#c,4@p+021p!2+H%27!$/T$!sL%7!#3p'!#=E$ZO!#_V$`Pp+04[g06b1S=r!sJ&;E!#i#$;E!1f9&47O3S=sp+048g06bLp!#VN&9f0Q!s?&O5O4g01^oQ4jQ!4#l%!26r$=tg01iYS=!&3j&O2!#_5%[O3g06clp!#T|$kp!#^x+2S=v!#;K'4jQ=tQ=!&+r&O2!t2$GQ=vO2!s3&1Q30O1g06e!tl$\!sB&!u^$fgg06hMS=w!'p91!sv%3S=xQ1Bg06in!%@F%!w=$mS=y!sH&!#@N'g06kJS=zQ=xQ!sD+S={!#@<%{!#D^&!tH&li!#9\$,2AFp,3HFWp,6TRFBLKp,3FLPp+05C!{i$p!#P^&!#Wp'!#ZQ%p!'x1%5?!~s$p+05!$&\$p!#XzM!#co+`!#Ps%!#b^%2!v{0!$z7$!wO%!sG'p!'1e&Xp!-4E%!-UA$Vp!'yw%!-65$Hp!00i%!-n<%p!-5%&Jf1Q!ys+=zQ!wL+!1bC$!#d7+!vn%]O3S=|!vn&|!vn,!3'b$!s_/6!v[$!ya&^p!334%!-7u$=p!1ni/7p!3:m%4CQ!1b-3!#@>2]!tn2!#]|1!}-$O2f2g06nFQ=|O1Q!4Aq'Q1Cg01`K!vt0!1Q`$=Lf0!#X&4!t9%`!#X,-4g06ng!yO-!#f_-!#Us$!#]4$p!#ec0!y]'!#_Z$!#fm^cp!z<'Np!-R}%3!xq$9f2!#fo-;cQ=FO3Q=GO2f1!#W4/;bO3O1Q;cg070C!sU-f1!3j$4!#ZW/!#ZJn!#Z1A!wC%b!#Z4-=QO3Q!#YnW!ss%d!#Yq,}!#YqH}O3S=~!#Yq;~!#Yq:p+028!#9g$i3|3Hc'pB013!'jo$5OUi3}2L!'^R$}i3~2k!sF%~i403Σ!s3$40p!,=G%!36x%p+01Sp+0!,3,$Kp+01Gp+01C!->\4!vR$g07!#l4,7O2S>!sy$c!-Nq&p+01of4fH!-<`,!#5H%Q!-<`1_!#5@&!t_$5?!-<`%!tgT!-<r$bQ56g0734Q>0O1!-<w%c!-<w2oO5ep$1Ji413FORpB2141i423C!&aq$42i434LED!s4%3i443LA!s3%4i454SINV!s4$5i462ZS!vt$6i475z!,D^&47!#>t'0!#>T+!#P-$!wr$gi483z!,D}$48!#?I1!sS693z!,ED$49!sSE:3z!,Ec$4:!sS=i4;4ART1!u@$;i4<3NO!u[%<i4=2S!v7%=i4>4Hc1!yQ%>i4?3FR!t&%?i4@4STK!s4%@!ug2!#A]3i4A3MI!sS%A!#B2Bi4B3WM!sS%B!sSEC3MU!sS%C!sSCp+01@f0O!,XN$!#CC?!1VV'T!w9C!s+$U!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLHe!sLC!sF'1!#3y,!s/%!sl-h!sl?213ni4D3Hc!|\%Di4E2!s2&EO8i4F2W'!~v$Fi4G1W!s1$Gi4H3RMd!s3$HpB212!&Hq$qi4I2C!#3Z$!&0;$!#LV%!tQ+!tw8!#M<$3o!uECi4J2DW!tj$J!uK7!sR'213Li4K3Blh!sS$Ki4L2B!#7\$L!tYA2gi4M2Bb!sR$M!sREN2B!t2%N!t_?!sR%O2B!u_$4O!sREP2Bw!sR$P!sREQ2B!w,$4Q!sRER4Bim!y-$4R!sT=i4S4BEL!xg%Si4T4G_LO!s4$Ti4U2R!vj%Ui4V2R!vJ%!#5<'!#6V:i4W2R!vJ%W!sREX2R!vJ%X!sREY2R!vJ%Y!sREZ2R!vJ%Z!sR?2!sR$[3LAY!uk$[!se$!,jQ$8!#Bp$0fkfjO8i4\3ESP!sL$\i4]3sp_!s3$]i4^3R!s@&^i4_6DEPT!+sA$4_i4`4LIBm!tY$`i4a3F!vr&ai4b3ZSH!s3$bi4c4FRM!u5$4ci4d2LV!s2$di4e3SP!s?%ei4f2AL!s2$fi4g3TOP!s3$gi4h3LO!|A%hi4i3ST!sY%ii4j3MI!s3%ji4k4AR!sA&k!0:1;<i4l6de_arti4m5de_mii4n6de_stki4o6de_lowi4p6de_topi4q7de_al16i4r!sO$p0i4s7de_livei4t8de_framei4u6de_zshi4v9!s<'si4w!s}$ibn6!wo&!s,&<114l14m14n14o14p14q14r14s14t14u14v14wi4x4ENV!{2%xi4y5G_SP!v~%yi4z4G_A!{%%z!~ME{4G_A!{'%{!|{E|4G_A!{,%|!sTE}4G_A!{/%}!sTE~4G_A!{1%~!sTD505G_SLOpB0150!sUE15G_LO!zO$51!|7Cp!|&/B0126i521T!sc$2!4Gr1|f{!#J/%2dfz!4H%$K!4R4+!&^u'f!3hB,fVO2!4<7Jf[fZQ2efY!4H,1|f{!t=,sfr!sj8SQ2gfXfTfS!'dS%y!sj%iQ2j!4X^/^fWfV!#sl$k!s1+1`!s1&2fY!#P`F2^fYfXO2S>1!#PP8fZ!tA,>1O3S>2!4<,,ZfVQ1VQ>2!#PG6OHO3ei533FRM!wN$!+/U$qi543RA!xu%4i553AIN!s3$5i563MA!se$56i573SN!s3%7i583SYE!s3$8i593L!#<8$59i5:2H!s2%:i5;2W!s2%;i5<3WRP!s3$<i5=3HFL!s3$=!tT$ri5>3HF!sx%>i5?4!$:e$015?i5@3ON!to%@i5A3I!s3&Ai5B2I!s2%Bi5C3BE!sz%Ci5D4CRED!s4$Di5E5DEPT!~>$5Ei5F3ENV!s3$Fi5G4DOU!zX%Gi5H3TI!tF%Hi5I3D!v&&Ii5J2S!sL%JpB0146!~w2!#g74Y!#J~,Q!s29i5K3M!s}&Ki5L3FD!uE%Li5M2lo!s2$Mi5N5rest!wC%Ni5O3inp!s3$Oi5P5flush!s5$Pi5Q1d!s1$Qi5R1!v,%RpB013Gi5S2fc!s8$Si5T1F!s1$Ti5U2t!t^$5Ui5V2t5!s2$Vi5W2t4!s2$Wi5X2t!yF$5Xi5Y3s!255$5Yi5Z3s!&MP$5Zi5[2s9!s2$[i5\2s!~Y$5\i5]2s!~k$5]i5^2s!t<%^i5_2s!t<%_i5`2s!t<%`i5a2s!t<%ai5b2s!{-$5bi5c2a!sn%ci5d2a!sn%di5e2a!sn%ei5f2a!sn%fi5g2a!sn%gi5h2a!sn%!vI$2!-$D$!#fn$wi5i2s!u<%ii5j2t!sP%ji5k2t!ua%ki5l2!wI&l!sb$4i5m2g!wN%m!s8$9i5n2ra!s8$ni5o3PM!w6%oi5p2Σ!s2$pg074!,d@$O1eo").
Qed.
End THM.
