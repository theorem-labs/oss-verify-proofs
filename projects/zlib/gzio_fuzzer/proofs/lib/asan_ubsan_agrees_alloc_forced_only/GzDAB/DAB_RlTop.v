(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateOverlay RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout RT_iface D_defs D_kit Zlib_iface Zh_kit ZA_kit ZA_env Z_dimgA Z_defl_iface Z_trees_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_defs Z_slowA_kit2 Z_slowA_ledger Zg_defl_ifaceA Zg_slowA_ledger Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel DAA_RlModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfFe DAB_FbKit DAB_HfFbC DAB_RlDefs DAB_RlKit DAB_RlPro DAB_RlFillw
  DAB_RlFill DAB_RlScan DAB_RlMatch DAB_RlLit DAB_RlFe DAB_RlFbKit DAB_RlFbA DAB_RlTail DAB_RlFbC DAB_RlFbD DAB_RlEpi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DAB_RlTop () := KReplay.lz_vm "#%+II99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C!t9qRefDeflFastMCfw_rest_fill_windowI47Corelib4Init5Logic2eq00!s@29Datatypes4prod!sF/7Numbers7BinNums1Z!u=s6ZIface3arr!te=list!v^~tM7!v^&!t1q9!x|&Lz;!w^-C!w^77f_equalK!waA1C!zm}9ds!zh$us!t3~>ds_pending_buf!t8~C!t81_size!uO~!uO/out!t8~:!t8,!t4~7ds_wrap!z/~9ds_gzhead!vL~:!t3$index!uA~9ds_metho!uA~e=ds_last_flush!uD~9ds_w!|?~!|?$!t3%bits!t3~!t3%mask!~Y~>ds!#8%%!vR~!vR$<ds_hash!t6~!t61!we~!t60!wh~!|H'!vV%hif!#7B~?ds_match_length!uJ~=ds_prev!t>%!t7~B!uJ+availabl!#<6~>!uM'!v_~!v_%C!uN$x_chain!t=~!t=&A!t=&lazy!wz~!wz%8ds_level!t2~;ds_strategy!{N~=ds_good!vR~!vR%=ds_nice!t7~!t7%?ds_dyn_ltree_fc!t9~!t91dl!t9~!t9'd!uL~!uL2d!uL~!uL&=ds_bl_!uJ~!uJ&!t7/!uH~!uH%l!#5O$ode!t7~=ds_d!t7~!t7+>!vY%!t8~!t8';!t8%coun!#?+~7ds_he!#N:~!u@$heap_len!t5~!t5+ma!#N=~8ds_dep!#=V~!y|$lit_buf!#HL~!#<G&ym_nex!#VF~:!t5&en!#T-~:ds_opt!y~~!#3r&static!t7~!uE'matche!#Qm~9ds_bi!#^_~!#4{&i_vali!xo~e8cs_inpu!#6/~7!#Ea$m!xg~:cs_out_rev!t4~<cs!#M|$!#az~!t6&tota!t6~!t6$6cs_msg!u@~<cs_data_typ!#7;o2AS8ShapeAlg4TSe!vEqB8RT_iface3rts!#t3q!#o@,68trip_inv00C56Stdlib6ZArith6BinInt1Z2leK!#rQ>2!sD=8positive01!sKG3!xx~<ds_lookahead!ub<3add!#6S~!#48$start!v/G2!#rl73no!z,p5GzDAB9DAB_RlKit3RKB!t-u:!t-%Defs7RB_HEAD!t3tA;DAA_RlModel6rdist2!t3~!t3+1!wU~t4RKB9!wV~fs6RB_FBAI45stdpp9bitvector;definitions2bv00!~g>N02C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!#5'n3Lib5Fcsr05fcsr0!$$R=6option00I!tz:?!s<23Run6config!$#Jp!xU35RINVB!#9=y4ASTA!uiK>!wu$!sE+=machin!$-#w3Lib6MState2MS!{K~fs5rleRBC!{J@7Z_to_b!#CJpB6D_defs4TP_A!#9p;6shiftr!tHpP6Z_drep5dl_As!v|~fs:RB_MATCH_TC!~8x3fcvK!~4C!#8;o6Common8PropExec7seg_rom!{ftImageA5bsegs!$6U73and!$4OqB:Zlib!~{%7za_same!#E>oB6ZA_env5denvA!#90?Z!#D#q!#5M+:rt_pres_fp!t0z7rt_live!t,z9rt_fram!#VNqB<Z_defl!t3%6slow_W!}nurame5wmono!t&s4Step8rw_cell!#50u!#B\,FRR!#=+pA7ZG_drep3DS!#6'o1B7Z_dimgA3haI!#9@w4dl_S!v+y=zs_call!xAu!t2,4dout!#5=oP:Z_!|M$kit3Box!#EQ35Peano2le00C!#:];!$#Eu!y|,din!~9tRzCPS2rzC!#9%v7de!#6R$4!#Ab%5Lists4List2In!vEy7dchunks!uHx6de_low!#Vu<sub!#98y6rt_sp0!#:>zSTACK_WIN!#7&~8RINVB_AM!#:Aymun!$'Yq!#`O,ART!v:~t;WINVRB_refl!t6~t6!t6%!t1zIface;ZA_HR_!yi$!|9<>pow_pos_nonneg!#c<=t!#EI?1!}C=p!$X+94True!#dW=:pow!te'!#4i&9micromega9SatDivModCZ_mod!sP&!u>C6moduloK!t_72eq01!#X9;:comparison!u'>7!sL%e!$Uq<list01I!uH5:ZM!s1';!s|%!y#$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!$\?<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#Q;-!sF81!t@A=!t@0C!zI<4fin!#my=mu!$7#~8ds_ins_!$-k~>!$I&'star!#xpq!$f1%7arr_ge!#yu~9!$S`'!t3~!$6l%d!t1~7!$LC%!#s376eq_indC:!#>YyTop4RLEG8KQ_close!#>`t;!t8%Match:rleB_!#q&$!uI~!uI$2KQ!uC~!uC02!#<mA!#7>6!#<m:2!#7GC5Psatz06!sOK!tl=3nat!sEC1!u2N1!taK4!#:G=3Pol!#:EJ!#<tF5!sJF!#<JE5!t`I5!spE7!~H88!~H%_r!#M<r4Exec8evt_done!#Dx<div_mo!#;@=div!sC<=mod_pos_boundK!#FSF2K!#Ht<1!u{s9LiaTuning9zify!v%$!y-F7!#Jh75False!#yF~it?!#S;$of_!#Nxz!#4y-4ERH!t1}Fillw4ER!$%>v!u<0KD1B!#9N~4RLEG4RKMB".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** ** The image-free lemmas (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_RlTop.v), B-suffixed *)

Lemma SNE_rl_fillB : forall X fl, ds_sym_next (fst (rl_fill X fl)) = ds_sym_next X /\ ds_sym_end (fst (rl_fill X fl)) = ds_sym_end X.
Proof.
  intros X fl. unfold rl_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <=? _); [| split; reflexivity].
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; decompose [and] K; split; assumption.
Qed.

Lemma W_rl_fillB : forall X fl, za_W (fst (rl_fill X fl)) = za_W X /\ ds_match_available (fst (rl_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold rl_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ <=? _); [| split; reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; (split; [unfold za_W; rewrite K8, K14; lia| exact K14]).
Qed.

Lemma AI_rl_fillB : forall X fl, (ds_lookahead X <= MAX_MATCH -> fw_wf 32768 32768 X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (rl_fill X fl))).
Proof.
  intros X fl FW A0. unfold rl_fill. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) ltac:(unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *; lia)) as F.
  cbv zeta in F. destruct F as (HW' & _). pose proof (wf_ai _ _ _ HW') as AI.
  cbv zeta. destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; lia.
Qed.

Lemma W_tlit1RB : forall X, za_W (tlit1 X) = za_W X.
Proof.
  intros X. assert (E : ds_sym_next (tlit1 X) = ds_sym_next X + 3) by reflexivity.
  rewrite (za_W_sym3 X _ E).
  assert (E2 : ds_lookahead (tlit1 X) = ds_lookahead X - 1) by reflexivity.
  assert (E3 : cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X)) by reflexivity.
  assert (E4 : ds_match_available (tlit1 X) = ds_match_available X) by reflexivity.
  rewrite E2, E3, E4. lia.
Qed.
Lemma AI_tlit1RB : forall X, cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X). Proof. reflexivity. Qed.
Lemma MA_tlit1RB : forall X, ds_match_available (tlit1 X) = ds_match_available X. Proof. reflexivity. Qed.
Lemma LA_tlit1RB : forall X, ds_lookahead (tlit1 X) = ds_lookahead X - 1. Proof. reflexivity. Qed.

Lemma W_set_mlB : forall X v, za_W (set_match_length X v) = za_W X.
Proof. intros X v. apply za_W_same; reflexivity. Qed.
Lemma W_rl_scanB : forall X, za_W (rl_scan X) = za_W X.
Proof. intros X. rewrite (rl_scan_ml X) at 1. apply W_set_mlB. Qed.
Lemma AI_rl_scanB : forall X, cs_avail_in (ds_strm (rl_scan X)) = cs_avail_in (ds_strm X).
Proof. intros X. rewrite (rl_scan_ml X) at 1. reflexivity. Qed.
Lemma MA_rl_scanB : forall X, ds_match_available (rl_scan X) = ds_match_available X.
Proof. intros X. rewrite (rl_scan_ml X) at 1. reflexivity. Qed.

Lemma SN_rdB : forall Y, ds_sym_next (rdist2 (rdist1 Y)) = ds_sym_next Y + 3. Proof. reflexivity. Qed.
Lemma LA_rdB : forall Y, ds_lookahead (rdist2 (rdist1 Y)) = ds_lookahead Y - ds_match_length Y. Proof. reflexivity. Qed.
Lemma AI_rdB : forall Y, cs_avail_in (ds_strm (rdist2 (rdist1 Y))) = cs_avail_in (ds_strm Y). Proof. reflexivity. Qed.
Lemma MA_rdB : forall Y, ds_match_available (rdist2 (rdist1 Y)) = ds_match_available Y. Proof. reflexivity. Qed.
Lemma W_rdB : forall Y, za_W (rdist2 (rdist1 Y)) = za_W Y + 1 - ds_match_length Y.
Proof. intros Y. rewrite (za_W_sym3 Y _ (SN_rdB Y)), LA_rdB, AI_rdB, MA_rdB. lia. Qed.

Lemma rwrapB_SF : forall s s', SF s' = SF s -> ds_wrap s' = ds_wrap s.
Proof. intros s s' E. unfold SF in E. congruence. Qed.

Lemma rwrapB_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof. intros X last. pose proof (RefDeflSafeLF.PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & Ew) & _). exact Ew. Qed.

Lemma rwrapB_fill_window : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. ltac2:(KReplay.run1z (kr_t_DAB_RlTop ()) [] "##[Cp%1p%2p'2g0000g001[f0O1g003Jg003dS10Q!s%dg004DS11g004bS12O2S13Q11O2S14!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!u^V!s%C1!t&&H!s-&I!s-&J!s-&K!s-&LQ!vB%M!s-&N!s-&O!s-&P!s-&Q!s-&R!s^&S!s-&T!s-&U!sF&V!s-&W!s>&X!s-&Y!s>&Z!s6&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&bO2S1c!ue42g006;S1dQ11O!sO$e!sW&f!s-&g!s-&h!s-&iO2S1jg006[S1kg008>S1lf0O1O1Q1k!s/$3g009bS1mQ!y:$!s+$0Q!yN$Q11f0f0i201pn2001120000!s+%000i211tpB0121g00:?S1n!s_'nQ!z@$!s/$4!s/'3!s/'1!uC%:_S1oQ1lf1O1!|3$<DS1p!s7+O4g00=nS1q!s91?]S1r!s91AGS1s!s91BmS1t!s9-S1uQ!tnOQ1of!vE$p!sh$4Q1q!s/'r!s/'s!s/'t!s/%S1vQ1mQ18!vd$8!vg$!vs&f0f1!vb7!v]%!tD$!sP%ug00DPS1w!u20x!sH-vQ1w!t>'y!t>$9!t;$9!t>$8!sJ$8!t>F!sP%xg00F5S1z!t>0{!sH-yQ1z!t>'|!t>$:!t;$:!t>$9!sJ$9!t>F!sP%{g00G[S1}!t>0~!sH-|Q1}!t>&20!t>$;!t;$;!t>$:!sJ$:!t>F!sP%~g00I@S21!t>/22!sH,20Q21!t>'3!t>$<!t;$<!t>$;!sl$;!t>F!sP$22g00JiS24!t>05!sH-3Q24!t>'6!t>$=!t;$=!t>$<!t>$<!t>F!sP$25g00LNS27!t>08!sH-6Q27!t>'9!t>$>!t;$>!t>$=!t>$=!t>F!sP$28g00N3S2:!t>0;!sH-9Q2:!t>'<!t>$?!t;$?!t>$>!t>$>!t>F!sP$2;g00OXS2=!t>0>!sH-<Q2=!t>'?!t>$@!t;$@!t>$?!t>$?!t>F!sP$2>g00QBS2@!t>0A!sH-?Q2@!t>'B!t>$A!t;$A!t>$@!t>$@!t>F!sP$2Ag00RjS2C!t>0D!sH-BQ2C!t>'E!t>$B!t;$B!t>$A!t>$A!t>F!sP$2Dg00TRS2F!t>0G!sH-EQ2F!t>'H!t>$C!t;$C!t>$B!t>$B!t>F!sP$2Gg00V:S2I!t>0J!sH-HQ2I!t>'K!t>$D!t;$D!t>$C!t>$C!t>F!sP$2Jg00WcS2L!t>0M!sH-KQ2L!t>'N!t>$E!t;$E!t>$D!t>$D!t>F!sP$2Mg00YNS2O!t>0P!sH-NQ2O!t>'Q!t>$F!t;$F!t>$E!t>$E!t>F!sP$2Pg00[7S2R!t>0S!sH-QQ2R!t>'T!t>$G!t;$!#Ba$F!t>$F!t>F!sP$2Sg00\eS2U!t>0V!sH-TQ2U!t>'W!t>$c!t;$!#@P$GQ1bQ1G!t>%11!t>$1!t>8!sP$!t$&a!tt$nQ1`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'YQ1!#89$X!s8'W!s/'V!sA'U!s/'T!sA'S!s/'R!s/'Q!sJ'P!s/'O!s/'N!s/'M!s/'L!s/'K!se'J!s/'I!s/'H!s/'1Q11g00^OS2X!w%+g00`>S2Y!w:-g00akS2Z!s91cOS2[!s91e6S2\!s91f_S2]!s91hHS2^!s91j3S2_!s91k^S2`!s91mIS2a!s91o4S2b!s9010]S2c!s912FS2d!s913oS2e!s915XS2f!s917BS2g!s918iS2h!s91:LS2i!s91<3S2j!s91=ZS2k!s91?>S2l!s91@hS2m!s91BOS2n!s91D5S2o!s91E[S2!#F?01GDS2!#F?01HjS2!#F?01JOS2!#F?-O4S2t!y6$!{|%W!s2$!{|~!{|~!{|[Q2Xf1O1Q2Y!v4$4Q2Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/'f!s/'g!s/'h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'!#Jo&2!#Jo&2!#Jo&2!#Jo%O4S2uQ1mQ1jQ1c!s+$0!s/$iQ1c!#6H%0!#6H=!sP$!yV&h!vq'g!s/'f!s/'e!s/'2Q!#Pc%g01L6S2vg01MZS2!#KJ+S2x!sD$O=S2yQ2xO!zu%PcS2z!s5,RKS2{!s5,T3S2|!s5,UUS2}!s5&O4!tw-u!twUQ2vQ2!#Lt$1Q2y!s2+O4Q2z!s40{!s40|!s40}!s4-O4f0O6!s$Gi221RpB2122i231s!w?$3o").
Qed.

Lemma rwrapB_rl_fill : forall X flush, ds_wrap (fst (rl_fill X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold rl_fill. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [|reflexivity]. cbv zeta.
  destruct (_ && _); [|destruct (_ =? 0)]; cbn [fst]; apply rwrapB_fill_window.
Qed.

Lemma rwrapB_rbody : forall X flush, ds_wrap (fst (deflate_rle_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite <- (rwrapB_rl_fill X flush). rewrite rle_body_eq.
  destruct (snd (rl_fill X flush)); cbn [fst]; [reflexivity|]. set (X1 := fst (rl_fill X flush)). clearbody X1.
  rewrite st_bflush_fst.
  assert (E7 : ds_wrap (fst (rl_tally (rl_scan X1))) = ds_wrap X1)
    by (rewrite (rwrapB_SF _ _ (SF_rl_tally (rl_scan X1))); exact (rwrapB_SF _ _ (SF_rl_scan X1))).
  destruct (snd (rl_tally (rl_scan X1))); [rewrite rwrapB_fbo|]; exact E7.
Qed.

Lemma rwrapB_break_rng : forall ws hs X flush, (ds_lookahead X <= MAX_MATCH -> fw_wf ws hs X) ->
  snd (deflate_rle_body X flush) = LBreak -> 0 <= ds_wrap X <= 2.
Proof.
  intros ws hs X flush FW B. destruct (Z.leb_spec (ds_lookahead X) MAX_MATCH) as [E|NE]; [exact (wf_wrap _ _ _ (FW E))|].
  exfalso. revert B. rewrite rle_body_eq. unfold rl_fill.
  replace (ds_lookahead X <=? MAX_MATCH) with false by (symmetry; apply Z.leb_gt; exact NE).
  cbn [fst snd]. destruct (snd (rl_tally (rl_scan X))).
  - rewrite hf_bflush_true. cbn [snd]. destruct (_ =? 0); discriminate.
  - unfold st_bflush. cbn [snd]. discriminate.
Qed.

(** zlib 1.4's FLUSH_BLOCK(s, 1) answer with wrap <> 0: the model's ([DAB_HfFbC.fin_codeB], as DAB_HfTop.hfin_codeB_wrap) *)
Lemma rfin_codeB_wrap : forall Y, 0 < ds_wrap Y <= 2 -> fin_codeB Y = if cs_avail_out (ds_strm Y) =? 0 then 2 else 3.
Proof.
  intros Y W. unfold fin_codeB. destruct (cs_avail_out (ds_strm Y) =? 0); [|reflexivity].
  replace (ds_wrap Y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite orb_true_r. reflexivity.
Qed.

Section RLEG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (j0 : list byte) (BUD BW FO : Z).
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

Local Notation RI := (RINVB RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKB' := (RKB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKB9' := (RKB9 RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKS' := (RKS RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBret' := (RKBret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBk' := (RKBk RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKBt' := (RKBt RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation RKDB' := (RKDB RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0).
Local Notation ROOM s := (Box (le (OUT s) (length rest0))).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac rinvb_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (RINVB_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 SPH ONO _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVRB_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation ROW W SINV :=
  (RINVB_of_WINVRB RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

(** the match site [RB_MATCH_T], a3 = match_length (the scan's exit with a run of 3 or more) *)
Definition RKMB (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (c : config),
    RI Σc k X m zp1 zp2 zp3 zresv ->
    ASTA RT Σc PMc (eq (MS (rleRB L sp_ x1 gp (wz TP_A) x5 x10 x11 x12 (wz (ds_match_length X)) x14 x15 x16 x17
                              (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                        F (wz RB_MATCH_T) fc None m (seg_rom bsegs))) c ->
    rz bsegs c T.

(** the post "the continuation at this state" *)
Definition KQ (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz bsegs c T.

Lemma KQ_close : forall T Σc ms0 c, evt bsegs (KQ T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz bsegs c T.
Proof.
  intros T Σc ms0 c W Hc. walk_cps W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma RKB_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKB' T Σc k pc X) -> RKB' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold RKB.
  intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma RKB9_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKB9' T Σc k pc X) -> RKB9' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold RKB9.
  intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma RKBt_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> RKBt' T Σc k pc X) -> RKBt' T Σc k pc X.
Proof.
  intros T Σc k pc X H. unfold RKBt.
  intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.
Lemma RKDB_za : forall T Σc k X, (za_same RT Σ0 Σc k -> RKDB' T Σc k X) -> RKDB' T Σc k X.
Proof.
  intros T Σc k X H. unfold RKDB.
  intros x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc.
  exact (H (proj1 SINV) x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc).
Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flushR : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW BW k X -> 16383 <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + 16383 <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [lia| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

(** ** the stages: each walk piece closed at the continuation of each of its exits *)

Lemma stage_litR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> 1 <= ds_lookahead Y -> ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKB' T Σc k RB_HEAD (tlit1 Y)) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKB9' T Σc k RB_FBA (tlit1 Y)) ->
  RKB9' T Σc k RB_LIT Y.
Proof.
  intros T Σc k Y SV LA1 WS LBS KH KA.
  unfold RKB9. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV LA1 WS LBS).
  - intros NE. unfold ERHB. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KH NE y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros EQ. unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KA EQ y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

(** the match test with a run under 3: on to the literal *)
Lemma stage_mtestR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  0 <= ds_match_length Y < 3 -> RKB9' T Σc k RB_LIT Y -> RKB9' T Σc k RB_MATCH Y.
Proof.
  intros T Σc k Y ML KL.
  unfold RKB9. intros x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_mtest RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 ML).
  unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
  apply evt_done. intros c1 Hc1.
  exact (KL y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

Lemma stage_matchR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> 3 <= ds_match_length Y -> ds_match_length Y <= ds_lookahead Y -> ds_strstart Y + ds_match_length Y <= 65536 ->
  ds_w_size Y = 32768 -> ds_lit_bufsize Y = 16384 ->
  (ds_sym_next Y + 3 <> ds_sym_end Y -> RKB' T Σc k RB_HEAD (rdist2 (rdist1 Y))) ->
  (ds_sym_next Y + 3 = ds_sym_end Y -> RKB9' T Σc k RB_FBA (rdist2 (rdist1 Y))) ->
  RKMB T Σc k Y.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAB_RlTop ()) [] "#&>|p%1p%2p%3p%4p%5p'2p'3p'4g01W=g01XZp,2RTO1g004DS10g0000g01Z5S11f0O1g01[[S12g01\7S13g01\US14g01]:S15O1O1S16g00WcS17f1O1O2Q12Q17f2!se$]_S18f2!s>&g01_GS19g01_dS1:f3O1Q17f3!sF%3g01aKS1;Q!s%Q!tV&<O1S1=O1S1>O1S1?O1S1@!sA%AO1S1BO1!s$'S1CO1S1D!s2%EO2g003JS1FQ!u|$JiS1Gf4O1Q13Q1DO1S1HO3Q!sE&1?>S1If5!sE&!sp$JO3g01b0S1K!sM%Q!u\$@hS1Lf6O1Q16O2g01BOS1Mf6O1O3!v>$bI!wJ$p,3Σ0p,3PMcp,1Lp,5flushp,3inpp,5rest0p,2lop,3sp_p,2gpp,2rap,2s0p,2s1p,2s2p,2s3p,2s4p,2s5p,2s6p,2s7p,2s8p,2s9p,3s10!s+$1p,2mep,2j0f:f9f8g01ciS1Ng01eNS1Og01g3S1Pf7!vW$NpB1000!uY+Q1Lf7!uT&Q1M!sL$3g01hX!uM~!uMQ;f:f9g01j9S1QQ1OQ1Pf8!uC/g01k]S1Rg01l@S1SQ1@O1S1TO1S1UQ!s%Fg01l^Q1SQ14!zM/VO1Q1UO2S1Wg01mJS1X!sS%nhQ1R!sV$=!sP%YO1!tY%S1Zg006;S1[Q1YO1S1\Q!s%&Ug01oJS1]g020?S1^!w#0!vyI!vtnOfNfMf5f4f3f2f1OOg021aS1_!te$fP!xb%Q1Fg023=S1`g024DS1ag025^S1b!u&%3sp_fE!xd$g027AS1cQ1Tg027gO2S1dfDfCfBfAQ!s>$Q17fNO1O2f@f?f>f=Q!sU'9A!|~$29ap,1L!}O&!#3+14!w`+eO1S1f!~h'g!#4'$6O2O2S1hf<!yI%OCf8!t-+;<O2S1ig02<dS1jf7O1g02>>S1kQ1UO1S1lf6g02>`S1mg02@DS1nO1O7O2f1O5f1Q!ww~!wwHQfPfOf7f6!w{%!ww$AaS1og02B<S1p!tm-fRfQO4Q!sB$C]S1q!xC%Rf8p,1LQ1!t2$p_g02E:S1r!w,4!v~$sO1S1t!#6q'2S1u!uS$O6!t#%EXS1vg02G:S1w!tK-O2S1xg02HY!s;2y!tD+J:!v_&!vQ3O4S1z!uk$f8!t6'K\S1{Q1n!s='3!s=%M8S1|Q1nf8Q1ug02NV!w[1!wBgj0O@S1}!vi'P7S1~g02QQS20!tI$p,1LfPO5Q1oQ!t\&g02RkS21!{-%g02TES22Q2!yJ$g01MZS23fPO1!x:'O7!t-'UiS24!s~+!v='Q!sU%!t3$g02WDS25g02XcS26g02Y=S27!#:u$O=S28!sU'1O2Q27Q1Y!sn'O2S29O2!tb$Y]S2:!t8-3inpO4O2!s$1g02[7S2;Q1nf4fTO3f0Q!y~1TfS!u3$Q!yy'Uf;!yy%!yB-Q1vQ1xQ!xn'Q!xP';!sD&!xK,;!xK$!vh&;Q1uQ!wC&Q1~Q!w9%!t,$fS!w9/;Q!w4'Q!w/+Q23fSO1!#;Z$f7!w&&Q!v}%;!v}3S!v}&Q25Q26!vU$0Q!vi%S!vi'!vY$Q!vT%;!vT?!v,/Vf<!v,L<!v,4<!v,/<!v,8!t,$fT!v,/<!v,:TO1!#5o$f8!v,1<!v,3T!v,=T!v,7<!v,=Q!yT%8fX!yT%!v6&Xf>!v6L?!v64?!v6/?!v68?!v6$W!v6/?!v6:WO1f>f=f<f;!v61?!v63W!v6=W!v67?!v6>!uf=@!uf4@!uf/@!uf8@!uf$X!uf/@!uf:XO1!#<k$f<!uf1@!uf3X!uf=X!uf7@!uf;!xt&<f\!xt%!uo9B!uo4C!uo/C!uo8C!uo$[!uo/C!uo:[O1fBfAf@f?!uo1C!uo3[!uo=[!uo7C!uo<!uF1D!uF/D!uF8D!uF$\!uF/D!uF:\O1!#B;$f@!uF1D!uF3\!uF=\!uF7D!uF9!x5&@f`!x5%!uO,F!uO/G!uO8G!uO$_!uO/G!uO:_O1fFfEfDfC!uO1G!uO3_!uO=_!uO7G!uO:!ta+H!u28H!u2$`!u2/H!u2:`O1fG!u4%!u21H!u23`!u2=`!u27H!u27!wY&Dfd!wY%!tj$J!u;8K!u;$c!u;/K!u;:cO1fJfIfHfG!u;1K!u;3c!u;=c!u;7K!u;8!tu/L!tu$d!tu/L!tu:dO1fK!tw%!tu1L!tu3d!tu=d!tu7L!tu5!w0&Hfh!w0%!t~'N!t~$f!t~/O!t~:gO1fNfMfLfK!t~1O!t~3g!t~=g!t~7O!t~6!t]+P!t]:hO1!#Om%L!t]1P!t]3h!t]=h!t]7P!t]3!v[&Lfl!ze-R!tf:jO1!#L\%N!tf1S!tf3k!tf=k!tf7S!tf4!t&+T!t&3l!t&=l!t&7T!t&1!uh&Pfp!uh$!t3%V!t33n!t3=o!t37W!t32!s`8p!s`7X!s`/!tk&Tft!tk%!si4r!si7[!si/g02\P!#CS$vf\p!#CS,fMO7g003dQ10Q10O2S2<g02]mS2=Q2<f0g02^D!xg%O3Q!s;%1Q!#PR%fxO2O3!#YD$i201cpB1120g02_b!sG%wf]!t=0NO7Q12g02a>S2>g02a[!sO&O2g02c9O2!#E;$2g02d!#da$p,2AF!#Ty~!#Ty>p,3SPHp,3ONOfxfwfvf^f]f\f[fZfXOSQ1Zg02f?Q1zf_f0O3!#<X$f`f1O3g02g!uV&{f!vH+!vN'12m'!vO$1g02i6!#WX~!#WXDy!uS$_!uS+YOPg02j^S2?!t\1!tVzj0f_!tO/OJp,2LOQ12Q19!t<$g02lAO2!tC%!y6$miS2@!#\k&!#\\$2A!s6$4!s%'VO1S2!#hY%S2CO2S2Dg02nQS2Eg02nmS2FQ2AO2S2GQ12Q2FQ2CO2Q2EQ2Fg02oKS2HQ2A!s<$S2IO2!#ar%2J!s/'K!s^'!sl$Lg02ohS2Mg030DS2N!sc%f1O3pB0!xf$22HapB0122S2OQ2LQ2M!si'IO2S2P!y=+!sI$Qg030h!#HM&3Q1>O1S2RO2S2S!s^%!v1'!sl'R!s1'g031Y!s`&!sX%TO2S2U!zF/S2Vf2g0329S2Wg032SS2Xg0339!uK'O2Q2GeS2YO1Q2J!#3/$g033ZS2Zg034:S2[O1Q1[Q2[O1g034fS2\!sK%5DS2]Q10f2O2f1g035bS2^Q10O1O4g036@S2_!s5$g036^S2`g037BS2a!s;'7mS2bg038LS2cQ2cg038lS2dg039LS2eQ!sQ&Q2bQ!sG$Q!sB$:0S2f!tR%:[S2g!s1%;>S2h!u8$5O2S2iQ!s?+aS2j!s?$!#cQ1!#=X$!yV&kO2Q!sM&EO2S2lO3S2mO3g03<DS2nQ!t'&!zM&2S2o!u\$<kS2pO7Q1kQ2cO1Q!u+9Q!u#$!ta%Q2iQ!t_,BO1S2qO2O3Q2nQ2oO4Q2pO7O8g03=K!sr,dO2S2rg03=mf0f2Q!x?$>_S2sg03??S2tO2Q1FQ!s6%_f!w]$Q2tO3dg03@K!tG$Ff1O3O4S2ui234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!{B$6i274__x2!s4$7!yL%!~+%f0Q19Q2k!vc&vO2f1!#tw%9f1Q2qO2f2!|w'!{l$6!s+$7f0!#3x'lof5O3i287__arith!tQ$8i297__sat34!s7$9i2:!s7&2!s7$:i2;!s7&3!s7$;!sN%!#3n,!tO$!|a'fyQ11fzO1Q11f{!#<y%_p+01@!#AS$!}$$1:p+01MO!u=+!s8&NO1Q18!s0&O2g03@jS2wQ2AQ1G!s=+!}o+!sQ%O!sm%o!}y+AGS2xp+01P!#=}$EQ!s5+Q!#4K$!#5I/!#k@'2yO1S2zO1S2{O1S2|O2S2}!t>%!#vy%TRp+01QO1Q2>g00QBS2~!s8'13!{+&!#w2+0N3p+01R!sV$!u9&R!sQ3!u/+0V:S30p+01S!u/'!s5+!sY$?O1S31!#F~'!uz%7p+01T!vi+!s5'!}O'4Q!#y\$O1S32!sa0g03BkS3!tp$U!t?+!s5'!vH&31O2S34!s_20`>S35p+01V!s_+!s5'Q!vQ'!tp+Lp+01W!x[/!s8'!#w@$2wQ16Q1I!sM+!sf2Mp+01X!t7'!s5+!x:-!u^%<!u\%6O1S37O2S38!so%0!sr+f0O2S39Q2Ef0Q!yn/Z!tE4g03DUS3:!#5E$F2p+01[O1f1O3S3;!uj&;!tL$A!sc%!#@5&<1j!}5$<!tH&!t>+~!sj&!uU1!t1'GWp+01\!t1'<!t1&<!~T$!~<0!t#3!u9%\!t#;I!|i$]!t#'=!t#&=!t#F3!#y'&!|;/=!#80+!s$$!tC70hHp+01^!tC'>!tC&>!tC0i2=1i!tH$=!tH;!}E$3?!t7'S3@!t:5k^S3Ap+01_!t='B!t=&B!uZ5=g03J]S3C!t@$G!tt&!#6j'!#47%_!#47'_!z6%wQ2Af0O2O2i2>1zpB012>f?Q1!u^$YO6!se0^!se+^!se,Q1HO2S3DO2Q!tL&I!t9+0!|=3`!|=4`!|=0!tZ%O!#8|$>f7Q1J!tW+!sp1_!sp4_!}/2JO2S3!vF$g03K9p+01cp+01bQ1aQ!#{R-p+01Wp,2gpQ1dp+01Vp+01Up+01Tp+01S!#{O'!u9+p+01!#62$p+01Pp+01OQ1hp+01Np+0!~'%!td$KOCp+01JQ1iQ1jp+01IO1Q1lp+01HQ1mQ!#zQ$p+01Cg03Lc!#LZ,+0!tu'!$'HFQ1d!#HRkUp,3LOS!#Ld'LAYp,3BELp,2IOfZfYg03NLS3!ts$!vu%O2S3!z7$!yR$`p!vt$!vl6p!vZ6p!vW6p+0!xl%!yf$!s{$!t,$!tA$Ep+01DfXf!t1$!x1$^p+01[p+01ZQ!$+rHQ1WQ1XQ1ZQ!$'y,Q!#LX~!#LX/p+01\Q!ux$24O1!$']&f0OJQ2W!|L$7p+025!{Q%!$1t$7!sW&5O1O1!sG-3!sY'8p+026!sY/8!sY&6!sY%!sG+!sY+:p+027!sY/:!sY&7!sY%!sG+!sY+!}'&28!}'&S3H!sd,L!sd&8!sd$3H!s],Mp+029!t8/M!sR&9!t8%!sG+3Q2Wg004bS3IQ3Ap+02:!s^'!s8$!s^&:!t2%!sG+3g03P0!|S02=!|S~!|S>p!|SAuftQ!|N$2>!ts$!#3\$c!uN&;!#fM+!#jv&!#oo&!#uP&!#{o&fsf6Q2@!#@f+JQ!#Q|'3!#DY&FQ34!#Ql'3K!s/'L!#Q/%!#QW$31!#QW+!#QQ%3M!#QQ/34O2S3N!#QQ/3OQ2DQ2KQ2OQ2QQ2SQ2V!t^&2|O2S3P!t^,2|!t^+2}!t^,Q!s/'R!t^02|!t^5S!#S10}O2S3T!t^1U!v+'7O2S3V!v+-7!v+,8!tL,W!s/'X!v+17!tL5Y!v+18O2S3Z!tL1[f1Q2YO1S3\Q3Wf4!s3&]Q3Qf8!s3&^Q2Jf;!s3&_Q3Kp-!#M/$!s%&g03QYS3`Q2[g03R9S3ag03ReS3b!sD%SNS3c!s1%T7S3dQ!s%-g03TVS3e!#Df$fO1S3gO1S3hO1S3iO2S3jQ!sn$Q!si$Q3hO2S3k!s4'eO2S3lO3S3!#R1$U5S3nO2Q!t\$Q3aQ!tR'UaS3o!s1%V!#Uf$r!#RO&3pQ3jO3S3q!t81fO2Q!t&%rO3Q!s}$2ZQ2[O1O3O3!#V:&Q2\Q10!s+']Q10f3O2S3sf2Q!#V4'S3tf!sP+!s;%f4!sZ0!zi$uf4!sZ,O4O4Q!#Vg%Q2`!#T+8!#TC?ig03VkS3v!#U:%2BO2S3w!#T8%!#U0+`!#W69WRS3x!sB:X6!s?7f6O6!tcA3wQ2n!#U}%32O2S3y!#Up&!t`C!#W%GoQ2m!#Vq%!#W~$<O2!t/&S3z!t0a!#X&$6O2S3{Q2nQ!vi+S3|!t$g!$?84!s%Y4!s%:!sA>!s%$2{!#Ju1!s$jS3}O2S3~!#[O/S40!vR+!y|9!y_B!wI$2i!{4'!{qB!wv$!z%,O8!s$'Q2rQ2u!#[u$!#[i$!#[`$!#[X$!#[P$i2?4__x3!s4$?i2@4__x4!s4$@i2A4__p!#\0$A!#5q1!#>w$f0f3O3S41Q1of5Q12f4Q!#U_&2Q19f3Q2vO2!~b$4!s:%6f6!sD%3}f5!#OC'16!s3%2f5!sg&!#7t'!s+;!#\w'!s+$?!s+$@!s+$A!#[Q+7p+02I!#@@$!s2'!#]M,!#CO+I!x=$43fCfdp+01@p+02G!#>y$O:!#]f&B!#]D$40!s7$Bi2C!#]U%8!s7$Ci2D!s7&5!s7$D!#]l,:!#]x-!sD%i2E!sU&6!s7$Ei2F!s7&7!s7$F!s}'G!s=&!s_%G!tM%Q3JQ3LQ3MQ!#>:73PQ3RQ3SQ3UQ3VQ3XQ3YQ3[Q3\Q3WQ3]Q3QQ3^Q2JQ3_Q3K!xL1!s%$!#9b0!#94&!#:~$iO1S44O1O2S45!sG04!x\$6!s:'jQ3lO3O3!#9`&!s{3o!s+$pQ45O3!t71gO2S47Q3r!sc,!#:EC!#:#/3!#9y%5O2S48O4!#:W-f1!sY86!sY&6O2S49O4S4:f6!sJ&3uf6!#:doQ!#:_'1fO2S4;!#3H'<!#9$f!t$%sO2S4=Q4;O3Q2ng03XZS4>Q!#7C'2AO2S4?!#7Q&HO2O3S4@!#<:H!#8LF2FO2S4AQ2nQ4=!uX+B!t$C!#:ra!#<}$!vq+!t<D!#;-C!#7|a!uw%!#7|'S4C!#8#F2l!#8#5!#8'J!#7{$!#7s&H4__x!sF%Hi2I4__x!sN%IQ!~X5!#8+&4O3!#7p%!#7G$3D!#7c$2Ff7O2S4D!sD&4!#86$!|w$EQ12f7f8O2S4F!#8'%8!#8B'!s]$GQ1oQ!sc$f7!#_+2!s+G!#8J<H!s+$If!#SV&I!#Sr'I!#TW'!#8R28!#8R0HfBfZfk!#8T'F!#8Y-=!w,$!#8=$B!#7D$!#7r$!#8+,!#885!s+$E!s+$F!s\-!#7o~!#7o>!#J-'kQ3rO3S4I!#6_3!#6]E6Q48O4S4J!#6VE4Q49O4f3!#JX,4K!#6?boQ3v!#3Z+!}wD!#6Sm!#r5%2S4L!#He2VO2S4M!~E+N!tC`4;!#651O!#5k`~!su$L!su+P!su,!#4;E!#{1+!#45Z!#4,$!#3}A1f5O3S4QQ4QQ4EQ!#3K$3}!#=&$RQ12f5f6!#DP_!#3+,!~zA4HQ43fBfC!~l-!~g%!~=%!~g~!~gr!#BU:3kO3S4S!s=&47!#Uo$4TO3S4U!~rA!#UQ-!~K23uO4!#UI-S4V!#Adg!~KM!#?Fe!#>0,4C!{X[!wK041!#<'%4O2S4WQ4!#;\&!s6$XQ4W!{5S!#;/-!#:s/:!#:s0YfA!#:q&!z~%!zx%!#:g~!#:gv!{/5!#K/-4I!#JH5!#:gE7Q!#J<&!s=2!#J&$7O2S4ZO4O4f1Q!#:Td!#Im-;Q2yO1S4[O2S4\!#HBg!#;[$;!srhg!w$$\Q4=!#;%$!#J5K!#;=D!#:hD!#:;K!$6a'o!#<w%l!#:F3!#:H`i2J4__x!sF%JQ!zU8!#GX&6!$0o&f2f5!#Gd'8f7!#Gd,19f5!#GW$6O2S4]Q12f8f9O2Q4G!#H='7O2Q1E!#G?K!#;3C!s+$J!#G?N43Q4YfAfCfZ!#;E3!#G-~!#G-v!#G$5mO3S4^!#W;8jQ4T!#Vr5S4_!#;J<4V!#i[0!#3+f!#EJ1f!#EJ$`Q3{O3S4a!}DJ!#Qf\4`!t1'!sSAa!sS$>!v0${!#VI&JO2O3!}A'7!#<~o!uH:!#S[Dg03Y=S4bg03Yd!u1$?Q1SQ36O1O3S4cO!#Su-S4d!#>1c!~v&!#d;$1!~N$e!$<G$4W!#SC'16O2Q!$/L$Q42Q4X!sF&2Ef4Q!$8x$S4f!~P/S4g!#>]JL!#>]6L!#>]-f@fY!#>Z~!#>Z~!x2$_!#={73sf2Q4V!#QJ$!}N'!#=RltO2S4h!}9~!}9&h!}9IhQ4bQ!{#-!#F:+d!#F6f4fQ!z1MM!z17M!z10?f`!z1~!z1%g03ZGQ!$-8';O1Q3I!y0$!$=?2f2f!~^$i!$$$$4i!$=25i2K1!$UA$KfM!$-y+;!uE$0O6Q!%?f+L!sB/!up,!s5$O3S4jO1!$53K!$59~!$59L2:!%=V$p+02R!uh$!$5>,g03ZeS4kQ1n!$/r%Vp+02UO2!$=;2fF!$1V&!$/s>OCf7!$=D&NO2S4lQ1j!%CQ$lf5!$<]+S4mQ1]Q!%;@%!tF%!%;C&Q1`!tK4G!tK+!$1B=OCf8Q!t@%7!t@%6!t@,O2f0O5p+02N!#4~Xg03\C!t]%!$Zy%!yK'2RQ2FO3S4nO1!s9%!sM&19Q2wQ2Rg03\d!sa-S4oO2Q2T!$f4+g03]A!sH+Q2WQ2Xg03]h!$1d+RO2!#9u%2U!s:$T!s:$O2g03^Ng03^j!t10peQ4pf0Q2MQ2Lf5f0f1!$C^%KQ2LQ3Z!|&$Kf6Q2YO1Q3Wf3!sR&:!sR4T!sR%Q3_Q3Qf6!sN&@!sN32P!sz&A!sz%2Jf9!sR&E!sz4N!sR&F!tN&!#PC9!#PF@!s8&S!#Xd,!#ta%!#tc946Q4^!#tBK!#P]%!#Pm25!s628Q!#Ps$!#dr=!sW49!sU$3!s?4!s64]Q10f8O2!t/%!#;ME!s=8g03`NS4q!#<$U!#ri$!yj$rQ3vQ4A!#:H&6!#OMH4M!#G8+!#E@$4r!$1u&{!$_4$!#=-$eO2S4s!#EP+8!#E-C!uFW!#Hb&4[!#Hb$t!#>X+3?O2S4u!tN&S4v!uY/!#?\U4u!t&$!$,6+w!suat!#Jy,i!#Ji%x!t'+y!#U2d!tMAs!xm0!#U\M!wnW4x!vZ2zO6O8!#Uoj!s+$Ji2L4__x8!s4$LQ!#4/:4ng03a2S4{!#7T$!#J9%4!#8/'f8!#vA$!#7u&!sG&6f7O3Q!s\28f3!#Vg'8Q!#Jq$!#V7$!#VW$7!$Hj&f9Q2F!sD%3}!#w-$!#@2$9f7Q16O2f8!t+-!s+P!#VqI!s+$Lf0Q4!#D3,n!#AP$L!s502T!#D_0!s@&!#L1%nO1f?fbfdfep+01ep,2AL!#Dm%?!wz$!#Dm-Gi2M2z!$gp$M!#DI,F!s8-!#Dm$9!s8-!#E?-M!#CW,!$M?&aO!%Yg'!s5&O3O1ei2N2H1!s\$Ni2O2H!$2?$Oi2P1H!s1$P!t#-!#F@M!$JWG!%Pf%f1g03aOS4|!$|W~!$|WK!$MJ<!$|n$p+02W!#DZ+!#E5+UO1O1p+02=f7p+02<p+02;p+02:p+029!uf'p+027f2O^f0OJi2Q3Hc!#>X$Qi2R2!s2&R!#Eg/Q4mO3eO4i2S2W!sG%Si2T3zrv!s3$Ti2U3zr!$:m$Ui2V3zr!sM%Vi2W3zr!$:k$Wi2X2m!s?%Xi2Y3f!t<&Yi2Z2F!s2%Zi2[3u3!sX%[i2\3u3!$KG$\i2]3u29!s3$]i2^3u!#3o%^i2_3u!#4&%_i2`3u1!#4'$`i2a3u1!sM%ai2b3u1!sM%bi2c3u1!$<c$ci2d3u1!u7%di2e3u1!t]%ei2f3u1!t]%fi2g3u1!t]%gi2h2u!ss%hi2i2u!sK%ig03c;!#K%D!$Suo!wu&?p+02>O2S4}p+01d!y4,!$jf$4~OHei2j2NE!tz$jQ4j!#Me~!#Mes9!uH,Q!#Me2Q!#M`-Up+02T!#M`5E!#L;'!~z4Q1h!#Ma6QO2S50!#Ma951!#Ma1U!#Ma?!#O-=Q!%`W1!tA%!#Mb>L!$/#~!$/#7j!$/#,!$?,17O3!$?XAqQ4U!#Isb6Q4:!#Ia?4J!$/U0!#I%D4v!#B&C!#DgC!#D+f!#C8-zO!$+Y~0f4!#pr$!#A^%!$z{'f6Q19f!%h$%3Q4]Q4R!#A-+5!#A-$6!%7%0!#@qXf!$d',b!#@b0!s5$!#@_4b!#@_'bO1fVfX!#eR$Y!$,-~!#?'NQ!#>~~!#>~qV!#5x+!#6N+T!#>~&<!#>~$!#>y,p+028!#>~-6!#>~%!#I@$Q!s+$R!#6x/Q51O3eO!#<M$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$`!s+$!#b'$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$ig03d^!#=#~!#=#6!#<p'QQ4~OIei2k2E!vH%kOti2l3EDT!y}$li2m3ES!zD%mi2n3ESN!s3$ni2o3ESS!s3$oi2p3ELA!s3$pi2q3EML!s3$qi2r2W!#?d$ri2s3zq!#Bv$si2t3zq!#@e$ti2u3zq!#@e$ui2v3zq!sZ%!sS%1i2w3fc'!s3$wi2x2F!s2%xi2y3y!#Bp%yi2z3y!#Bp%zi2{3y!#Bp%{i2|3y!#4A%|i2}3y!#Bc%}i2~3y!#Bc%~i303y!#Bc$30i313y!#Bc$31i323y!#Bc$32i333y!#Bc$33i343y!#BV$34i352y!sf%5i362y!th$36g03fA!#BV~!#BV7!$xC$!|R%1`O1OHeOop+01AO6i373RsnpB2137i383Rsl!s3$8i394Rdf!z}$39i3:4Rl!s4&:i3;3Rp!{F$3;i3<3Rh!s3%<i3=3Rw!s3%=i3>3Rs!{[$3>!s+$7i3?5Rlazy!s5$?i3@3Rms!s3$@i3A3Rml!s3$Ai3B3Rh!s@%Bi3C3Rwm!s3$Ci3D3Rh!s3%Di3E3Ri!|T$3Ei3F5Rlook!s5$F!s+$8i3G4Rstr!s4$G!#5x?!#C+$Ai3H6ti_stri3I5ti_sli3J7ti_looki3K5ti_ihi3L5ti_hmi3M5ti_wmi3N!s8$si3O5ti_mli3P!s/$si3Q!sg$azyi3R!s{$ni3S!s/$ei3T!sg$bi3U!sg$bi3V5ti_pbi3W6ti_lfci3X6ti_dfcn1010!s#$1A113H13I13J13K13L13M13N13O13P13Q13R13S13T13U13V13W13X!}H$Pi3Y4G_LO!x\$Yi3Z3LO'!s3$Zi3[2W0!s2$[i3\2AM!s2$\i3]3LOW!s3$]i3^2LV!s2$^i3_3DIN!w%$_i3`5ROOMd!s5$`!vr$2n20!u'+2!s/&pB0!tV$a4OUT!sT%a!sTEb2ZS!sR$b!sREc2ST!sR$c!sR+1!sR;d2FR!sR$d!sREe3WM!{=%e!sSEf4PRE!u%%f!sTEg3ENV!sS$g!sSEh4SAME!sT$h!sT?!x^%i2H!}v%ii3j4SI!t6&j!st$0i3k5zresv!s;$ki3l3zp!#5@$li3m3zp!#5@$mi3n3z!$f{$3ni3o1!}A%oi3p2!#3#%pi3q1!}6%qi3r3x!#7A$3ri3s3x!#7A$3si3t3x!#7A$3ti3u3x!#7A$3ui3v3x!#7A$3vi3w3x!#7A$3wi3x3x!#7A%xi3y3x!#7A%yi3z3x!#74%zi3{3x!#Rq$3{i3|3x!#7A%|i3}2!$X;$3}i3~2!%FF$3~g03gd!#Mr'4ei402KApB0140i412KH!s2$1i423LB!x=$42i432W!s2%3i444SSML!s4$4i454MLL!sg%5i463ML!vk$46i472S!wA$47i481Y!s1$8i491k!s1$9i4:3Σ!vi$4:i4;1!{'$4;o").
Qed.

Lemma stage_scanR : forall (T : TSet) (Σc : rts RT) (k : Z) (Y : deflate_state),
  trip_inv Y -> ds_w_size Y = 32768 -> 3 <= ds_lookahead Y <= 65536 -> (0 < ds_strstart Y -> ds_strstart Y + 258 < 65536) ->
  (ds_match_length (rl_scan Y) < 3 -> RKB9' T Σc k RB_MATCH (rl_scan Y)) ->
  (3 <= ds_match_length (rl_scan Y) -> RKMB T Σc k (rl_scan Y)) ->
  RKS' T Σc k (set_match_length Y 0).
Proof.
  intros T Σc k Y TI WS LA SSB KL KM.
  unfold RKS. intros x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_scan RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m Y x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 TI WS LA SSB).
  - intros ML. unfold ERB9. intros y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KL ML y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros ML. unfold ERMB. intros y1 y5 y10 y11 y12 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KM ML y1 y5 y10 y11 y12 y14 y15 y16 y17 y26 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

Lemma stage_tailR : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> RKBt' T Σc k RB_FBC (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> RKBret' T Σc k 1 (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> RKDB' T Σc k (set_insert X1 0)) ->
  RKBk' T Σc k X1.
Proof.
  intros T Σc k X1 RSN KC KR KD.
  unfold RKBk. intros x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv c SINV Hc. rinvb_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (rleB_tail RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m X1 x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RSN ltac:(lia)).
  - intros F4. unfold ERBt. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KC F4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
  - intros F4 S0. unfold ERBe.
    intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KR F4 S0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1
             (ROW W1 SINV) Hc1).
  - intros F4 S1. unfold ERBd. intros y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KD F4 S1 y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv c1 (ROW W1 SINV) Hc1).
Qed.

(** ** the loop *)

Lemma rleB_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> fb_entry X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = 49149 -> 0 <= ds_lookahead X7 ->
  ledgerW BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retW BW FO k' (flush_block_only X7 0) -> RKBret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerW BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> RKB' T Σ' k' RB_HEAD (flush_block_only X7 0)) ->
  RKB9' T Σc k RB_FBA X7.
Proof.
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = 16383) by (rewrite SN; reflexivity).
  assert (WX : 16383 <= za_W X7) by (pose proof (ledgerW_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fbo; exact (ledgerW_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fbo X7 0)); exact (ledgerW_ma _ _ _ LED)).
  assert (EY : za_W (flush_block_only X7 0) + 16383 <= za_W X7) by (rewrite W_fbo, S3; lia).
  apply RKB9_za. intros SAME. destruct (cred_flushR Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (rleB_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
           T Σc k X7 FOK FE (g_lbs _ _ C) (g_ws _ _ C) (g_aout _ _ C) (room_OUT _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerW_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

(** after the tally (literal or match) of state Z2 into T7: back to the head, or the flush site *)
Lemma rle_after_tallyB : forall (T : TSet) (Σ' : rts RT) (k : Z) (Z2 T7 : deflate_state),
  SCFGg inp T7 -> ds_sym_next T7 = ds_sym_next Z2 + 3 -> ds_sym_end T7 = ds_sym_end Z2 -> ds_sym_end Z2 = 49149 ->
  0 <= ds_lookahead T7 -> ledgerW BW k T7 ->
  (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> flush_ok T7 0) ->
  (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> fb_entry T7 0) ->
  ROOM (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
  (forall Σ'' k', snd (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LCont ->
     ledgerW BW k' (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
     ds_sym_end (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) = 49149 ->
     RKB' T Σ'' k' RB_HEAD (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (forall Σ'' k' bs, snd (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)) = LRet bs ->
     retW BW FO k' (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2))) ->
     RKBret' T Σ'' k' (bs_code bs) (fst (st_bflush T7 (ds_sym_next Z2 + 3 =? ds_sym_end Z2)))) ->
  (ds_sym_next Z2 + 3 <> ds_sym_end Z2 -> RKB' T Σ' k RB_HEAD T7) /\ (ds_sym_next Z2 + 3 = ds_sym_end Z2 -> RKB9' T Σ' k RB_FBA T7).
Proof.
  intros T Σ' k Z2 T7 C7 SN7 SE7 SYE LA7 LED FOK FE RM KC KR. split.
  - intros NE. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
    rewrite st_bflush_false, hf_fst, hf_snd in KC.
    apply (KC Σ' k eq_refl); [exact LED| rewrite SE7; exact SYE].
  - intros EQ. replace (ds_sym_next Z2 + 3 =? ds_sym_end Z2) with true in RM, KC, KR by (symmetry; apply Z.eqb_eq; exact EQ).
    specialize (FOK EQ). specialize (FE EQ). rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
    apply (rleB_siteA T Σ' k T7 C7 FOK FE RM); [lia| exact LA7| exact LED| |].
    + intros Σ'' k' A0 LK. rewrite A0 in KR. exact (KR Σ'' k' need_more eq_refl LK).
    + intros Σ'' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only T7 0)) =? 0) with false in KC
        by (symmetry; apply Z.eqb_neq; exact A0).
      apply (KC Σ'' k' eq_refl LED'). rewrite SE', SE7. exact SYE.
Qed.

Lemma rleB_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> rle_trip_ok 32768 32768 X flush -> ROOM (fst (deflate_rle_body X flush)) ->
  ledgerW BW k X -> - 2 ^ 62 <= ds_block_start X < 2 ^ 62 -> rtrip_fe X flush ->
  (forall Σ' k', snd (deflate_rle_body X flush) = LCont -> ledgerW BW k' (fst (deflate_rle_body X flush)) ->
                 ds_sym_end (fst (deflate_rle_body X flush)) = 49149 -> RKB' T Σ' k' RB_HEAD (fst (deflate_rle_body X flush))) ->
  (forall Σ' k', snd (deflate_rle_body X flush) = LBreak -> ledgerW BW k' (fst (deflate_rle_body X flush)) ->
                 ds_sym_end (fst (deflate_rle_body X flush)) = 49149 -> RKBk' T Σ' k' (fst (deflate_rle_body X flush))) ->
  (forall Σ' k' bs, snd (deflate_rle_body X flush) = LRet bs -> retW BW FO k' (fst (deflate_rle_body X flush)) ->
                    RKBret' T Σ' k' (bs_code bs) (fst (deflate_rle_body X flush))) ->
  RKB' T Σc k RB_HEAD X.
Proof.
  intros T Σc k X C SYE TOK RM LED RBS TFE KC KB KR. pose proof TOK as (RLA & FW & RLA1 & HOK).
  destruct (rl_fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_rl_fillB X flush) as [F1 F2].
  assert (LED1 : ledgerW BW k (fst (rl_fill X flush))).
  { destruct (W_rl_fillB X flush) as [WF MF]. apply (ledgerW_step _ _ _ _ LED).
    - exact (AI_rl_fillB X flush FW (ledgerW_ai _ _ _ LED)).
    - rewrite MF. exact (ledgerW_ma _ _ _ LED).
    - rewrite WF. lia. }
  apply RKB_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED ltac:(lia)). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  unfold rtrip_fe in TFE.
  apply (rleB_fill RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL
           T Σc k X RLA FW RLA1 Cain Ctie CRc RBS).
  - (* need_more *)
    intros Σ' X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LRet need_more)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KR. rewrite hf_fst, hf_snd in KR. rewrite EF, hf_fst in LED1.
    exact (KR Σ' k need_more eq_refl (ledgerW_ret _ _ _ _ LED1 FO0)).
  - (* the break *)
    intros Σ' X1 EF.
    assert (ES : deflate_rle_body X flush = (X1, LBreak)) by (rewrite rle_body_eq, EF; reflexivity).
    rewrite ES in KB. rewrite hf_fst, hf_snd in KB. rewrite EF in F1, F2, LED1. rewrite hf_fst in F1, F2, LED1.
    apply (KB Σ' k eq_refl); [exact LED1| rewrite F2; exact SYE].
  - (* lookahead under 3: the literal, no scan *)
    intros Σ' X1 EF LA3.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). specialize (TFE eq_refl).
    cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1' & _ & TI2 & _ & FOK).
    assert (RS : rl_scan X1 = set_match_length X1 0) by (apply rl_scan_short; left; unfold MIN_MATCH; lia).
    rewrite RS in ES, TI2, FOK, TFE.
    rewrite (rl_tally_lit (set_match_length X1 0) ltac:(unfold MIN_MATCH; cbn; lia)) in ES, FOK, TFE. cbn [fst snd] in FOK, TFE.
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) (SCFGg_set_ml inp X1 0 CF1)) as C7.
    assert (LED7 : ledgerW BW k (tlit1 (set_match_length X1 0))).
    { apply (ledgerW_step _ _ _ _ LED1).
      - rewrite AI_tlit1RB. exact (ledgerW_ai _ _ _ LED1).
      - rewrite MA_tlit1RB. exact (ledgerW_ma _ _ _ LED1).
      - rewrite W_tlit1RB, W_set_mlB. lia. }
    destruct (rle_after_tallyB T Σ' k (set_match_length X1 0) (tlit1 (set_match_length X1 0)) C7 eq_refl eq_refl
                ltac:(cbn [ds_sym_end set_match_length]; rewrite F2; exact SYE)
                ltac:(rewrite LA_tlit1RB; cbn [ds_lookahead set_match_length]; lia) LED7
                (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun E => TFE (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
    exact (stage_litR T Σ' k (set_match_length X1 0) TI2 ltac:(cbn [ds_lookahead set_match_length]; lia)
             (g_ws _ _ (SCFGg_set_ml inp X1 0 CF1)) (g_lbs _ _ (SCFGg_set_ml inp X1 0 CF1)) A1 A2).
  - (* the scan *)
    intros Σ' X1 EF LA3.
    assert (ES : deflate_rle_body X flush = st_bflush (fst (rl_tally (rl_scan X1))) (snd (rl_tally (rl_scan X1))))
      by (rewrite rle_body_eq, EF; reflexivity).
    rewrite EF in HOK, CF1, F1, F2, LED1, TFE. cbn [fst snd] in HOK, CF1, F1, F2, LED1, TFE. specialize (HOK eq_refl). specialize (TFE eq_refl).
    cbv zeta in HOK.
    destruct HOK as (TI1 & RLA1' & SSB & TI2 & MLB & FOK).
    rewrite ES in RM, KC, KR. clear ES KB.
    pose proof (SCFGg_SF _ _ _ (SF_rl_scan X1) CF1) as C2.
    assert (SE2 : ds_sym_end (rl_scan X1) = ds_sym_end X1) by (rewrite (rl_scan_ml X1) at 1; reflexivity).
    assert (LED2 : ledgerW BW k (rl_scan X1)).
    { apply (ledgerW_step _ _ _ _ LED1).
      - rewrite AI_rl_scanB. exact (ledgerW_ai _ _ _ LED1).
      - rewrite MA_rl_scanB. exact (ledgerW_ma _ _ _ LED1).
      - rewrite W_rl_scanB. lia. }
    pose proof (ti_ml _ TI2) as ML2.
    apply (stage_scanR T Σ' k X1 TI1 (g_ws _ _ CF1) ltac:(unfold MIN_MATCH in *; lia) ltac:(intros SS0; specialize (SSB ltac:(unfold MIN_MATCH; lia) SS0); unfold MAX_MATCH in SSB; lia)).
    + (* run under 3: the match test, then the literal *)
      intros SHORT.
      rewrite (rl_tally_lit (rl_scan X1) SHORT) in RM, KC, KR, FOK, TFE. cbn [fst snd] in FOK, TFE.
      pose proof (SCFGg_SF _ _ _ (SF_tlit1 _) C2) as C7.
      assert (LED7 : ledgerW BW k (tlit1 (rl_scan X1))).
      { apply (ledgerW_step _ _ _ _ LED2).
        - rewrite AI_tlit1RB. exact (ledgerW_ai _ _ _ LED2).
        - rewrite MA_tlit1RB. exact (ledgerW_ma _ _ _ LED2).
        - rewrite W_tlit1RB. lia. }
      destruct (rle_after_tallyB T Σ' k (rl_scan X1) (tlit1 (rl_scan X1)) C7 eq_refl eq_refl
                  ltac:(rewrite SE2, F2; exact SYE) ltac:(rewrite LA_tlit1RB, rl_scan_la; lia) LED7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun E => TFE (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      apply (stage_mtestR T Σ' k (rl_scan X1) ltac:(unfold MIN_MATCH in SHORT; lia)).
      exact (stage_litR T Σ' k (rl_scan X1) TI2 ltac:(rewrite rl_scan_la; lia) (g_ws _ _ C2) (g_lbs _ _ C2) A1 A2).
    + (* a run: the match at distance 1 *)
      intros LONG.
      destruct (rl_tally_dist_eq (rl_scan X1) LONG) as [E1 E2].
      specialize (MLB LONG). rewrite rl_scan_la, rl_scan_ss in MLB.
      assert (CT : SCFGg inp (rdist2 (rdist1 (rl_scan X1)))) by (rewrite <- E1; exact (SCFGg_SF _ _ _ (SF_rl_tally _) C2)).
      rewrite E1, E2 in RM, KC, KR. rewrite E1, E2 in FOK. rewrite E1, E2 in TFE.
      assert (LED7 : ledgerW BW k (rdist2 (rdist1 (rl_scan X1)))).
      { apply (ledgerW_step _ _ _ _ LED2).
        - rewrite AI_rdB. exact (ledgerW_ai _ _ _ LED2).
        - rewrite MA_rdB. exact (ledgerW_ma _ _ _ LED2).
        - rewrite W_rdB. unfold MIN_MATCH in LONG. lia. }
      destruct (rle_after_tallyB T Σ' k (rl_scan X1) (rdist2 (rdist1 (rl_scan X1))) CT eq_refl eq_refl
                  ltac:(rewrite SE2, F2; exact SYE) ltac:(rewrite LA_rdB, rl_scan_la; lia) LED7
                  (fun E => FOK (proj2 (Z.eqb_eq _ _) E)) (fun E => TFE (proj2 (Z.eqb_eq _ _) E)) RM KC KR) as [A1 A2].
      exact (stage_matchR T Σ' k (rl_scan X1) TI2 ltac:(unfold MIN_MATCH in LONG; lia) ltac:(rewrite rl_scan_la; lia) ltac:(rewrite rl_scan_ss; lia)
               (g_ws _ _ C2) (g_lbs _ _ C2) A1 A2).
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma rleB_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGg inp X1 -> 0 < ds_wrap X1 <= 2 ->
  ds_sym_end X1 = 49149 -> hr_tail_ok 32768 X1 flush -> htail_fe1 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  ledgerW BW k X1 -> tail_forced (set_insert X1 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (huff_tailres X1 flush)) -> RKBret' T Σ' k' (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush))) ->
  RKBk' T Σc k X1.
Proof.
  intros T Σc k X1 C WR SYE (RSS & RSN & FOK & FOKD) (FEC & FED) RM LED TF KR.
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  assert (WI : za_W (set_insert X1 0) = za_W X1) by (apply za_W_same; reflexivity).
  assert (WT : forall last, za_W (flush_block_only (set_insert X1 0) last) <= za_W X1).
  { intros last. rewrite W_fbo, WI. change (ds_sym_next (set_insert X1 0)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  assert (WRT : - 2 <= ds_wrap (set_insert X1 0) <= 2) by (change (ds_wrap (set_insert X1 0)) with (ds_wrap X1); lia).
  unfold huff_tailres in RM, KR.
  apply (stage_tailR T Σc k X1 RSN).
  -
    intros HF. specialize (FOK HF). specialize (FEC HF).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply RKBt_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (rleB_fbC RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOK FEC (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) WRT (room_OUT _ RM) CRED).
    intros Σ'. rewrite (rfin_codeB_wrap (flush_block_only (set_insert X1 0) 1) ltac:(rewrite rwrapB_fbo; exact WR)).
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
    apply RKDB_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (rleB_fbD RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me j0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOKD FED (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma rleB_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_wrap X <> 0 ->
  ds_sym_end X = 49149 -> rle_loop_ok 32768 32768 f X flush -> rtail_safe flush f X ->
  rloop_fe f X flush -> rtail_fe flush f X -> rbs_ok f X flush -> ROOM (fst (rle_res flush f X)) ->
  ledgerW BW k X -> loop_forced (deflate_rle_loop f X flush) (fun s => set_insert s 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (rle_res flush f X)) -> RKBret' T Σ' k' (bs_code (snd (rle_res flush f X))) (fst (rle_res flush f X))) ->
  RKB' T Σc k RB_HEAD X.
Proof.
  induction f as [|f IH]; intros T Σc k X C CW SYE LOK TS LFE TFE RBS RM LED TF HRET; [destruct LOK|].
  rewrite rle_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite rtail_safe_S in TS.
  rewrite rloop_fe_S in LFE. destruct LFE as [TRFE LFE]. rewrite rtail_fe_S in TFE. rewrite rbs_ok_S in RBS. destruct RBS as [RBS0 RBS].
  destruct (rbody_frameg inp X flush C TOK) as [C' O'].
  rewrite rle_res_S in RM, HRET. rewrite rl_loop_step in TF.
  remember (snd (deflate_rle_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (rleB_trip T Σc k X C SYE TOK); [| exact LED| exact RBS0| exact TRFE| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'.
      assert (CW' : ds_wrap (fst (deflate_rle_body X flush)) <> 0) by (rewrite rwrapB_rbody; exact CW).
      exact (IH T Σ' k' _ C' CW' SYE' LOK TS LFE TFE RBS RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (rleB_trip T Σc k X C SYE TOK); [| exact LED| exact RBS0| exact TRFE| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'.
      assert (WR : 0 < ds_wrap (fst (deflate_rle_body X flush)) <= 2)
        by (rewrite rwrapB_rbody; pose proof (rwrapB_break_rng _ _ X flush (proj1 (proj2 TOK)) ES); lia).
      exact (rleB_tailall T Σ' k' _ C' WR SYE' TS TFE RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd in HRET. rewrite hf_fst in RM.
    apply (rleB_trip T Σc k X C SYE TOK RM LED RBS0 TRFE).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End RLEG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsE RT.
Hypothesis FLP : flush_pending_cpsA RT.

Theorem deflate_rle_proofA : deflate_rle_cpsA RT.
Proof.
  unfold deflate_rle_cpsA.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE RFE RBS HFL WRP WS HS LBS SYE SN0 MA0 AIN RAO ROOM FRM.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_HR_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openA BEL'.

  destruct (rle_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  destruct RFE as (LFE & TFE).
  assert (C0 : SCFGg inp d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_rle_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_rres inp flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (rleB_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1)
    as (ms1 & (m1 & j0 & y1 & y5 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y25 & y26 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1').
  clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : RINVB RT Σ L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m j0 Σ 0 d m1 zp1 zp2 zp3 zresv).
  { split; [repeat split; try reflexivity; lia|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bsegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [unfold FRRB; exact FR1|]. split.
    { apply (DST_agree haI bsegs m m1 L d ST). eapply (ag_blocks_munch haI); [exact LAY| exact MU1| ..]; cbn [disjoint_from]; lia. }
    split.
    { pose proof (rw_cells_bound bsegs m _ _ ZS) as ZB. apply (ZG_dview.rw_cells_agree bsegs m m1 _ _ ZS). revert ZB.
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
      eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    split; [| split; [exact RMd|]].
    { eapply dout_agree; [exact DOUT| exact (unbox _ RMd)|]. eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; lia]. }
    unfold din in *. apply (ZG_dview.bytes_at_agree bsegs m m1 _ _ DIN). rewrite zb8_length. fold (zlength inp).
    destruct (Z.eq_dec (zlength inp) 0) as [Z0|NZ]; [rewrite Z0; intros a Ha; lia|].
    pose proof (dio_full_of _ _ _ _ _ _ IO ltac:(unfold zlength in *; lia)) as IO'.
    pose proof (fi_ni _ _ _ _ _ _ IO') as NI0. pose proof (fi_io _ _ _ _ _ _ IO') as SEPio. pose proof (fi_is _ _ _ _ _ _ IO') as SEPis. pose proof (fi_iw _ _ _ _ _ _ IO') as SEPiw. pose proof (fi_ip _ _ _ _ _ _ IO') as SEPip. pose proof (fi_ih _ _ _ _ _ _ IO') as SEPih. pose proof (fi_ib _ _ _ _ _ _ IO') as SEPib. pose proof (fi_iS _ _ _ _ _ _ IO') as SEPiS. pose proof NI0 as NI0'.
    eapply agree_iv_munch; [exact MU1| lia| lia| cbn [disjoint_from]; unfold zlength, io_low in *; lia]. }

  assert (LA0 : 0 <= ds_lookahead d).
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite rle_loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerW (3 * za_W d) 0 d)
    by (apply ledgerW_init; [exact (proj1 AIN)| exact MA0| apply za_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (wpre_budget d (rle_forced d flush)) as CB0.
  pose proof (loop_forced_range (deflate_rle_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush) as FOR.
  refine (rleB_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m j0
            (ZA_RLE_COSTG d flush) (3 * za_W d) (rle_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d C0 WRP SYE LOK TSAFE LFE TFE RBS (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y10 y11 y12 y13 y14 y15 y16 y17 y25 y26 y29 y30 y31 F (mkFc fc FRM) m1 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (rleB_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m j0 MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (za_wpost d (fst (rle_res flush (lz_fuel d) d)) (rle_forced d flush)) (ZA_RLE_COSTG d flush)) k' _ _ (ret_cost _ _ _ _ LK)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold rleRB. unfold RB_HEAD, rleRB in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
