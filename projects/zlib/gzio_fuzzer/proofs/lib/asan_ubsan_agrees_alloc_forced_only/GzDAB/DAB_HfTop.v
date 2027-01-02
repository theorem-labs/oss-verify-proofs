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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model DAA_HfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_Iface DAB_HfDefs DAB_HfKit DAB_HfPro DAB_HfFill DAB_HfLit DAB_HfFe DAB_FbKit
  DAB_HfFbA DAB_HfTail DAB_HfFbC DAB_HfFbD DAB_HfEpi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DAB_HfTop () := KReplay.lz_vm "##r+I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00C!t9qRefDeflFastMCfw_rest_fill_windowI47Corelib4Init5Logic2eq00!s@29Datatypes4prod!sF/7Numbers7BinNums1Z!u=s6ZIface3arr!te=list!v^~tM7!v^&!t1q9!x|&Lz;!w^-C!w^77f_equalK!waA1C!zm}9ds!zh$us!t3~>ds_pending_buf!t8~C!t81_size!uO~!uO/out!t8~:!t8,!t4~7ds_wrap!z/~9ds_gzhead!vL~:!t3$index!uA~9ds_metho!uA~e=ds_last_flush!uD~9ds_w!|?~!|?$!t3%bits!t3~!t3%mask!~Y~>ds!#8%%!vR~!vR$<ds_hash!t6~!t61!we~!t60!wh~!|H'!vV%hif!#7B~?ds_match_length!uJ~=ds_prev!t>%!t7~B!uJ+availabl!#<6~>!uM'!v_~!v_%C!uN$x_chain!t=~!t=&A!t=&lazy!wz~!wz%8ds_level!t2~;ds_strategy!{N~=ds_good!vR~!vR%=ds_nice!t7~!t7%?ds_dyn_ltree_fc!t9~!t91dl!t9~!t9'd!uL~!uL2d!uL~!uL&=ds_bl_!uJ~!uJ&!t7/!uH~!uH%l!#5O$ode!t7~=ds_d!t7~!t7+>!vY%!t8~!t8';!t8%coun!#?+~7ds_he!#N:~!u@$heap_len!t5~!t5+ma!#N=~8ds_dep!#=V~!y|$lit_buf!#HL~!#<G&ym_nex!#VF~:!t5&en!#T-~:ds_opt!y~~!#3r&static!t7~!uE'matche!#Qm~9ds_bi!#^_~!#4{&i_vali!xo~e8cs_inpu!#6/~7!#Ea$m!xg~:cs_out_rev!t4~<cs!#M|$!#az~!t6&tota!t6~!t6$6cs_msg!u@~<cs_data_type".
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
Proof. ltac2:(KReplay.run1z (kr_t_DAB_HfTop ()) [] "##[Cp%1p%2p'2g0000g001[f0O1g003Jg003dS10Q!s%dg004DS11g004bS12O2S13Q11O2S14!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!u^V!s%C1!t&&H!s-&I!s-&J!s-&K!s-&LQ!vB%M!s-&N!s-&O!s-&P!s-&Q!s-&R!s^&S!s-&T!s-&U!sF&V!s-&W!s>&X!s-&Y!s>&Z!s6&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&bO2S1c!ue42g006;S1dQ11O!sO$e!sW&f!s-&g!s-&h!s-&iO2S1jg006[S1kg008>S1lf0O1O1Q1k!s/$3g009bS1mQ!y:$!s+$0Q!yN$Q11f0f0i201pn2001120000!s+%000i211tpB0121g00:?S1n!s_'nQ!z@$!s/$4!s/'3!s/'1!uC%:_S1oQ1lf1O1!|3$<DS1p!s7+O4g00=nS1q!s91?]S1r!s91AGS1s!s91BmS1t!s9-S1uQ!tnOQ1of!vE$p!sh$4Q1q!s/'r!s/'s!s/'t!s/%S1vQ1mQ18!vd$8!vg$!vs&f0f1!vb7!v]%!tD$!sP%ug00DPS1w!u20x!sH-vQ1w!t>'y!t>$9!t;$9!t>$8!sJ$8!t>F!sP%xg00F5S1z!t>0{!sH-yQ1z!t>'|!t>$:!t;$:!t>$9!sJ$9!t>F!sP%{g00G[S1}!t>0~!sH-|Q1}!t>&20!t>$;!t;$;!t>$:!sJ$:!t>F!sP%~g00I@S21!t>/22!sH,20Q21!t>'3!t>$<!t;$<!t>$;!sl$;!t>F!sP$22g00JiS24!t>05!sH-3Q24!t>'6!t>$=!t;$=!t>$<!t>$<!t>F!sP$25g00LNS27!t>08!sH-6Q27!t>'9!t>$>!t;$>!t>$=!t>$=!t>F!sP$28g00N3S2:!t>0;!sH-9Q2:!t>'<!t>$?!t;$?!t>$>!t>$>!t>F!sP$2;g00OXS2=!t>0>!sH-<Q2=!t>'?!t>$@!t;$@!t>$?!t>$?!t>F!sP$2>g00QBS2@!t>0A!sH-?Q2@!t>'B!t>$A!t;$A!t>$@!t>$@!t>F!sP$2Ag00RjS2C!t>0D!sH-BQ2C!t>'E!t>$B!t;$B!t>$A!t>$A!t>F!sP$2Dg00TRS2F!t>0G!sH-EQ2F!t>'H!t>$C!t;$C!t>$B!t>$B!t>F!sP$2Gg00V:S2I!t>0J!sH-HQ2I!t>'K!t>$D!t;$D!t>$C!t>$C!t>F!sP$2Jg00WcS2L!t>0M!sH-KQ2L!t>'N!t>$E!t;$E!t>$D!t>$D!t>F!sP$2Mg00YNS2O!t>0P!sH-NQ2O!t>'Q!t>$F!t;$F!t>$E!t>$E!t>F!sP$2Pg00[7S2R!t>0S!sH-QQ2R!t>'T!t>$G!t;$!#Ba$F!t>$F!t>F!sP$2Sg00\eS2U!t>0V!sH-TQ2U!t>'W!t>$c!t;$!#@P$GQ1bQ1G!t>%11!t>$1!t>8!sP$!t$&a!tt$nQ1`!s/'_!s/'^!s/']!s/'\!s/'[!s/'Z!s/'YQ1!#89$X!s8'W!s/'V!sA'U!s/'T!sA'S!s/'R!s/'Q!sJ'P!s/'O!s/'N!s/'M!s/'L!s/'K!se'J!s/'I!s/'H!s/'1Q11g00^OS2X!w%+g00`>S2Y!w:-g00akS2Z!s91cOS2[!s91e6S2\!s91f_S2]!s91hHS2^!s91j3S2_!s91k^S2`!s91mIS2a!s91o4S2b!s9010]S2c!s912FS2d!s913oS2e!s915XS2f!s917BS2g!s918iS2h!s91:LS2i!s91<3S2j!s91=ZS2k!s91?>S2l!s91@hS2m!s91BOS2n!s91D5S2o!s91E[S2!#F?01GDS2!#F?01HjS2!#F?01JOS2!#F?-O4S2t!y6$!{|%W!s2$!{|~!{|~!{|[Q2Xf1O1Q2Y!v4$4Q2Z!s/'[!s/'\!s/']!s/'^!s/'_!s/'`!s/'a!s/'b!s/'c!s/'d!s/'e!s/'f!s/'g!s/'h!s/'i!s/'j!s/'k!s/'l!s/'m!s/'n!s/'o!s/'!#Jo&2!#Jo&2!#Jo&2!#Jo%O4S2uQ1mQ1jQ1c!s+$0!s/$iQ1c!#6H%0!#6H=!sP$!yV&h!vq'g!s/'f!s/'e!s/'2Q!#Pc%g01L6S2vg01MZS2!#KJ+S2x!sD$O=S2yQ2xO!zu%PcS2z!s5,RKS2{!s5,T3S2|!s5,UUS2}!s5&O4!tw-u!twUQ2vQ2!#Lt$1Q2y!s2+O4Q2z!s40{!s40|!s40}!s4-O4f0O6!s$Gi221RpB2122i231s!w?$3o").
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
  intros T Σc k X7 C FOK FE RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = 16383) by (rewrite SN; reflexivity).
  assert (WX : 16383 <= za_W X7) by (pose proof (ledgerW_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fbo; exact (ledgerW_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fbo X7 0)); exact (ledgerW_ma _ _ _ LED)).
  assert (EY : za_W (flush_block_only X7 0) + 16383 <= za_W X7) by (rewrite W_fbo, S3; lia).
  apply HKSB_za. intros SAME. destruct (cred_flushB Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (hufB_fbA RT AF TRFBLK FLP Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO
           T Σc k X7 FOK FE (g_lbs _ _ C) (g_ws _ _ C) (g_aout _ _ C) (room_OUT _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerW_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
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
  unfold deflate_huff_cpsA.
  intros until lo. intros FDO MST -> -> -> [ZS ST] DIN TIE DOUT ENV DEPTH CRED BEL IO INO ONO SAFE HFE HBS HFL WRP WS HS LBS SYE SN0 MA0 AIN RAO ROOM FRM.
  intros T c Hc Hk.
  pose proof (denvA_geom RT AF Σ m L _ lo ENV) as (G_LOS & G_SLO & G_As & G_Aw & G_Ap & G_Ah & G_Ab & G_SPH).
  pose proof ENV as ENV'. destruct ENV' as [ART0 MI0 ST0 LOW TOP AL SP0 LV FRM0 ZSH FRS LIBm].
  pose proof DEPTH as DEPTH0. unfold ZA_HR_STACK, RT_STACK in DEPTH0.
  pose proof (bv_unsigned_in_range 64 sp) as RSP.
  set (sp_ := bv_unsigned sp) in *. assert (ESP : sp = wz sp_) by (symmetry; apply Z_to_bv_bv_unsigned). clearbody sp_. subst sp.
  pose proof (st_lay _ _ _ _ _ _ ST) as LAY. pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (G_LO : lo + 512 <= sp_) by lia.
  pose proof BEL as BEL'. below_openA BEL'.

  destruct (huff_safe_open d flush SAFE WS HS) as (DW & LOK & TSAFE).
  destruct HFE as (LFE & TFE).
  assert (C0 : SCFGg inp d) by (constructor; [assumption| assumption| assumption| exact (proj2 AIN)| assumption| assumption]).
  rewrite deflate_huff_res in ROOM, Hk.
  assert (RMd : Box (length (cs_out_rev (ds_strm d)) <= length rest0)%nat).
  { constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush (lz_fuel d) d C0 LOK)| exact ROOM]. }

  pose proof (hufB_pro L flush lo sp_ gp (wz TP_A) m G_LO G_LOS G_SPH LAY BEL ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                ST0 MI0 (af_client_consts RT AF Σ m ART0)) as W.
  to_cps RT AF W c Hc Σ MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σ _ _ c1 Hc1)
    as (ms1 & (m1 & y1 & y5 & y6 & y7 & y10 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y26 & y28 & y29 & y30 & y31 & -> & MU1 & WM1 & MI1 & STK1 & FR1) & Hc1').
  clear Hc1.

  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  assert (ART1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(lo, sp_)] lo ART0 LOW MU1 WM1). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP in *. lia. }
  destruct ZS as (zp1 & zp2 & zp3 & zresv & ZS).
  assert (SINV : HINVB RT Σ L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m Σ 0 d m1 zp1 zp2 zp3 zresv).
  { split; [repeat split; try reflexivity; lia|]. split.
    { constructor.
      - exact ART1. - exact MI1. - exact STK1. - exact LOW. - unfold USTACK_TOP in *; lia. - clear - AL; Z.div_mod_to_equations; lia. - lia. - exact LV. - exact FRM0.
      - apply (zsh_munch bsegs _ m m1 (dl_S L) 14 ZSH MU1). cbn [disjoint_from]. lia.
      - exact FRS.
      - apply (LIB_A_of_munch m m1 [(lo, sp_)]); [exact LIBm| exact MU1|]. intros x Hx. pose proof (LIB_FP_range x Hx) as Rx. unfold SEGTOP_A in Rx. cbn [outside]. lia. }
    split; [intros a Ha Ho; apply MU1; unfold slow_W in Ho; cbn [outside] in Ho |- *; lia|].
    split; [exact WM1|]. split; [unfold FRHB; exact FR1|]. split.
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
  { revert LOK. destruct (lz_fuel d) as [|f0]; [intros []|]. intros LOK. rewrite huff_loop_ok_S in LOK. destruct LOK as [(LA & _) _]. lia. }
  assert (LED0 : ledgerW (3 * za_W d) 0 d)
    by (apply ledgerW_init; [exact (proj1 AIN)| exact MA0| apply za_W_nonneg; [exact SN0| exact LA0| exact (proj1 AIN)| exact MA0]]).
  pose proof (wpre_budget d (huff_forced d flush)) as CB0.
  pose proof (loop_forced_range (deflate_huff_loop (lz_fuel d) d flush) (fun s => set_insert s 0) flush) as FOR.
  refine (huffB_loop RT AF HFW TRFBLK FLP Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m
            (ZA_HUFF_COSTG d flush) (3 * za_W d) (huff_forced d flush) FDO MST DEPTH G_LOS G_SPH LAY BEL IO AL INO ONO HFL CRED CB0 (proj1 FOR)
            (lz_fuel d) T Σ 0 d C0 WRP SYE LOK TSAFE LFE TFE HBS (P.Z_slow_kit.box _ ROOM) LED0 (Z.le_refl _) _
            y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y26 y28 y29 y30 y31 F (mkFc fc FRM) m1 zp1 zp2 zp3 zresv c1 SINV _).
  -
    intros Σ' k' LK.
    apply (hufB_epig RT AF Σ PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m MST DEPTH G_LOS G_SPH T Σ'
             (Z.min (za_wpost d (fst (huff_res flush (lz_fuel d) d)) (huff_forced d flush)) (ZA_HUFF_COSTG d flush)) k' _ _ (ret_cost _ _ _ _ LK)).
    intros c' Hc'. apply Hk. first [exact Hc'| rewrite (unsigned_lit sp_) by lia; exact Hc'| rewrite (unsigned_lit sp_) in Hc' by lia; exact Hc'].
  - unfold hufRB. unfold HB_HEAD, hufRB in Hc1'. first [exact Hc1'| rewrite (unsigned_lit sp_) in Hc1' by lia; exact Hc1'| rewrite (unsigned_lit sp_) by lia; exact Hc1'].
Qed.
End THM.
