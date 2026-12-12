(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_HfTop: deflate_huff (0x92d78) on gzio's ASan image

    [deflate_huff_proofA] proves [DAA_Iface.deflate_huff_cpsA] from compress_fuzzer's fill_window, _tr_flush_block,
    _tr_flush_bits and __asan_memcpy statements, as compress_fuzzer's [A.Zg_fastA.deflate_fast_proofG] does for
    deflate_fast: the prologue ([DAA_HfPro.hufA_pro]), then the loop by induction on the fuel ([huffA_loop] over
    [DAA_HfModel.huff_res]), each trip by [huffA_trip] (fill, literal, the loop's FLUSH_BLOCK site), the tail by
    [huffA_tailall], and the epilogue [DAA_HfEpi.hufA_epig].  The runtime budget is compress_fuzzer's W ledger
    ([A.Zg_slowA_ledger.ledgerW]): a full block lowers W by 16383 and costs 3; the tail block is paid by the call's
    forced flag ([A.Zg_defl_ifaceA.huff_forced]).

    The walk pieces end in [evt] posts; [KQ] is the post "the continuation at this state", so each stage
    closes its walk with [KQ_close] and hands each exit of the walk straight to its continuation. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA ZBridge Arr RzCPS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel RefDeflSafeW RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow RT_iface D_defs D_kit D_rlkit Zlib_iface Zh_kit ZG_dview ZG_drep ZA_kit ZA_env Z_dimgA ZG_dkit Z_defl_iface Z_trees_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Import Z_slowA_defs Z_slowA_kit2 Z_slowA_ledger Zg_defl_ifaceA Zg_slowA_ledger Zg_defl_iface2A.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.GzDAA Require Import DAA_Model DAA_Iface DAA_HfDefs DAA_HfKit DAA_HfKit2 DAA_HfPro DAA_HfFill DAA_HfLit
  DAA_HfFbA2 DAA_HfTail DAA_HfFbC2 DAA_HfFbD2 DAA_HfEpi DAA_HfModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.A Require Z_slowA_fbC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_DAA_HfTop () := KReplay.lz_vm "#%^=C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1A8RT_iface3rtsI4ELinuxProcessSemantics?!s<25State5Model00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3C!u7:5Riscv7Prelude5bvmap!swG1I!v{^3Lib5Fcsr05fcsr000I!tA+4Init9Datatypes6option00!t>_1P6Z_drep4dlay!srbZ<Deflate!xY$=d!s3%_state!u?/!x>4Z!u]>4list00!zpj9fdfs_onlyC!wlcRzCPS:mat_stable!u825Logic2eq00C!{S@7Z_to_bvC!x5g5dl_AsC!tY78eq_ind_r!via6D_defs4TP_A!spa7ZG!z9%DREP!sqc_dimgA3haI!xGc6ImageA5asegs!uXi3din!xMa<Z_defl!{'%7din_tie!wEjdoutC!~Vm7ds_strm!#3Q_A6ZA_env5denvA!|QC;bv_unsignedC56Stdlib6ZArith6BinInt1Z2le!sB<3add!uy_5GzDAA9DAA_Iface;ZA_HR_STACK!s~o=ZA_HUFF_COSTG!#5jjrt_credit!ygi:dlay_belowI!swh7dio_sep!#8TaZ6Z!vc$7zlength!x|<6of_natC!#<h;!sf%!#8?8or!#@I-!#:k71!w-a:Zlib!x%%8in_chunk!xyj7rt_live!#:&kNI!ubl6in_stk!timO!}PjModel9huff_saf!#>F83and!#FQ?Z01!sD@2!#=j73no!#7arwrap!syn9ds_w_size!s{n<ds_hash!s~s>ds_lit_buf!t$r:ds_sym_end!s|n;!s|&nex!xuoBds_match_availabl!v%o;cs!s~%_in!#=C=t!#=C<pow!yco!t^+out!}s3Peano2le!#9qb!x{1cs_out_rev!#9Z;3fst!#NK`9!tA&Lz;block!#NF&!u?a:!s|&Blk<!#OG&huff!s|_!#Me+3cp!#HAa!#:i'4ASTA!#WCJ>Riscv!sE+=machine!vQh!ta,8entry_st!vKdFcsr03fcv!#:aiIface?ZA_DEFLATE_HUFF!ula!#I7%6dpost!#P8a!#Ll/6slow_W!~}=m!#N'aA>Zg!t>-A8za_wpo!w}a!s|4;huff_force!#8a`!#P&1bs_code!#3_<s!#9ya!#R4,z!#R~jDST!sp_2AS8ShapeAlg4TSet!~VK3Run6config!~Da!#4q+2rz!|Gh:denvA_geom!y5a!#`o+_S!sph5dl_Aw!sqmp!sqmh!sqmb!x4a!#jB+ART!ypc3Mem7mem_inv!zddFrame3stk!#6@<su!utk6rt_sp!#f<kSTACK_WIN!swj:U!sx%TOP!#Ud<modulo!t@j7rt_ceil!#if<prod00C4!t]&5Lists4List2In!#6nh7dchunks!#4Wdkit5shome!xPkrt_frame!tji3zsh!#Z';3nat!#s&-!sE71!#<613Nat3addI!s\@!{Vb!#XC,9ZA_FRAMES!{Xk!st%_MAX!w$bL_libA5LIB_A!#eu@D!#eu,_in_range!sYA:bv_!}-$u!#o386eq_sym!#5cb6MStateC!#q9%_!#gn-!|xh6st_lay!ssi3dsB!#e$h8dlay_okA!zic!sw'<dlayA!xH%!#DCi6di_top!#5_'9micromega;ZifyClasses7rew_iff!sMB5mkrel!#8224Znat5Nat2Z6inj_le!smB6mkapp2!sn+5!sm$8PeanoNa!~|+!t6>7inj_addK!#gc7eq01!sc>9is_nonneg!tv69SatDivModCZ_mod!sP&!sW'!#:}:>pow_po!t#'!#cD74True00!sj<:pow!sf9!#5o+:comparison!sp>7!sL%eI!uV5:ZM!wY,!s\$!yq$00K!sR56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKin!#9h<4uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!sIE1!tbD3Op203K!v=A1!sF<!$/m&2!wF<8B!ul&C!zS@CZ!sT$Checker_sou!w{?bool!#s/>!sF$1!t@A=!t@0C!zk<4fin!#{^<3mul!#7X^!#\5$;DAA_HfModel>!#or'_open!$2raRefDeflFast13DWF!#:Q`!#qn2<!tz$loop_o!#sb`!#dI-7lz_fue!vvr:htail!vw$K!tx_P=Zg_slow!#H9$5SCFGg!#Fi3!#8I$5proj2I!t=u0!#C^;ind!vVq8!xR$r!#@#`!s}5@!#iv-_res!w[a:Z!vC%kit3Box!#>G,!#?L58le_tran!#BJ`P<Z!w_-3OUT!w?rOUT_hresI!v8p!~_kHfPro8hufA_pr!#U7j@af_client_consts!#Kjb4Exec3evt!$>_9x!#c@d!#Lu%2MS!vxe:!vx%Defs5hufRA!syp7HA_HEAD!s{_6Common8PropExec7seg_ro!#P[c!#_@$5munch!$1xA!#Vt<!#[E$1!tZjwmono!$,-?3!z]dStep8rw_cells!x[p4FRMH!v$i3mkR!spdRzCPS<cps_realiz!#];cI_lift9asta_evt'!sub!$H$$;ASTA_unpac!$7}a!#_'%:shad!#U1$!#JcE5!#I#H5!sqF!#J`E7!uXbShadow3SHB!soh4sha!#\$a6Layout@K_HIGH_SHADOW_hi!s|a!#YK&5io_no!y,h<ART_of_munch!sxiw!#<#,!#Xo8or!$A4b!#=?'=!t;&static!s{j7in!$A7d!#j,,in_ffra!#j~k@!sw+_s!zp$K!#Pp?!#Y_/2!~8D5Psatz06!sOK2!tLN1!yyh;!yy'nil!|`i=zs_call!#;F$!zt83and!$I'm7za_s!y%m:rt_pres_f!#|w_!#G~/Kit3FRH!tpj6rt_vsh!#8\D4K!y:d!$V2+1!#c'<div_mo!#YI=div!sC<=mod_pos_bou!#Z5=!sM$neg!sM25!un$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!}'N3!~$K4!wc>3Pol!#b^G7!#>yH!#bZE5!#MB75Fals!$<}c!#3P%9zsh!#;B%!t]5!#mJ-;!#n`%!$C5$!sQ@9and_morp!szC8or!sN'!u^68!t<%fl!slB3inj!sI68ZifyInst7Inj_Z_Z!#pjDapp!xNF6!sJF!#Lhi=disjoint_f!#O@a!~u+>LIB_A!#A$i!#=x/!#v4f:D_lib!#6,$LIB_FP!ukh<!sr%!#}I%!uii8SEGTO!$lma!xY,7outsid!tlk7a!#>`$K!#twF2!#>-7!#v,$!{0d9LiaTuning9zify_don!$kyi9DST_agre!svj?ag_blocks!|&e!#VR'>!#VR&!#;H%!yCcCells:!sx%!$Z<cA8ZG_dview!tu,!vof!s|,!ss$_iv!#9YG6eq!$%:$!zq:3appI!v^h4cell00K!ssn!#G?`!$Xh4next_in!tqo2!sso5!ufn;cs_total_!$Qja!$]i4!s}%!$x%b!$>q+msg_ptr!ttn6cs_msg!tni:di_zcalloc!#6bi!sw$f!~qc!w_5data_typ!s~o8cs_adler!#4mi8!#4m&!wckout!#6^e!#sP-5unbox!#7Ujbytes_a!tsh!$PT%3zb8!$Js<eq_dec!#LU16Specif7sum!$,6$C!#4fa3Mem2wa!x4i;d!sS$ll_of!$?mj!sx&!$?mj6io_lo!$WBiapar!#6<i8sh_!sue!th':zb8_!%$R%!sv^!#[825HINVA!#5Dnds_lookahea!%0,j!$1k,trip_ok!$3e`!$1k,8!$2d$ut!$p2mA!$,:/body!u~e!$6i4!$4m%_S!$6iaFillWin!t$$5fw_wf!$6kp7hu_fill!yzn@set!$zK%!%0d%!t&a!$9d,68!yx$inv!$xLc!s|/6st_l!%6&a!tv2flush!$:^bA?!$7M%A_ledger<!s,%W_init!$8k<1!tDq;za_W!$K{&!t$p7!uF&!s|a!$q}14za_W!uxrwpre_budge!$syp7za_wpre!t}qAloop!$tw%!#\Ve!#6<<loo!%3`n:set_inser!$x#q!v--!#6;iHfTop:huffA!u|%!#o@;le!#g_$!xPp4retW!uAlEpi9hufA_epi!~@r8ret_c!$}@a!t{-I!x?$!zC0cpsA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Notation Box := P.Z_slow_kit.Box.
Notation unbox := P.Z_slow_kit.unbox.

(** W of the huff walk's steps *)
Lemma W_hu_fill : forall X fl, za_W (fst (hu_fill X fl)) = za_W X /\ ds_match_available (fst (hu_fill X fl)) = ds_match_available X.
Proof.
  intros X fl. unfold hu_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ =? 0); [| split; reflexivity].
  destruct K as (_ & _ & _ & _ & _ & _ & _ & K8 & _ & _ & _ & _ & _ & K14 & _ & _ & _ & _ & _ & _ & K21).
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; (split; [unfold za_W; rewrite K8, K14; lia| exact K14]).
Qed.

Lemma AI_hu_fill : forall X fl, (ds_lookahead X = 0 -> fw_wf 32768 32768 X) -> 0 <= cs_avail_in (ds_strm X) ->
  0 <= cs_avail_in (ds_strm (fst (hu_fill X fl))).
Proof.
  intros X fl FW A0. unfold hu_fill. destruct (Z.eqb_spec (ds_lookahead X) 0) as [Hl|Hl]; [| exact A0].
  pose proof (fill_window_facts 32768 32768 X (FW Hl) ltac:(rewrite Hl; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH; lia)) as F.
  cbv zeta in F. destruct F as (HW' & _). pose proof (wf_ai _ _ _ HW') as AI.
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; lia.
Qed.

Lemma W_tlit1 : forall X, za_W (tlit1 X) = za_W X.
Proof.
  intros X. assert (E : ds_sym_next (tlit1 X) = ds_sym_next X + 3) by reflexivity.
  rewrite (za_W_sym3 X _ E).
  assert (E2 : ds_lookahead (tlit1 X) = ds_lookahead X - 1) by reflexivity.
  assert (E3 : cs_avail_in (ds_strm (tlit1 X)) = cs_avail_in (ds_strm X)) by reflexivity.
  assert (E4 : ds_match_available (tlit1 X) = ds_match_available X) by reflexivity.
  rewrite E2, E3, E4. lia.
Qed.

Lemma hwrap_SF : forall s s', SF s' = SF s -> ds_wrap s' = ds_wrap s.
Proof. intros s s' E. unfold SF in E. congruence. Qed.

Lemma hwrap_fbo : forall X last, ds_wrap (flush_block_only X last) = ds_wrap X.
Proof. intros X last. pose proof (RefDeflSafeLF.PF_fields _ _ (PF_fbo X last)) as (_ & (_ & _ & _ & _ & _ & _ & _ & Ew) & _). exact Ew. Qed.

Lemma hwrap_fill_window : forall s, ds_wrap (fill_window s) = ds_wrap s.
Proof. intros s. pose proof (fw_rest_fill_window s) as R. unfold fw_rest in R. congruence. Qed.

Lemma hwrap_hu_fill : forall X flush, ds_wrap (fst (hu_fill X flush)) = ds_wrap X.
Proof.
  intros X flush. unfold hu_fill. destruct (ds_lookahead X =? 0); [|reflexivity]. cbv zeta.
  destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; apply hwrap_fill_window.
Qed.

Lemma hwrap_hbody : forall X flush, ds_wrap (fst (deflate_huff_body X flush)) = ds_wrap X.
Proof.
  intros X flush. rewrite <- (hwrap_hu_fill X flush). rewrite huff_body_eq.
  destruct (snd (hu_fill X flush)); cbn [fst]; [reflexivity|]. set (X1 := fst (hu_fill X flush)). clearbody X1.
  rewrite st_bflush_fst.
  pose proof (hwrap_SF _ _ (SF_st_lit (set_match_length X1 0))) as E7.
  destruct (snd (st_lit (set_match_length X1 0))); [rewrite hwrap_fbo|]; exact E7.
Qed.

Lemma hwrap_break_rng : forall ws hs X flush, (ds_lookahead X = 0 -> fw_wf ws hs X) ->
  snd (deflate_huff_body X flush) = LBreak -> 0 <= ds_wrap X <= 2.
Proof.
  intros ws hs X flush FW B. destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [exact (wf_wrap _ _ _ (FW E))|].
  exfalso. revert B. rewrite huff_body_eq. unfold hu_fill.
  replace (ds_lookahead X =? 0) with false by (symmetry; apply Z.eqb_neq; exact NE).
  cbn [fst snd]. destruct (snd (st_lit (set_match_length X 0))).
  - rewrite hf_bflush_true. cbn [snd]. destruct (_ =? 0); discriminate.
  - unfold st_bflush. cbn [snd]. discriminate.
Qed.

Lemma hfin_code_wrap : forall Y, 0 < ds_wrap Y <= 2 ->
  Z_slowA_fbC.slowA_fin_code Y = if cs_avail_out (ds_strm Y) =? 0 then 2 else 3.
Proof.
  intros Y W. unfold Z_slowA_fbC.slowA_fin_code. destruct (cs_avail_out (ds_strm Y) =? 0); [|reflexivity].
  replace (ds_wrap Y mod 2^32 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite Z.mod_small by lia; lia).
  rewrite andb_false_r. reflexivity.
Qed.

Section HUFG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsA RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (BUD BW FO : Z).
Variable jsp0 : list byte.   (* 1.4 deflate_huff never writes sp+0 *)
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

Local Notation HKA' := (HKA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0).
Local Notation HKAret' := (HKAret RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0).
Local Notation HKSA' := (HKSA RT Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0).
Local Notation ROOM s := (Box (OUT s <= length rest0)%nat).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

Local Ltac hinva_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LV; pose proof (de_low _ _ _ _ _ _ ENV) as LOW;
  pose proof (HINVA_AM RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 SPH ONO _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVH_refl RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 _ _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation HOW W SINV :=
  (HINVA_of_WINVH RT AF Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

(** the post "the continuation at this state" *)
Definition KQ (T : TSet) (Σc : rts RT) : machine_state -> Prop := fun ms => forall c, ASTA RT Σc PMc (eq ms) c -> rz asegs c T.

Lemma KQ_close : forall T Σc ms0 c, evt asegs (KQ T Σc) ms0 -> ASTA RT Σc PMc (eq ms0) c -> rz asegs c T.
Proof.
  intros T Σc ms0 c W Hc. walk_cps W c Hc Σc MST.
  intros c1 Hc1. destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & HQ & Hc1'). exact (HQ c1 Hc1').
Qed.

Lemma room_OUT : forall s, ROOM s -> (length (cs_out_rev (ds_strm s)) <= length rest0)%nat.
Proof. intros s [H]. exact H. Qed.

Lemma HKA_za : forall T Σc k pc X, (za_same RT Σ0 Σc k -> HKA' T Σc k pc X) -> HKA' T Σc k pc X.
Proof. intros T Σc k pc X H. unfold HKA. intros until c. intros SINV Hc. exact (H (proj1 SINV) _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m _ _ _ _ _ c SINV Hc). Qed.
Lemma HKSA_za : forall T Σc k X, (za_same RT Σ0 Σc k -> HKSA' T Σc k X) -> HKSA' T Σc k X.
Proof. intros T Σc k X H. unfold HKSA. intros until c. intros SINV Hc. exact (H (proj1 SINV) _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m _ _ _ _ _ c SINV Hc). Qed.

(* a full block inside the loop: W pays it *)
Lemma cred_flush : forall Σc k X Y, za_same RT Σ0 Σc k -> ledgerW BW k X -> 16383 <= za_W X ->
  0 <= cs_avail_in (ds_strm Y) -> 0 <= ds_match_available Y -> za_W Y + 16383 <= za_W X ->
  ZA_TRFB_COST <= rt_credit RT Σc /\ ledgerW BW (k + ZA_TRFB_COST) Y.
Proof.
  intros Σc k X Y SAME LED WX AY MY EY. split.
  - apply (credit_of_same RT Σ0 Σc BUD k SAME CR0). apply (ledgerW_credit BW BUD k X LED); [lia| exact WX].
  - exact (ledgerW_flush BW k X Y LED WX AY MY EY).
Qed.

(** ** the stages: each walk piece closed at the continuation of each of its exits *)

Lemma stage_litH : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  trip_inv (set_match_length X 0) -> 1 <= ds_lookahead X -> ds_w_size X = 32768 -> ds_lit_bufsize X = 16384 ->
  (ds_sym_next X + 3 <> ds_sym_end X -> HKA' T Σc k HA_HEAD (tlit1 (set_match_length X 0))) ->
  (ds_sym_next X + 3 = ds_sym_end X -> HKSA' T Σc k (tlit1 (set_match_length X 0))) ->
  HKA' T Σc k HA_LIT X.
Proof.
  intros T Σc k X SV LA1 WS LBS KH KA.
  unfold HKA. intros until c. intros SINV Hc. hinva_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (hufA_lit RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 jsp0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m X j128 x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 SV LA1 WS LBS).
  - intros NE. unfold EHH. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KH NE y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv j128 c1 (HOW W1 SINV) Hc1).
  - intros EQ. unfold EHHa. intros y1 y5 y6 y7 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KA EQ y1 y5 y6 y7 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv j128 c1 (HOW W1 SINV) Hc1).
Qed.

Lemma stage_tailH : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  0 <= ds_sym_next X1 < 2^31 ->
  (flush = 4 -> HKA' T Σc k HA_FBC (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 = 0 -> HKAret' T Σc k 1 (set_insert X1 0)) ->
  (flush <> 4 -> ds_sym_next X1 <> 0 -> HKA' T Σc k HA_FBD (set_insert X1 0)) ->
  HKA' T Σc k HA_BRK X1.
Proof.
  intros T Σc k X1 RSN KC KR KD.
  unfold HKA. intros until c. intros SINV Hc. hinva_open SINV.
  pose proof LO as LO'. unfold ZA_HR_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  refine (KQ_close T Σc _ c _ Hc).
  apply (hufA_tail RT AF Σc L flush inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 jsp0 G_LO LOS SPH LAY BEL IO LV LOW
           (KQ T Σc) m X1 j128 x1 x5 x6 x7 x10 x11 x12 x13 x14 x16 x17 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RSN ltac:(lia)).
  - intros F4. unfold EHH. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KC F4 y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv j128 c1 (HOW W1 SINV) Hc1).
  - intros F4 S0. unfold EHHe.
    intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KR F4 S0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv j128 _ c1
             (HINVA_HINVA2 RT Σ0 L flush inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 _ _ _ _ _ _ _ _ _ (HOW W1 SINV)) Hc1).
  - intros F4 S1. unfold EHH. intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv W1.
    apply evt_done. intros c1 Hc1.
    exact (KD F4 S1 y1 y5 y6 y7 y10 y11 y12 y13 y14 y16 y17 y29 y30 y31 F' fc' m' zq1 zq2 zq3 zqv j128 c1 (HOW W1 SINV) Hc1).
Qed.

(** ** the loop *)

Lemma huffA_siteA : forall (T : TSet) (Σc : rts RT) (k : Z) (X7 : deflate_state),
  SCFGg inp X7 -> flush_ok X7 0 -> ROOM (flush_block_only X7 0) -> ds_sym_next X7 = 49149 -> 0 <= ds_lookahead X7 -> ledgerW BW k X7 ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) = 0 -> retW BW FO k' (flush_block_only X7 0) -> HKAret' T Σ' k' 0 (flush_block_only X7 0)) ->
  (forall Σ' k', cs_avail_out (ds_strm (flush_block_only X7 0)) <> 0 -> ledgerW BW k' (flush_block_only X7 0) ->
                 ds_sym_end (flush_block_only X7 0) = ds_sym_end X7 -> HKA' T Σ' k' HA_HEAD (flush_block_only X7 0)) ->
  HKSA' T Σc k X7.
Proof.
  intros T Σc k X7 C FOK RM SN LA LED K0 K1.
  assert (S3 : ds_sym_next X7 / 3 = 16383) by (rewrite SN; reflexivity).
  assert (WX : 16383 <= za_W X7) by (pose proof (ledgerW_low _ _ _ LED); lia).
  assert (AY : 0 <= cs_avail_in (ds_strm (flush_block_only X7 0))) by (rewrite AI_fbo; exact (ledgerW_ai _ _ _ LED)).
  assert (MY : 0 <= ds_match_available (flush_block_only X7 0)) by (rewrite (proj2 (LA_fbo X7 0)); exact (ledgerW_ma _ _ _ LED)).
  assert (EY : za_W (flush_block_only X7 0) + 16383 <= za_W X7) by (rewrite W_fbo, S3; lia).
  apply HKSA_za. intros SAME. destruct (cred_flush Σc k X7 _ SAME LED WX AY MY EY) as (CRED & LED').
  apply (hufA_fbA RT AF TRFBLK TRFB MCPY Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
           T Σc k X7 FOK (g_lbs _ _ C) (g_ws _ _ C) (g_aout _ _ C) (room_OUT _ RM) CRED).
  - intros Σ' A0. exact (K0 Σ' _ A0 (ledgerW_ret _ _ _ _ LED' FO0)).
  - intros Σ' A0. apply (K1 Σ' _ A0); [exact LED'| apply SE_flush_block_only].
Qed.

Lemma huffA_trip : forall (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_sym_end X = 49149 -> huff_trip_ok 32768 32768 X flush -> ROOM (fst (deflate_huff_body X flush)) ->
  ledgerW BW k X ->
  (forall Σ' k', snd (deflate_huff_body X flush) = LCont -> ledgerW BW k' (fst (deflate_huff_body X flush)) ->
                 ds_sym_end (fst (deflate_huff_body X flush)) = 49149 -> HKA' T Σ' k' HA_HEAD (fst (deflate_huff_body X flush))) ->
  (forall Σ' k', snd (deflate_huff_body X flush) = LBreak -> ledgerW BW k' (fst (deflate_huff_body X flush)) ->
                 ds_sym_end (fst (deflate_huff_body X flush)) = 49149 -> HKA' T Σ' k' HA_BRK (fst (deflate_huff_body X flush))) ->
  (forall Σ' k' bs, snd (deflate_huff_body X flush) = LRet bs -> retW BW FO k' (fst (deflate_huff_body X flush)) ->
                    HKAret' T Σ' k' (bs_code bs) (fst (deflate_huff_body X flush))) ->
  HKA' T Σc k HA_HEAD X.
Proof.
  intros T Σc k X C SYE TOK RM LED KC KB KR. pose proof TOK as (RLA & FW & RLA1 & HOK).
  destruct (hu_fill_frameg inp X flush C FW) as [CF1 _].
  pose proof C as [Cws Chs Clbs Cain Caout Ctie].
  destruct (SNE_hu_fill X flush) as [F1 F2].
  assert (LED1 : ledgerW BW k (fst (hu_fill X flush))).
  { destruct (W_hu_fill X flush) as [WF MF]. apply (ledgerW_step _ _ _ _ LED).
    - exact (AI_hu_fill X flush FW (ledgerW_ai _ _ _ LED)).
    - rewrite MF. exact (ledgerW_ma _ _ _ LED).
    - rewrite WF. lia. }
  apply HKA_za. intros SAME.
  assert (CRc : 0 <= rt_credit RT Σc).
  { pose proof (ledgerW_kle BW BUD k X LED ltac:(lia)). pose proof (ledgerW_k _ _ _ LED). pose proof (za_same_credit RT Σ0 Σc k SAME). lia. }
  apply (hufA_fill RT AF HFW Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO HFL
           T Σc k X RLA FW RLA1 Cain Ctie CRc).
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
    cbn [fst snd] in RM, KC, KR, FOK. rewrite <- E7 in C7.
    assert (SN7 : ds_sym_next Y7 = ds_sym_next X1 + 3) by (rewrite E7; reflexivity).
    assert (SE7 : ds_sym_end Y7 = ds_sym_end X1) by (rewrite E7; reflexivity).
    assert (LA7 : ds_lookahead Y7 = ds_lookahead X1 - 1) by (rewrite E7; reflexivity).
    assert (LED7 : ledgerW BW k Y7).
    { apply (ledgerW_step _ _ _ _ LED1).
      - rewrite E7. exact (ledgerW_ai _ _ _ LED1).
      - rewrite E7. exact (ledgerW_ma _ _ _ LED1).
      - rewrite E7, W_tlit1. apply Z.eq_le_incl. apply za_W_same; reflexivity. }
    change (ds_sym_next (set_match_length X1 0)) with (ds_sym_next X1) in RM, KC, KR, FOK.
    change (ds_sym_end (set_match_length X1 0)) with (ds_sym_end X1) in RM, KC, KR, FOK.
    apply (stage_litH T Σ' k X1 SV1 ltac:(lia) (g_ws _ _ CF1) (g_lbs _ _ CF1)).
    + intros NE. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with false in KC by (symmetry; apply Z.eqb_neq; exact NE).
      rewrite st_bflush_false, hf_fst, hf_snd in KC.
      apply (KC Σ' k eq_refl).
      * exact LED7.
      * rewrite SE7, F2. exact SYE.
    + intros EQ. rewrite <- E7. replace (ds_sym_next X1 + 3 =? ds_sym_end X1) with true in RM, KC, KR, FOK by (symmetry; apply Z.eqb_eq; exact EQ).
      specialize (FOK eq_refl). rewrite hf_bflush_true in RM, KC, KR. rewrite hf_fst in RM, KC, KR. rewrite hf_snd in KC, KR.
      apply (huffA_siteA T Σ' k Y7 C7 FOK RM); [lia| lia| exact LED7| |].
      * intros Σ'' k' A0 LK. rewrite A0 in KR. exact (KR Σ'' k' need_more eq_refl LK).
      * intros Σ'' k' A0 LED' SE'. replace (cs_avail_out (ds_strm (flush_block_only Y7 0)) =? 0) with false in KC
          by (symmetry; apply Z.eqb_neq; exact A0).
        apply (KC Σ'' k' eq_refl LED'). rewrite SE', SE7, F2. exact SYE.
Qed.

(* the tail: FLUSH_BLOCK(s, 1) at Z_FINISH, FLUSH_BLOCK(s, 0) when sym_next <> 0; both have forced = 1, so FO pays *)
Lemma huffA_tailall : forall (T : TSet) (Σc : rts RT) (k : Z) (X1 : deflate_state),
  SCFGg inp X1 -> 0 < ds_wrap X1 <= 2 ->
  ds_sym_end X1 = 49149 -> hr_tail_ok 32768 X1 flush -> ROOM (fst (huff_tailres X1 flush)) ->
  ledgerW BW k X1 -> tail_forced (set_insert X1 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (huff_tailres X1 flush)) -> HKAret' T Σ' k' (bs_code (snd (huff_tailres X1 flush))) (fst (huff_tailres X1 flush))) ->
  HKA' T Σc k HA_BRK X1.
Proof.
  intros T Σc k X1 C WR SYE (RSS & RSN & FOK & FOKD) RM LED TF KR.
  pose proof (SCFGg_set_insert inp X1 0 C) as CT.
  assert (WI : za_W (set_insert X1 0) = za_W X1) by (apply za_W_same; reflexivity).
  assert (WT : forall last, za_W (flush_block_only (set_insert X1 0) last) <= za_W X1).
  { intros last. rewrite W_fbo, WI. change (ds_sym_next (set_insert X1 0)) with (ds_sym_next X1).
    pose proof (Z.div_pos (ds_sym_next X1) 3 ltac:(lia) ltac:(lia)). lia. }
  unfold huff_tailres in RM, KR.
  apply (stage_tailH T Σc k X1 RSN).
  -
    intros HF. specialize (FOK HF).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_introl ltac:(unfold Z_FINISH; exact HF))) in TF.
    replace (deflate_tail (set_insert X1 0) flush) with (deflate_tail (set_insert X1 0) Z_FINISH) in RM, KR by (unfold Z_FINISH; rewrite HF; reflexivity).
    rewrite hf_tail_finish_eq in RM, KR. rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 1)) as (KB & RT1).
    apply HKA_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (hufA_fbC RT AF TRFBLK TRFB MCPY Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOK (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) (room_OUT _ RM) CRED).
    intros Σ'. rewrite (hfin_code_wrap (flush_block_only (set_insert X1 0) 1) ltac:(rewrite hwrap_fbo; exact WR)).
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
    intros NF S1. specialize (FOKD NF S1).
    rewrite (tail_forced_one (set_insert X1 0) flush (or_intror ltac:(cbn [ds_sym_next set_insert]; exact S1))) in TF.
    rewrite (deflate_tail_nf_eq (set_insert X1 0) flush ltac:(unfold Z_FINISH; exact NF)) in RM, KR.
    replace (ds_sym_next (set_insert X1 0) =? 0) with false in RM, KR by (symmetry; apply Z.eqb_neq; cbn [ds_sym_next set_insert]; exact S1). cbn [negb] in RM, KR.
    rewrite hf_fst in RM, KR. rewrite hf_snd in KR.
    destruct (ledgerW_tail BW FO BUD k X1 _ LED CB TF (WT 0)) as (KB & RT1).
    apply HKA_za. intros SAME.
    assert (CRED : ZA_TRFB_COST <= rt_credit RT Σc) by exact (credit_of_same RT Σ0 Σc BUD k SAME CR0 KB).
    apply (hufA_fbD RT AF TRFBLK TRFB MCPY Σ0 PMc L flush inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me jsp0 FDO MST LO LOS SPH LAY BEL IO AL INO ONO
             T Σc k (set_insert X1 0) FOKD (g_lbs _ _ CT) (g_ws _ _ CT) (g_aout _ _ CT) (room_OUT _ RM) CRED).
    intros Σ'. destruct (Sumbool.sumbool_of_bool (cs_avail_out (ds_strm (flush_block_only (set_insert X1 0) 0)) =? 0)) as [E|E]; rewrite E in KR |- *;
      cbn [bs_code] in KR; apply KR; exact RT1.
Qed.

Lemma huffA_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  SCFGg inp X -> ds_wrap X <> 0 ->
  ds_sym_end X = 49149 -> huff_loop_ok 32768 32768 f X flush -> htail_safe flush f X -> ROOM (fst (huff_res flush f X)) ->
  ledgerW BW k X -> loop_forced (deflate_huff_loop f X flush) (fun s => set_insert s 0) flush <= FO ->
  (forall Σ' k', retW BW FO k' (fst (huff_res flush f X)) -> HKAret' T Σ' k' (bs_code (snd (huff_res flush f X))) (fst (huff_res flush f X))) ->
  HKA' T Σc k HA_HEAD X.
Proof.
  induction f as [|f IH]; intros T Σc k X C CW SYE LOK TS RM LED TF HRET; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite htail_safe_S in TS.
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  rewrite huff_res_S in RM, HRET. rewrite hf_loop_step in TF.
  remember (snd (deflate_huff_body X flush)) as o eqn:ES. symmetry in ES. destruct o as [| |bs].
  -
    apply (huffA_trip T Σc k X C SYE TOK); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply (OUT_hres inp flush f _ C' LOK)| exact RM].
    + intros Σ' k' _ LED' SYE'.
      assert (CW' : ds_wrap (fst (deflate_huff_body X flush)) <> 0) by (rewrite hwrap_hbody; exact CW).
      exact (IH T Σ' k' _ C' CW' SYE' LOK TS RM LED' TF HRET).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs E'. rewrite ES in E'. discriminate.
  -
    apply (huffA_trip T Σc k X C SYE TOK); [| exact LED| | |].
    + destruct RM as [RM]. constructor. eapply Nat.le_trans; [apply OUT_htailres| exact RM].
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' _ LED' SYE'.
      assert (WR : 0 < ds_wrap (fst (deflate_huff_body X flush)) <= 2)
        by (rewrite hwrap_hbody; pose proof (hwrap_break_rng _ _ X flush (proj1 (proj2 TOK)) ES); lia).
      exact (huffA_tailall T Σ' k' _ C' WR SYE' TS RM LED' TF HRET).
    + intros Σ' k' bs' E'. rewrite ES in E'. discriminate.
  -
    rewrite hf_fst, hf_snd in HRET. rewrite hf_fst in RM.
    apply (huffA_trip T Σc k X C SYE TOK RM LED).
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' E'. rewrite ES in E'. discriminate.
    + intros Σ' k' bs' E' LK. rewrite ES in E'. injection E' as <-. exact (HRET Σ' k' LK).
Qed.
End HUFG.

Section THM.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis HFW : fill_window_cpsG RT.
Hypothesis TRFBLK : tr_flush_block_cpsA RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.

Theorem deflate_huff_proofA : deflate_huff_cpsA RT.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAA_HfTop ()) [] "#4p6p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3p'4p'5p'6g0000S10p,2RTO1g001;p-0pB1000g0021S11g002TS12g0032S13Q!s%1g003WS14O1O1S15O1S16O1S17!s7%8O1S19O1S1:Q!s%|g004<Q!tq$4hS1;!th$!t`&<O1Q1:O2g005M!sR%6[S1=Q11Q12Q16!sM%>O1S1?!up%S1@g007=g008IS1Ag009dS1Bg00:BS1CQ1BO1Q1CQ!s\%DQ!sA%bfX!vb$<3fY!s/$=DS1EQ1:fPg00=^S1FQ19g00>DS1Gf7O1O2O3g00?OS1H!u@$FQ19Q1Gf8O1O2!s8$!sf$Q!s@%f7O2S1IO3!s=&YQ!sx'?mO2S1JO3S1Kg00A7S1Lg00BBS1Mg00CLS1Nf<f;f:O5S1Og00DYS1PQ1Nf=f<f9O4S1Qg00EcS1Rf:f<O2S1Sg00G6S1TQ1Nf?f>f:g00HAS1Uf=O1O5S1Vg00ITS1W!yW$fcf@f?g00JaS1XQ19f`O2S1Yf:O6S1Zg00KKS1[g00KgS1\f;g00LDS1]O2Q!sV%aO2O2S1^Q!sL$M\S1_f@f?!x'$O6S1`!t6%e!sM%ag00PGS1bfBf=!sh&cO2S1cO3S1dg00QXS1eQ1MfCg00RhS1fQ1Bf@!sv$T5S1gg00TUS1hQ1>f?O2O1f>!so&dO2S1iO6S1jg00U5S1k!w<$!xk%fAg00UOS1l!s5$O3Q1kg00UoS1mg00WAS1n!tz%h!t;$XPS1ofDO1Q!tQ%AO2S1p!xk$Y[S1q!sR&!tJ&eO2Q!sU'pO5!ud%rQ!tP&DfAQ1l!z:&sO3Q1mQ!t<'i!t<$ZkS1tfEO1Q1gQ!uS%AO2O1O3O2S1ug00\6S1vfEfDO2S1wg00]LS1x!w=%]gS1yfEO2Q1[fEg00^ES1zQ1<O1S1{!t[%|g00^cS1}!t`$Bg00_<S1~fGO1Q1yO3O1S20!sB+`OS21fHO1Q1zQ!#3G3!s%-8O1!}D$22!s/%O1S2!sr$4O1S25O1S26O3S27!t%+adS28fIO1Q!s@%9!s@+c<S2:fJ!tC%!sg%;O3S2<!sH+dVS2=fK!te&!#3;$;!s%C<O1S2>O1S2?O1S2@!tw'!s$1S2AO3S2BQ1[Q1yg00elS2CfLO1O2S2D!s=+gCS2EfM!s=%FQ!wI$!s@%haS2GQ1UfN!sv%H!xH$j8S2IQ2Hg00jTS2J!vo'!#5B$2K!u@'!s%+!s?&L!s,%MO1S2NO2S2O!x6$2P!tA/k1S2QQ1UfO!sT%RO2Q2IQ2RQ!sU'Sg00lIS2T!yl$Bg00lcS2UQ1Ug00n9S2VQ1Ag00nVS2Wg00olS2XfPfOO2O3!v8$2!zN&M!sw%Yg011BS2ZQ1Ng012LS2[!{0%vfuQ1Eg013XS2\g014_S2]ftfsfrfqfpfofnfmflfIfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUg015oS2^fTO1g0179S2_fSOSO2O4g018US2`!tN+!t;+mfl!s}8Mg019aS2afRfNfM!}t&sO2O4S2bg01;3S2cg01;PS2dfQQ!v>$Q2WQ2XfQfP!#8M$1<fS2e!s6'Q1_!s1&2S2ffSQ1:Q1@!wm$EQ1:f1!#8B&1>?S2gg01?RS2h!s~,SfRO2S2i!w7$!sw$xQ1LQ1MQ1Nf0fT!tS-iO3S2jO5Q!#81$0fTfPQ1UQ2jO1S2k!#4$$i202m'pB0120i211v!s1$1S2lOHS2mO3!#;z$!s+~!s+Xi222a0!tz$2!vY&P!#<4%6!v5%!#<`$I!s+$KQ1OQ1QQ1SQ1VQ1ZQ1^Q1aQ1dQ1jQ1rQ1uQ1wQ1|Q20Q27Q29Q2<Q2BQ2DQ2FQ2PQ2SQ2YQ!{-$Q!{%1Q2\Q!zw7!#>'+R!~]%nfH!{/MQ!{&%Q!z},Q!wR~!wR\i232a1!wL$!#@C&XQ1J!wE,J!s+$!wB~!wB,G!wB-2n!xz&PO2S2o!w>a!#383G!#38<Q2bQ!~5$2lOH!wv~!wvTi242tp!wp$4!#36+;f:f9O5Q1xg01?oS2p!s?&<f;Q1Uf:O1O5g01A9S2q!sA,f:O5!xA~!xA'Q1J!xB1!x8sQ1J!x9~!x9uf0Q!wh+>f=Q1Uf<O1O5Q!wc+?f>f=O5Q!#Ir$@f?f<O4Q1Rf=f?O2!#8W%BfA!sc%@!sc$!#IU&ffCfBQ1cf=O6Q1[Q1\f>Q!#I4$iO2!s8$_fCfBO2Q!#Hx&hO2O2Q1bfEf@!#;e%f!#6|$eQ1MfF!#G5%CO2!#F%+BO2O1fA!sU&gO2O6Q!#HK0DQ!#HF-!#F~-k!#G`$G!#H7'DO2S2rO3Q!#H2&k!s~&h!sP,2r!#;0$!#H/+DQ!#H#2lO2Q1t!#FB$!tw'D!#Gz&Q1vfHfGO2!#B+'fH!#Ge$HQ!#GX$Q!#GP&Q1~!#Ej$yO3O1!s:&21fK!#F@%!s8'8fL!s82:fMO1Q2;!s8,=fNO1Q2AO3!tC%Q2CfO!#BB$!s5%EfP!s5%!td&Q!#E$$Q!#Ce$s!#Ce%s!#Ce%!sM-QQ1UfR!sM%t!sM&t!sM'!#D+&Q2UQ2k!#CZ,PO2O2g01BCg01CPS2u!}r+{fz!}r,yfxfwQ1J!#B@+!#;R+W!sv%FQ19fUO2!#Cj%k!#CjDQ2^fY!~,%XOSO2f0O5Q2u!~2+}f|f{fzfyQ1J!tE$!sx7TQ2afYfUfT!y<&zO2S2vO4Q2cQ2dfX!#CH/XfW!{2$2e!s1+1_!s1&2fZ!#C@9Q2gQ!#C6-ZfYO2S2w!#C69[!tA-wO3S2x!#C6,[fWQ1UQ2xO1!{%%!#C,$!#C$$f0OIg01DES2yQ1Nf1f4!#4T&i252c'pB1125g01EN!vB$p,2AFf}fZfYQ2vfTfFO8!y''!#Nv@!s%M!#Mm:!#N9B2M!#M{6zO1S2{!s@5!s$SS2|fT!{h,\g01F^S2}!yh$!ur22LO1S2~!sa+30O2!sc0Q1G!s^7!u\,3Q2?!tR631!so2g01GhS32!st-25O1S33O1S34!sT5I3S35!sT$!sD7J>S36!sD<KIS37!sD2!uD$2v!tJ$7O1S38O2Q2JQ!#Pv$2@O1S39O2S3:O2!s$1!t$&2|fU!v8/2}fZO1Q!vQ$U!vQ2!s?$1!s?332!s?%4!s?45!s?;6!s?;7!s?2!tH%!~F${O2Q!uT$!uA3Q!|J%4f5O3f0!uJ&W!uJ2]!uJ'X!uJ2]!uJ'X!uJ2]!tW'!s?15!s?;6!s?;7!s?2!uJ-~!uJ<!u2/^!u2'Y!u22^!u2'Y!u22^!t?'!s?15!s?;6!s?;7!s?2!u2,p+01@!u59!wW&8f9!wW'!u>%`!u>'[!u>2a!u>'\!u>2a!tK'!s?15!s?;6!s?;7!s?2!u>1C!u>:!tr/b!tr']!tr2b!t#'!s?15!s?;6!s?;7!s?2!tr1D!tr7!w0&<f=!w0-1Gfd!t{'_!t{2e!t0'`!t{2!s?:6!s?;7!s?2!t{1G!t{8!tW/f!sd'a!tW2!s?:6!s?;7!s?2!tW1H!tW5!vR&@fA!vR-32fh!sm'c!t`2i!s?'d!t`2!s?:7!s?2!t`1K!t`6!t</j!sb'e!t<2!s?:7!s?2!t<1L!t<3!ut&DfE!ut/5fl!sk'g!tE2m!s?'h!tE2!s?1!tE1O!tE4!sy/n!s`'i!sy2!s?1!sy1P!sy1!u>&HfI!u>/6fp!si'k!t&2q!s?'l!t&5S!t&2!s^/r!s^'m!s^5T!s^/!t`&LfM!t`/7ft!sg'o!sg5W!sg/fc!#O,&p+01[fwfv!sP,XO2fqO6!sH/\!#Hr$!sH'YO2fr!tS&QfRO3f0g01LTS3;!sY+hp+01EO3g01M_S3<Q1Np+01FO2g01NkS3=!s8&Gp+01A!t',gO2O4Q1[g01P5S3>g01PRS3?!t$+k!si$Q`O2p+01B!ua5i!ua&g01S1S3@O2!#lS&1TCS3!t:-j!v3'1y!#MM%!s@'!t3%TcS3B!tG+nO!#L@$V2S3CQ1BQ1BO2S3Dg01VRS3EQ3D!v#$ViS3Fp!{y$1O3Q!s?%1!#PK&p+021O2!#HK+61cpB1126g01X7!sM/0!t=$YBS3G!s:/Q!t++Q2}!t6'4g01ZS!vr&N!s?&MO1g01[\S3HQ!s%Ig01\;S3I!#EZ$JO1S3KO1S3LO1S3MO1S3N!#Ew&OO1S3P!#F/+QO4Q2Tg01\ZS3RQ1hQ!vD$g01]1S3SO2S3TQ!u@-2!vm&]PS3U!s0$^cS3V!s0$`5p!}?$1f{!xL%p+01KQ!#xk+!vd'2g01a@!s7&!#Qm/!sM+2O2S3W!#Qn$3Wg01b3Q19O1S3X!}9%!sO'3O2!t~%b\!#|m'f0O2S3Yp+024g01c8!s0$O1O4!#O-$!s5$Q3Y!#cJ+!s\$1O2S3ZQ1:!#RR&p+02!t3$8!#RX'p+027f0p+025Q1J!tP$!t~$!uR$!xZ$p+01o!#Rm'p+01U!#Rp+p!#3U$p+01l!zq$!{8$p+01ip!}7'gp+01fp+01ep+01dp+01cp+01bp+01ap+01`p+01_p+01^p+01]p+0!w5%[p+01Zp+01Yp+01XQ2!sG$WO1Q2!sV$VOSO2fm!#S`/p+02;p+02!v8$9f!uC$7!uU&!uP+!tkVRQ2!s8$Wp+01S!s8$f4!#T9&!t\$!#T<-!s7$p!vN$!#TB$!s72!sz%!s7+!vc$X!#TQH!sQ$!tX$O2S3[!#TW8p+01Y!t_,3[O3S3\!#TZ+p!vt'UQ1UQ3\!#T`:!#6c%1fq!#b1,125!s>&ofpO3i272Hk!s>$7i282H!#3U$8i292s!#fB$9!zE/8!wY&!zE-6Q3Zp!{0$!wo2!zA&p+01n!zF0T!zF1R!va%!zA~!zA$p+01W!zF&V!zF+U!zF$l!zF4!zA%!ui$!}M&3!tu$26!u]&!uX,!tsUQ!zN&!yZ$R!s8$f3!zN/U!zN3Up!#=^$!zN+!s7-!t#%!s7+!vk$W!zNM!{{$VO2S3]!zN=!#]E,3]O3S3^!zN1!sp$T!zN$^!zNDp!zN1g01dSg01e`!t@%!tc,!uN+GO7g01fjQ1M!t|&g01h;!s5&Wf0!u&&xQ2IQ1y!y~&W!#c9'EQ1BQ3A!s>,!#=P1\!s@/1!#D?2!s|'32!s|9!s>+!s|4!s@-4!s|<5!s|:5!s|<5!s|F6!s|:6!s|<6!s|F7!s|:7!s|<7!s|<!sy%!#?S$!sy5!s>+Q1zQ16O1S3_!t%+!#Fw&!sK,30!#F^&1[g01iNS3`Q1M!#@u'!t/$!s$3Q!yJ5X!yJ:X!yJ<X!yJFX!yJ:X!yJ<X!yJFX!yJ:X!yJ<X!yJFX!yJ:X!yJ<X!yJFX!yJ:X!yJ<X!yJCX!yJ:!s_$!yB;X!yB2Q!y=1X!y=5!#4e%qfr!#MG$!yF1Z!yF:Z!yF<Z!yFF[!yF:[!yF<[!yFF[!yF:[!yF<[!yFF[!yF:[!yF<[!yFF[!yF:[!yF<[!yFC[!yF:[!yF?[!yFA[!yF6!x=5\!x=:\!x=<\!x=F\!x=:\!x=<\!x=F\!x=:\!x=<\!x=F\!x=:\!x=<\!x=C\!x=:\!x=?\!x=A\!x=3!~[&ufv!~[1!wl%^!xF:^!xF<^!xFF_!xF:_!xF<_!xFF_!xF:_!xF<_!xFF_!xF:_!xF<_!xFC_!xF:_!xF?_!xFA_!xF4!w=5`!w=:`!w=<`!w=F`!w=:`!w=<`!w=F`!w=:`!w=<`!w=C`!w=:`!w=?`!w=A`!w=1!|[&yfz!|[2!vl$b!wF:b!wF<b!wFFc!wF:c!wF<c!wFFc!wF:c!wF<c!wFCc!wF:c!wF?c!wFAc!wF2!v=5d!v=:d!v=<d!v=Fd!v=:d!v=<d!v=Cd!v=:d!v=?d!v=Ad!v=/!z[&}f~!z[2!ul$f!vF:f!vF<f!vFFg!vF:g!vF<g!vFCg!vF:g!vF?g!vFAg!vF0!u=5h!u=:h!u=<h!u=Ch!u=:h!u=?h!u=Ah!u=,!x[%p+01Bp+01C!xa2!tr$j!uL:j!uL<j!uLCk!uL:k!uL?k!uLAk!uL,g01j[S3aQ2TQ!#jc%!#jS/!$Ty$3bQ3UO2S3cQ3VO!#og'gQ3bO1S3d!s1$UO1O2S3e!s3$V!s3%fg01kBS3gQ3SQ1BQ2TQ1g!#Su$kgS3hQ3cQ3eg01lIS3iQ3S!s%&1B!s%%g01loS3j!s\$!s%%\g01mOS3kQ3bQ3dg01n2S3l!v;$dO2Q3U!t\'Q!s<%!tj-mOBQ3V!to'!sF-!t}&nO<fMO4Q3fQ!v1%!$>i'!#_E4!#iz$!$[a+S3o!$?0$p!#rq$S3p!vH&gQ3oO1S3q!s1$pO1S3rO2S3sQ!v64Q3hQ3oQ3q!tj&3qO2Q3pQ3r!s7'rO2O<p+01HO4Q3sg01nLS3t!x$5R!x$%uO1!tS$y!tK$u!yd$3t!uv%!s>,!uv&vQ!sp%!u;%lO2S3w!sN0w!sf+U!s>0!v~&x!sf'!vR9!#d/%!vR/y!sm0yO1!zQ$o1S3z!#F}$23!|J+!sM$!s;+!s8,8O2S3{!s4'!#Gw%25!s^&O2!$K&-Q3z!{k%24!|O+[!||+24!s~/_O2S3|!s~,!sI%6!s^&!s~1g01obS3}Q2KQ!$9L$~!}}'KO2S40!sm'9!#rw$1y!}R$!sc%S41!s/'!t]+!s\$3g020JS44g020fS45!t,%f1O3pB0000i2:2HapB012:S46Q43Q44!t9':O2S47!#de,:S48Q3zfT!vo-fTO2Q!v\-fV!vT:37p+028!wT2!s;'!sk1!s>&:!wI<36p+029!ss2!s;'!ss3!s>$;!ss:!w9$2NO2S49Q!w-+2N!w-+2O!w-,:!s/';!vI&!vq%2N!vq,!vk'<!vk02OO2S4=!vk1>!uA$5p+02<!uA2!s;'!uA3!s>$>!v6<1Gp+02=!ss1!s;+!ss2!s>%?!ss8f3Q3lg021JS4?g0220S4@!yo'O2Q40eS4AO1S4BQ4:f9Q!s3%CQ41!#6{&lg022QS4DO1Q1CQ4DO1g023=S4EQ1Bg023[S4FQ1Bf2O2S4Gf1g0249S4H!$R<$4S4Ig024WS4J!s8$g0255S4Kg025YS4L!s;'6DS4Mg026cS4NQ4Ng027CS4Og027cS4PQ!sQ&Q4MQ!sG$Q!sB$8GS4Q!tX%92S4R!s1&US4!#96$4O2S4TQ!s?':8S4U!s?$!$J+@!$n5&O1O1S4VO!$Fe04WO2Q!sn%3!t/$XO3S4YO3g02:[S4ZQ!tL&!$o=%2S4[O4g02;BS4\O7g02;bS4]Q4NO1Q!uR9Q!uM$!u/%Q4TQ!u,+22O1S4^O2O3Q4ZQ4[O4Q4\O7O8g02<D!sr,!zk$_g02<ff0f2!xy%=XS4`g02>8S4aO2Q1EQ!s6%Xf0f!y&$aO3dg02?D!t>$yf1O3O4S4bi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x!$dg$>i2?4__x!#r9$?!ys'[Q1\f0Q1\Q4W!vh&cO2f!#6|&\f1Q4^O2f!{=/12>!s+$?f0f^!|n$f`O3i2@7__arith!tM$@i2A7__sat20!s7$Ai2B!s7%15!s7$Bi2C!s7&2!s7$Ci2D!s7&3!s7$Di2E!s7&4!s7$E!s_'F!s=&6!s7$Fi2G!s7&7!s7$Gi2H!s7&8!s7$Hi2I!s7&9!s7$I!tb'J!ts&1!s7$Ji2K!s7&!tb%Ki2L5cstr!t`%Li2M!s5$!sD%Mi2N!s5$!sd%Ni2O!s5$!uh%Oi2P4cstr!s4$Pi2Q5ROOM!sC%Qi2R4FRS!s4%R!w5%p+01g!w8%I!#x\'bp+01mp+01hfJ!#E;'34!#@o%!#EK+!#hs$nO!#hs$!sE4!#]]$!$:`&!sE55!sE&g02?cS4dQ2KQ26O2S4e!sU76!st'!sE97!t;@!#G#$!sE$0!sE-[!s0$fK!#G=&O!#Ii1Hp+01!$<>'!uy%k!uy421!uy-l!uy4!sE%4!sE75!sE'!uJ'l!ui4!sE>7!t'@!#@E$1!ui-l!ui+lfN!ui2!uH22!uH-m!uH52!tC-m!uH52!u%-m!uH5!sE=7!t'@!uH%2!uH-m!uH+mfO!x19Lp+01!$?g-!uW%4!uW-o!uW55!tR,20!uW55!u8,!sE26!sEA7!t'@!uW%5!uW,!sE%[!s0$fR!ww9!u#%6!sz-1!u#56!t`-1!u#5!sE=7!t'@!#GA,0!sE-!u#$1fS!wV7Pp+01Q!$K//p!#E7&!t1&3!u659!to-4!u65!sE=7!sE'!t''4!u659!u6-4!u6+4fV!w58!t^$:!t?-5!t^5!sE=!#GG+4!sE6!t^%:!t^-5!t^+5!$ey$!vl1Tp+01U!$L#/p!#Em%!tN'7!tm5=!sE-8!tm5=!tm-8!tm5=!tm-8!tm+8fZ!vK6!t=$>!t=-9!t=5>!t=-9!t=5>!t=-9!t=+9f[!v&3Xp+01Y!$Lk/p+02@!tL-;!tL5A!tL-<!tL5A!tL-<!tL+<f^!ua4!st$B!st-=!st5B!st-=!st+=f_!u@1\p+01]!$MK/p+02D!t'-?!t'5E!t'-@!t'+@fb!tw1!sS%F!sS-A!sS+Afc!tV/`p+01a!tV-!sb%H!sb-C!sb+DffO2g02@@p+02I!sO$p!$:W&mp+01l!$}&%2A]S4f!sL$O1!s8%BnS4gQ26Q26g02DGS4h!sF&!ss,O5g02EXS4i!s5$Q!sI1O3!u]'!t%%J!t%$Q!s|'!sT&J!sT%J!sY%5Q!sr%I!sD2O3!u|/ep+01f!u|$!t%%L!t%8M!sc%M!sH%!t%'L!sD2!$vx$!sc4N!sE%N!sJ%!sc'M!sD2O3!td,ip+01j!td%!sr1P!sT%Pp+02O!sr+P!sD&Q!sD%QO3g02G!sP,Rp+02!#:\$p!$Jd$2HE!xe$!$w$%!sK$!#L{$j!#Sk$4j!#Sk$+020O3p!$B`%2BO8g02H`!t%,!y-$J4S4kQ3C!#[`$O2S4l!#[e%S!sK&Q4l!#_c:f0!%<90!u9%2O2i2S1!$Dk$S!tO$g02JPS4m!sy$!ui&S!ui%SO3S4ng02KgS4o!tG/O6!#a';4n!tG5P!z$$4kQ!u8+T!t-%!u8%!$Cc-3;p+03:p+039!$Cc%tO2S4pp+03!$K6%32p+03!tq$!t}$gp+02!z#$ep+02dp+02cp+02bp+02ap+02!vz$_!u4$!$Cf$2Wp!uF+ft!$Cf,2!$K6+f1!$CY&2Vp+02!$K%,!s7,!x<$!$K%Ff3!$CI;2!$Jq+f3O3S4q!$CH/2Y!t;$Q1UQ4q!$CHBp+022!$CK0!x\%foQ!xT%S!xT&T!xT%TO3Q!xL%!w['O6!wZ2!wU%p+03!$H?&s!un$3!$H?%!wR$3!ty$!wRP^p+02!$H?%!vp%!|c$Qfs!wW/!ys/!u7$T!u7&U!u7%UO!vR$r!wq&!}-$!$HL,!s7,!wq$!$HLG!t6%V!t6&W!t6%WO3S4s!x3=!$HV,4sO3S4t!x41!{_%!x4$t!x4G1!$HY22MFS4u!}02!v#&!#Y9$v!}&,RO2S4wO2S4xg02NUQ4vg02O:Q4rO1Q4wg02PIp!{j'!vq3f2f4O6f!tt$g02Q`S4yQ4xO1g02R!yC$!|N$!#5:$ft!}S-2XfZp!$P<&Qfpp+02A!yV+5p+034p+033!~#1np+02!w<$lp+02kp+02jp+02ip!~EX!yq$]p+02\p+02[p+02Zp!|Z&1Ap+01Bg02TD!{K%,2AFp!#4+%!#nu$CO5O[g02U\S4zQ1NQ2\g02VeS4{!yU$@Q4{Q1DQ1D!s/1:Q1:!s/~!s/>!{8%2\fAg02W?S4|g02XIS4}p!vf&1Gp+03IQ1Jf=!%<o$f9f8f7f6f5f4f3f2f1f0OBp+02!%EP%g02Y\O2S4~!$TM$2kO1Q4]Q1:O1S50f@g02[1S51Q1NO1O7!|#$g02\ES52g02]QS53Q3Dg02^1S54!#]n$!x-'1GO4Q1lQ3DO1S55O3p+02jf@!sl'^QS56!#=V$!s=+Q3<Q1Nf@O2S57!s6$=!s6$!sz$!#ZA%Gg02_]S58!#c<65O1S59O1S5:!#c7,5;O2S5<O4g02`;S5!s{%Q5<g02aIS5>!vc'2gf?f>!#5L'2!{3+4!{G+6!{v$p+038!{`+:p+03Cp+03Dp+03KOAO4!#Iv&O2i2T3y3!#a@$TO2i2U3y3!~v%UO2i2V3y29!s5$VO2i2W3y17!s5$WO2i2X3y16!s5$XO2i2Y3y14!s5$YO2i2Z3y13!s5$ZO2i2[3y1!#3~$[O2i2\3y1!tF%\O2i2]3y1!tF%]O2i2^2y!t6%^O2i2_2y!t5%_O2i2`2y!#9Q$`O2i2a2y!sm%aO2i2b4j128!s6$bO2i2c4jsp!s~%cO2i2d2m!sT%dO2i2e2ms!s4$eQ!zs$b[S5?!vX$Q!#>70!#3E7!$]V-2!%8h,p!#=8$p!#3d~!#3d%OOp+02Z!#9@&_O2S5@!|?&YO1Q5!#8o%!|5/2\!}e%Q4|Q!ud%;!#<K%v!#<K$9!uk&!y_$6!uu2!uk0Y!uk1W!sf%!tB$op!uu|!uk%\Q!u`+[!u`+Z!u`,S5Af0O3S5BQ4k!ue0<!ue&w!t}%:!ue&8!uj7!ue0Z!ue1XO!#9='!uj~^!ue%]!ue,\!ue+[!ue,!uX$!#8~%Q4!#8y~!#8yhQ4|Q!#8o$mp+01Kp+03M!#8oF30Q!#8b'o!v$$f@!{F01xQ52Q53Q3DQ!#8F-h!t6$O4Q!#8>&n!#8#&!#89'!s8,!#8/2h!$s9'!#7V$CO4Q!#7Q'CQ!#7L$!xd$k!#7L&!#78@;p+03<p+03=p+03!sX$Gp+03Hp+03O!#7L0pB!#7E$!s-$U!s-&V!s-&W!s-&X!s-&Y!s-&ZO!#6l'!s-$\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&eS5Df0O!#8$$e!w`&6i2f1H!s9$f!s?%Q2\Q5B!zR~!zR~!}q$!~t%L!#@CGo!zR,n!zROg!t6$!zR-m!zR4m!zR<g!zR&J!zR&E!zR/E!zR&lp+02j!zR'4!zWTF!zW+N!zR~!zRfFf!#K~0eg02ce!%Z@,!uI+<!#;F%5AO2S5GO4!sH6!zo~!zoxkp+01Ip+03K!zoHn!zo,m!zoOf!t6$!zo-l!zo4l!zo<f!zo&I!zo&H!zo/H!zo&kp+02i!zo'!#F_J!zt,Ep!zt'M!zo~!zofIO4p!%'%'g02e8!#Oy0!zH&5GQ5Ip+02Rf0O8ftQ!%W^+p!#9/&=Q5Ff0O5g02f!$>_'3?!sF$Q5D!#7H$Q4{Q2\Q2\Q1x!{F~!{Fynp!#xp%3N!#>cG1!{F+30!{FOi!t6$!{F-o!{F4o!{F<i!{F&L!{F&J!{F/J!{F&n!|2%!{F&!#>^O!x?$Hp+03!~H$P!{F~!{F^S5K!s1$ef0O1!zi/@!u:$!xJ&0O2S5Lf2O5!s`&eO2Q!z`/5K!sb/A!sg$Q5Lf3!sX,!#]K%!wn$7O3f0!sa&4!{@~!{@s30p+0!yo$3P!{@H3!{@,2!{@Ok!t6$!{@,31!{@3!s8-!{@3k!{@&N!{@&M!{@/M!{@%!#Lr$n!{@'!{6K!y+$!xM$Jp+03Kp+03R!{@~!{@^!zO/Cp+03BQ5Lf5O!#~X%4!z5~!z5iB!z5,1p+01Op+03Q!z5H4!z5,3!z5Ol!t6$!z5-2!z542!z5<l!z5&O!z5&N!z5/N!z5&1!#7;$!z5&!z0P!uP$!z0$Lp+03S!z5~!z5jDp+03C!x=&1O2S5Of6O!%<m&7p+02;!#ya$!zK~!zKiD!zK,3p+01Q!wI$!zKH6!zK,5!zKOn!t6$!zK-4!zK44!zK<n!zK&Q!zK&P!zK/P!zK&!#6X%!zK&!zAK!#eu+Mp+03!tW$U!zK~!zK_4!yo~!yoiE!yo,4p!%AC%3T!yoH7!yo,6!yoOo!t6$!yo-5!yo45!yo<o!yo&R!yo&Q!yo/Q!yo&4p+032!yo'!yjPEp!yj'Op+03V!yo~!yo\!#5:-Hp+03G!x;&5O2f:!#57';p+02?!#U>&f0!zF~!zFeG!zF,6p!$=Y%3V!zFH9!zF,8!zFN!#=l$T!zF-7!zF47!zF;31!zF&T!zF&R!zF/R!zF&6p+034!zF'!z<K!#\4+Pp+03Qp+03X!zF~!zFV!y^~!y^bH!y^,7p!%L+%3W!y^H:!y^,9!y^%A!y^H2!t6$!y^-8fA!y^2!s8+!#{]$A!#G&$!ye%!xv$2!ye&U!ye&S!ye+AQ5S!ye&7p+035!ye'!y`PHp!y`'Rp+03Y!ye~!yeT!#4}-Lp!#_|$!x:$9O2f>!#4}'?p+02C!#4}-!z<~!z<ZJ!z<,9p+!%SL$3Y!z<H<!z<,;!z<%C!z<H4!t6$!z<-:fC!z<2!s8+!z<%C!z</!yH$4!z<&W!z<&T!z<+CQ5T!z<&9p+037!z<'!z2KIp!#Qc&Sp+03!xS$[!z<~!z<N!yT~!yTYK!yT,:p!$Ny%3Z!yTH=!yT,<!yT%D!yTH5!t6$!yT-;fD!yT2!s8+!yT%D!yT/!xe$5!yT&X!yT&U!yT+DQ5U!yT&:p+038f@!yT%!yOPKp!yO'Up+03\!yT~!yTL!#4b-Pp+03O!x2&=O2fB!#4b'Cp+02G!#4b4!z'~!z'KM!z',<p!%f#%3\!z'H?!z',>!z'%F!z'H7!t6$!z'-=fF!z'2!s8+!z'%F!z'/!y7$7!z'&Z!z'&V!z'+FQ5V!z'&<p+03:fB!z'%!yyKLp!#Pb&Vp+03Wp+03^!z'~!z'F!yC~!yCPN!yC,=p+!%lI$3]!yCH@!yC,?!yC%G!yCH8!t6$!yC->fG!yC2!s8+!yC%G!yC/!xT$8!yC&[!yC&W!yC+GQ5W!yC&=p+03;fCf?p!y>S!tT$!y>$Xp+03_!yC~!yCD!#4@-!s'$S!#j]&O2fF!#4@'Gp+02K!#4@-!yr~!yrHP!yr,?p!%sG%3_!yrHB!yr,A!yr%I!yrH:!t6$!yr-@fI!yr2!s8+!yr%I!yr/!x~$:!yr&]!yr&X!yr+IQ5X!yr&!yi$=fE!#I[$!yhKOp!#9L&Yp+03Zp+03a!yr~!yr>!y2~!y2GQ!y2,@p!%wc%3`Q1Jf>!y2CC!y2,B!y2%J!y2H;!t6$!y2-A!$~,&!y2+!s8+!y2%J!y2/!xC$;!y2&^!y2&Y!y2+JQ5Y!y2&@p+03>fFf!tE$!y,PQp!y,'[p+03b!y2~!y2<!#3v-Xp!#Sk$!#b0$O2fJ!#3v'Kp+02O!#3v~!#3v@!ya+S!ya,Bp!$l4%3bQ1Jf@!yaCE!ya,D!ya%L!yaH=!t6$!ya-CfL!ya2!s8+!ya%L!ya/!xm$=!ya&`!ya&Z!ya+LQ5Z!ya&!#<W$fH!#H^$!yWKRp!#NT&\p+03]p+03d!ya~!ya6!xy~!xy>T!xy,Cp!&+P%3cQ1JfAf=!xyAF!xy,E!xy%M!xyH>!t6$!xy-DfM!xy2!s8+!xy%M!xy/!x2$>!xy&a!xy&[!xy+MQ5[!xy&Cp+03AfIfEp!xtS!~%$!xt$!uV$e!xy~!xy4!#3T-!zL$[!wr&IO2fN!#3T'Op!$np$!#3T~!#3T5!yP+V!yP,Ep!&3+%3eQ1JfCf?!yPAH!yP,G!yP%O!yPH@!t6$!yP-FfO!yP2!s8+!yP%O!yP/!x\$@!yP&c!yP&\!yP+OQ5\!yP&!yG$CfK!#Ga$!yFKUp!#MF&_p+03`p+03g!yP~!yP-!xh~!xh5W!xh,Fp!&8s%3fQ1JfDf@f<!xh?I!xh,H!xh%P!xhHA!t6$!xh-GfP!xh2!s8+!xh%P!xh/!wy$A!xh&d!xh&]!xh+PQ5]!xh&Fp+03DfLfHp!xcSWp!xc'ap+03h!xh~!xh+!#32-!tI$_!#Wy&O2fR!#32'Sp!$r,$!#32~!#32+!y?+Y!y?,Hp!&?>%3hQ1JfFfBf>!y??K!y?,J!y?%R!y?HC!t6$!y?-IfR!y?2!s8+!y?%R!y?/!xK$C!y?&f!y?&^!y?+RQ5^!y?&!y6$Ff!#Fd%!y5KXp!#L8&bp+03cp+03j!y?~]!~y~!xW-Z!xW,Ip!&Dt%3iQ1JfG!#8\%!xW<L!xW,K!xW%S!xWHD!t6$!xW-JfS!xW2!s8+!xW%S!xW/!wh$D!xW&g!xW&_!xW+SQ5_!xW&Ip+03GfOfKp!xRSZp!xR'dp+03k!xW~]!~h/!t<$c!#PF&O2fV!~h+Wp+02[!~h~Q!y-/\!y-,Kp!%3Y%3kQ1JfIfEfAf=!y-=N!y-,M!y-%U!y-HF!t6$!y--LfU!y-2!s8+!y-%U!y-/!x:$F!y-&i!y-&`!y-+UQ5`!y-&!x}$IfQ!#Eg$!x|K[p!#C\&ep+03fp+03m!y-y!xF~]!xF,Lp!%%2%3lQ1Jf!#8%+!xF:O!xF,N!xF%V!xFHG!t6$!xF-MfV!xF2!s8+!xF%V!xF/!wW$G!xF&j!xF&a!xF+VQ5a!xF&Lp+03JfRf!sz$!xAP]p!xA'gp+03n!xFw!~F/h!t9$!wZ&UO2fZ!~F+[p+02_!~Fy!xu+_!xu,Np!%th%3nQ1JfLfH!#D;%!xu:Q!xu,P!xu%X!xuHI!t6$!xu-OfX!xu2!s8+!xu%X!xu/!x%$I!xu&l!xu&b!xu+XQ5b!xu&!#30%T!#Dj$!xkK!uG$_p!wb'ip+040!xuq!x5u`!x5,Op!%Gq%3oQ1JfM!#7N,!x58R!x5,Q!x5%Y!x5HJ!t6$!x5-PfY!x52!s8+!x5%Y!x5/!wF$J!x5&m!x5&c!x5+YQ5c!x5&Op!~w$UfQp!x0S`p!x0&3jp+041!x5o!}|/!|D$k!#GY&O2f^!}|+_p+02c!}|p!xd+b!xd,Qp!%H$%41Q1JfOfK!#C>'!xd8T!xd,S!xd%[!xdHL!t6$!xd-Rf[!xd2!s8+!xd%[!xd/!wp$L!xd&o!xd&d!xd+[Q5d!xd&!x[$OfW!#Cm$!xZKap!#Hf&kp!w^&43!xdi!w|lc!w|,Rp!%RZ%42Q1JfP!#6s/!w|6U!w|,T!w|%\!w|HM!t6$!w|-Sf\!w|2!s8+!w|%\!w|/!w5$M!w|%20!w|&e!w|+\Q5e!w|&Rp!~U$Xf!{}$!wwPcp!|W'mp+044!w|g!}Z-40p!#5i$!#A4$O2fb!}Z+cp+02g!}Zg!xS+e!xS,Tp!&nD%44Q1JfRfN!#BA,!xS6W!xS,V!xS%^!xSHO!t6$!xS-Uf^!xS2!s8+!xS%^!xS/!t?$O!xS&2!xS&f!xS+^Q5f!xS&!xJ$RfZ!#Bp$!xIKdp!#GX&np+03op+046!xSa!wkcf!wk,Up!$vN%45Q1JfS!#6@1!wk4X!wk,W!wk%_!wkHP!t6$!wk-Vf_!wk2!s8+!wk%_!wk/!v|$P!wk&3!wk&g!wk+_Q5g!wk&Up!~3$[fWp!wfSfp!wf'0p+047!wk_!}8/4p+043!wB&aO2ff!}8+gp+02k!}8^!xB+h!xB,Wp!%]?%47Q1JfUfQ!#AD/!xB4Z!xB,!%@O$fa!xBHR!t6$!xB-Xfa!xB2!s8+!xB%a!xB/!wN$R!xB&5!xB&h!xB+aQ5h!xB&!x9$Uf]!#As$!x8Kgp!#FJ%41p+042p+049!xBY!wZZi!wZ,Xp!%ax%48Q1JfV!#5e3!wZ2[!wZ,Z!wZ%b!wZHS!t6$!wZ-Yfb!wZ2!s8+!wZ%b!wZ/!vk$S!wZ&6!wZ&i!wZ+bQ5i!wZ&Xp!}i$^fZp!wUR!#Jy$!wU$3p+04:!wZW!|n/8!{Q&!#9w$O2fj!|n+kp+02o!|nU!x1+k!x1,Zp!'&W%4:Q1JfXfT!#@G1!x12]!x1,!%Dm$fd!x1HU!t6$!x1-[fd!x12!s8+!x1%d!x1/!w=$U!x1&8!x1&j!x1+dQ5j!x1&!x$$Xf`!#@v$!x#J3jp!#E<%!#5-$5p+04<!x1Q!wIQl!wI,[p!'+<%4;Q1JfY!#525!wI0^!wI,]!wI%e!wIHV!t6$!wI-\fe!wI2!s8+!wI%e!wI/!vZ$V!wI&9!wI&k!wI+eQ5k!wI&[p!}G$af]p!wDR!#IZ$!wD$6p+04=!wIO!|L/<!vm&!#4`$O2fn!|L+op+033!|LL!wx+n!wx,]p!'8[%4=Q1Jf[fW!#?J3!wx0`!wx,_!wx%g!wxHX!t6$!wx-^fg!wx2!s8+!wx%g!wx/!w+$X!wx&;!wx&l!wx+gQ5l!wx&!wo$[fc!#?y$!wnJ3mp!#D-%47!#4`'?!wxI!w8Ho!w8,^p+02!xC$>Q1Jf\!#4W7!w8-a!w8,`!w8%h!w8HY!t6$!w8-_fh!w82!s8+!w8%h!w8/!vI$Y!w8&<!w8&m!w8+hQ5m!w8&!#6@$fdf`p!w3R!#CS$!w3$9p+04@!w8G!|&/@!wn$!w&&mO2fr!|&+sp+037!|&C!wg+q!wg,`p+02>!t,$Q1Jf^fZ!#>M5!wg-c!wg,b!wg%j!wgH[!t6$!wg-afj!wg2!s8+!wg%j!wg/!vs$[!wg&>!wg&n!wg+jQ5n!wg&!w^$^ff!#>|$!w]K0p!#Bx&:p+04;p+04B!wgA!w#?r!w#,ap+02?p+04AQ1Jf_!#3|9!w#+d!w#,c!w#%k!w#H!v8$?!w#-bfk!w#2!s8+!w#%k!w#/!v8$\!w#&?!w#&o!w#+kQ5o!w#&ap!|[$gfc!vzT2!vz+!~q$C!w#?!{`/D!sT$!z{'O2fv!{`+wp+03;!{`:!wV+t!wV,cp!%rv%4CQ1Jfaf]!#=P7!wV+f!wV,e!wV%m!wVH^!t6$!wV-dfm!wV2!s8+!wV%m!wV/!vb$^!wV&A!wV&p!wV+mQ5p!wV&!wM$afi!#>#$!wLK3p!#Aj&=p+04!~`$E!wV9!vn6u!vn,dp+02B!wl$Q1Jfb!#3I;!vn&g!vn,f!vn%n!vnH_!t6$!vn-efn!vn2!s8+!vn%n!vn/!v#$_!vn&B!vn&q!vn+nQ5q!vn&dp!|9$jff!viT5!vi+!~O$F!vn7!{>/Hp+04!%%_&uO2fz!{>+{p+03!%%_/!wE-w!wE,fp+02!|-$FQ1Jfdf`!#<S9!wE&i!wE,h!wE%p!wEHa!t6$!wE-gfp!wE2!s8+!wE%p!wE/p!sj$!wE&D!wE&r!wE+pQ5r!wE&!w<$dfl!#=&$!w;K6p!#@\&@p+04!~>$H!wE1!v],x!v],gp+02E!wM&Jfe!~n=!v]%j!v],i!v]%q!v]Hb!t6$!v]-hfq!v]2!s8+!v]%q!v]/q!sj$!v]&E!v]&s!v]+qQ5s!v]&gp!{o$mfi!vXT8!vX+!~,$I!v]/!zt/Lp+04!${V&yO2f~!zt'p+01@p+03!${Y/!sN$z!w:,ip+02G!t1$Q1Jfgfc!#;\:!w:%l!w:,k!w:%s!w:1H!%r<%!t,%jp!&?v%4JQ1Jfh!{z=!t,%m!t,,l!t,%t!t,,!%QB&!xB7!}1$!%^I,3lfuO3S5t!xE0!s;$!xE,u!xE/u!sm$!xE&!%^S&u!xE+uQ5u!xE&k!vW$fqfm!x1E9p!#@U/<p+04!{I$Fp+04!%^S,S5v!xH1Pp+04OQ5Op!&,^$!xD,Dp+03GO3S5w!xG%!s+%i2g3ms!%|?$g!vG<e!wX$!vG-kft!{c2!s8+!vD%t!vD/t!sj$!vD&H!vD&x!vD+tQ5x!vD&jp!|V$pflp!{TI!vI2D!vI+L!{c01xQ5tQ5v!vJ6!{D$!z;,lp!&EJ%4LQ1Jfjff!#;X:!z;%!%mN+3!%mN%v!{B-2!wN'!w<'f0!w$9hp+02!%u1,3nfw!w$2ofx!w$/x!w$/x!yt$!w$&!%]S&y!w$+xQ5y!w$&n!u[$ftfpp!z7I!#?D+?p!#;8&I!v^$!w$,!tv/40fy!tv/y!tv/y!xS$!tv&M!tv&z!tv+yQ5z!tv&op+03mfufq!tqT@!tq+!x6$Q!tv'!xk/!s'$S!xk240p!&IO%4PQ1Jfn!xm=!xk$4!%Zh+4!%Zh%z!xk3G!};/Hp+03!$p6-!vS+2f{!vS/|!vS/|!v%$!vS&P!vS&{!vS+|Q5{!vS%!|?%0fx!}$$!vDG!#8{+Cp!#8g&Mp+04T!vS+!tb+}!tb/!|:$!%Mf%2!%Mf&|!tb+}Q5|!tb&!}v$1fyfu!t]TD!t]+!vB$!%Mf%!x5/Xp+04W!x534p!&CV%4TQ1Jfr!x7=!x5%!%JR+4!%JR%~!x53K!x5/Lp+03!$hM-!v?$p!+2r%!vB'p!&>+%4!%Bt%2!%Bt&}!vE'!sH$Q5}!vH&!}C$4f|!~+$!v9G!#8b+Gp!#5#&Qp+04!%Bw%!tY0!sb$!%=h%2!%=h&~!tY/BQ5~!tY&!|~$5f}!}g$!tTQH!tT+!wH$YOA!%wE/4\p+04[!wy38p!&HV%4XQ1Jfv!w{=!wy%;!wy,:!wy$p+01C!w|3O!w|/Pp+03!$`u-!v9+!u=$!%9e%2!%9e$!v6/E!s@&!%3Q$!v@&:!u+'1A!}W$!v4G!#4B+Kp!#42&Up+04\!vC3_p+04^!vC3;p!&Dt%4[Q1Jfyfufqfmfi!#Ft4!vC%>!vC,=!vC+F!vC3RO5g02gX!&[x$4<O1Q!'8{;4`O2O2S60!'8{$61!'8{160O1S62!'37,63!'4+,64!'5f861Q63Q!'8l6Q!'8g0Q3kQ60Q62!'6&%62!'8]1!'8M2nO<p+02^O4Q64!'8@>4m!w$$!&KS$4<O1!s,%3!'4v'65!&LP'49O2S66!uo&gQ65O1S67!s1$6O1S68O2S69!ub:5Q67!u5'7O2Q66Q68!s7'8!'8J&YO4Q69!'6k;!t}%<!t}&=!t}%=!t}/:!'6u-6:!',q$!'9;44c!x@%;!sU0;!sU'!vd%!'9'/4=O2S6<!sV0<O1S6=!'9-,3xQ!'8,&4CO!'8,44C!'/R3!s>%EO!'7z?4DO!'7z44D!ss%!'7o24FO!'7o6Q3~Q42Q46Q48Q3zp+02e!to-!s6$!tj1p+02g!'63>4HO!'6344H!uZ5!s>$JO!'63?4IO!'6344I!ss5!s>$K!ss949Q4;Q4<Q!'4q,4LO!'4q44L!t#5!s>$NO!'4q?4MO!'4q44M!ss4!s>%O!tt:BQ4:Q4CQ41p-0p-0!~T$lQ!'4@-Q!'40$!{;$>Q!'3o%Q4K!'3:9hhS6?!'1&8!'1A?!'18$yO2S6@g02iLS6AQ4T!'16%S6BQ!s}9g02j3S6C!sB7f3O6S6DQ!t_X!'2z030O2O3S6EQ4Zg02jWS6F!u-,2KO2S6GQ12Q2@O1O3S6H!u0+IQ!tl:4O6S6JO7O7O7Q!'4_&!tzW6@Q4Z!vK/K!uRBTQ6AQ!tq+O7O8Q4_Q4bpB212;!s+$<!s+$=pB!'3h$h4__p!#Q^$hi2i4__p!#_v$i!yO-!'Mn%f0O2S6LQ1xf1Q1!&p[%f0!vb$S6M!'Am$6Nf!#\F-[!'5d$2S6OQ2If1!'Nl%!zl+!'4H&h!s+$if!',<$!'N2-4Q!&J;$!'O'/4QO!'O'-!s:+p+02VO!'4$$@i2j8!'4J%!'3j$ji2k!s8'!'2l$ki2l!s8&2!'3l$li2m!sJ'!'2G$mi2n!s8'!'3;$n!sb'o!s>'!'3q$oi2p!s8'!tR%pi2q!s8'!'6A$qi2r!s8'!'5a$r!tj's!s>'!'5W$si2t!s8'!tj%!'8t$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$!$mJ%1[g02k:g02lCS6P!#?q+O1S6Q!&o%$6Qg02mMO2O2g02nc!+'m$4=!+jg$p+04:O2Q68p!#D}&[p+03fO7!y-+Q1t!sX$O!'%O,yQ68!#@P+!sF'!s;$!so$!y9%g02oo!#;y$!&7C%4bp!#G@%1I!#T~449p+02\!#T~+!s7%jp+02gf@f<g03!#J;$!sO%Q55!+BD,4bO2S6R!#=<-!s8$S!sW$!{P&1[!ui$f0!v<$!&ff$]!tz%32S!sH,;f1!sH%1Q3@!#>&$TQ1kg032mf1O1!s2%4B!tN/d!'=>&kg035Q!tW/dO2S6Uf1!t6$6bQ!s2%!|W&!#Df16UO2S6V!#DZ%W!#DZ2VO1S6X!#DZ-Y!#DZ-Z!#Av9WQ6Y!#DZKVQ6X!#B:&X!#DZHbO4Q6Z!#DZD?!#B[%@!#B[$@!#B[-[Q6<!#DM+[O1S6\Q6=O2S6]!uM:[Q6\!tx'\O2Q6<Q6=!s7'=!#DE&]O4Q6]!#DEA@!th&A!th%A!th/^!#C>/^!#DE;g!yA%_!sU0_!#DE>AO2S6`!sV0`!sV+!#DB2GO!#DB5G!#DB9IO!#DB@HO!#DB5H!#DB9JO!#DBIi!#DB1i!#DB4k!#DB?!#BL2!s;'!#DB7!#BL<!#Cm$!#BL1!s;+!#DB7!#BL:!#DB6PO!#DB5P!#DB9RO!#DB@QO!#DB5Q!#DB9SO!#DBH!s%2!~N,!s%553Q4Dg038:S6ag038fS6bQ1Bg039OS6cQ1BQ3OO2Q!s<$Q!s7&HQ3I!|+%d!s9'I!#BL$eO3g03:8S6fO2!#Eo&O3S6g!#Et+EQ1B!s+7FQ1Bf4O2S6hf9Q!'S9+6if3!sJ08O2S6j!sJ1kO4f2!sv66O2S6l!sR/!s^1mO4f1!t\<5O2S6n!sd3!sG-9O2S6o!sG/O4S6p!sL,!sR-7O2S6q!tY=rO4O4!#H~A!#G@XT!'Ry/S6s!sVB[Q6A!'Tc&!uy$t!#EO'!#Fu'!tnn6@!t>-7O2!tv+u!#HW:;O6S6v!t\~!t\'!+x1$<O1S6wO1!ti-x!ti;<O6S6y!ti~!ti'3Q!ta2z!ta;=O6S6{!vL~!vL,59O1S6|!td-}!td;>O6S6~!td~!td&5:!t\,70!t\;?O6S71!yh~!yh-6!w}/72!ta;@O6S73!ta|4ZQ!~6+!tQ;AO6S74!tQE!#TGE6t!#TG&8O2S75!'`>%!'b]F!s%d33O1!s$aS76O2S77!vN'!#USA!#6`H!su+O7O8!s$3!#U6@!s+$?i2u4__x!&mn$ui2v4__x!'#5$vi2w4__x!&~5$wi2x4__x!&~Q$xi2y4__x!&~m$yi2z4__x!&~A$zi2{4__x!'$P${!#V>$!#V6$i2|4__p!t<%|i2}4__p!t<%}i2~4__p!t<%~i304__p!t<$30i314__p!t<$3!#@1T1xQ1[f0f1O2S78Q2If1!#W/$S79!#Wh+4O2S7:f:!#Q_$!s:%:O2S7;f!'L$%7;f>!s0+@!s0+B!s0+!%{Z%1[Q1yf9O2S7<!%ti$[Q1\f:!#C-$76!sL'f9!t/%=Q2If:!s?$!#Bw0!s+P!'fG'!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!#YU-!s+$|!s+$}!s+$~pB113!t$$31f0Q2Ip+033Q3!,,D&!#Yl&!#E1$U!#E^'!+&l+!s@-1O!+&l&!sb0!#K4$!sb7!s@-4!sb:5!sb<5!sbD6!sb<6!sbD7!sb<7!sbC!#M#$!sH$!+,=9!sC%!+,=;4UO!#US%!t</!u&,!up,!v^+!wL,!sh+!x8$fFp+04PfEp!';5&!%67$p!'%P&!$nZ$p!&G/&=O!'k,$@!#]'$!s+$k!s+$l!s+$m!s+$n!s>-o!s+$!'o6$q!s+$r!sb-s!s+$!#]OMQ6TeO3i322Hx!~i$2i331!s1%3g03:dQ6RQ!#ZR%O3O8O<Q!+z'+4bp!'h=$Q4!&?[7!&1x0!#z%&4D!vT&CO1g03<5S7>!#^E%C!'B/$4BO1!$]Y'7O4i344resv!te$4O2i352!#5I$35O2i362!#du$36O2i372!#e9$37!#{}+Wp+03Z!#][$1!tvKF!tv&EO1Q!tq+E!tq&D!tq1!ti'!tc'!t]'!t7HG!#rH,!t7+F!t7&EO1!$\K'!t7<!u`,[p+03^!'XQ$!tC@I!#Vv,!tC+H!tC&GO1!$Y#'!tC6!s~?J!s~&I!s~/I!s~&HO1!$U~'!s~4!u;,_p+03b!u;/!t21L!t2&K!t2/K!t2&JO1!$RZ'!t2-!sm6M!sm&L!sm/L!sm&KO1!$OY'!sm+!tq,c!#en$!tq$!sy-O!sy&N!sy/N!sy&MO1!$L5'7O4g03=IS7?g03=d!|b'53!s'$Q1yO4Q1x!,+\,!s@$1Z!t4%!$'S$!%:J%7@!un%6S7AQ1xg03?!#e`-53O2S7B!#^W,!s8%C!si%2a!sy$p!$'X&J!s=$O4p!$0\%1ZO6S7DQ!$:}-!s>&3S7E!s>$!$,<&ZQ7@g03@G!sy+Mp+051p+04jp+04ip+04`p!$+L'p+04]p!$/x'p+04!uX$Yp!$5/'p!+rl'OAO4S7FQ1x!,Xy'!v1,p!w<$5S7G!t`2!wW%O!wW/O!wW&NO1!$M/'7S7HO4S7I!w<$T!t&4K!sZ,O5S7JQ1xQ4y!'Ot4!sG$1O!'Yu+4KO2S7!s'$LO1S7M!,Zu$!t+1LO4S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2Q7?Q1EQ1C!'I,$7VQ7BQ7B!#;=%!s?%TO1S7WQ7CQ7CO3S7X!#;y,?!xt1YQ7YO3S7Z!sI'Dg03AW!sK1[Q7[O3S7\Q1[Q3>!,\$&!sF+]Q1yO2Q7]O2S7^O2S7_O2S7`O2Q3lQ!tq$!u/%7XQ7`!s:$WQ7C!s:&ZQ7_!#gK%7Y!s:&\Q7^!s:$DQ7[O!#k\37CO2S7a!#k\$7b!#k\17aO1S7c!#k\,7d!#k\,7e!#i587bQ7d!#k\J7aQ7c!u+'cO!#k\F31O4S7fQ7e!#k_DN!#iu%O!#iu$O!#iu,7g!yr,LO2S7!,<m&gQ7gO1S7i!s1$hO1S7jO2S7k!ue:gQ7i!u8'iO2Q7hQ7j!s7'j!#kt&lO4S7lQ7k!#kwAO!u$&!'fM$4P!u$/mO1S7n!#e#&gQ7m!s>%o!#k}656!#Jh$pO1S7q!s[-!s7$rO2S7s!#l-:!|G$tO1S7u!s_-t!t<%v!#l47V!#EM%S7w!sY&!s>+O!#l76!+qM&!#Jw0S7x!#l:+W!#Ed%S7y!sd&!s>+O!#l=6YO!#l=6S7z!#l@438!t{&!tf&!s9$O!#lC23!#M0$S7|!sy3}!#lI+!+mF&S7~!sb'!s>'O!#lL6]!uo98!#lO,!+i&&S8!#pP&!s>+O!#lR6^!sy:2!#lU8!+di&S83!sp'!s>'O!#lX6a!t,:4!#l[+!+aM&S85!yG'!s>'O!#l^6b!sy:6!#la-Q1!$1w4!$1m-!#W,=g03BeS87Q!#gJ$6@!#Z2%!$,m&!#W%@!tG$[Q3>f0Q1yO2f0!tv$12!s7$!#7[+HO2O!$&<$!#KA~!#KA?O4!s$%Q7?Q7AQ7Ug03CH!#@{7!#@n%f@!&&[&8Q!#6D$!#4E$7nQ7oQ7qQ!~u17uQ!~P17wQ7xQ7yQ!|f27{Q7}Q7~Q80Q81Q!z;283Q84Q85Q!xQQ!#_z[4TQ!#_o&!$2z'Q!+B#N!$6105;O2S88O3S89!t#+!#]{+8!yfH!$3?$8!#SH,1\!+@K$!t,%!#Y~,!#Y3-f0p!&5Y&^O!$1y$!#RH~!#RH@!u'%7@!u>&@O2eg03DUS8;!s<+!,r^'38Q1yO3S8<O1S8=!s<&!#HC$n!uk&>Q1\Q4dQ38g03E6S8?Q8>!~z&Q3A!s3,!$N+&g03ESS8@!s@'!+R~&8O2S8A!#W[&!#3r$!t8$!%W;%8!#ev%8C!sZ%8C!#40/g03F:S8DQ!sN&Q2I!u6&2S8EQ!#_`$38!s}+3!%S<%8F!s}&G!xA%8G!sZ$!s}/aS8HQ!sN&Q8!-<B%Q8?!so&!xm'I!v\&y!u`-GGS8JQ!sA'!sb+!tS+!%O<%8K!sG&!$[W'Q8?Q!s<'!sW/!%K$$!s>+8;p+034!sd&!wh&p!&^2%!w]%Q8?!s7%!wZ+!s5/!t>,@!s=,Q!wN1p+036!vD&L!wC&L!wC0Q8D!sK,Q!w51p+037!sd&M!w&&M!w&0Q8H!sK,!w#/p!#>#'!vt-Q8J!s>-!vq-p+039!s<$!s0$!vh-!s@,Q1BQ7|Q1Bf5Q3lQ4?Q!+S-$!v:&8AeS8NO!$>h'!$>}$8OQ2I!~Y&O2f=Q!sI1!z'%f8!sk'1!$$V8GmS8PQ!$$Q&HYS8!#;/%I!sM%8!+PQ&8R!$$H&MO2O3!$$n0KO2S8S!s:1JO2S8TQ!sv$Q8RQ6dO3!s$%Q!t@'!sQ'N!$%f'!sT+8S!t2+8T!sb+Q6aQ6eQ6fO!$AN%!$%f&!$%c76hf2!#~n,8U!$$G'6nf3!$#h-!#8iC!$IB93IcS8V!#9DT75g03JGS8WQ6@!#8=&6S8X!#9CI!#up'!wb&YQ8W!+Vc&3JnS8Z!t4%!sP'<O2S8[O3Q4[O3!#9U,!#u~W!$GbH75!$%9K!s=:!v+LR!y<$YQ88O3!v#+Q!uz+6tO3Q4T!uoN!#t9B!w}/!trJT!s[0S8\!#teN!s+$u!s+$!-D&$wQ!~,28<g03KQS8]!#Fr&^!#40$f3!#6q'f5!+Wr$!#41'1xQ!$Jj'!#3p%^!#<<'f!%V`$!sd,6O2f3!sd/!t,$4!#<z%_Q8_!#HC-!s+2!#qd=f0f4f;p+03>f3f:f9f1!'+Z$GO!$Hz$@i382H0pB2138i392H5!s2$9i3:2!+Vl$3:i3;2q!s2%;i3<2H8!s2$<i3=2H7!s2$=i3>2H6!s2$>!sh'?2H4!s2$?i3@1r!s1$@i3A1q!s1$Ai3B2H3!s2$Bi3C2H2!s2$Ci3D2H1!s2$D!th%!tz$f!#F{~!#F{M!$WJ5I!$5@Cs!{2I89!+a/1!{%G!td&78Q1[Q8:!+_::Q!,ga+5H!#;y$Bp+03JO!$O~$!#Ey~!#Ey?p!'yT'g03KnQ1N!$Mj5!#et&Q55O3S8`p!#ed'!#co,!%t`$2fQg03M=S8aQ1xQ1k!#G&%!$Pi'!-UX$8bQ1gQ3QO1S8cO2S8d!t6$O2S8e!+Fi%mQ8bO2S8fO2S8gQ4!+Pb&!sx'8bQ1zQ2~O1S8hO2S8i!si+jQ!s\%k!s\$g03MhS8lQ!sl$Q!s<$g03NQS8mQ8eQ8fQ!sX$Q3g!yz'[Q1Bf0pB013!#UK$B!#9y$O9S8nQ1[f1f0O2O1i3E1y!sM$E!sS%S8oQ8dQ8iQ3i!#4z21BQ1\!t#0!s19\!sS&3l!tC&WS8p!tQ+P:S8qQ1\!tQ&4O2i3F1m!sc$Fi3G1n!s1$GS8rQ8bQ8b!#_B%8bO2Q8cQ8hg03P^S8s!#bJ/!#bD%!t`83S!sj&1gf0O1!#pI%3S8tQ3QQ8h!t0'hO2O<O!yH+4J!s?%!w]&O<Q8nQ8fO1O6Q8nQ44!s0$!#3^~!#3^G!$,^7!$,dD!$E_?6if9Q!$Dy%!$DH/6pf3Q!$C#$S8u!$C&Y6v!#@7F!$5hY;!s%Q2!$5hd8v!$:c'!$:B[6uQ6yO7S8w!sg[xQ6{O7S8x!sg[zQ6~O7S8y!sg[}Q71O7S8z!sgZ70Q73O7S8{!sg[2Q74O7S8|!sgZ!$>hE8Y!$>hABO6S8}O7S8~!#FM`!$ke$|O2S90!#=o/!s}+!u<9g03QCS91!tAV!#^D08h!+yC3!uk;CO6S92O7g03Qg!sH7O5S93!$=tZp!#H53!s+$x!s+$y!s+$z!s+$!$=</!s+$|!s+$}!s+$~pB01!+?G$31i3H4__p8!s4$Hi3I4__p9!s4$I!#6PY1xf9!#UQ$!~p$!$<<$:f;O2S94!s3$;f=O2S95!s3&?O2S96!s3&AO2S97!s3&CO2S98!s3&EO2S99!s3$<fGO2S9:Q!-BL$9!#?90f9!wz$f:O2fJO2Q44O!$<v~!$<v]!s+$H!s+$If0!#Ag$3B!#BC+dO1O1S9;O2!$=F%B!$=F:!,I9&S9<!$=I4!-<~&!$=I<!,Ix7!s@,!$=I?!tI,=!$=L4!se@6!tI<6!sbD7!sb<7!sbC!vz+!$=L<!,Kh@4!,Kh'!s[$!#=1T!-QHFQ!xe$!uD-!v2,!vx,!wi+!xW,!tp+!#Kc&4_Q9;!&X|$ip!$pR&np!+Gj&6p+!+Kh,47OKpB!#r:~!#r:Dg03RKS9>Q8`Q8bQ8cO3eO9p+031g03S_p!#K}+8`p+030f!#aK%U3g03VDf0O2g03WT!#H'$!xK&34!$r#'g03Xf!x-$!$+I'7p!$+>$9?!$+>-7rQ!$+6+9@Q!$+6+9A!$%O89?Q9@!$+6KpQ7!,EL&7rO!$+6G4O4S9BQ9A!$+6DQ!$&4%R!$&4$R!$&4,9C!$%-+OO2S9D!uj&gQ9CO1S9E!s1$DO1S9FO2S9G!ue:CQ9E!u8&9EO2Q9DQ9F!s7'F!$+6&oO4S9HQ9G!$+6A!+hT%4!+hT$4S!u$/IO1S9J!ts$y!tk$!$hA$9K!$+679O2O2S9LO1S9M!s[-!/&?$9N!$+3:SO2S9OO1S9P!s\-O!s\%Q!$+37Y!#5W'!#s0$y!s>,O!$+36!$%r&!#~E19S!$+3+Z!#4K%S9T!sd&!s>+O!$+36!,j{&!sy3U!$+35;!t{&V!sk%!s9$O!$+33=!tq8W!$+0+!$&]&S9X!s_'!s>'O!$+06`!ul:Y!$+0+!$'%'9Z!sd'!s>'O!$+06!$'%99[!$+08!$&]&S9\!sp'!s>'!t,/9=!sv3]!$'y+!,b$&S9^!y5'!s>'O!$'y6e!sV+!x<$`!t#1a!#Qwp!#Q@|[!#Q@Z;!s/,!,Cn2!s$;S9b!#PWM!#P8D!#OqD!#ORD!#O3D!#NlD!#NMD!#MAa!#M6%T!#M6HQ!#rw9!$cH<92O7O6Q!#L/~!#L/T!s+$Hp!#Kwf1Q!z8$2Q94Q95Q96Q97Q98Q99Q!#K1'8!#?5%xQ7=fJO2Q!#o8&!#K+~!#K+p2I!'2&$E!#Jt'EQ3XO2S9c!#Jw5!,ij&S9d!#Jw4!sC$!#Jw+S9e!#Jz5!,jT7!s@,!#Hs+S9f!#J}5!se85!se8g!#J}5!se86!se8h!#K$5!,la;!se5i!#K'5!,lM>4!,lM@4!,lM'S9j!sD$4fG!#J0'!sb$!u=,!v-,!vw+!wh,!su+!xZ$!xk$4b!$a^$lp!+^r%!+dq$5p!'l@&=p!&yw%4:!#J/~!#J/Fg03Z6S9k!#o75Mp+03!&`^&S9lf2O2ei3J2RxpB213J!~v$!#i^%O6OBQ7?Q7DQ7TQ1:g03[D!$WQ-!x;$G!s5/!$6q$1X!-UK%O4Q9k!$WZ%Q!tN'4Lp+02oO4!sN&!w{$fTf2Q!#Ht$!#Fu$9JQ9KQ9MQ!#EP09PQ!#E'09RQ9SQ9TQ!#CA19VQ9WQ9XQ9YQ9ZQ!#@q19\Q9]Q9^Q9aQ8;!#Ui1!$4P'!#?y,!$4U,!#@71O2Q9_!$4P/!sG0!$1v$g03\SO2S9mQ8AeS9!&+c%9`Q2IQ9_!so&g03]9S9og03]US9p!so&!,wB&S9qeQ9qQ8;!~H3!u#+!s>%h!u#2!s<,3!$;7'!s:1S9r!u91!sE/Q!t}'!#Cu%r!$6[$9r!uv+oQ9p!sY&i!sx+seQ9s!t{$!},$j!t{5!s>$k!t{3!s<+!t{-!s:0S9t!t{2!sE-!t{3!/0:%9t!t{2!sY$l!sx+ueQ9u!t{$7p+04m!t{5!s>$n!t{3!s<+!t{-!s:0S9v!t{2!sE-!t{3vO2S9w!t~$v!t~2!s\$o!s{+xeQ9x!$<F%N!ty1p!&ee%!$<F/O!to,!s5,S9y!$<I3O!te6y!vb&y!tb0p+03P!sn&zeQ9zQ8;!#69$53O!#7l&!$C&'_Q1!/W'$9{!s9&!sQ%4!vp,_Q8?!s<-!#N]$!#8i'!s:+S9|!vp1!sE/Q9m!$C0&_O2eS9}!u@0|!u@&|!t+'!v|%!sh%5!t/+~eQ9~!x|$2!$X1$!x|4!s>$7!x|3!s<+!x|-!s:0S:0!x|2!sE-!w=2:!%M>$Q:0!xy2!sY$!,oZ&S:1eQ:1f0Q44Q43fI!$~#$i3K1apB013KS:2Q43Q4=pB1!s5$3fJ!,jx$:4Q4:f!,n1$3fQ!s`%!s['5!s[$7!s['6fR!s[&7!#N9$Q!#D=+!$,p2!vA$4Gf!%^G&3O2S:8O4S:9!#N-Y!#HIS!#N\E!#qH'O7O6S::!#nb:5O6S:;!#J=D::!#I`%!#IPQh!vk1xQ79!#GK'f!,Vl&x!$&[$2!#_v$!$6w$!#Gr:!#GB6hf0!sk$}!yv&!{X%@O1Q1Y!$LK%Y!#BG'!s>$30O!%S'$1!s_01G!s_9!s>,31!s_8!zu%!s_5!s>,34!s_95!s_:!s>+4e!s_96!s_:6!s_C7!s_:7!tyB1t!v;:!s>,!$g5+5<O2O!vJ,4!&>6,O2!$5A$^Q1Yp+05;f^O!%]z$!#E'-ri3L2zhpB213!#DG$!#D}$n!s8%!th/p+05!#BN&YO2S:<!#3b%<p+03W!tQ-ei3M3H!,m-$3Mi3N3H!,mL$3Ni3O3H!,mj$3Oi3P3H!,n0$3Pi3Q3H!,o/$3Qi3R3H!,na$3Ri3S3H!,o#$3Si3T3H!,oE$3Ti3U3H1!$;x$Ui3V3H1!$=E$Vi3W2H!tO%W!s+$!|N$3=!s+$!$=?%!s+$?!s+$B!s+$C!s+$!$<i/!s+$!$WX~!$WX-9kQ9l!w$&!x-$eO2i3X2HopB013X!~I$:!#6[$Q7DeQ7?Q7EQ7SfM!s1$FQ7RfD!s1$GQ7Qg03^i!$v4'!#l+%p!$v9'p+04@g03`9Q1MQ!$9O-!sJ'2ifQ!$3&~!$3&K!#8s:I!$_eh!%@a%1!$#Y3S:=!#7XB!$$z9:=Q6JO7!#7tR!#7n-[!$_l%1!%bu&!#|[,!/7Q%2!$Ge$!#7a>h!#{%,!#Ki'!%fd$_!s7,p+03o!%k_&!{&-!$`@~!$`@4!#t+$!tc%O!#8T$3e!z?~!z?~!z?RX!z74>!z7[>!z7YS:?!z:64!z:%S:@!z=34!z=JS:A!z@-!#|&'!z@'!s7+p+03k!z@~!z@O!tc%!z@$4!z@~!z@~!z@-!y`\!zyI!$X`$6G!$8B&6O2O3!$6x3!zPYB!un,!z?44e!z?LC!z?/5!z?35!z?-g!z?~!z?P5!z?'4e!z?~!z?MQ:BQ!vf16!vf36!vf-c!vf~!vfP6!vf~!vfY?Q!#5g07!vf37!vf-_!vf~!vfP7!#5g/O<O8Q7?Q7IQ7Pg03aO!#E9&!#im%OO1Q7Hf0O5!#LC&y!s@,!$1^'!sR,1gg03bcS:DQ7HO1!sJ$!/]#'18O1S:EO2S:FO!#ch$d4!t?&Qp+0!#Q@&4P!%=H-P!%<K%OO1!&kQ&O7S:G!&/B+y!s],O2S:H!td0P!#M~$!/BMK!s%~!s%~!s%kQ!$#EB!s$~!s$lS:IO1S:JO2Q!z#+eJS:K!#oj5!#n='55O3S:Lp!&Nw%!yV+QO1Q!s30:JO2S:MfSQ3a!z@3Q!z@%NQ1[Q:M!tL$S:!++i%!s<%!sq030O2S:P!sN&QO2S:RQ8lQ:NQ:O!sW7!$\=-0O1S:SO2S:T!sg$g03f`!sa$NQ3lp-0Q:NO2Q1E!s1%Q:NO3eO3!$`-=8o!u'$T!$_\_8r!t~-!ua-lQ!#fd&!vD'UQ:JQ:SQ!$_&M8tQ:IQ30!su&30O2O<S:VOBQ:FQ:!$;@&!vn%W!#eu%!s@$!#5C$6f0O4S:XQ:R!#sf{!-T]$!#5=$Y!-T]+:!#~o$!s1$F!#@s&S:Z!s/'[!-T]/:E!-T]3:\!-T]/!uZ%]!#Ac,:S:^!$7t+!$7D&S:_!sX&!s>+O!$7t6!$6Y&!$6|1:`!$7t8!$K=':a!sp'!#Bo+!%<~5f!t,:b!$8'+!$7S':c!sd&!s>+!sy/9d!sj3d!#=/$f7!#hb%eQ:Zf<!s3&f!#HD,!%7[S!#gy:BQ6D!#g&-K!#G5GhS:g!tY'xQ6Lf1O2Q6O!#Fn3hS:!#ex&!$%F0jO!#nR%:i!$vW$:j!#40&\!sI/!$%L<j!}1%kO2O2!s9,p!'He&!#@0'!#?@$!#?^$!#@6ei3Y!&AX%4!#`e$Yi3Z!s8'!#a+$Z!sP$!#@ZGi3[3ZB!so%[Q8aQ:OQ:Q!#5/DP!#5/v!#4u$30Q:VOBS:l!#47%:WO<Q!#3o~YQ:YQ:[Q:\Q:^Q:_Q!}`2:aQ:bQ:cQ!|,'Q!{~$Q!{w'!$7?,!{}l!&OP;6J!s@<IQ:;!&NA1!$d/@EQ4ZQ!&Oc$6GQ19O3S:m!$ydN!$:w0!v$0!&MG$f2!}V$N!#pf$!#Fd&f!#=F&n!#7g,!}l/!s+$!$8[%f0Q:kQ:j!#8@%!}3-!}+3!#l8-!}+rp!|x$p!|lR!sV$[O4Q!$yr1!#=b,>Q:M!#=b0oO2S:pp!%W=%:q!$yt%o!sL1rO2S:s!$y{4!t%1P!s[1tO2S:u!t%+vQ!sm%w!sm%8lQ!sx$Q!s7$Q8mQ:qQ:rQ!sN$!~qBpQ:u!~q{oQ:t!t&93>!t&E!sJ$!sS$!$xb$!$zW%Q8qQ3>!$zR+!sT$F!s+$G!#58%:l!ta:O!&mP%L!s'$!$yJ+L!$yJ&:r!$yJ1!#4l~!#4lb!vm'!#fEp!#3b$!$oIJ!#_Ua7!t@'T!#_Mi!#ft/6M!#n%6>Q:n!$;i%!#n0OH!#4p-p+04e!#4u/49!#X,/!#4u~!#4uT9>Q:L!{q/oO3eO9i3\2ZB!|J$\Q1xQ!#V58:Dg03gFS:xg03gcS:yQ53Q:yg03i0S:z!-%T&\Q!+%,$PO1g03j=S:{!#W]+O!#}n$1!sa+kSS:|!--1&G!sO2!sM,l`S:}Q3Lf>O2!s;%Q!t@'g03mmS:~!sb9Q!tg0t!uF-!%no1!s^+!to/Q!tj,Q!t-;!te$:!te7oDS;0!s]41lQ:yO1!%Hr&!%Hz'!se340\S;1Q1Mg041jS;2!vd;!uY-G!uV&!sC6g043<Q1M!sC%S;!t?64M!sF-4!t'4y!s?%5!v92g045]S;6!v>@6!v>6475S;7!w}<f!vK>O!$ed'!#W}'48IS;8!{C-!#V+0gQ:DQ:xQ!zt'Q!zo5!{x$!zj'P!w+5!ze4!sJ$S;9!ud4?!ud4Q!z^+P!z^DQ!z^8P!z^JP!wF8;!t`5!zY+P!zYRQ!zT$Q!zO+P!zOCQ!t_0!z8+!yy+!yi4Q!yd+!uD97!uD67!v~<f3!y_Gp!#^+'O4pB113\e!#5b>Q:G!z?0Q!z:C!#fC'!wo-!'FZ'7!tR<f0O1O!$2y$\Q7?Q7JQ7Og049Y!$/$8!%}7,p+04=g04:jQ7Lp!-uS%:K!$/</!z1&O!u&%!s3-gQ7KO1O2S;:!$/V~!$/VJQ:gQ!#U`'!#X_$!%xN,`!#4H$;O2S;<!wv&!uB%dO1Q;;!#nF%!#L/$!s>'fV!%Fi~!%FiF!vu|!#E#-!#^D'!/[z+!#^A,!$p25!s>$!$p28!#^>8a!t#2!s;'!#^;7!#_B8!#^8+b!ss1!s;+!#^5/<!te3!#U';!$eVQ!%`=%Q6a!%^v0P!%^v+TQ6eO3O3Q!&a>0!&a;>!%^=$f:!%BQ&jf:!%^R-!&`l16l!sE/!s\+!$Ih$:O2!sc1!&`s96n!sk04!s='o!tI23!s\1q!tI3!t7/!#XYZy!s@<{!$2iJ[O3S;=!%=E/S;>!%B}]72Q!&Z@~!&Z@&13Q2>O1!$sL'Q!&Z#]6xQ!&Y&]6zQ!&X=F!sd;}Q8}!w3]0Q92!w3|4ZQ8!%@]BDO6!tNE!zJF8YQ4Y!#QX$8!#Ry3!s}^[!%{4Z!{{%!#a''S;?!$ug4!$uiri3]5__x!-YX$3]pB!$ux~!$ux2BQ1xf:Q1xf;!#Tz%!&Y6$;@f2O2S;A!#={$!&Xw&5O2f=!s7/;O2S;B!0r_$xQ;B!,c2&;!0qP%!s0$E!s0+!0oO/:!/;7$!tF&:Q4cO2f;!s7+<!#:W$!%~[+f:!sD$!#dQ/!s+Y!$w<Y3]pB!$wBY9cQ9eQ9fQ9gQ9hQ9iQ!$rZ$!#BX1c!#BX$C!#ww'!#B=$!/a[$!$s#bp+04bQ;C!s{,fY!$s2H!,Ea$aO!#B_$!#Z%~!#Z%Q!%\L~!%\LQ!|`-!#aq1!$b+[:;!#97;!#7>86O6S;DQ!#=a1!#bB|;=!#bB,!#?1,E!to;7O6S;F!#b`Tu!#5l5!w?6xf3Q1xf4Q!#4f+!#c&01\!$b{$S;G!#c3%3O2S;Hf6!#c6@u!~W5!$RR-!#Lr&O2Q;<!}p0!$<d,;;!#MC/!'?6$!$Rg~!$RgG!#QY'3>Q;:!s6,O2O3eO9O9Q7?Q7MQ7Np+01ig04<9!#S1/!#[4%OO1g04=OS;Ip!&Wd$p!+5i$HQ3S!#Ys$!s>%2S;JQ3SQ;8!#c_+!#cl/!%hT++!$<k&!&X8%Gg04>X!'?<+!ss$KQ1yO2g04?8S;L!$$f%!s<%3S;MQ1}Q;!'1D$!sD+!sg+MO!%'G$S;N!sN$NO1!tf,Q!tf/!s3$!s]'NO2S;O!#V^0f!%yO%Q;O!sy&PQ1H!t<$y!s=$!s}'S!s}/SO1f!/7j$4Tp!,PW$i3^1z!ue$^!{:%!z~$!sT/!%Y:$!sj/!#b'$2O2!'[f<58O!{^$Q!%L<$;RQ!&QT0;QO1S;SQ!%LD+;TQ!%LD+;U!%I]8;RQ;T!%LDJ;QQ;!%n%&;SO!%LDG6O4Q;U!%LAD!/-?%4!/-?$!#4D$!#[L$S;V!#<O+QO2S;W!uo&gQ;VO1S;X!s1$WO1S;YO2S;!'@n9;VQ;!'@A&;XO2Q;WQ;Y!s7'Y!%LA%21O4Q;ZQ!%L>@!/&:%!&kk%4!/-,$;[!u$'\O!'=C,;!&Ko%!%L;5;!xC%]!sU0]!sU'!%L56!xk$!'?Q/;!'?Q'!%L/3[!#W11!s;'O!%L+6]!#W1;!#?m$!07N+!s^$!s;+O!%K~6^O!'>JH!%KU%!se%!s6$O!%Kx3?!te:!%KE0!sY'!s;'O!%Kr6!&N#8!#y\G!$Y[B!#X052!s6;!#V\$>!&84-!s2/!#XT0!ssH4G!ss?S;_O!'9#x!#U,&6|!{_%`Q!/fD+;!s<+a!#O''!#N{?aQ6A!#@1%;`Q6@!&5P+!#AC,J!#{?YxQ!'#:%!$c=$!#6p&f3!#>q9h!#8`%?p!/CO$4?XS;bfFO1!~Q%jQ!s4'O3fF!#7r%iO1fE!$T?~!$T?F!uq$!$ra&!#:V'R!#:V-R!#9j%p+04Sp!'Ll$e!#;g+OO2S;cf0O6i3_2Z!#Qf$_f0O1Q1}Q;PO1g04@_!#l0%RQ;c!#Lt/NO2S;dO1S;ep!%=c'p+04;!$+bF!#6w&p+04TO2S;f!#5D/f!#6K,!t=%!sK$g!sK0g!#5i;Z!#5i6Z!#5i9\!#5iA[!#5i6[!#5i9]!#5iJ<!#5i1<!#5i4>!#5i?_!#5i6_!#5i9a!uZ<!#iq0!s^'!s;'O!#jF6!#6^9!#jF7cO!#jF5!%Ye4!s>%eO!#jF@dO!#jF5!$JP4!%@71;hO2S;i!sy0!%BE'!tA'!%BE2!zM$!%BE3!$KL+Q;h!%BE6!sG%!%6:';iQ2IQ;h!s['!%62$!#UQ+!tn%jeQ;j!%B#+h!ta4!s>%iO!%B#6i!ta,!vf+!%A,';k!%B#6i!ts1!vV%;k!#Wu$;k!t{1!sY%!%Af&S;leQ;l!%B#+k!t{5!s>$lO!%B#6l!t{1!s:0S;m!%B#6l!t{8m!t{&m!t{2!sY$!%Af&S;neQ;n!%B#+n!t{5!%@X'!%B#4o!t{1!%A&0;o!%B#6o!t{8o!t{&o!t{27p+050!sx+peQ;p!%A|%O!tv1p!+{v%!%A|/P!tl,!s5,S;q!%A|3P!tb6q!tb&q!tb0p+03Q!sn&reQ;r!%A|+!02''!%Ai15O!%Ai6!%@L&O!%Ai,!%@`';s!%Ai6!sE%Q!%AZ0;!1Q;%;s!%AZ6!03/&S;teQ;t!%AZ+7!xW5!s>$8O!%AZ68!xW1!s:0S;u!%AZ68!xW8u!t{&u!xW2!sY$!01A&S;veQ;v!%AZ$:2Q:3Q!%A1,:5Q:6Q:7!&gN[6K!#kbB!%@M98\O6!#B_+B!#jaDQ1BQ8O!v~%f!1WX$!%>B+!#hG$2!#g'3!&mf%g!#><'5>O2O1fYf_!$$$5rpB!%9E9!#Z]%!sn-7!$2F$e!sG$M!s+$N!s+$O!s+$P!s+$Q!s+$!$=s$S!s+$T!s+$U!s+$V!s+$!%85~!%85Ei3`5cstr!%:R$`!s;$!#[sH!v2%;cO2eO8g04B1S;w!#CE-!#C0-O6Q!sC+S!#DC+PO2Q9Fp!%7}%3!#Y`,T!#E1-!s3$!sZ'QO!%>`$4Up+01_!#Y]$!'s:'!sV$!0P7+!#=P$!sa'aO2S;x!sA,\!sV,Q!s>$3:O2g04CBS;y!s?$Q;xp!'1z%3B!+G#-!#`_-e!t=2!#F5,!t@$zO1S;{O2S;|!tE'!s^'Q;{!uC%`!t%'k!sI0fO!%An/4b!z5%!%b'$!$^n,!sT+O!$<X$DOS;}!uT&g!v\/dO2!#lZ+Q;CO4Q!sO+h!sO/eO2!#>y%hO1Q31!sO/i!sO/fO2!#FY%!1D:%!sO-j!sO/gO2!#=v,4e!sO/k!sO/hO2!#>-,!sO1l!sO/iO!#oh&l!tI4m!sO/j!$Wp'mO1Q30!sO&!u~$n!w%2j!$<V$G!sB'!uq+!sT$o!sT2k!sT$!uv%o!tS/t!#<]&!sT/l!sT%5!sB'!uR+!sT$1!sT2m!sT%6!sB'!sT12!sT2n!sT%7!sB'!tX13!sT2o!sT$!#:w$3!v2&g04EZ!#<o,!s`%4!s`150!zA$3f@!}+255!}+952O2S;~!}+455O1Q!s>$3:O2Q!}#$55Q;~!t3$p+03S!}#+!$uc651p+03!-dk&S<0p+057p+02A!t/&6O!#3J+!s3%!ta'3O2O2S<1fx!#dL=Z!sK%2!#dL$<3!#dL1<2O1S<4Q!#dL+<5Q!#dL+<6!#ah8<3Q<5!#dLJ<2Q<4!#b+%<4O!#dLGXO4S<7Q<6!#dOC55!#bP$56O1!s,%!#dO+<8!x`,3O2S<!/}x$!uo$8O1S<:!s1$9O1S<;O2S<<!ue:8Q<:!u8':O2Q<9Q<;!s7';!#dO&SO4S<=Q<<!#dR@5!/vI%57!u$%7!u$/>O1S<?!#7'+<>!s>%@!#dU7]!xL%AO1S<B!s[-A!s[%C!#d[957O2S<DO1S<E!s\-D!s\%F!#Uv65!0Iu&S<G!sY&!s>+O!#Uy55!0Ix8S<H!#U|'5>O!#Eb%<I!sd&!s>+O!#V#5!%Tg$!&1j4<J!#V&5!%kY$S<K!sk%!s9$O!#V,3a!tq8L!#V0'5B!ul+!&5i&!s>+O!#V355D!ul:N!#V6'5!+E22!s;'O!#V655!+E29!#V665F!t#2!s;'O!#V655H!t#9!#V6&5!+%d1!s;+O!#V655!+%d&S<OO2S<P!sy0!#V6&!tA+!#V61!sd$!#V63!sz+O2Q<O!#V65!sG&!#Jn'<PQ2IQ<O!#Jf0!sQ%!+F<&S<QeQ<Q!#V6'5K!ta4!s>%LO!#V655L!ta,!vf+!s:'S<R!#V65!sE&!#Lc1<!2=\%<R!t{1!sY%!+&U&S<SeQ<S!#V6'5N!t{5!s>$OO!#V655O!t{1!s:0S<T!#V65!sE&!t{3T!t{&T!t{2!sY$!+'Q&S<UeQ<U!#V6'5Q!t{5!s>$RO!#V655R!t{1!s:0S<V!#V65!sE&!t{3V!t{&V!t{2!sY$!+++&S<WeQ<W!#V6$42!tv1p!,Py$!#V6/43!tl,!s5,S<X!#V62!s@$!tb3X!tb&X!tb0p+04!'/w$S<YeQ<Y!#V6+!'Eg&!#V62XO!#V66!184&O!#V6,!s:'S<Z!#V66!sE%!#V61<Z!tv&Z!#V66!'Fs&S<[eQ<[!#V6+Z!xW5!s>$[O!#V66[!xW1!s:0S<\!#V66[!xW8\!t{&\!xW2!sY$!'FW'<]eQ<]!#V6D!#tmC!#sb%1Q!#s7]!+NN;!$EQF!#s1+!+Lm$!#WXY!#snB!'->0!#X&+K!$CeO!#se06L!s+$O!%e,$!#XK%2!#XK1!xE$!#XK8!#t&2!#HO0d!#G9-aO2S<^!#H\0dQ<^p+05_p+04BO4O2Q<^!sc,fop!+uG$!uB$!#Y@H!#;Z%!si$]O!#Y8~!#Y8~!#Y8-!s+$!#Y%H!#He$!#Ff$<?Q<@Q<BQ!#EA0<EQ!#Dt0<GQ<HQ<IQ!#C21<KQ<LQ<MQ<N!$\;7!#A6'!#Ac/E!#Ac9!#@B&!#AcF!+^<2!s;'!#Ac7!+^<<!#@:0!#Ac/I!#Ac9!#?Z&S<_O2S<`!#Ac8J!#6U3!sd,!#Ac4!+_8+Q<!&4:6!sG&!#Ac+`Q2IQ<_!#6;0!sQ%!#@`+aeQ<a!#Ac+M!ta4!s>%N!#Ac7NO!#88/!s:0S<b!#Ac6NO!#886b!#88%b!#881!sY$!#@`+ceQ<c!#Ac+P!t{5!s>$Q!#Ac7Q!t{1!s:0S<d!#Ac6Q!t{8d!t{&d!t{2!sY$!#@`+eeQ<e!#Ac+S!t{5!s>$T!#Ac7T!t{1!s:0S<f!#Ac6T!t{8f!t{&f!t{2!sY$U!sx+geQ<g!#Ac%!'I944!'I924!'I90!s5&S<h!#Ac35!tb6h!tb&!#xN0p+04!'IQ%<ieQ<i!#Ac+!#@#&!#Ac2Z!#Ac7!&[m&!#Ac-!&\%'<j!#Ac6!sE%!#Ac2!0K'%<j!#Ac6!$%5&S<keQ<k!#Ac+\!xW5!s>$]!#Ac7]!xW1!s:0S<l!#Ac6]!xW8l!t{&l!xW2!sY$!&],'<meQ<m!#Ac943fO!&2~-Q43Q:]pB113KfPQ4AO1Q:Zf6!sR&V!sR0:6fW!sI%!$O~5!':5T!#B=9J!$P=T!$^2E!$^g+;D!%A'1;?!#AJO!$Nb>!%@O$f!w{';@Q3:O2f!#kr'[Q;G!%@R8?!$N@7!#A1$i!#AP+fO2S<np+05dp+04GO!%QK&<n!y3%!#@_'iO1O2Q<n!s5,ftO!+d}$!$X/-spB!#AT'!#?=$p!s8-!#Af4!#C6&_!#C6-\!uT$:F!#Ax~!#Ax~!#Ax1!$ZFU!#B+E!$7^,5!}^$oO!$79,<o!#?N$!#`l,!sK$p!sK0p!sK'!#`f3!1'}&!#@5&!s;'O!#`c6@!#4@'!#A?2!#5O$?!#73&!s^%!s;+O!#`]6AO!#`]6!#`Z5`!to-!s6$O!#`W3b!te:!#:j$!#_Y2!s;'O!#`Q6!+}e<!#=\$D!ss2!s;'!#Ei7F!ss9!#Ei7!+b?2!s;'!#Ei7!+b?<!#_S1!xr&!s;'!#Ei7!#^^+qO2S<r!sy0!#Ei'!#Fd'!#Ei1J!#Ei7!#GZ+Q<q!#Ei6!sG%!#Ei+rQ2IQ<!$0'0!#GY3seQ<s!#Ei+L!ta4!#F%+!#Ei4M!ta,!vf+!#_T+t!#Ei6M!ts1!vV%<!&Pb%<!&Pb2!#Fc1ueQ<u!#Ei+O!t{5!#F%'!#Ei4P!t{1!#_T1v!#Ei6P!t{8v!t{&!&P_2!#Fc1weQ<w!#Ei+R!t{5!#F%'!#Ei4S!t{1!#_T1x!#Ei6S!t{8x!t{&x!t{2!#Fc1yeQ<y!#Ei%3!tv1!#E|$!#Ei14!tl,!#_^-z!#Ei34!tb6z!tb&z!tb0!#FY-{eQ<{!#Ei+!1q-'!#Ei1Y!#Ei7!+#5+!#5q+!#_T+!&RI7!sE%!#Ei2!&R:%<!&R:7!#Fc+}eQ<}!#Ei+[!xW5!#F%'!#Ei4\!xW1!#_T1~!#Ei6\!xW8~!t{&~!xW2!#Fc0=0eQ=0!#`NG!$wz6!#`Z78Uf1Q:8!#`U[;!%^q;;F!$nUQ8O6!$n+:;>!#aLAt!&ti/S=1!#Es$!$oE[;EQ=1!$n?Zv!#FaE!#Fg&4Q1xf5Q1xf6Q1kQ;AQ1[f3f!&P|&2O!$n]&;HQ1[f4!$nN$!$nCDv!#G/71!#EQ,eO!%F/+p+05bO2O1S=!{3$!$|;&yQ!s6$!#G7-eO!$k:%Cp+05`Q=2!s?,fpO!#Dp$!#aoI!%_$,!sj%^O!$q6%!s6-!tr/[!$5B%!sD+O!$8G$5!2Z=$p+04<!sC1!&O+$!t?$!#Gu~!#Gu~!#Gu&!$<xN!vy56!vy%<1!s6,O2S=!29u$51!v^'3T!sF/!v^'Q9>Q<0!sp-=3!%W&%a4NI0'!tn$ai3b3_H!+_>$bi3c3_H!+_Y$ci3d3_H5!s3$di3e3_H!$qb$ei3f3_H!+R/$fi3g3_H!#S-$gi3h3_H!%-=$hi3i5SEPiS!s5$ii3j!s5$b!s5$ji3k!s5$!}%$3ki3l!s5$p!s5$li3m!s5$w!s5$mi3n!s5$s!s5$ni3o!s5$!&QO$oi3p3_H!$\y$pi3q2_!%/a$qi3r3NI!s?%rf@!2zF$!/=:=Ai3s5fi_nii3t!s/$oi3u6fi_imgi3v5fi_ioi3w!s/$si3x!s/$wi3y!s/$pi3z!s/$hi3{!s/$bi3|!s/$Si3}5fi_osi3~!s/$wi40!s/$pi41!s/$hi42!s/$bi43!s/$Si445fi_zon60!s#$1!s,&A113s13t13u13v13w13x13y13z13{13|13}13~140141142143144i453IO!xh$45i462NZpB0146f0O1i471si481en20011470002111481113G!s\$7!$Ca+!%L8&!s3,gQ;J!#3p&!+N0%4e!#O;$Q!$y2'O2g04Fi!s4'6O7Q7Ne!+6\&!s$,g04H9!+6]/!+N_+!,os%p!'hn'p!+Nse!u%%Vp!+R,%p!$FL%1Z!+N1&p+01ROP!+Fg+!$8G%!$tl@Pf0p+04Q!$59+Q;dO2!0{y058p!$;<%56!%Sm$p+03!#5~%!2Gt%4!w/$np+04ep+04dp+04cp!,:t&ap!uk?O!&za%Tp!u_&!vk$32!0|#,4S!'B83f!x9$SO3!1$g&4S!s>$O2S=4O!0{w%!s:-5!$IH%Q1!0{zI4Tf4!sX$O3S=6!0{r;4!2NS,=6O3S=7!0{r/4V!tQ$Q1UQ=7!0{rE3!-IE'pB112!119%!uf-!11i'f!z7$!vT$SO!+BP%g04IKS=8p!+eb&S=9i493LOKpB1149i4:5TSAFE!s5$:!t2$7i4;4ROOM!s:$;f0!yMBOQ3!,kw%!yN,!$C|'MO2!yX4!yS%p+055!yX,!}C%53!yX&!yS$!t,$!ySP!|@$N!yX&!x\$!&`Q'31!yX/R!'Jl4!u<%R!yY-Rp!$Od%!yV'!s7+!wD$T!ySMS!t+&TO3S=:!yT=!v{-=:O3S=;!yT1U!ty%1UQ=;!yTGn!yT8!ub-!18@+!s9%!|0&5Q8]Q=9f0n!#7m&!t/$49!s+$:!t;$7!s2$;!#3^DQQ3Hf0!$sw$!'Nd,Q9D!y149!#3h+!y1,!#?'%!2[y%5!v#$op+04fp!#3hRP!y1&!vf%p!#3h%3!2Q}-4T!%'\43Hf2!%'Y,!y5&!|z&!y5,!s7+!y5$V!y5MUQ3Hf4!t0%VO3S=<!y9=W!y9-<O3S==!y91W!u%%1UQ==!y9F40!y98!uj2!y=-Hf3!%+]%!sB%5Q4kp-0!sH0!uA'!sM$O5p-0f0i4<1P!yI$<f0Q1xg04JcS=>!s\%!sU-4g04L<S=?p-0!vG&=?g04MPS=@!sN-2S=A!#5V-4!v7&=?Q=A!+nO$UO5Q44Q44i4=2bsn01133000301001014=O2S=Bg04Nk!sl'!u//O6Q=BQ1xQ!tu/!w#$VO4Q!tp1Q!tk%!sD&2S=C!tk/5!tk-C!tk%V!tk'!te6!#M5&8p!+Xe$O2f0!tS0!#>O$!+i?%x!sU0!0y;%[!s5,!&vy%!zH'B!s@-1yO3g04PHS=D!t+,!/9-'!t,2!u;&1=Q=?O1g04Q[S=Ep!#@4'O2S=FO3O1S=!+Fy%=G!tK+E!s^'!vQ&!s4'=FO3Q4]!s3$!t[$RoS=H!t91Q!t4%!#AG$!{~%yO2!sG$xg04TK!$}m$!t{+zQ14O1Q=8!%<s$!v+%f0!v%-EQ4`!tW&4`g04UaS=I!sT$3Q4a!tV$W3!tS&4`Q=If1!%`a$y!#Ry&O2O2S=Ji4>2s1pB214>!s?,!y39!u6'S=K!y3/9!y3-K!y3%Z!y3K\!#=m$L!tI%!$6q$=L!xm,\!xm<]!xm&Q!xh/^!xhH!wU&!#<f$O2S=M!xc%N!w1&N!xcEM!xc/Q!x^:!#7_$!x^0=J!w1I!sa'S=O!w1/<!w1-O!w1%]!w1?!$ZK<D!xn%P!$ZK$=Q!$ZK1=PO1S=RQ!$ZK+=SQ!$ZK+=T!$Wd8=QQ=S!$ZKJ=PQ=R!$X$%=RO!$ZKGBO4Q=T!%?qD_Q3Hf>!#7n$`!$XC,=U!#Cc+!v}$!ul'gQ=UO1S=W!s1$VO1S=XO2S=Y!u_:UQ=W!u2'WO2Q=VQ=!%@#&=XO2O<f=O4Q=Y!$Z?@4`Q3Hf?!tw%a!tw/Z!#w;-=!%/D%!$Z65G!x7%[!sU0!%-~%!#xg/;zO1Q;|!%0`7!'Cd'!si%!s;+O!#x$5!%$b,!#<h'!#x$-4!28~+!s^$!s;+O!#x$,:i!#wqCI!t`-!s6$O!#wq3K!tV:37p!%$I,!sY'!s;'!sn%9w!s\46p!'Bm-!s\&!s;'O!#wZ5!%#k,!ss0!#wZ70!t#2!s;'O!#wZ62!w&<!#u=$1!ss1!s;+O!#wZ63!tt:!%AJ4!&IbkK!&RaX!tV'xQ8O!&R^;!#f%$=8p!$k3%4eO2!s5,fGO!+C5~!+C5FB013!#_E$qi4?2LApB014?!&Bx$n2011!#\O$121!#Kc+2f!sF'1!sF%0!sF/2!#L'&!#L15i4@2!&DJ$4@f0O1n0113G010201!#\?$!1bV'p+01!&Ty%!s=%!$+N+!#<D$OO!#[~$XGp+04Pg04YbS=!'kY&;!26{%;9!1^-&3nO3S=]p+03og04Z=p!#XE&0f0Q!s?&O5O4g04[WQ4dQ!3tQ%!3tH$=^g04\mS=!'y-$!#@{$y!s2%3g04^?p+04Q!#Kx%!#L`$O2S=!3>V+4dQ=^Q!sf%!,_1$4dQ2AQ=`O2!s3%1zQ2zO1g04_Y!st%!sB%!u^$`ng04bNS=a!'w51!sv%3S=bQ1Ag04ci!%EG%!w-$7S=c!sH&!#?M'g04e?S=dQ=bQ!sD+S=!3<$%=e!#C]&!tH&fX!#7i$,2AFp,3HFWp,6TRFBLKp,4TRFBp,4MCPYp!#]L-!#Nc$Rp!#Of-!#\P%!{f$p!#WB%!#]Z_UQ=5!vw0S!vw$=4p!,8V%!'8c$Mp!-:W%!-S\$Np!+$I%!-<K$!06b$p!-tc'p!-E5&?f1Q!yh+=dQ!wA+!'yN&p!#U2%!vc%RO3S=f!vc&f!vc,f0O3!s_03n!vH$!yV&Sp!2Ae%!-FW$4p!1+y'Q!1Ya$9IQ7t!{&$20O2f2g04goQ=fO1Q!45$'Q1Bg04hP!v'0!31H$!zP%!#PS%2f0Q;[!{K$ic!xE-+05;p+05:p!#Mq&!sW%!u],p!%l[%!#\D$9p+05!#n1$p+0!uS%gp!#V%MXp!00@%!y/%Cp!-O\&!yC$1f2!#U~+V!#?p2U!vl&V!#Tw,gO3S=h!uc&!#Qo+i!#V2'!s:'O2f1!#Up/=gO3O1Q=hg04k!xf$VQ=hQ=if1!3`&1p+05<!vI,!#Y/+6!#Y/$8!#Y/%3!v;'!#U9$!v;PS!#Y/%Xp!wE/36!#Y/-W!v/3!1a]%4!1a]$4W!#Y2,!#S,&!u~+!s7+!to$Y!#Y2LX!t3&Y!t3%YO3S=j!#Y5<Z!#Y5,jO3S=k!#Y50Z!u/%1UQ=k!#Y5:p+024!#9c$i4A3Hc'pB014A!sH$5OVi4B2LK!s:$Bi4C2k!sF%Ci4D3Σ!s3%Dp!37<&Op!1J}%1Gp+01Cf~fz!-E80!v>,p+01_!-U8&p!,Ge%1kf4fH!-B~,!#_$'!-B~0T!#5<+!y$%!tNK!&X$$!/EH+4VO!-C5&_!-C52kO5ep$1Gi4E3FORpB214Ei4F3C!&gx$4Fi4G4LED!s4%Gi4H3LA!s3%Hi4I4SINV!s4$Ii4J2ZS!vL$Ji4K5z!,K0&4K!#>H'!#sl'2!#Nz%!#>H$i4L3z!,KO$4L!#>u1!sS6M3z!,Kn$4M!sSEN3z!,L5$4N!sS=i4O4ART!#Un$Oi4P3NO!u[%Pi4Q2S!v7%Qi4R4Hc1!y%%Ri4S3FR!t&%Si4T4STK!s4%T!ug2!#A13i4U3MI!sS%U!#A^Bi4V3WM!sS%V!sSEW3MU!sS%W!#B`C{f0O!,^u$!#Bl?!1ND'T!w6C!s+$U!sLHV!sLHW!sLHX!sLHY!sLHZ!sLH[!sLH\!sLH]!sLH^!sLH_!sLH`!sLHa!sLHb!sLHc!sLHd!sLC!sF'1!#3P,!s/%!sl-g!sl?2148i4X3Hc!|3%Xi4Y2!s2&YO8i4Z2W!$$W$Zi4[1W!s1$[i4\3RMd!s3$\pB2127!s2$;i4]2C!s}%]!sj$:!s+$9!twCi4^2DW!sR$!xG8!sR'213Ki4_3Blh!sS$_i4`2B!#6e$!x4,!t3<a2Bb!sR$a!sREb2B!t2%b!t_?!sR%c2Bp!sR$c!sREd2Bw!sR$d!sREe2Bs!sR$e!sREf4Bimg!sT$f!sT=i4g4BEL!xA%gi4h4G_LO!s4$hi4i2R!vj%ii4j2R!vJ%j!x'+!tJ<k2R!vJ%k!sREl2R!vJ%l!sREm2R!vJ%m!sREn2R!vJ%n!sR?2!sR$o3LAY!uk$o!se$!,p+$8p+025f0fkfjO8i4p3ESP!sL$pi4q3sp_!s3$qi4r3R!s@&ri4s6DEPT!+xt$4si4t4LIBm!tY$ti4u3F!vr&ui4v3ZSH!s3$vi4w4FRM!u5$4wi4x2LV!s2$xi4y3SP!s?%yi4z2AL!s2$zi4{3TO!#t5${i4|3LO!|A%|i4}3ST!sY%}i4~3M!$6L$4~i504AR!sA%50!$6P;<i516de_arti525de_mii536de_stki546de_lowi556de_topi567de_al16i57!sO$p0i587de_livei598de_framei5:6de_zshi5;9!s<'si5<!s}$ib!$642<115115215315415515615715815915:15;15<i5=4ENV!{2$5=i5>5G_SP!v~$5>i5?4G_A!{%$5?!~MD5@4G_A!{'$5@!|{D5A4G_A!{,$5A!sTEB4G_A!{/$5B!sTEC4G_A!{1$5C!sTED5G_SLO!sU$D!sUEE5G_LO!zO$5E!|7Cp!|&/B0126i5F1T!sc$F!4<O1yfx!#I%%2]fw!4<^$J!4F5+!&d,'f!3]i,fSO2!41WHfYfXQ2^f!3\|$fV!4<b1yfx!tB,pfo!so8PQ2afUfQfP!'j[%!+o;$!41S$!4LH-XfTf!$%P$2e!s1+1_!s1&2f!$%RG2XfVfUO2S=l!#O68f!$%B-lO3S=m!41S,Wf!$%<$m!#O,6OHO3epB014;i5G3RA!xm%Gi5H3AIN!s3$Hi5I3MA!~W%Ii5J3SN!s3%Ji5K3SYE!s3$Ki5L3L!#<0$5Li5M2H!s2%Mi5N2W!s2%Ni5O3WRP!s3$Oi5P3HFL!s3$Pi5Q4!$6A$015Qi5R3ON!t\%Ri5S3I!s3&Si5T2I!s2%Ti5U3BE!sg%Ui5V4CRED!s4$Vi5W5DEPT!}{%Wi5X3ENV!s3$Xi5Y4DOU!z=%Yi5Z3TI!tF%Zi5[3D!uo&[i5\2S!sL%\pB014J!~\2!#Io4Y!#Io,Q!s29i5]3M!s}&]i5^3FD!uE%^i5_2lo!s2$_i5`5rest!w0%`i5a3in!#3-$ai5b5flus!#3k$bi5c1d!s1$ci5d1!v,%!s7$3Fi5e2fc!s8$ei5f1F!s1$fi5g2t!t^$5gi5h2t5!s2$hi5i2t4!s2$ii5j2t3!s2$ji5k3s!2+5$5ki5l3s!&QY$5li5m2s9!s2$mi5n2s!~>$5ni5o2s!~P$5oi5p2s!t<%pi5q2s!t<%qi5r2s!t<%ri5s2s!t<%si5t2s!zf$5ti5u2a!sn%ui5v2a!sn%vi5w2a!sn%wi5x2a!sn%xi5y2a!sn%yi5z2a!sn%!&Sf$!-,\$!#RA$>i5{2s!u<%{i5|2t!sP%|i5}2t!ua%}i5~2!wI&~!sb$4i602g!wN$6!xb%9i612ra!s8$1i623PM!w6$62i632Σ!s2$3g04lP!#aD%eo").
Qed.
End THM.
