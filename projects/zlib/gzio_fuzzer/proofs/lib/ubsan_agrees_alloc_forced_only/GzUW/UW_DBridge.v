(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface Z_dview Z_drep Z_dkit Z_trees_iface Z_dinit_kit Z_tr_init.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require Import UCrc_kit UCrc_top UW_DReset UW_DInit2c UW_DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require GzCall.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_UW_DBridge () := KReplay.lz_vm "##V5I99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib4Init5Logic2eq!s@49Datatypes4bool00C!tnk7!tn&Ad!tv-CheckK!tQA2C!u378eq_ind_r!u7=prod!uW/7Numbers7BinNums1Z00K!sdA1!uul6ZIface>Z_STREAM_ERROR!t,l5Trees7tr_initC!ykx>set_last_flush!t3y8set_strm!t,y:!t,%atusC56Stdlib6ZArith6BinInt1Z3ltb!tLy7ds_wrap!t+y?set_pending_ou!xtz;!t4-!y~zcset_data_type!y~z!t3$ms!u:~t_total!wQ}=!t3-in!zq}strmK!#6E>!#5}s8MSG_NULL!t#s9Z_UNKNOWN!#4m}!~A$!#3d;op!sC>eqb!w0@2!sD=8positive!sKI3!#6_yGZIP_STATE!t/zINIT!t/~e:!|d$adler!t/l9!t/&Lz:crc32!#=<p!t+,<!u,$!t-&!y_@3!|hs4Z_OK!uIv7lm!vLqARef!t+&InitLib2LM!t+j2Gz6GzDefs!v,%!~F;8ltb_spec!#F<;8BoolSpec00!sl<2lt!sB>e!#G^76eq_sym!#HBA1!#JO73and!t]>6ltb_lt!yos3ar!}?m5ZProg3blk!w@<6option00!#NYx5cstrm00K!t+x!#O_11!xr<indK!sB72eq!#=em!|z5:!~,&_LM!y_Ag!#D#l!#Q1&<!v;&Rese!#3V~3RK!#S>j4GzUW9UW_D!u'$7rk_wrap".
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* ------------------------------------------------------------------------- *)
(* deflateReset, closed                                                      *)
(* ------------------------------------------------------------------------- *)

(** the model's deflateReset at any wrap (plain GzW/DReset's) *)
Lemma deflateReset_eq_anyU : forall s, deflateStateCheck s = false ->
  deflateReset s = (LM (tr_init (RK0 (rk_wrap s))), Z_OK).
Proof.
  ltac2:(KReplay.run1z (kr_t_UW_DBridge ()) [] "#$<Jp%1p%2p'2g0000S10g001VS11g0020S12g002PS13f0O1g0043S14O3S15g004SS16Q12Q14!s+$1g0051S17Q!sn$5QS18O2S19Q!s9$Q18Q19!sP$9f!sG$oS1:!s?%f2g006OO4Q!s8'g007nS1;g009ES1<g00:jS1=g00<IS1>!sn$0g00=jS1?g00>GS1@g00?eS1Ag00AKS1BQ1=!t%$BmS1Cg00DRS1Dg00F1S1Eg00GVS1Fg00I:S1Gf2!uZ$JXS1HO2Q1HO2g00K6S1I!s0$LOS1JO2!sA&!s'$S1KO1S1L!sS'MiS1MQ1Kg00OHS1NQ1LO1O2S1OQ1Kn010!s#$2!w3%P!u:$8g00OeS1QQ1@Q1P!tQ$PBg00P`S1Rg00QES1SO1O1S1T!t3$QjS1Ug00SKS1V!s{1O2S1Wg00TlS1XQ1GQ1WO1!t5%Q!t0&!s7$!so%VMS1Yg00WkS1Z!so3!sH$YKQ1RQ!tM'[O!v@%YiS1\O4!sX0!t4%9Q1Qf0Q1\O2!x8/[>S1]f1O1f0!xQ-f!s5$!tF1i201xi211si223retn20011!sB$12012112!t%0\YS1^Q1;Q1<Q1=Q1>Q1AQ!xg$!y8%Q1?Q1@f2O1!ww&_Q1Mf2Q1N!s=&!wf%`f2!we3aQ1CQ1DQ1EQ1F!vj$a!sk&!s'&IO2Q!y#5b!w51b!w5&Q1UQ!wt7cQ!wo&c!wo3c!s`+YQ!we7Q!wV%!wX$^7S1dO4O3i231bpB0123g00_MQ1@f1!u,&g00_oS1eg00`SS1f!sB/S1gg00`oS1hQ1H!s@&O2S1i!v_&!sO,jO3Q1_!tz$eQ!sl%3!v7+!sd'3O1O2Q11!~P+!uL$\!y0$S1k!x0+Q1]!x'1!wz,!x7+f5!wP2f5!wOGlO1S1m!s3&nQ1MQ1l!xe$m!tj%l!x_3o!wF1o!x$Bp!x$'p!x$3p!x$IS1qO1Q1\!{y-Q1qQ!|i2101!sE-!{Q?f1Q1Mf5!{A&5!{A%f5!u]3r!{>4r!vmGs!uZ1s!v<Bt!v<'t!v<3t!{>KQ!{9%f1!y|&4!{-,aKS1u!s}$ng00agS1v!t0$8g00bGS1w!z9$2Q1?f1f!t^$xQ1vO3Q1ff2f!{?$ypB1000Q1f!sI%!sX,!sG&z!sX$!sL%S1{Q1y!sI,3f2O2S1|!sI-g00bb!sq%f0n20!uN'!#4j$000i241m!}Q$4i251n!s1$5!u,%Q1{pB1124!s+$5f0!{f06!{f36!wwG}O1S1~!}F$0Q15Q1g!vf$!#:J$i262Hw!t<$6i272Hc!s2$7f6!vc%cBS20!tj'!s%=!sJ%20Q!sSG!s%;!se%!s%/!sA2!s2+!sn@g00dVS21g00eiS22Q21O1Q!s-:g00fKS23!xA'3g00giS24fqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^f]f\f[fZfYfXfWfVfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2!yX$!}G$4O3S25!{b%Q24fr!ti~!tiJOrO1S26!yw%27f0!tl&!#46'24fs!tw~!twJOrS28!#5<228!|CEO1S29!s0$e!}T$6!s+$7i287ds_str!}v%8i29Bds_pending_buf_blk!sB$9i2:;ds_head!s;+:i2;;ds_prev!s;+;i2<=ds_window!s=+<i2=;ds_sel!s|,=i2>=ds_high_water!s=$>i2?;ds_bi_valid!s;$?i2@9!s;%buf!s9$@i2A9ds_insert!s9$Ai2B:ds_matches!s:$Bi2C=!u_$atic_le!#4R$Ci2D:ds_opt!s:+Di2E:ds_sym_en!tG%Ei2F;!s:&nex!t6%Fi2G>ds_lit_bufsiz!vy%Gi2H8ds_depth!s8$Hi2I!vX&p_max!s;$Ii2J!s;+!tK'Ji2K7!s;&!s7$Ki2L!u~$l_coun!tH%Li2M>!s;%max_cod!tH%Mi2N=ds_d!s=1Ni2O=ds_!sT2Oi2P=!sl%tree_dl!s=$Pi2Q!s=/fc!s=$Qi2R?ds_dyn_d!sV/Ri2S!s?1!sX&Si2T!s?'l!sX/Ti2U!s?1!sX&Ui2V=ds_nice!x,%!s=$Vi2W=ds_good!s=-Wi2X!w[$trategy!s;$Xi2Y8ds_leve!t<%Yi2ZA!x}$x_lazy!sh-Zi2[C!sA&chain_leng!w{&[i2\>!{@'!s>-\i2]<ds_lookahea!y8%]i2^>!z3'_sta!zK&^i2_!ts&!s;,_i2`B!sS+availabl!w\%`i2a=!tE'!ty,ai2b?!sY+!t]-bi2c!xz%ock!tG-ci2d!|f$ash_shif!s=%di2e<!s='mas!};%ei2f!s<+bit!|C%fi2g!s<+!{E+gi2h8!}$%_!tQ%hi2i!zs&!v'%ii2j7!u:&!s7$ji2k>!~o,!sr+ki2l9!s>+!s9$li2m!s9$!tl,mi2n!s9%!ti+ni2o!s9%!sr+oi2p!{L$ast_flus!tk%pi2q9ds_metho!tm%qi2r:ds_gzinde!}D%ri2s9!s:$!u<+si2t7ds_wr!}B&ti2u:!#5s+!s:$ui2v>!#6/,ou!w-%vi2wC!#6G1!ty+wi2x>!sC1!s>$xi2y9!#4T%u!u_%y!#=L~!#=LLi2z1dn0112z0001r112y12x12w12v12u12t12s12r12q12p12o12n12m12l12k12j12i12h12g12f12e12d12c12b12a12`12_12^12]12\12[12Z12Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J12I12H12G12F12E12D12C12B12A12@12?12>12=12<12;12:129128f5f1O2O3i2{1HpB212{O4!#Ao&vQ1nO3g00iOS2:!s9'!#Oa1!#OVAf0Q1M!#Fm+7!#Fm27!#FmE2;!#Lf$Q2;O1S2<O1O2S2=Q2;!#Ln12>!#KU/2>!#L7@2?!#L7%2?!#L71!s7%!#OME2@!#OM32@!#OM5S2A!#OPEMf7!#OH%7!#Wc%2B!#@z3B!vPGC!uE1C!v#BD!v#'D!v#3D!#O8OS2EO3!}m$3Q16!ue$!ub2MQ1}!uZ$~!uV%F!t=1F!twBG!tw'G!tw3G!wxKHO1!tg$!{'9!#]x$4S2I!wv-!u7-2=!tE1=!u#BJ!u#'J!u#3J!u#IQ!#_u5!w++z!#Of,!}K;!wG2O!tT01O!u6BK!u6'K!u63K!w7KLO!|14L!#XXX`!#X,3`O!{sFM!u/1M!uiBN!ui'N!ui3NO!#X,P!#T2$!#T+,Q!#T#~!#T#vQ2!#Sm;!s-,3Q25Q27g00ikS2O!z@$!#5BDQ28!#7}&8!#5D&P!#5D3P!xOGQ!wm1Q!xOBR!xO'R!xO3R!xOQ2!};$!#PX%!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$!#hj$!#L7$!#Do$!#Cs$!#Ca$!#D\$!#Ei$i!s+$j!s+$!#F`$!#Kp$!#T1$!#Oo$o!s+$!#EN$q!s+$!#Rv$!#DD$!#E:$u!s+$!#H0$!#Gc$!#FJ$!#Db~!#DbM!#D]%1!#D]~!#D]~!#D]:Q1]Q2HO1S2Sg00jES2T!s6$O6!#9|;2S!#8Q2H!#8QXMf6!#AY%6!#3;&U!#3;3U!#3;FV!~Y1V!#3;AW!#3;&!#vt22W!#8dQS2XeQ2XeQ1?Q1~!t\&Yf0O6!#HO$!{%$6f0O1!#q&+4!#o>$!#j6%Q14!#7H&!#j+'xQ14O3Q1hf1f2O2S2Z!#i{&hf0f!#qh&2Q1z!sO$!#ir%2[Q2Z!s@'|!s@-g00kk!#ii@|1!#Vp$|!s+$!#9H'[pB1!s;$1120f0Q!#hv/i!uI'LO2!#;d~!#;d~!#;dV!ul%26O2f0!s3'9!#bi1!s+$!#97~!#97~!#97~!#97~!#97~!#97j!#Vn~!#Vn~!#Vn=!#Vi24Q1nO3Q!#Vd%!$3:%Q19Q!#S>=2;!#7-+2<!#7c?\!#7c&\!#7c2\!#7cHS2]!#7f%S2^!#RAA}!t0-~!te@_!te'_!te3_!teK`O1S2a!#R/5!#Qw-2]!#PT7!u?'zQ!#I'12a!ua&bO!#>'$!t4$cQ2T!s1$!#=~>c!#=~2`!#=~62bO3S2deQ!s&$!#;B7n2002123000010211000!s'$i2}2b0!sU$}!s+$3Q13!$3G%!tg&g00lKS2e!$-X$!yU0g00miS2f!u2$0Q1jQ1Mf1!#?9%1!$&6%1!w721!#=T,e!zW'!t+7Q2fg00oH!sp&!s\-!uO$!#81$1o").
Qed.

(** a running stream's representation is a reset's input representation (plain GzW/DReset's) *)
Lemma DST_DSTiU : forall m L s, DST m L s -> DSTi m L s.
Proof.
  intros m L s [A B C D Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend LENS LAY].
  constructor; try assumption.
  destruct B as (h1 & h2 & h3 & HB).
  exists (wz (dl_As L + 212)), (wz Z_SL_DESC), (wz (dl_As L + 2504)), (wz Z_SD_DESC), (wz (dl_As L + 2748)), (wz Z_SBL_DESC),
    h1, h2, h3.
  exact HB.
Qed.

(** deflateReset at any wrap, closed: _tr_init and crc32(0, Z_NULL, 0) by their U proofs *)
Definition deflateReset_gU := deflateReset_anyU tr_init_spec crc32_null_specU.

(* ------------------------------------------------------------------------- *)
(* Footprints                                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma outside_in : forall W x lo hi, outside W x -> In (lo, hi) W -> ~ (lo <= x < hi).
Proof.
  induction W as [|[a b] W IH]; intros x lo hi O I; cbn in *; [contradiction|].
  destruct O as [N O]. destruct I as [E|I]; [inversion E; subst; exact N| exact (IH x lo hi O I)].
Qed.

(** Each interval of [W] inside one of [W']: a write in [W] is a write in [W']. *)
Lemma sub_fp_of_in : forall W W', Forall (fun iv => exists jv, In jv W' /\ fst jv <= fst iv /\ snd iv <= snd jv) W ->
  sub_fp W W'.
Proof.
  unfold sub_fp. induction W as [|[a b] W IH]; intros W' HF x Hx; cbn; [exact I|].
  apply Forall_cons_iff in HF. destruct HF as [([l h] & Hin & H1 & H2) HF]. cbn in H1, H2.
  split; [| exact (IH W' HF x Hx)]. intros Hab. apply (outside_in W' x l h Hx Hin). lia.
Qed.

Section Bridge.
Context {St ptr IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Hypothesis GRET : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_relro : forall c s m O sp tp lo, env c s m O sp tp lo -> relro_clean m.
(** [law_heap_img] at 0x10000 / 0x43000: an owned block lies below 0x10000 or above the U image *)
Hypothesis L_img : forall c s m O sp tp lo, env c s m O sp tp lo ->
  Forall (fun iv => snd iv <= 0x10000 \/ 0x63000 <= fst iv) (fp_of addr O).
(** the free stack lies above the U image, and no owned block starts at 0 *)
Hypothesis L_loimg : forall c s m O sp tp lo, env c s m O sp tp lo -> 0x63000 <= lo.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : forall c s m O sp tp lo, env c s m O sp tp lo -> bv_unsigned sp < 2 ^ 62.
Hypothesis DINV_OK : forall x, dinv x ->
  deflateStateCheck x = false /\ - 2 <= ds_wrap x <= 2 /\ 0 <= ds_level x <= 9 /\ ds_w_size x = 32768 /\ ds_hash_size x = 32768.
Hypothesis DINV_RESET : forall x, dinv x -> dinv (fst (deflateReset x)).
(** 1.4 (as plain GzW/DBridge): deflateResetKeep clears s->gzhead, which the model keeps, so deflateReset's contract
    asks gzhead = 0; gzio never sets a header (the kit's dwf: df_gzhead) *)
Hypothesis DINV_GZ : forall x, dinv x -> ds_gzhead x = 0.
Hypothesis DINV_LIVE : forall x, dinv x -> ds_status (fst (deflateReset x)) <> FINISH_STATE.

(** The intervals of [W] lie off address 0 and below [lo] when the gz layer owns them. *)
Lemma owned_in_bounds : forall c s m O sp tp lo W, env c s m O sp tp lo -> owned_in addr O W ->
  Forall (fun iv => 0 < fst iv /\ snd iv <= lo) W.
Proof.
  intros c s m O sp tp lo W E OW. pose proof (L_heap _ _ _ _ _ _ _ E) as HB. pose proof (L_pos _ _ _ _ _ _ _ E) as HP.
  rewrite Forall_forall in HB, HP. unfold owned_in in OW. refine (Forall_impl _ _ OW).
  intros iv (lo' & hi' & Hin & H1 & H2). specialize (HB _ Hin). specialize (HP _ Hin). cbn in HB, HP. lia.
Qed.

(** An owned interval lies below 0x10000 or above the U image. *)
Lemma owned_in_img : forall c s m O sp tp lo a b W, env c s m O sp tp lo -> owned_in addr O ((a, b) :: W) ->
  b <= 0x10000 \/ 0x63000 <= a.
Proof.
  intros c s m O sp tp lo a b W E OW. pose proof (L_img _ _ _ _ _ _ _ E) as HI. rewrite Forall_forall in HI.
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _].
  specialize (HI _ Hin). cbn in H1, H2, HI. lia.
Qed.

(** Writes in the free stack and in owned intervals are writes the gz layer may make. *)
Lemma owned_sub_fp : forall O lo hi W, owned_in addr O W -> sub_fp ((lo, hi) :: W) ((lo, hi) :: fp_of addr O).
Proof.
  intros O lo hi W OW. apply sub_fp_of_in. constructor.
  - exists (lo, hi). split; [left; reflexivity| cbn; lia].
  - unfold owned_in in OW. refine (Forall_impl _ _ OW). intros iv (lo' & hi' & Hin & H1 & H2).
    exists (lo', hi'). split; [right; exact Hin| cbn; lia].
Qed.

(** Kept intervals inside owned allocations or above sp miss the free stack. *)
Lemma kept_off_stack : forall c s m O sp tp lo Kx, env c s m O sp tp lo ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  Forall (fun iv => snd iv <= lo \/ bv_unsigned sp <= fst iv) Kx.
Proof.
  intros c s m O sp tp lo Kx E HK. pose proof (L_sep _ _ _ _ _ _ _ E) as SEP. rewrite Forall_forall in SEP.
  refine (Forall_impl _ _ HK). intros [a b] [OW|H]; cbn in *; [| lia].
  unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & H1 & H2) _]. cbn in H1, H2.
  specialize (SEP _ Hin). cbn in SEP. lia.
Qed.

(** The stream relation at the call: zrd's cells with the public part give the kit's stream cells. *)
Lemma zs_raw_of_zrd : forall m S d ni ai ti no ao to p1 p2, rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) ->
  (exists p3 resv, rw_cells usegs m (S + 48) (zs_priv_cells (dlay_of addr S 0 0 d) (cs_msg (ds_strm (dd_x d)))
                                                 (cs_data_type (ds_strm (dd_x d))) (cs_adler (ds_strm (dd_x d))) p3 resv)) ->
  exists p3 resv, rw_cells usegs m S (zs_rawU (addr (dd_s d)) ni ai ti no ao to p1 p2 (wz (msg_ptr (cs_msg (ds_strm (dd_x d))))) (wz 0)
                                       (wz (cs_data_type (ds_strm (dd_x d)))) p3 (wz (cs_adler (ds_strm (dd_x d)))) resv).
Proof.
  intros m S d ni ai ti no ao to p1 p2 ZH (p3 & resv & PR). exists p3, resv.
  unfold zs_rawU. apply (proj2 (rw_cells_appU usegs m S _ _)). split; [exact ZH|].
  cbn [cells_size csize zs_pub Nat.add]. change (Z.of_nat 48) with 48. exact PR.
Qed.

Lemma ds_strm_LM : forall s, ds_strm (LM s) = ds_strm s.
Proof. intros s. destruct s. reflexivity. Qed.
Lemma ds_strm_tr_init : forall s, ds_strm (tr_init s) = ds_strm s.
Proof. intros s. destruct s. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* deflateReset                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma dreset_call : forall (O : list (ptr * Z)) (S ni ai no ao : Z) (d : dstate ptr) (p1 p2 : list byte) (Kx : list (Z * Z))
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (c : Cl) (s : St) (lo : Z),
  disj_all ((S, S + ZSTREAM_PUB) :: (S + ZSTREAM_PUB, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) Kx ->
  owned_in addr O ((S, S + ZSTREAM_SIZE) :: fp_of addr (dblocks d)) ->
  Forall (fun iv => owned_in addr O [iv] \/ bv_unsigned sp <= fst iv) Kx ->
  env c s m O sp tp lo ->
  rw_cells usegs m S (zs_head ni ai (d_tin d) no ao (d_tout d) p1 p2) -> zrd addr dinv m S d ->
  lo <= bv_unsigned sp - Z_DRESET_STACKU -> frm0 fc ->
  implM usegs (mret (gd_reset_of d)) s
    (gz_post usegs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo [] Kx (fun _ => O)
       (fun d' _ m' a0' => a0' = gzw Z_OK /\ dblocks d' = dblocks d /\ d_tin d' = 0 /\ d_tout d' = 0
          /\ (exists p1' p2', rw_cells usegs m' S (zs_head ni ai 0 no ao 0 p1' p2')) /\ zrd addr dinv m' S d'
          /\ ds_status (dd_x d') <> FINISH_STATE))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_DRESETU) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros DJ OW KO ENV ZH ZRD LOSP FRM.
  destruct ZRD as (PR & DS & INV). destruct (DINV_OK _ INV) as (CHK & WR & LV & WS & HS).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK.
  pose proof (L_relro _ _ _ _ _ _ _ ENV) as RC. pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB.
  pose proof (owned_in_bounds _ _ _ _ _ _ _ _ ENV OW) as BND. unfold dblocks, fp_of in BND. cbn [map fst snd] in BND.
  apply Forall_cons_iff in BND. destruct BND as [(BS1 & BS2) BND]. cbn [fst snd] in BS1, BS2.
  apply Forall_cons_iff in BND. destruct BND as [(Bs1 & Bs2) BND]. cbn [fst snd] in Bs1, Bs2.
  apply Forall_cons_iff in BND. destruct BND as [(Bw1 & Bw2) BND]. cbn [fst snd] in Bw1, Bw2.
  apply Forall_cons_iff in BND. destruct BND as [(Bp1 & Bp2) BND]. cbn [fst snd] in Bp1, Bp2.
  apply Forall_cons_iff in BND. destruct BND as [(Bh1 & Bh2) BND]. cbn [fst snd] in Bh1, Bh2.
  apply Forall_cons_iff in BND. destruct BND as [(Bb1 & Bb2) _]. cbn [fst snd] in Bb1, Bb2.
  unfold ZSTREAM_SIZE in *. unfold ZSTREAM_PUB in *.
  destruct (zs_raw_of_zrd m S d ni ai (d_tin d) no ao (d_tout d) p1 p2 ZH PR) as (p3 & resv & ZS).
  set (x := dd_x d) in *. set (L := dlay_of addr S 0 0 d) in *.
  assert (BEL : dlay_below L lo (bv_unsigned sp)).
  { pose proof (L_loimg _ _ _ _ _ _ _ ENV) as LOI.
    assert (SIMG : dimg_S L) by (subst L; unfold dimg_S, dlay_of; cbn [dl_S]; pose proof (owned_in_img _ _ _ _ _ _ _ _ _ _ ENV OW) as OIm; lia).
    unfold dlay_below, dbel_S, dbel_NI. repeat split; first [exact SIMG| subst L; unfold dlay_of; cbn [dl_S dl_As dl_Aw dl_Ap dl_Ah dl_Ab dl_NI]; lia]. }
  apply implM_ret.
  eapply evt_mono.
  { eapply (deflateReset_gU L x ni ai (d_tin d) no ao (d_tout d) p1 p2 _ _ _ p3 _ resv lo).
    - apply DST_DSTiU. exact DS.
    - subst L. unfold dlay_of. cbn [dl_S dl_As]. exact ZS.
    - exact RC.
    - exact CHK.
    - exact WR.
    - exact LV.
    - exact WS.
    - exact HS.
    - exact (DINV_GZ _ INV). (* 1.4: deflateReset_gU's gzhead premise *)
    - exact STK.
    - exact BEL.
    - exact LOSP.
    - exact MI.
    - subst L. reflexivity. }
  intros ms' POST. cbv beta.
  destruct POST as (u0 & u1 & u2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & EA0 & ZS' & ST').
  subst L. unfold dlay_of in MU', ZS', ST'. cbn [dl_S dl_As dl_Ah] in MU', ZS'.
  replace (LM (tr_init (RK0 (rk_wrap x)))) with (fst (deflateReset x)) in ST' by (rewrite (deflateReset_eq_anyU x CHK); reflexivity).
  unfold gz_post. do 15 eexists. exists F, fc, m'.
  split; [reflexivity|]. split; [exact FRM|].
  assert (MUO : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m').
  { eapply munch_weaken; [| exact MU']. intros y Hy.
    apply (sub_fp_of_in _ ((lo, bv_unsigned sp) :: (S, S + 112) :: fp_of addr (dblocks d))).
    - unfold dblocks, fp_of. cbn [map fst snd].
      apply Forall_cons; [exists (lo, bv_unsigned sp); split; [left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (S, S + 112); split; [right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_s d), addr (dd_s d) + 5968); split; [right; right; left; reflexivity| cbn; lia]|].
      apply Forall_cons; [exists (addr (dd_h d), addr (dd_h d) + 65536); split; [do 5 right; left; reflexivity| cbn; lia]| apply Forall_nil].
    - apply (owned_sub_fp O lo (bv_unsigned sp) _ OW). exact Hy. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MUO WM' MI') as [ENV' FR'].
  split; [exact ENV'|]. split; [exact FR'|].
  split.
  { assert (MU2 : munch [(lo, bv_unsigned sp); (S, S + 48); (S + 48, S + 112); (addr (dd_s d), addr (dd_s d) + 5968);
                         (addr (dd_h d), addr (dd_h d) + 65536)] m m').
    { eapply munch_weaken; [| exact MU']. intros y Hy. cbn [outside] in Hy |- *. lia. }
    apply (GzCall.disj_all_keeps usegs _ Kx m m' MU2 WM').
    pose proof (kept_off_stack _ _ _ _ _ _ _ Kx ENV KO) as KS.
    unfold disj_all in DJ |- *. rewrite Forall_forall in DJ, KS |- *. intros [a b] Hin.
    specialize (DJ _ Hin). specialize (KS _ Hin). unfold dblocks, fp_of in DJ. cbn [map fst snd disjoint_from] in DJ, KS |- *.
    lia. }
  assert (EST : ds_strm (fst (deflateReset x)) = ds_strm (RK0 (rk_wrap x))).
  { rewrite (deflateReset_eq_anyU x CHK). cbn [fst]. rewrite ds_strm_LM, ds_strm_tr_init. reflexivity. }
  split; [rewrite EA0; unfold gzw; reflexivity|].
  split; [reflexivity|].
  split; [unfold d_tin, gd_reset_of, set_dx; cbn [dd_x]; fold x; rewrite EST; unfold RK0, rk_wrap; destruct (ds_wrap x <? 0); reflexivity|].
  split; [unfold d_tout, gd_reset_of, set_dx; cbn [dd_x]; fold x; rewrite EST; unfold RK0, rk_wrap; destruct (ds_wrap x <? 0); reflexivity|].
  unfold zs_rawU in ZS'. apply rw_cells_appU in ZS'. destruct ZS' as [ZP' ZQ'].
  cbn [cells_size csize zs_pub Nat.add] in ZQ'. change (Z.of_nat 48) with 48 in ZQ'.
  split; [exists p1, p2; exact ZP'|].
  split; [| unfold gd_reset_of, set_dx; cbn [dd_x]; exact (DINV_LIVE x INV)].
  unfold zrd, gd_reset_of, set_dx. cbn [dd_x dd_s dd_w dd_p dd_h dd_b]. fold x.
  split; [| split; [unfold dlay_of; exact ST'| apply DINV_RESET; exact INV]].
  exists p3, resv. rewrite EST. unfold zs_priv_cells, dlay_of. cbn [dl_As].
  unfold rk_adler, RK0, rk_wrap in *. destruct (ds_wrap x <? 0); cbn in ZQ' |- *; exact ZQ'.
Qed.

End Bridge.
