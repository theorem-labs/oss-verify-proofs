(* mmap-port            (srep_defP): the P laws of ZdRepP.srep_def (the top's srep_defP), the P twin of             's
   DU/Zd/ZdLawsU (frame, cursor, id map) and DU/Zd/ZdReadU (the field reads, the header-id map, the z_stream), over
   DP/ZRepLawsP (the agreement lemmas, zsrep_agree / zsrep_cur, P_sync's cursor cells). U's proofs with the names mapped.
   One theorem per top premise (ledger rows):
   - SD_FRAME_P = srep_def_frame_ok: memory that agrees on the z_stream and the five blocks keeps srep_def;
   - SD_MAP_P   = srep_def_map_ok: a block map that agrees on the stream's ids keeps it;
   - SD_HA_P    = srep_def_HA_at_ok: a header-id map that agrees at the stream's own gzhead id keeps it
                  (srep_def_HA_ok: one that extends the map);
   - SD_ADLER_P = srep_def_adler_ok: adler's cell;
   - SD_P13_P   = srep_def_p13_ok: strstart / lookahead / high_water through the state pointer (patch 13);
   - SD_P17_P   = srep_def_p17_ok: level / matches through the state pointer (patch 17x);
   and srep_def_cur_ok / srep_def_cur_frame_ok (the cursor laws, P_sync's zs_curwP / cur_ivlP text) and srep_def_zs_ok
   (U's SREP_DEF_ZS). Each is proved for the exact form srep_def0 first, then for the twin form through
   ZdTwinU (image free: the twin has the model state's block ids and core fields). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ZRepLawsP.   (* the agreement lemmas, zsrep_agree / zsrep_cur, zs_curwP *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdTwinU.  (* image free: DEQs_def_blks, deq_eq *)
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdLawsP () := KReplay.lz_vm "#$4,I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX?0C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Malloc<!s,%Blocks5block!t:>Z00I:!t:U8ZlibSpec6zmodel6ZIface5zstrm!syi<DeflateState=d!s3%_state00I!v>V2E18DSLayout7ds_ptrs00C;!spU4D17b2DP2Zd6ZdRepP7srep_atC:!stZ7DslSpec7Lib!sw$fp_blks!xwW!sr/InvD8def!ss$!zT25Logic2eq!z-Y3Lib3Mem2wa!um\2DP5ZRepP5zsrep!tU_5wr!wG_2DP5DPImg5psegs!#3/=Z!~bI1!w483and00!vNe8!vN$_hzC!{pb6p_strmC56Stdlib6ZArith6BinInt1Z2lt!v&@1!s`<6modulo!t$>e!sB<3add!sC=pow!v`fgzh_addrC!#4[r9ds_gzhead!#3ca4DS6p<ds6p_scalars!tzt:set!t{n;!t{$array!tzh9TreeM!s0$tree_lens!#7Xh:dsk_range!swj7dsizesP!sti9dsk_byt!tld!yZ-windowA!swg:!sw$prev!sunhead!tloen!sud!wT&=!wT$locks_hz!#4&eHOOK_HDR!tmi6dsk_wr!z8napart!{~lk_inv!vTe;grant_at!wJZ!#5_?;ds_self_blk!zBg9!zB$SIZE!vei<s!ut~e=ds!~}&!uv$!#?:a8!#3r&C!#Jyl7arr_len!#=Dw!t|m!yj4prev!vrg!#6m%!#AK<mul!u7t7!u7&!v8xhead!v8jhead!usx!t#xBds_pending_buf!uzg=p!sx/!u$t>!u$1!#5$h8dsk_bou!#Nr_9ZRepLawsP8!#5v$in!tlb7Zd!sv$;in_def_sel!ugj9!#7i'K!#[eB1C4!~F&5Lists4List2I!uRk!tX'i!#6Mg4Prog3!#;~d!tl':!w@&w!x:tprev!syr!#MPe!tt4endC!#V;7notC4ELinuxProcessSemantics?!s<2>Riscv!sE+5wview!z6D2K!#W[;1!}]i?fields!sF%!}de!#Q+,layout!#CBlval!#N;gB!tl-_within!#=\;>pow_pos_nonneg!#\174True00!sj<:pow!sf&!#3L'9micromega9SatDivModCZ_mod!sP&!sW'!s{;7div_mo!#Z3=di!#@'<=mod!uM$bound!sMAneg!sM25!u/$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vg=1!#bSZ9LiaTuning9zify_doneK!#e8:1!#m$;:comparison!xC>7!sL%e!}x<4list01I!x`5:ZM!s1';!s|%!u[$!#nA-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op205!spE2K!urA!t8J3!w$<8B!uN&C!yq@CZ!sT$Checker_sou!w]?bool!#w4-!sF81!t@A=!t@0C!zM<4find!vgE3!sIE7!#HuY6MemRel5cells!uk<3nat!x=>!sE$1!#SXrget!#JLs?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4v;!t,%count!#U-zp!t#t8ds_depth!#GPh>cell!#GO+!#<|?1!#?_8or02!#C8<sub!#wc<of_nat!#5jD!#:AE4!u1@!#9p+!tR&:!s,%_dec;Z_le_gt_dec!#9C16Specif7sum!#9C$!#y^<gtI!v<;0!vV<!#L]i;wr_at!sE%!#O:78eq_ind_r".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the blocks *)

Lemma sgrant_in : forall L ob ptr n x ids, sgrant_at L ob ptr n -> (forall b, ob = Some b -> In b ids) ->
  ptr <= x < ptr + n -> LibRepP.fp_blks L ids x.
Proof. intros L ob ptr n x ids (b & E & G) Hin Hx. exact (ZRepLawsP.grant_in L b ptr n x ids G (Hin b E) Hx). Qed.

(** the five ids are in def_blks *)
Lemma in_def_self : forall ds, In (ds_self_blk ds) (LibInvD.def_blks ds).
Proof. intros ds. unfold LibInvD.def_blks. left. reflexivity. Qed.
Lemma in_def_win : forall ds b, ds_window_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof. intros ds b E. unfold LibInvD.def_blks. rewrite E. cbn [LibInvD.oblk app]. right. left. reflexivity. Qed.
Lemma in_def_prev : forall ds b, ds_prev_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. cbn [LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_head : forall ds b, ds_head_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right.
  cbn [LibInvD.oblk app]. left. reflexivity.
Qed.
Lemma in_def_pend : forall ds b, ds_pending_buf_blk ds = Some b -> In b (LibInvD.def_blks ds).
Proof.
  intros ds b E. unfold LibInvD.def_blks. rewrite E. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
  cbn [LibInvD.oblk app]. left. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the frame law *)

(** r15: the z_stream's 112 bytes stay writable when only its four cursor cells change and the new memory holds
    them (the padding is outside [ZRepLawsP.cur_ivlP]) *)
Lemma wr_at_strm_cur : forall (m m' : mem) pv ni ai no ao, wr_at psegs m pv 112 ->
  (forall x, pv <= x < pv + 112 -> ~ ZRepLawsP.cur_ivlP pv x -> m' (wa x) = m (wa x)) ->
  ZRepLawsP.zs_curwP m' pv ni ai no ao -> wr_at psegs m' pv 112.
Proof.
  intros m m' pv ni ai no ao (H0 & H1 & H) AG (C1 & C2 & C3 & C4).
  destruct C1 as [_ (_ & _ & W1)]. destruct C2 as [_ (_ & _ & W2)].
  destruct C3 as [_ (_ & _ & W3)]. destruct C4 as [_ (_ & _ & W4)].
  cbn [cells_size csize Nat.add] in W1, W2, W3, W4.
  split; [exact H0|]. split; [exact H1|]. intros i Hi.
  assert (KEEP : ~ ZRepLawsP.cur_ivlP pv (pv + i) -> wview psegs m' (wa (pv + i)) <> None).
  { intros Hc. pose proof (H i Hi) as W. unfold wview in *. rewrite (AG (pv + i)) by first [exact Hc | clear - Hi; lia]. exact W. }
  destruct (Z_lt_le_dec i 8) as [L1|L1].
  { specialize (W1 i ltac:(lia)). replace (pv + 0 + i) with (pv + i) in W1 by lia. exact W1. }
  destruct (Z_lt_le_dec i 12) as [L2|L2].
  { specialize (W2 (i - 8) ltac:(lia)). replace (pv + 8 + (i - 8)) with (pv + i) in W2 by lia. exact W2. }
  destruct (Z_lt_le_dec i 24) as [L3|L3]; [apply KEEP; unfold ZRepLawsP.cur_ivlP; clear - L2 L3; lia|].
  destruct (Z_lt_le_dec i 32) as [L4|L4].
  { specialize (W3 (i - 24) ltac:(lia)). replace (pv + 24 + (i - 24)) with (pv + i) in W3 by lia. exact W3. }
  destruct (Z_lt_le_dec i 36) as [L5|L5].
  { specialize (W4 (i - 32) ltac:(lia)). replace (pv + 32 + (i - 32)) with (pv + i) in W4 by lia. exact W4. }
  apply KEEP. unfold ZRepLawsP.cur_ivlP. clear - L5. lia.
Qed.

(** srep_at across agreement on the five blocks, given the z_stream in the new memory *)
Lemma srep_at_frame_gen : forall (m m' : mem) L HA pv z ds S p gh,
  srep_at m L HA pv z ds S p gh ->
  (forall a, LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  zsrep m' pv S z ->
  wr_at psegs m' pv 112 ->   (* r15 *)
  srep_at m' L HA pv z ds S p gh.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdLawsP ()) [] "#,w2p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;S19Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]S1=Q19g003;O1!sD%g004IS1>Q19Q1>!s<'Q1>g004gg006:!s3%7[!s-%8eS1?f9f7f6f5f4f3f2f1f0O9!sE%:3f9g00;DS1@f5O1f0O3g00<QS1AQ1;f;g00<kS1Bf1O1O1f<Q!s1'O3!tJ%i201apB1120g00=jf:f7f4f6O4g00?2S1Cg00@4S1Df;f8g00A<S1E!vZ2AZS1FQ1FQ!v`'G!t1$1S1HO1S1IO1S1J!sx$B?S1Kg00BZS1LQ!so,F!s+'!s//FQ1I!so%!s$3S1MQ!tT1!sl-!s5/H!sf9O1S1Nf=f9f6f8O6Q1KQ1A!vq%CeS1O!vj$9O3Q!t{$DlS1Pg00EHS1Qf6O2!sV/EfS1Rf6!t]$!yJ$SO2Q1Q!sb'FFS1Tg00FbS1Uf6g00G?S1V!u4'!vN&W!s6$!ur+3!tr'XO1S1YO2S1ZO2Q1VQ!sP&!zO$[O2S1\!t\$g00G\S1]f:g00HgS1^f7O1f4!tT'JBS1_f=f6f5g00KSS1`f7f4O2O4!sG%LoS1a!sG$7!sZ'N?S1bf7O1!s5%OWS1c!s5,PhS1d!s5,R6S1e!s5,SFS1ff=f5!su,TWS1g!s91UfS1h!s91W5S1i!s91XDS1jg00YXS1kf;!{q%O5!sC%ZcS1lf=!s;&!uC&\0S1m!xJ$5f7!z5$]@S1n!sK&3O2!s$EQ1?f=f<f;f:f9f8!sa&9f3Q1LQ1MQ1Nf?f;f8f:!yT-Q1Of8O1f<!u1$Q1PQ1Qf9!yE-Q1Rf9Q!y8/Q1TQ1Uf9Q!xO%!x<%Q1]f=Q1^f:O1!u~&Q1_f@f9f8Q1`f:f7!x$&Q1a!s=$:!sK&bf:!wI$Q1c!s0+d!s0+e!s0+ff@!u2$!s\%g!s40h!s40i!s40jQ1kf>!v2%!wI$Q1lf@!s6&!t_%mf<!vP$:O4Q1n!sA&!w:J!vf-9O1f=!vf/:!vf2:!vf7:!vf4>Q1^f;O1f8!vf+Af:f9Q1`f;f8!vf-Af:f;!vf+;!vf+!s0'd!s0+e!s0+ffAf9!s\+g!s40h!s40i!s40!vf$?!yt%!vf+A!s6&!vf'=!v[$;!vf%!sA%!vfFQ1?fAf@f?f>!{$,O9f0!vz,;O1f?!vz/=!vz2=!vz7=!vz4AQ1^f>O1!uM+_fDf=f<Q1`f>f;!vz-Df=f>!vz+>!vz+!s0'd!s0+e!s0+ffDf<!s\+g!s40h!s40i!s40!vz$B!ut%!vz+D!s6&!vz'@!v:$>!vz%!sA%!vzH!vP'>!vP2>!vP7>!vP4BQ1^f?!#3%,_fEf>f=Q1`f?f<!vP-Ef>!wj+bf?!vP+!s0'd!s0+e!s0+ffEf=!s\+g!s40h!s40i!s40!vP$C!yH%!vP+E!s6&!vP'A!vE$?!vP%!sA%!vPDQ1?fEfDfCfB!zR,!zJ%!vd$@!vd2A!vd7A!vd4EQ1^fB!{'-_fHfAf@Q1`fBf?!vd-HfAfB!vd+B!vd+!s0'd!s0+e!s0+ffHf@!s\+g!s40h!s40i!s40!vd$F!u`%!vd+H!s6&!vd'D!u~$B!vd%!sA%!vdF!vA-B!vA7B!vA4FQ1^fCO1f@!vA+IfBfAQ1`fCf@!vA-IfBfC!vA+C!vA+!s0'd!s0+e!s0+ffIfA!s\+g!s40h!s40i!s40!vA$G!x}%!vA+I!s6&!vA'E!v6$C!vA%!sA%!vABQ1?fIfHfGfF!z,,!#5I-RfD!vU7E!vU4IQ1^fFO1!u$+_fLfEfDQ1`fFfC!vU-LfEfF!vU+F!vU+!s0'd!s0+e!s0+ffLfD!s\+g!s40h!s40i!s40!vU$J!uS%!vU+L!s6&!vU'H!uq$F!vU%!sA%!vUD!v#'F!v#4JQ1^fGO1fD!v#+MfFfEQ1`fGfD!v#-MfFfG!v#+G!v#+!s0'd!s0+e!s0+ffMfE!s\+g!s40h!s40i!s40!v#$K!xV%!v#+M!s6&!v#'I!ut$G!v#%!sA%!v#@Q1?fMfLfKfJ!y\,!yT%!v;$H!v;4MQ1^fJO1!tf+_fPfIfHQ1`fJfG!v;-PfIfJ!v;+J!v;+!s0'd!s0+e!s0+ffPfH!s\+g!s40h!s40i!s40!v;$N!u;%!v;+P!s6&!v;'L!uY$J!v;%!sA%!v;B!uh$NQ1^fKO1fH!uh+QfJfIQ1`fKfH!uh-QfJfK!uh+K!uh+!s0'd!s0+e!s0+ffQfI!s\+g!s40h!s40i!s40!uh$O!x#%!uh+Q!s6&!uh'M!u]$K!uh%!sA%!uh>Q1?fQfPfOfN!y',!x{%]fPQ1^fMO1!w9+_fTfMfLQ1`fNfK!u|-TfMfN!u|+N!u|+!s0'd!s0+e!s0+ffTfL!s\+g!s40h!s40i!s40!u|$R!t~%!u|+T!s6&!u|'P!uD$N!u|%!sA%!u|@!uS$UfNfMQ1`fOfL!uS-UfNfO!uS+O!uS+!s0'd!s0+e!s0+ffUfM!s\+g!s40h!s40i!s40!uS$S!wU%!uS+U!s6&!uS'Q!uH$O!uS%!sA%!uS<Q1?fUfTfSfR!xW,!xO%_fWfPfOQ1`fQfN!ug-XfQfR!ug+R!ug+!s0'd!s0+e!s0+ffXfP!s\+g!s40h!s40i!s40!ug$V!tk%!ug+X!s6&!ug'T!u1$R!ug%!sA%!ug>!u:$YfRfS!u:+S!u:+!s0'd!s0+e!s0+ffYfQ!s\+g!s40h!s40i!s40!u:$W!w%%!u:+Y!s6&!u:'U!u/$S!u:%!sA%!u::Q1?fYfXfWfV!x%,!wy%af[fTfU!uN+V!uN+!s0'd!s0+e!s0+ff\fTfV!uN+!s4/h!s40i!s40!uN$Z!tT%!uN+\!s6&!uN'X!tr$V!uN%!sA%!uN<!u&$W!u&+!s0'd!s0+e!s0+ff]fUfW!u&+!s4/h!s40i!s40!u&$[!vZ%!u&+]!s6&!u&'Y!tw$W!u&%!sA%!u&8Q1?f]f\f[fZ!wX,!wP%bfY!u>+Z!u>+!s0'e!s0+ff`fXfZ!u>+!s4/h!s40i!s40!u>$^!tF%!u>+`!s6&!u>'\!td$Z!u>%!sA%!u>:!tv$[!tv+!s0'e!s0+ffafYf[!tv+!s4/h!s40i!s40!tv$_!v@%!tv+a!s6&!tv']!tk$[!tv%!sA%!tv6Q1?faf`f_f^!w<,!w4%cf]!u2+^!u2+!s0'ffdf\f^!u2+!s4/h!s40i!s40!u2$b!t<%!u2+d!s6&!u2'`!tZ$^!u2%!sA%3!w$:df_!tj+!s0'ffef]f_!tj+!s4/h!s40i!s40!tj$c!v&%!tj+e!s6&!tj'a!t_$_!tj%!sA%3!vt7efdfcfb!v|,!vt%dfa!t~+b!t~+hf`fb!t~+!s4/h!s40i!s40!t~$f!t2%!t~+h!s6&!t~'d!tP$b!t~%!sA%3!vh8efc!t^+ifafc!t^+!s4/h!s40i!s40!t^$g!ul%!t^+i!s6&!t^'e!tS$c!t^%!sA%3!v\5ifhfgff!vd,!v\%efe!tr+lfdff!tr+!s4/h!s40i!s40!tr$j!t$%!tr+l!s6&!tr'h!tF$f!tr%!sA%3!vP6ffmfefg!tR+!s4/h!s40i!s40!tR$k!uV%!tR+m!s6&!tR'i!tG$g!tR%!sA%3!vD3mflfkfj!vL,!vD%ffofgfi!tf+pfhfj!tf+!s4/i!s40!tf$n!sv%!tf+p!s6&!tf'l!t<$j!tf%!sA%3!v84gfqfifk!tB+!s4/i!s40!tB$o!u<%!tB+q!s6&!tB'm!t7$k!tB%!sA%3!v$1qfpfofn!v0,!v$%gfsfkfm!tV+tflfn!tV+!s4/!tV$r!sh%!tV+t!s6&!tV'p!t-$n!tV%!sA%3!up2hfufmfo!t2+!s4/!t2$s!tv%!t2+u!s6&!t2'q!t#$o!t2%!sA%3!u`/uftfsfr!uh,!u`%hfwfofq!tF+xfpfr!tF/v!sZ%!tF+x!s6&!tF't!sx$r!tF%!sA%3!uP0ifyfqfs!sz/w!tX%!sz+y!s6&!sz'u!so$s!sz%!sA%3!u@,yfxfwfv!uH,!u@%if{fsfu!t6/z!sL%!t6+|!s6&!t6'x!sj$v!t6%!sA%3!u0-!sj${!t:%!sj+}!s6&!sj'y!s_$w!sj%!sA%3!tx'}f|f{fz!u$,!tx%!s~$}!s<%!s~'p+01A!sQ%!t%+|!sI$z!t%%!sA%3!tk+!sX$B!t,%!sX+}!sM${!sX%!sA%3!tY$!sS$!t2$p+01@f~!tj,!tb%!su$D!s<%!su'!tb%}f|f~!sx%!s\$!sx%!sF'Bf~f}!sz$!sI$!t++O3!tD&Fp+01E!t+$p+01C!tX6!tP%m!sJ+!s@%!sO$!s{+!s^-O3f9!vc%p+01H!t%2!vo$g00^NS1o!sJ&Ig00_\S1pp+01EO1!sY$g00a9S1q!sW'bGS1r!sW-cZS1s!sW&g00e9S1t!t5$!s5$fBS1u!#|T$gUS1v!sO&O2!x?&!sp/i0S1w!sp,jMS1x!sp,kTS1yQ1WQ!sv'l1S1z!sv,!sx7mJS1{!sx,ngS1|!sx&Q!ss1onS1}!ss@11GS1~!ss+12kS20!ss+!sm%149S21!uZ-g015YS22!sj$!s>%!#6V-p+01Kp+01J!sG+!wn$Gp!y$6!xm%!wr'KQ!wm%G!wm%FQ!wh&!u&,LQ!w^%HO1Q!wY%F!tx'Q!wO%H!wO6LQ!wJ%!s\$x!s\+!vK,Q!w;%H!vF8LQ!w6%!sd$|!sd8}!sd@~!sd'!vz%!u$,!vu%!u$'!vp%L!s9%!#8p0!ss'M!uu&I!uu+G!uu2I!uu6M!uu&I!uu+G!uu8I!u78M!uu&I!uu+G!uu8!sd<~!sd'!uu%G!uu2I!uu0M!s9%!ye1Op+01N!sE+!vA$!yy8!ye%!tJ'O!vL&K!vL+I!vL2K!vL6P!vL&L!vL+J!vL8L!uf8P!vL&L!vL+J!vL8!sd<~!sd'!vL%J!vL2L!vL0P!s9%!yA7Q!u=&M!u=+K!u=8M!tW8Q!u=&M!u=+K!u=8!sd<~!sd'!u=%K!u=2M!u=0Q!s9%!xa/Sp+01R!sC+!u_$!xu8!xa1S!ul&O!ul+M!ul8O!u-8T!ul&P!ul+N!ul8P!sd;~!sd'!ul%N!ul2P!ul0T!s9%!x%5U!tU&Q!tU+O!tU8Q!tU8U!tU&Q!tU+O!tU2Q!tU0U!s9%!wA,Wp+01V!sA+!tu$!wU8!wA1W!u+&S!u++Q!u+8S!u+8X!u+&T!u++R!u+2T!u+0X!s9%!vY3Y!sm&U!sm+S!sm2U!sm0Y!s9%!uq'[p+01Z!s?+!t3$!v,8!uq1[!tD&W!tD+U!tD2W!tD0\!t'$O2!v3$KQ!sz%Yf0O2Q1Pf0Q!t8%YQ1q!y4%S23!tS$f1g016hp+01_!#;q%[!#;q$ZQ1qf1Q!#Ap$[O1fCg0187!s4'0O9O2i212HxpB0121i221!s1%!tS$23Q1AQ1;p+01`!$B&'p+01a!$B83pB1!s\$9Q1=O1!u9$>g019J!sU$!$CN%4S24Q1=!s|$!sO%f4g01:ZS25Q1=f0O2O3g01;<S26Q1=!u2+`!$CI-31b!t<$3S27!vJ+f4!vG/f4f!#I,%S28!vz$!vC$;!zo$e!$E4%!t''aO1f3f2!v,%!v#%!uz%i243Hin!s3$4i251G!s1$5i261!s<%6i273ptr!s3$7i282ob!s2$8!v$1Q24Q!t{%28!vr,f!vr0g!vr:!s2+!s8'6!s+$7!s+$8g01<dS29!vr&29O1!#:~%\O1Q25Q29f0O2S2:O3S2;g01>!t<$]!wW$3i291E!u$$9!s+$3Q29Q2;Q26Q29!v@+]!tb2!sL$!t?/w!sL&Q!t5%<g01?Cp+01^!t5%!t04<!t02^!t0C{!sL&!t0&=g01@!}5$_!t0:=!t02_!t0C~!sL&!t0&>g01Ai!z;$!t0:>!t02`!t03fP!#M\%e!t%$!u8$!vG%!#Me$CQ!#Fn$f!sE$Q1q!s>3!#@-%^O!#@-0`O1!#rN'!sR-x!sR+!#:w3!sX%!sZ6|!sZ8}!sZ?!#4y$^!#4y1!tb+!t'-O!sO+JO4O!#?u'?!uj+!v6$dp+01cp+01bp+01a!st$p!vO+!#6R$!s|'h!sI$!vI5i!vI&a!vI2c!vI6i!vI&a!vI8c!um8i!vI&a!vI8!sZ;!vI%a!vI2c!vI3i!vI&a!vI4!st-j!uX&b!uX2d!uX6j!uX&b!uX8d!t|8j!uX&b!uX8!sZ;!uX%b!uX2d!uX3j!uX&b!uX0!xy&jp+01!|x$!xL$gp!y5;!xy1l!v/&d!v/2f!v/6m!v/&e!v/8g!uS8m!v/&e!v/8!sZ;!v/%e!v/2g!v/3m!v/&e!v/2!sr-n!u&&f!u&8h!tN8n!u&&f!u&8!sZ;!u&%f!u&2h!u&3n!u&&f!u&-!x1&n!uJ$p+0!#5F$kp!xE;!x1020!uY&h!uY8j!t}72!#Du&i!uY8k!sZ:!uY%i!uY2k!uY221!uY&i!uY0!sp-2!tL&j!tL8l!tL82!tL&j!tL2l!tL32!tL&j!tL+!v}%22!tj$!vP$p+01op!w9;!v}14!t{&l!t{8n!t{85!t{&m!t{2o!t{35!t{&m!t{-!sn-6!sn&n!sn120!sn36!sn&n!sn&!ui&6!t2$!u<$p+023!u}<!ui18!tE%20!tE22!tE39!tE%21!tE&fA!sB,:!t@$!#9[+TQ1Q!tX$!uZ&T!#HY$24Q1qO!$;r&>!sQ+!#BN$?!#Eb%qO2O2S2@g01C<S2A!#D,$g01CUS2B!t@&=Q1B!s{&6f1O2O1O3g01DRS2CQ1:O1S2DO3!$dp&i2:1ipB112:!y9+;!u/+9!u~$p+027p!vg6!vN%!uI'6!uI27!uI12@Q!u$'Q!t{+@!t{,9!t{'Q!tn/!ti,!t$-8!t$FA!t$,:!t$>!ui&!s'$>p+02=p+02<p!u};!ui+!t$%!tWFD!tW,=!tW>fF!yK,C!#:,$2;O!#:,/2=!#:,,TQ1Q!sM&<O1!v?-!s;,!sb0>!}Y%!yx/!yn+!sM-?!~$&2!u@6F!u@%!t/&>O1!wxB!vs$!uG%p+02Bp+02Ap+02@p!w96!yc,!t/,!uM5?!uM2A!uMIBO1O2S2E!uP:I!uP0A!uPD!tb1@O1Q2E!tSEC!vz>J!tP0B!tP@!vx&Hp+02Gp+02Fp+02Ep!w4;!zr,!t,,!tg0D!vcIF!u6>M!u60E!u6@f!#8&,L!#=M$2DO!#=M5!t@+!{Y/x!t/&!wN0!s;'!sj6G!u++!uU7!sU4!#k&&!u]9O!u]'x!t%&!{iGM!u_$p+02Kp+02Jp+02Ip!x06!{i/!t/'!u]5H!u]8J!u]Q!#hf$2S2F!u`:R!u`0J!{yM!sV$IO1Q2F!t[KL!w:@S!tX0K!|%GQp+02Pp+02Op+02Np!wL;!|%/!t,'!to6M!v{QO!uF@V!uF0N!|9AP!|9,U!#Ba$2M!#Ba6!tB+!|9/|!t/&!wf0!s;'!sj6P!u]L!sU$Q!u]@X!u]'|!t%&!|9GV!u_$p+02Tp+02Sp+02Rp!x@6!|9/!t/'!u]5!#gF72S!u]QT!|9'G!u`:[!u`0S!|9M!sV$RO1Q2G!t[KU!w:@\!tX0T!|9GZp+02Yp+02Xp+02Wp!wL;!|9/!t,'!to6V!v{QX!uF@_!uF0W!|9AU!|9,^!#I1%V!#I11!t<%!|1-!sM%W!yR1!s;+!sb0Y!tx%!#;k<!sM%Z!uv+!uE5a!uE&!t/%Y!{yI_!uG$p+02]p+02\p+02[p!x$6!{y-!t/+!uM5Z!uM2\!uMI]O1O2S2H!uP:d!uP0\!{iL!sV%[O1Q2H!tSE^!vz>e!tP0]!{aGcp+02bp+02ap+02`p!w4;!{a-!t,+!tg0_!vcIa!vc%I!u9:h!u90`!u9@g01E4S2J!%&4'p+02f!uL+!uB$b!%&@0!tw&!sJ$O3S2K!sC$P!#N|%`O2S2L!sV-R!s<$!$ll+S2M!w~+!sA&!$f\&S2N!sA$!vQ$dQ1^!uc&p!wz$3S2O!sE$_!tr+!w1%Q1!s-$!wC$^O2S2PO4S2Q!sR$a!sR1aO3S2R!s@$!ww%O!$S9%!s3/d!s3/e!s3/f!st+_!st+S!s@$g!s@6T!s@$h!s@6U!s@$i!s@6V!s@$!$8E%2!tK%p!u`+O5S2W!sH$l!sb+!sE/4S2X!sE$mp!x00!t-&4S2Y!$9`$!s\03S2ZO2S2[O2S2!wM$]O2S!vi%_O2S!xB%aO2S2bO2S2cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2p+02[Q2JQ2KQ2!uI$S!s4$LQ2jp+02O!s4$MQ2!v&$K!s4$NQ2!vR$G!s4$OQ2!vz$C!s4$QQ2fg01E!zC$!w:,`g01Feg01H5Q!#=t$!uh$`O3Q1qp+02?g01ICfwg01JZS2lQ1WQ1YO2S2m!zy%Q1WO2S2n!#>J&YO2!s?'ZO!#uF%S2o!s/'p!sN'!s\$qg01KBS2rg01K^S2s!t,%f1O3pB0000i2;2HapB012;S2tQ2qQ2r!si'!wB$u!}K-;S2vg01LBS2wp+02bQ1Sf[O3S2x!sZ'SO2S2y!s4'!|q$c!s<$!tz,zQ!u]&!xE${Q!uR,[!uR,\!sV,|!s/'}!tm&!u=&[!u=,!u7'~!u71\O2S30!u7031g01M3S3!xp$e!u#%33!#4[&>Q1S!~k%34O1S35!s<%!x>$Q1UQ1yQ1Sg01MTS36!s<&!uS$!ub&!s5%S37O2!#u5&S38g01N1S39!sH/:!u`'!s4$;!#4$&!vS'g!s?&<!v1%3<!vc13=g01NXS3>!sS/?!sz$!u7$2S3@!sz$!s7%!sz$h!sM&AO2Q1TQ3A!sO$!sz,Bg01O?S3C!sS/DQ34!v9&!uh%i!s?&E!vF$!sb'Fg01OeS3G!sI/H!sb,!tP%j!s?&I!s3$!sd,Jg01PKS3Kg01PgS3L!sS/MeS3NQ3Mf4g01R3S3Og01RMS3Pg01S3S3Q!vf'O2Q3;eO1S3R!vn3k!ss&S!vn&S!sW&S3Tf1!yk$qf9f0f1!$$d%0S3UQ2qQ!yU$!s5$Vf:Q3OQ3PQ!t?&W!#;+$neS3WO1S3XQ2|f4!sr&?!sr1Y!zW$u!sr'Zf@Q!s[%[Q2o!$++$STS3\g01T4S3]O1g01T`S3^Q!s3&U@S3_Q1>f1O2S3`g01U^S3aQ1>!sE$V<S3bg01V`S3c!s;'WKS3dg01WjS3eQ3eg01XJS3fg01XjS3gQ!sQ&Q3dQ!sG$Q!sB$YNS3h!tc%Z9S3i!x-$!yi$jg01Z\g01[CS3k!s>$3O2S3lO4g01[fS3mO7Q2CQ3eO1Q!t/9Q!t&$Q!sr$\FS3nQ3lO4Q3mO7S3oO8g01\m!s_,fO2S3pg01]Of0f2Q!xl$^AS3qg01^aS3rO2Q1AQ!s6$_Af0f!xu$rO!up$_m!u3%f1O3O4S3si2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!$-b$?S3t!su$P!#i/%!yx%!wX%!#5~-?S3vf0p+033p+02bO2i2@7__arith!t#$@i2A7__sat13!s7$Ai2B!s7&2!s7$Bi2C2z!sT%Ci2D!sC&0!s7$Di2E6!s7$9!s6$E!sM'F2H!sH%F!tj%!{a$O2ei2G2H4!s@$Gi2H2H!tD%Hi2I2H!t?%Ii2J2H1!s2$J!sj%i2K1H!s1$K!t5-Di2L!t\&!sT%L!u#%!s+$AQ2mQ2pQ2tQ2vQ2xQ2zQ2{Q2}Q2~Q31Q33Q38Q3:Q3=Q3?Q3BQ3DQ3FQ3HQ3JQ!~F$Q3RQ!}L'3UQ3VQ!|i-3YQ3ZQ!|E'Q3\!|-$Q!|6&Q3`Q!{z&Q3b!z<9!zS>g01`LS3w!t$$lg01`oS3x!s4$!{k%WO2S3yQ11Q1XO1O3O3Q3nQ!sI&yQ18O3S3z!{4&!{nJ!t<&!t1'E!%Q-6!%Qq1!%OD'3{!s,%|!%O<%3}!%Q?/3~O2O3S40!tt$!tf'O8Q3pQ3s!wv$<!s+$=!s+$>!{L&4!$6G$TQ1Uf0!%-a-!s8$1Q3~!s8&!{Y042!{Y-ZO!yk%@!y'%!y7-C!yZ%!yf-!s8%F!#HG+k!t0,e!sB$G!s+$!zH%I!s+$!z_&!s+$!zZ0!s+$!zO1!#IG-!#o3&eO;Q2QeQ2JQ2RQ2eQ1Kg01aRS43!#Kr%g!s[,!%VI1X!vz$44!w'&45O2!sJ$4O1S46g01bVS47Q47g01c5S48!sM%9!%T70!s%+5!wy/O1S4:g01cTS4;!zP%dgS4<p!#Ms&O7Q1KQ!tt=FQ!tg,=O2Q46Q49Q4:Q!su'fHS4>!suL!%XK1!u'+!t2+?!u-,@!s/'A!tF+!uh0G!sQ,B!t]+giS4C!uTO!t4+D!uT,!su,iJS4E!uTO!wP/!u`'3{O1S4FO!w\0!%\f&4H!uT/4?O1S4I!tN+jkS4J!uEO!s}+K!uE,!su,lJS4L!wsR2Q!~d/S4MO2Q1W!wT'6O1S4N!t/+miS4O!t/T!vZ+!#4#&!t>/P!u?&7!s%$9!s;%Q!zA/oFS4R!tC/!whT!wc1!tJ,S!}A&3O1!tL$8O1!tG-20_S4T!tG-!#Yb$!s$'!ur8aQ!~>$!|U1Q!}G%b!vR>aQ!}56Q!}0%!s^BA!{?4Q!|1%!s^B!{w5Q!{r%!s^BH!z84Q!{&%!s^B!zp5Q!zk%!s^B!zO,!zG'Q!zB%!s^B!yo'!yb,Q!y]%b!y];aQ!y$@Q!x{%b!x{7!#Ux$;!sz,i!sz&b!y#>c!u76j!s^&c!y#>d!s^A!y#<!s^B!y#<!s^B!y#<!s^B!y#<!s^B!y#<!s^B!y#<d!y#3!s[-!y#Fd!y#7!tS0k!sv&d!xC>e!u36!s^-!xC<!s^B!xC<!s^B!xC<!s^B!xC<!s^B!xC<!s^B!xC<e!xC3!s[-!xCFe!xC5!tQ8e!~>>f!u1>e!xy>!s^B!xy<!s^B!xy<!s^B!xy<!s^B!xy<!s^B!xy<!s^B!xy<f!xy;e!xyHf!xy5O2O2f0!sw,m!sw&f!xD>g!u46n!s^&g!xD>h!s^A!xD<!s^B!xD<!s^B!xD<!s^B!xD<!s^B!xD<h!xD3!s[-!xDFh!xD5!tQ0o!st&h!wa>i!u16!s^-!wa<!s^B!wa<!s^B!wa<!s^B!wa<!s^B!wa<i!wa3!s[-!waFi!wa3!tO8i!#6x=j!u/>i!}Z>!s^B!xw<!s^B!xw<!s^B!xw<!s^B!xw<!s^B!xw<!s^B!xw<j!xw;i!xwHj!}Z5!#6x131!sw&j!wd>k!u4532!s^&k!wd>l!s^A!wd<!s^B!wd<!s^B!wd<!s^B!wd<l!wd2!s[/!wdFl!}]?33!sr&l!w#>m!u/6!s^-!w#<!s^B!w#<!s^B!w#<!s^B!w#<m!w#3!s[-!w#Fm!w#1!tM8m!#5\=n!u,>m!#5\=!s^B!|v<!s^B!xu<!s^B!xu<!s^B!xu<!s^B!xu<!s^B!xu<n!xu;m!xuHn!|v3!#5\45!sw&n!w+>o!u466!s^&o!w+=30!s^A!w+;!s^C!w+;!s^C!w+;!s^+!s[7!w+E!se'!|{87!sp%30!vE>1!u,6!s^-!vE<!s^B!vE<!s^B!vE<1!vE3!s[-!vEF1!vE/!tK81!#4@<32!u'>1!#4@<!s^C!#4@:!s^C!|:;!s^C!xs<!s^B!xs<!s^B!xs<!s^B!xs<2!xs;1!xsH2!|:1!#4@69!sw&2!vL>3!u46:!s^&3!vL>4!s^A!vL<!s^B!vL<4!vL3!s[-!vLF4!|A<;!sn&4!uc>5!u'6!s^-!uc<!s^B!uc<5!uc3!s[-!ucF5!uc,!tI85!~|>6!u%>5!~|>!s^B!~|<!s^B!~|<!s^B!{V<!s^B!xq<!s^B!xq<!s^B!xq<6!xq;5!xqH6!{V/!~|9=!sw&6!ul>7!u46>!s^&7!ul>8!s^A!ul<8!ul3!s[-!ulF8!{_:?!sl&8!u%>9!u%6!s^-!u%<9!u%3!s[-!u%F!se&!u#:9!}`>:!u#>9!}`>!s^B!}`<!s^B!}`<!s^B!}`<!s^B!zr<!s^B!xo<!s^B!xo<:!xo;9!xoH:!}`EA!sw&:!u4>;!u46B!s^&;!u4><!u43!s[-!u4F<!z}8C!sj&<!tG>=!tG3!s[-!tGF=!uf6!sh'=!|D>>!s^A!|D<!s^B!|D<!s^B!|D<!s^B!|D<!s^B!|D<!s^B!z6<!s^B!xm<>!xm;=!xmH>!|DEE!sw&>!tT>?!tT3F!s[&?!tTH@!se&2J!sh5@!zC$S4U!zF9AO1O2S4V!vY2!sd-=O2S4W!zL9!sd&XO7S4Y!sg;AO2S4Z!zU9!sg&[O7S4\!sg;DO2S4]!z^9!sg&^O7S4_!sg;HO2S4`!zg9!sg&aO7S4b!sg;KO2S4c!zp9!sg&dO7S4e!sg;MO2S4f!zy9!sg&gO7S4h!sg;PO2S4i!yT9!sg&jO7S4k!sd8SO2S4l!y]C!sn&mO7S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2g0229S4up+03G!t=%!yz0V!tI%1qfMp+01X!$N[0wp!#81$Sf{O3S4vQ!$`G03C!$\b04w!$O002p!|g%!uN$xQ!$^j,!ul$!$^j$!$[{$3F!$Z>&!t$%!s5'!$[H'4yQ39!s@,S4zQ!$^R33G!sB&{O2Q1PQ4{!tn2|Q3>!sN/}Q!$^B33H!sB&~O2Q1TQ4~!$^B050Q3C!sN-51!$^=13I!s?$!$^:-52Q!wC%!sA%S53!$^513J!s?$!s0$!s\,4Q3KQ3L!sF,S55eS56Q55Q!$]V33K!sI&7!ur%57!$]V&58!$S0E3tQ!$W8&Sp+03B!$N]&i2M!$Ty%!$Us$M!$MJ$!$NV,L!$Mn,!$Nh-Q!td$!$N`N!$NZ5!s+$MS59!zW04vQ!z&24xQ4yQ4zQ4|Q4}Q50Q51Q52Q53Q54Q!vR+!v&H41Q!$Qa&!v&$:!$Qa/!uwM!~5$KQ3~O2S5:!$QdQ!v&<!t%,@Q1qO2S5;!t%%S5<!$X<2g023NS5=!$VY%!$XF&!$_\@Q3n!$Vi%46O2S5>!$WT&!$Uj9!zD&46O2f!$\I$@S5?!wv~!wv3!$[+A!ud@l!ud$!$YX045O2O3S5@!uoB!$X[$!}{$Tf0!$XZ$45O2S5AO2!$XB$!y\&O!$^E$!yWQ!~3&!y\&!t#%B!yYhg023lS5CQ1TQ4:!$f8$5D!yo%Q1UQ4UQ1yQ46g024FS5E!sK$!#:3$O2S5FO2S5GO2g024cS5HQ49O1S5IO2Q5;O2S5J!xk~!xkow!s+,5@g025CS5K!s4$>g025fS5LQ!$`i'4:O2!$_i,!v&&MO3S5NO3S5OO3Q3y!$`~$40!yQN!w;&5AQ5GO2Q1WO2!yb%!#3?$P!ybg!t2'B!t2-5:!#4>h5JeQ5JeO3O@Q2JQ4YQ4tQ!#?X0!#En-X!#4i&fI!#?X$59Q5<Q!#38~!#38~!#38$=!#38$Q!#38V=O2S5R!#38u!t#$S!xSjCQ!#3$/W!y_%!~S-T!~S~!~S{QQ!}meR!|a/!}cpS!}cwTeQ5T!}c,\Q4s!}c2!#Oj-[!}c+E!}c~!}c~!}c7A!}c%U!}cWAO2S5V!}cv!t#$W!}cl1TQ4B!#=p%X!}n-Z!#=p$Q5E!sF$!#:g&O2S5Y!~-1Z!~-~!~-{UQ!#=V&Q!#=Q/BO2Q5MO3O3S5[!~OcVQ!vI$!~OvW!t$/!~OkZeQ5Z!~O,_Q4r!~O2!#ZR-^!~O+A!~O~!~O~!~O7D!~O%\!~OWDO2S5]!~Ov!t#$^!#=4l!~D/]Q!~+3_!~+~!~+{\Q!}ce]!}c|^!}cw_eQ5_!}c,bQ4q!}c2!#dN-a!}c+=!}c~!}c~!}c7H!}c%`!}cWHO2S5a!}cv!t#$b!#=4oI!#=4%c!}n-`!#=4,I!#=40d!~-1e!~-~!~-{`!#=49I!#=4,f!~OcaQ!vI$!~Ovb!t$/!~OkeeQ5e!~O,eQ4p!~O2!#o6-d!~O+9!~O~!~O~!~O7K!~O%g!~OWKO2S5h!~Ov!t#$i!#=4l!~D/cQ!~+3j!~+~!~+{gQ!}ceh!}c|i!}cwjeQ5j!}c,hQ4o!}c2!#y2-g!}c+5!}c/!wC3!#kdVy!#kYB2q!#kQ+k!~{~!~{~!~{%M!~{%l!~{WMO2S5m!~{v!t#$n!#>LoNQ1Q!#yg$!#3'%f!%rH%5E!sC$!#>I-o!#3C0p!#3C~!#3Cyl!#>I%3y!#>I0N!#>I'!#3abmQ!vF$!#3aun!t$/!#3ajpeQ5p!#3a+kQ4n!#3a1!$,+-j!#3a'1!#>F~!#>F~!#>F4P!~I%q!~IWPO2S5r!~Iv!t#$s!#jbxi!#jb%HQ4QO1!~-+t!~-~!~-{q!#jg$5>!}h^r!v,%46!}hts!t$/!}hkteQ5t!}h%!}_1!$7#8m!}i+0!#>Lq5M!#>LB1!$2E$!#9:&!#>Y+u!#36~!#36~1>Q4S!#36$v!#36VSO2S5w!#36u!t#$x!#36xlQ1y!yr+!$&d$y!#3F%!z#%O1S5z!#3N'{!#3N~!#3Nyv!#Uy&MQ5NO3O3Q5M!#3Y]wQ!v@$!{`+!#3^qx!t,4!#3cj{eQ5{eO3O@O4!s$1i2N2A!&nv$Ni2O2A8!s2$Of1f0O2n211100001012!s/$!%zY%Ki2P2A7!s2$P!sR'0!sR<Q2A6!s2$Q!sRER2A5!s2$R!sRES2A4!s2$S!sRET2A!&q\$T!sREU2A!%u`$U!sREV2A!%p|$V!sR=Q2ReQ2J!&/Q,2dp+027!s;$!&/Y'!&,>$3!s;$!&/a'2bp+01o!s;$!&/i'2ap+01kQ2JQ2SQ2`!#9&$!&'N%!&Nq%_O1!#913!&=?%v!sn&O2S5|!$ID%!s;-!sg-5|p+01gfv!&y-$!&16$!sD2FfuO5S5}!#3#/!%pX~!%pXZo!%oH+o!%mkC5~Q1>Q2?Q!%v$160f0!uy%32O1fcO!%mOX!&Xb&jO1!~CO!%mL<!wC~!wC5!wF5g026I!s>$_Q1>f2O2f!#?e'O4S61!wdD!#7|ElQ!%}[%!%sW%2S62O3S6!%u+$!%s6&S64!xW+64!xWCi2W4__x!~N%WS65!uV&1TQ1U!&%K$S66!%sW/f2O!%sV4!s+$WS67f!&YZ/!$wc$!yG-_O!%zi$!yGSU!yG,!}}0!&mm%!%t+k!#CL1!}~~!}~E!#CLE!#ZiHS68!xB%f0f0!#=J&S69!~%/!#=R/!w^M!w[,!~-pg026gS6:Q5|Q1QO2g027NS6;Q1T!s9/nS6<!s6'O2Q!sF%!y5/b!|5%=!#[W$6<Q!s1&g028JS6>!sV3c!sV%?!#sU$6@!#@-+!uV%!'$r&!#Df&EQ6?!#\>-O2Q5zO2!sW16?!$ch'6@g028dS6A!tH3d!tH%!$3,%6C!tH3b!tH5B!tH@bO1Q6BO2O2S6D!{;1wp+!&;S$f^O3S6E!$\8+37!~5'S6F!{^12p!&8u+6G!$\--2i!tD$!$\-$EO!&;c&i!$[|26H!$[|$!&9#&6I!$[|/3IO!&7S$I!$[o06J!$[o$!&8p&6K!$[o/!&82$TQ3S!$[b06L!$[b$2!&8Z%6M!&:y2l!$[b36N!$[b$!sA&S6O!&:q2m!$[b&2m!s\,P!$[b'!sF&S6QeS6RQ6QQ!&::4n!sI&!tJ$PQ6!&::'6!&/l~!&/l;!#3Q&j!#96'U!#96+U!#>gC6V!#3a&!#eK&f1!s0$!#>u0W!#8f17!{U%XfC!#?$Y!|I-o!sr%Y!tE$!#4'eO3i2X1l!uW$Xf0O1Q6<Q!~r&Q5CQ6CQ!|`26EQ!|=26GQ6HQ6IQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ!y1+6!#?X[Q61!#OyT3l!#Oy,LQ1>Q6!#gI$S6Z!#P//63!#9OG!#>t&[Q!#>t,!&3N%!#4Z-f1!$TU,6\!#=H$!#OO'66!#:2&!#?+&]f0Q6X!#:;%5O1!y:Z!#6=,m!#6=4Y!#6=1!t_,!s\06YO2!ymlY1g!vR$Yf0O1i2Z1sn200112Z00021112X1112Y!sX$ZO@Q2S!&4d$TQ2_!#LU1xp!#LU&WQ49!{x'zp!#LK'6^!#LK&!s;,!s]/yQ1WQ6^O2S6_p+01cfv!'EE$!#;,$!sO+!sD%BftO5S6`!#AV~!#AV15~Q!#K6$x!#Dm&Z!#K6\!uE$!#K6~!#K6~!#K62Q!#Jpj!#s@'62O3O3S6a!#Jk1b!#8[+b!#8[B!~m'c!~m/!~j&Wf!#vo$6d!&?D0!sB%!}8&!#Js9e!#93+z!#Js,!y++V!#Js\!y+'!&l90!|>$l!~x,!#J{jk!yN~!yN368Q!#IX$x!#IX`!v@,!|Pq6:Q6^!#Hf%;Q1T!s4,<!s1'!#II2!w]$!#II%f!sS,!s1'>!sQ3!#ID%g!#Gz%h!#8c,xp!#ID,WQ5EQ6g!#Gu2I!#8Y%!sR26gO!%-1+6hQ!#IB/!tF$!#IB%i!tF&j!tF3b!tF0i!tF@!sR,6i!sG%S6k!#?c~!#?c16VQ!#CC-z!#CC,l!#CCa!vJ$!#CC%m!#CCl!#C>1g!#C>+jQ!vY~!vY5!#C>u3yQ!#C0%!$'V&6a!#C0OnQ!#C07WQ!#Bt&WO2Q6d!#Bo2of0Q6l!#3R%!#Bob!{>$m!{j0m!#Bj2W!{j/!sR,6m!sG%!#4/gke!yC&Yf0O1!#BgBT!#Bg$UQ2^!#Bg1|p!#Bg6}p!#Bg+p!#Bg&!s;,!s]/!uQ%pO2S6qp+01_fv!'_|$!#3|$!sO+6qf}fsO5S6r!#Bd~!#Bd:|!#<^&Q!#Bd\!uB$!#Bd~!#Bdy6cQ!#?m-}!#?m,!v5+M!#?m\!v5'!#?m0!yD$!#?m~!#?m~!#?m2|!#?m`!v@,!yYq6:Q6p!#?m/p!#?@+p!#?m7!w]$!#?m%s!sS,s!#?m5!sQ$!#?m%t!#>M%u!#5a,|p!#?m3t!#>M:!sR26tO!#?m,u!#?m0!tF$!#?m%v!tF&w!tF3!#?m0v!tF@!#?m,v!sG%S6x!#?m~!#?m@}!#?m,y!#?ma!vJ$!#?m%z!#?m{t!#?m+wQ!vY~!vY6nQ!#=V$y!};&!#=Vb!y#$!#=V0z!#=V:!sR26z!#=Vmx!#=VOU!#=V$VQ2]!#=V0!'3e$!#~n62!%K<&!'4],!sU-2Ip+01[fv!'u7$!}R$!sD/fyfrO5S6{!#=C~!#=C9!tV$32O1fH!#=C[!uB%!#=C~!#=Cz5Q!#z#,!x'$!#=C%!v5,D!#=C[!v5+!t-/!#z#~!#z#~!#z#$!#=;&!v=+!#=;X!v8,!yQr6:Q2I!#=;-!s4+<!s1'!#=;1!w[%!#=;%|!#=;+|!#=;4!sQ%!#=;%}!#;s%~!#5F+!uB%!#xH5}!#v~9!sW,6}!#=8+~!#=8/!tC%!#=8$7!#pI$S71!tC3!#xC470!tC@bO1Q70O2O2S72!#=5~!#=5?!}$%!#=5$73!#=5`!vG%!#=5$74!#=5{}!#=5'71Q!vY~!vY6[Q6]f0Q73!}5&!#=5a!xw%!#oV474!#oV>!s\,74!#=7i!#=3NV!#=3$WQ2\p+01W!s4$XQ!'BR$!'Q}'!'AZ$!+,x3!$=J/5|O4S75!sF3!#o3,O4S76!sF3!#Sj,O4S77!sF2!#=m-O4S78!sc0O!sC'1JO4S79O2S7:O2S7;O2S7<O2g029>S7=p+!'Ct/Q1qfnfwO6Q2JQ75Q7<Q!sJ/!uL0fjQ5}!sP&6Q7;!sP2!uV-ffQ6`!sP&7Q7:!sP2!#VL-bQ6r!sP&8Q79!sP1!#@Y/^Q6{O6g02:P!$'{%!#lS$!u|'gf0!ut$i2[1z!xf$!'TB$!'M~0SO6!$Gc+Q2X!xd%YQ2Zp!+JL'!$H22!s$9!'Qi%!vf$ep+0!$D@$!'Qx<O9ei2\2_H!tj$\i2]3WB!$EP$]!$EP'0!$EG%!$E|3^3WB!s3%^!$E}1!sS0!{z%!t-%_3WH!t-%_!sY?!t-%`3WH!s3%`!t-Ka3WP!t-%a!t-Eb3WP!s3%b!t-Kc3WW!t-%c!v>Ed3WW!s3%d!t-Ke3WS!t-%e!t-Ef3WS!s3%f!t-Ci2g2WZ!sR$gi2h2WB!s2$h!t3Ei2W!y4%i!sREj2WP!s2$j!sREk2WW!s2$k!woEl2WS!s2$l!u^Em2I!#6h$mi2n2I!#7L$ni2o2IP!s2$oi2p2IW!s2$pi2q3AG!#9B$qi2r3AGT!s3$r!wX's2G!vJ%s!uJEt2G!vJ%t!sREu2G!vJ%u!sREv2G!vJ%v!vJEw2G!vJ%w!vJEx3DIv!sS$xi2y3APt!s3$y!t`Ez3WR!+JV$z!sSE{3BL!{H%{!sSE|2P!w6%|!sRE}2HD!s2$}!sRE~2PA!s2$~!sRD302W!sR$30!sRE13DB8!sS$1!sSE22D!};$32!sRE32RG!sR$3!xcD342TL!sR$4!sRE52AR!sR$5!sRE62SC!sR$6!sRE72G!uR%7!sRE82S!|7$38!sRE92S!v~%9!sRE:2!#5g$3:!sRE;5PSTRM!sU$;!sUE<2Z!|f$3<!sR'1!sR4i3=3WZm!sM$=i3>3ZS!s3%>i3?2A!x=%?i3@3SA!|y$3@i3A2gh!s2$Ai3B1p!s1$Bi3C1!t=%Ci3D2ds!s2$!{S%[i3E2p!}n$3Ei3F2H!zk%Fi3G1!xu%Gi3H2m'!s2$Hi3I1!tU%Io").
Qed.

Theorem srep_def0_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG. exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_agree m m' pv S z ZS). intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. eapply ZRepLawsP.wr_at_agree; [exact WZ|]. intros x Hx. apply AG. left.
    unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

Theorem srep_def0_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof.
  intros m L HA pv z ds (S & p & gh & ZS & _). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & D1 & D2 & D3 & D4 & D5) & _).
  exists ni, ai, no, ao. exact (conj D1 (conj D2 (conj D3 D4))).
Qed.

Theorem srep_def0_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def0 m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_def0 m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (S & p & gh & SAt) AG (ni & ai & no & ao & CUR). exists S, p, gh.
  pose proof SAt as SA0. destruct SA0 as (_ & PSTRM & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & WZ) & _).
  apply (srep_at_frame_gen m m' L HA pv z ds S p gh SAt); [intros a Ha; apply AG; right; exact Ha| |].
  - destruct SAt as (ZS & _). apply (ZRepLawsP.zsrep_cur m m' pv S z ni ai no ao ZS); [|exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
  - rewrite PSTRM in WZ. apply (wr_at_strm_cur m m' pv ni ai no ao WZ); [| exact CUR].
    intros x Hx Hc. apply AG. left. split; [|exact Hc]. unfold LibRepP.fp_strm, DslZlib.SIZEOF_z_stream. cbn. lia.
Qed.

(* ===================================================================== *)
(** ** the id-map law *)

Theorem srep_def0_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def0 m L HA pv z ds -> (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_def0 m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (S & p & gh & SAt) EQ. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  destruct BLK as ((blk & LB & E1 & R1) & (bw & EW & GW) & (bp & EP & GP) & (bh & EH & GH) & (bb & EB & GB) & BO).
  assert (MV : forall b ptr n, In b (LibInvD.def_blks ds) -> grant_at L b ptr n -> grant_at L' b ptr n).
  { intros b ptr n Hin (blk' & LB' & E' & R'). exists blk'. rewrite (EQ b Hin). exact (conj LB' (conj E' R')). }
  unfold srep_at, srep_at_hz. repeat match goal with |- _ /\ _ => split end; try assumption.
  unfold dsk_blocks, dsk_blocks_hz. repeat match goal with |- _ /\ _ => split end.
  - apply MV; [apply in_def_self|]. exists blk. exact (conj LB (conj E1 R1)).
  - exists bw. split; [exact EW|]. apply MV; [exact (in_def_win ds bw EW)| exact GW].
  - exists bp. split; [exact EP|]. apply MV; [exact (in_def_prev ds bp EP)| exact GP].
  - exists bh. split; [exact EH|]. apply MV; [exact (in_def_head ds bh EH)| exact GH].
  - exists bb. split; [exact EB|]. apply MV; [exact (in_def_pend ds bb EB)| exact GB].
  - (* r14b *) intros b blk' Hin Lb. rewrite (EQ b Hin) in Lb. exact (BO b blk' Hin Lb).
Qed.

(* ===================================================================== *)
(** ** the twin form: each law is its srep_def0 version at the twin (ZdTwinU.DEQs_def_blks) *)

(** SD_FRAME_P *)
Theorem srep_def_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, LibRepP.fp_strm pv a \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_frame_ok m m' L HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

Theorem srep_def_cur_ok : forall (m : mem) L HA pv z ds,
  srep_def m L HA pv z ds -> exists ni ai no ao : word, ZRepLawsP.zs_curwP m pv ni ai no ao.
Proof. intros m L HA pv z ds (ds2 & _ & S0 & _). exact (srep_def0_cur_ok m L HA pv z ds2 S0). Qed.

Theorem srep_def_cur_frame_ok : forall (m m' : mem) L HA pv z ds,
  srep_def m L HA pv z ds ->
  (forall a, (LibRepP.fp_strm pv a /\ ~ ZRepLawsP.cur_ivlP pv a) \/ LibRepP.fp_blks L (LibInvD.def_blks ds) a ->
             m' (wa a) = m (wa a)) ->
  (exists ni ai no ao : word, ZRepLawsP.zs_curwP m' pv ni ai no ao) ->
  srep_def m' L HA pv z ds.
Proof.
  intros m m' L HA pv z ds (ds2 & DQ & S0 & R4) AG CUR. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_cur_frame_ok m m' L HA pv z ds2 S0); [| exact CUR]. rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact AG.
Qed.

(** SD_MAP_P *)
Theorem srep_def_map_ok : forall (m : mem) L L' HA pv z ds,
  srep_def m L HA pv z ds -> (forall b, In b (LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
Proof.
  intros m L L' HA pv z ds (ds2 & DQ & S0 & R4) EQ. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_map_ok m L L' HA pv z ds2 S0). rewrite (ZdTwinU.DEQs_def_blks _ _ DQ). exact EQ.
Qed.

(* ===================================================================== *)
(** ** the reads (ZdReadU's twins) *)

(** SD_P13_P: the three state fields patch 13 reads inline, with the struct pointer and their C ranges *)
Theorem srep_def0_p13_ok : forall (m : mem) L HA pv z ds, srep_def0 m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells DPImg.psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 (ds_strstart ds))]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__high_water) [C8 (Z_to_bv 64 (ds_high_water ds))]
      /\ 0 <= ds_strstart ds < 2^32 /\ 0 <= ds_lookahead ds < 2^32 /\ 0 <= ds_high_water ds < 2^64.
Proof.
  intros m L HA pv z ds (S & p & gh & SAt).
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & ST0 & LA0 & SLW & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HW).
  pose proof DZ as (WB & _ & WS & _ & _ & _ & _ & _ & WSZ & _).
  unfold dsk_ranges in RG.
  pose proof (DS6p.ds6p_strstart _ _ _ _ SC) as CS. pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as CL.
  pose proof (DSLayout.dsl_high_water _ _ _ _ _ _ _ _ SC) as CH.
  cbn [ds_strstart ds_lookahead ds_high_water set_gzhead] in CS, CL, CH.
  assert (W15 : 2 ^ ds_w_bits ds <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  exists S. split; [lia|]. split; [exact S8|]. split; [exact SH|].
  split; [exact (proj1 (proj1 ZS))|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CS); lia|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CL); lia|].
  split; [apply (CellBridge.cell_ro_cells_C8 psegs m _ _ CH); lia|].
  lia.
Qed.

Theorem srep_def_p13_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells DPImg.psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__strstart) [C4 (Z_to_bv 64 (ds_strstart ds))]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__high_water) [C8 (Z_to_bv 64 (ds_high_water ds))]
      /\ 0 <= ds_strstart ds < 2^32 /\ 0 <= ds_lookahead ds < 2^32 /\ 0 <= ds_high_water ds < 2^64.
Proof.
  intros m L HA pv z ds (ds2 & DQ & S0 & _).
  assert (E1 : ds_strstart ds2 = ds_strstart ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_high_water ds2 = ds_high_water ds) by ZdTwinU.deq_eq DQ.
  pose proof (srep_def0_p13_ok m L HA pv z ds2 S0) as P. rewrite E1, E2, E3 in P. exact P.
Qed.

(** SD_P17_P: the two state fields patch 17x reads inline, with the struct pointer and their 32-bit ranges.
    s2b            (the keep-reset guard decided       ; the     's       , board         THE NAME STAYS): the
    decided guard is `!full && lookahead != 0 && lit_bufsize != 0`, so the two cells are now [ds_lookahead] (state +
    0xb4) and [ds_lit_bufsize] (state + 0x1708), where the old guard read level and matches. lookahead's range is
    dsk_inv's, lit_bufsize's is dsizesP's (2 ^ (hash_bits - 1), hash_bits <= 16), STRICT below (`0 <
    ds_lit_bufsize ds`, the     's word         the guard's third conjunct holds of every represented stream). *)
Theorem srep_def_p17_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
    exists S, 0 < S /\ S mod 8 = 0 /\ S + 2^13 <= 2^64
      /\ ro_cells DPImg.psegs m (pv + AddrP.o_z_stream__state) [C8 (Z_to_bv 64 S)]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__lookahead) [C4 (Z_to_bv 64 (ds_lookahead ds))]
      /\ ro_cells DPImg.psegs m (S + AddrP.o_deflate_state__lit_bufsize) [C4 (Z_to_bv 64 (ds_lit_bufsize ds))]
      /\ 0 <= ds_lookahead ds < 2^31 /\ 0 < ds_lit_bufsize ds < 2^31.
Proof.
  intros m L HA pv z ds (ds2 & DQ & SD0 & _).
  destruct SD0 as (S & p & gh & SAt).
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & SC & AR & TL & RG & DZ & DB8 & WA & PA & HD & PB & BLK & WRb & APt & DIv).
  pose proof DIv as (_ & _ & _ & _ & _ & _ & ST0 & LA0 & SLW & _).
  pose proof DZ as (WB & HB & WS & _ & _ & _ & _ & LBS & WSZ & _).
  pose proof (DS6p.ds6p_lookahead _ _ _ _ SC) as CLA.
  pose proof (MemRel.fields_nth DPImg.psegs m S _ _ 49 5896 4%nat _ SC eq_refl eq_refl) as CLB.
  cbn [ds_lookahead ds_lit_bufsize set_gzhead] in CLA, CLB.
  assert (E1 : ds_lookahead ds2 = ds_lookahead ds) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_lit_bufsize ds2 = ds_lit_bufsize ds) by ZdTwinU.deq_eq DQ.
  assert (W15 : 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  assert (H15 : 0 < 2 ^ (ds_hash_bits ds2 - 1) <= 2 ^ 15)
    by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  assert (RLA : 0 <= ds_lookahead ds < 2 ^ 31) by (rewrite <- E1; lia).
  assert (RLB : 0 < ds_lit_bufsize ds < 2 ^ 31) by (rewrite <- E2, LBS; lia).
  rewrite E1 in CLA. rewrite E2 in CLB.
  exists S. split; [lia|]. split; [exact S8|]. split; [exact SH|].
  split; [exact (proj1 (proj1 ZS))|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CLA); lia|].
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m _ _ CLB); lia|].
  exact (conj RLA RLB).
Qed.

(** the header-id map: a map that extends it keeps srep_def0 / srep_def *)
Theorem srep_def0_HA_ok : forall (m : mem) L HA HA' pv z ds, srep_def0 m L HA pv z ds ->
  (forall k a, HA k = Some a -> HA' k = Some a) -> srep_def0 m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (S & p & gh & SAt) EXT. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj _ R)))))).
  unfold gzh_addr in *. destruct (ds_gzhead ds =? 0); [exact GZ|].
  destruct GZ as (P & H & B). exact (conj P (conj (EXT _ _ H) B)).
Qed.

Theorem srep_def_HA_ok : forall (m : mem) L HA HA' pv z ds, srep_def m L HA pv z ds ->
  (forall k a, HA k = Some a -> HA' k = Some a) -> srep_def m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (ds2 & DQ & S0 & R4) EXT. exists ds2. split; [exact DQ|]. split; [|exact R4].
  exact (srep_def0_HA_ok m L HA HA' pv z ds2 S0 EXT).
Qed.

(** SD_HA_P: the at-key shape (the map agrees at the stream's own gzhead id) *)
Lemma srep_def0_HA_at : forall (m : mem) L HA HA' pv z ds, srep_def0 m L HA pv z ds ->
  HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def0 m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (S & p & gh & SAt) EK. exists S, p, gh.
  destruct SAt as (ZS & PSTRM & S0 & S8 & SH & GZ & R).
  refine (conj ZS (conj PSTRM (conj S0 (conj S8 (conj SH (conj _ R)))))).
  unfold gzh_addr in *. destruct (ds_gzhead ds =? 0); [exact GZ|].
  destruct GZ as (P & H & B). rewrite <- EK in H. exact (conj P (conj H B)).
Qed.

Theorem srep_def_HA_at_ok : forall (m : mem) L HA HA' pv z ds, srep_def m L HA pv z ds ->
  HA' (ds_gzhead ds) = HA (ds_gzhead ds) -> srep_def m L HA' pv z ds.
Proof.
  intros m L HA HA' pv z ds (ds2 & DQ & S0 & R4) EK. exists ds2. split; [exact DQ|]. split; [|exact R4].
  apply (srep_def0_HA_at m L HA HA' pv z ds2 S0).
  assert (E : ds_gzhead ds2 = ds_gzhead ds) by ZdTwinU.deq_eq DQ. rewrite E. exact EK.
Qed.

(** the z_stream's cells (U's SREP_DEF_ZS) *)
Theorem srep_def_zs_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds -> exists S, zsrep m pv S z.
Proof. intros m L HA pv z ds (ds2 & _ & (S & p & gh & ZS & _) & _). exists S. exact ZS. Qed.

(** SD_ADLER_P: adler's cell (96 = AddrP.o_z_stream__adler) *)
Theorem srep_def_adler_ok : forall (m : mem) L HA pv z ds, srep_def m L HA pv z ds ->
  rw_cells DPImg.psegs m (pv + 96) [C8 (Z_to_bv 64 (zs_adler z))] /\ 0 <= zs_adler z < 2^64.
Proof.
  intros m L HA pv z ds X. destruct (srep_def_zs_ok m L HA pv z ds X) as (S & ZS). unfold zsrep, zsrep_hz in ZS.
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & C8 & _ & _ & _ & _ & R & _). exact (conj C8 R).
Qed.
