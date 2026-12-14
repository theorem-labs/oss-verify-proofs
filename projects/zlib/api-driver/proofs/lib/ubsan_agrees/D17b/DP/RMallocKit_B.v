(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]









 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
(* tablify: table AddrP.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import F_malloc_free.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Export MallocKit_B.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RMallocKit_B () := KReplay.lz_vm "#$dvI99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4Spec6Malloc6mstate00I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00!sH<4list00C!v4V3Lib5Frame3ivlC:!vvVD17b2DP:R!vz%Rep5rmrep!t}25Logic3and00!t6j;rregions_wf!syj9!u1$_ctx!swj=!sw%globals!uol!s{$area!syk<!tv&roup!szrshadow!z\a5munch!sjbwmono!uR_5DPImg5psegs!tZW!#4,%;!s,%Kit_B9ivs_avoidC;!tg]<R!sy-7CANSEC18rrepfoot!x=j8rstaticsI!#5i>0!#7Cc!~3%!#5F3!#3G$2eq00C3!#7]$4base6lookupI!s:'gma!s'%00C!#8,%7n!tu%1N6eq_dec!sg'9countable;N_!s2+C!sq/;gmap_!t2%C!uQb9s_!#4`%K!#8<B1C56Stdlib6ZArith6BinInt1Z2lt!#:2=Z01!ttc6r_base!xT>Z00!tm<6modulo!tq@2!uS>e!u5c5r_len!t0<3add!t1c;round_up_pg!#4BZ8RunConst4ATOP!#=r<bool!#=rX!u$1anges_free!#8+kef_reservedK!u6A1C!#>K7not!~C9or!uiY!|v'!ts+5lr_lo!v|=prod!#4ad4area!wke4aptr!#4I'decidable;prod_!#4g%!#5$2Z!#5$;>!s]$!#5'3!#5I,Z!sD-!u1b7s!#?t$!#7Z9x00C!wJ;3fst!sC=snd!wdc5rkind!wee6r_kindK!t]i3!z3dghdr!uLe8s!#C{%I!#4wY5Cells4cell!#KJ\4Step8rw_cells!#9S<of_natC!ty`:!t2$_size!t}`>!t}'_bound!#9h<pow!#Ccs?r!tL+!sT$!#Eei;munch!sy^Common7RunDraw:atop_range!#RcF!#A'34Znat5Nat2Z9is_nonneg!#9b<list01I4!sk&9micromega:ZM!s1';!t$%!uF$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!#:b<uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!uvG3!#HdC2!wk<8B!sl&C!z<@CZ!sT$Checker_soun!#Ar2!#LV+1!srA=!sr0C!zj<4find!{O@3!sD@!x6F!wgF7!u]83and01!#Ehi4RCTX!srj?rctx_head!#:1%!#8xY3Arr6u64arr!#FOg7actives!ssh6usage!uR`5u8!uQk:unmap_seq!uTi8bounces!sti>ctx_tail!x~&!{478eq_ind_r!#7S;3nat!#G2=6length!sF,5Lists7ListDef3seqK!t%@1!sEA!#4n+!t#%4List:!tC%_seq!tG<map!vdh2pw!#HUc!{h%!u@?!t|lwz!t|c5!|q$!t\ib8!t\c9!|q+!spc7!|k&!#3B^<!#5n$!#GeBmul!t4_;u8!t3,!#HUr<!#e:&_ctx!#<q5;ZifyClasses7rew_iff!sMB9and_morph!sOB6eq!suF5mkrel!#4]8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#DFH5!x>t=r!zR&!sR$!vT8!w=$!#B/7!#A$15!se87iff_sym!#LY=7inj!xH$!{y;>pow_po!#M#&!#Yk74True!#e~=:pow!sf9!#9&+:comparison!sp>7!sL%e!|kv!}q%!wR%!#C^h6RMLOCK!#PRA2K!#3wY!#X[-2!#x<jRNEED_LOCKS!tfg4!#uYd:RPAGE_SIZE!t`g!#Iwj8RGOT_SSP!svj:RSSP_GUARD!#9xZ!#lU'3CAN!|0t>!#9u'mlock!t-t;!t-+nl!#6ju!t''pgsz!#=1}got!w@~guar!#sXc4conc!yzd6SECRET!#H0d_next!smc8a_nslots!t^dNSLOTS!t^dAREA_HDR!#GlcMETA_SIZE!#INg:meta!#Vd\!th/<get_!su$rec!zRdaadd!#8,f5!vEh5zero!$3aj9rarea_rep!#5,}area!#DU5!#h[:2!#FsC5Psatz06!sOK!sxL5!sOK7!uFN!$,_dm_prev!smf!#4}f5m_mem!slc7m_avail!snffreed!|ih9meta_wo!#:fd6g_meta!#JJ;4landC!$G\?;bv_unsigne!t]d<g_!#[t$_id!$Bpj:rgroup_rep!#l$9x01!#?V~ro!$9@X3Lib3Mem5wr_at!$#eb7cellva!$3be9cell_rea!x]d:get!$D]%K!uUk1!w1_8bytes_a!$Ayj;r!uT%_re!xq\!$FK$?!xs$_transpor!$0P25Peano2lt!ut_3m!#3WX!sf'2wa!#fd69nth_error!$&4u!ww'!sT%!}}~known!#]}H!#w#E4!#dm<sub!vd72In!#XS<prod01C<!utr8CTXFRAME;rctxW!$K~$!#6C8or!#@L7!#}I26!#;F]!$-v-8!s@$_on!svj>!#wM%_!#r/%!s|i=!#wV$!s{qA!#vu+!t#q?!#v~&!s}'!|[s@!$Yc'_frame'!#5i`<!$4j$weaken!sqa7outside!#x7;8list!#gm$!#f:;1!|$<!$-KF7!#g<75False!$`zb6sub_fp".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.


(* ====================================================================== *)
(* ---- from kitB1.v: MallocKit_B part 1: footprint predicates, generic transport, put_meta/ctx frame lemmas ---- *)


(* ====================================================================== *)
(** ** §1 The representation footprint [rrepfoot st a]: byte address [a] is
    described by [rmrep st m] (so a write there must be justified against
    the model).  Everything else may change freely ([rmrep_transport_unowned]). *)

Section CANSEC1. Context {rc : runConstT}.
Definition rrepfoot (st : mstate) (a : Z) : Prop :=
  (RCTX <= a < RCTX + 928) \/ (RMLOCK <= a < RMLOCK + 4) \/ (RNEED_LOCKS <= a < RNEED_LOCKS + 1) \/ (RPAGE_SIZE <= a < RPAGE_SIZE + 8)
  \/ (exists ak ar, (s_areas st) !! ak = Some ar /\ conc st ak <= a < conc st ak + 4096)
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 9)
  \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
        /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v)
  \/ (RGOT_SSP <= a < RGOT_SSP + 8) \/ (RSSP_GUARD <= a < RSSP_GUARD + 8).

Lemma rrepfoot_ctx st a : RCTX <= a < RCTX + 928 -> rrepfoot st a. Proof. intros; left; assumption. Qed.
Lemma rrepfoot_mlock st a : RMLOCK <= a < RMLOCK + 4 -> rrepfoot st a. Proof. intros; right; left; assumption. Qed.
Lemma rrepfoot_nl st a : RNEED_LOCKS <= a < RNEED_LOCKS + 1 -> rrepfoot st a. Proof. intros; do 2 right; left; assumption. Qed.
Lemma rrepfoot_pgsz st a : RPAGE_SIZE <= a < RPAGE_SIZE + 8 -> rrepfoot st a. Proof. intros; do 3 right; left; assumption. Qed.
Lemma rrepfoot_area st a ak ar : (s_areas st) !! ak = Some ar -> conc st ak <= a < conc st ak + 4096 -> rrepfoot st a.
Proof. intros; do 4 right; left. exists ak, ar. auto. Qed.
Lemma rrepfoot_group st a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 9 -> rrepfoot st a.
Proof. intros; do 5 right; left. exists b, gh. auto. Qed.
Lemma rrepfoot_known st a rid r v : (s_regions st) !! rid = Some r -> r_kind r = RKGroup ->
  r_base r <= a < r_base r + round_up_pg (r_len r) -> cell_read (get_shadow st rid) (a - r_base r) = Known v -> rrepfoot st a.
Proof. intros; do 6 right; left. exists rid, r, v. auto. Qed.
Lemma rrepfoot_got st a : RGOT_SSP <= a < RGOT_SSP + 8 -> rrepfoot st a. Proof. intros; do 7 right; left; assumption. Qed.
Lemma rrepfoot_guard st a : RSSP_GUARD <= a < RSSP_GUARD + 8 -> rrepfoot st a. Proof. intros; do 8 right; assumption. Qed.

Lemma rbytes_at_agree : forall m m' A bs,
  bytes_at psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> bytes_at psegs m' A bs.
Proof.
  intros m m' A bs (H0 & H1 & HB) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. unfold mrd. rewrite (AG (A + Z.of_nat i)) by lia. apply HB. exact Hi.
Qed.

Lemma rrw_cells_agree : forall m m' A cs,
  rw_cells psegs m A cs -> agree_on m m' A (Z.of_nat (cells_size cs)) -> wmono psegs m m' -> rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf HB] HW] AG WM. split; [split; [exact Hwf|]|].
  - eapply rbytes_at_agree; [exact HB|]. rewrite cells_bytes_length by assumption. exact AG.
  - eapply wr_at_transport; eauto.
Qed.

Lemma ru64arr_agree : forall m m' A ws,
  u64arr psegs m A ws -> agree_on m m' A (8 * Z.of_nat (length ws)) -> wmono psegs m m' -> u64arr psegs m' A ws.
Proof.
  intros m m' A ws [HB HW] AG WM. split; [|eapply wr_at_transport; eauto].
  eapply rbytes_at_agree; [exact HB|]. rewrite u64s_length. replace (Z.of_nat (8 * length ws)) with (8 * Z.of_nat (length ws)) by lia. exact AG.
Qed.

Lemma ru8arr_agree : forall m m' A bs,
  u8arr psegs m A bs -> agree_on m m' A (Z.of_nat (length bs)) -> wmono psegs m m' -> u8arr psegs m' A bs.
Proof. intros m m' A bs [HB HW] AG WM. split; [eapply rbytes_at_agree; eauto| eapply wr_at_transport; eauto]. Qed.

(** generalises [rmrep_transport_high]: any write set avoiding the footprint keeps [rmrep] *)
Lemma rmrep_transport_unowned : forall st m m' W,
  rmrep st m -> munch W m m' -> wmono psegs m m' -> ivs_avoid W (rrepfoot st) -> rmrep st m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#+7Bp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g0019S1!s-$\S11g002:S12Q!s%1g002_S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g003DS1;Q10Q11Q!sP%<O1S1=O1S1>pB1000S1?Q1?g003fS1@g004FO1g005HS1Ap,2rcf3f2O3g006US1Bg0070S1C!sA%4O2Q!s:$8CS1D!s:&f3O3!s<%9TS1E!sk&!sP':iS1F!sP4<<S1G!s7$2g00=PS1H!s4%!s$'g00>dS1If2!s]%g00?hS1Jg00@lS1Kf5f4!s<$B4S1Lf4g00CES1Mf7O1O2Q!uB'8f6O3!up%!s+/f0Q!uI'6!tw$Q!uD'7f6!tr$Q!u?'!sF'F!sF3G!s2$2Q1H!s/%!s$'!st/8f7!st17!st1!sF,G!s2$!st$!s/$!sr'If6!sL'JQ1Kf9f8O3Q1Lf8Q1Mf;!uc0<f:!uc;!t^&:f9!t^1:!t^1;f:!t^+;!sC%H!s/%!uR-!sa&;!sa1<f;!sa+<!sC%H!s/%!u?':!sJ'!u?$=f<!u?%<Q1Mf?!u?0@f>!u?;!tK&=!tK1?f>!tK+?f>!tK%!s/$!u++!sP&@f?!sP+@f?!sP%!s/$!ts%>!sH'!ts$Af@!ts%@Q1MfC!ts0DfB!ts;!t:&BfA!t:+CfB!t:%!s/$!tb&GfDfC!s=%!s/&IfB!s1$!tO'EfD!tO%DQ1MfG!tO0HfF!tO;GfFfE!t#%GfF!t#%E!s1$!t#'HfG!t#%GQ1MfJO1O2fD!{{+KO!}t&D_S1N!s:%L!s:'EoS1Og00FMS1Pg00GVS1QQ1;Q1PO1g00H0S1RQ1OQ!sD$HDS1SQ!sW$HXS1Tg00I1S1UQ1PO4S1Vg00IOS1W!sW$TQ!s?+Xf1g00IhS1YfNO1O6g00K2S1ZQ1Pf0O2S1[O!#3S%KTS1\g00L0S1]g00LNS1^f1!vK%BQ1Qg00MUS1_g00N3S1`Q!sE%g00NSS1aQ!#6w3Q18!#6r$bO1!s$'S1cO2Q1]!tD'O1S1dQ!t?$OMS1e!t?-dg00PSS1f!t7,Q0S1gQ!sL&1S1hO2g00R<S1i!v}$!sb%Qg00SBS1jg00Sbg00Tn!si&Q1hO3g00VBS1kO!#6#'S1l!xd%i201rpB1120i213rid!s3$1!t^$OQ1P!s+'!wp+Q!wk'Q1VQ1Xf3Q1YfPO1O6Q!w'%!t,$mO3!sZ>2Q1YfQ!sZ-1O2S1n!tx%bS1o!sb$Of5f3O3!u~$W;Q1dQ!v8%5O1Q!v3%5!v3%p!v3$WUS1qf3!v0%!sR'3!sR+!#;T%rO2Q1q!s`$2O2!u{%S1s!{p/i222r2!u~$2i234rid!s4%3i242r1!s2$4i254rid!s4%5!xJ%X`!u]$_O2S1tg00Y@S1u!u~'u!u~&tQ1uQ1Sg00ZGS1vg00[L!{+'_g00[jS1wO4S1xg00\C!{G-_Q1wg00\dO6S1yQ1uO4S1zQ1WQ1vQ1xQ!s:+{!{k$]BS1|!{k%!w,$u!{f%}!w,$^JS1~!wX$P!{S%!wr:g00^d!uL%f3O3S20!x^-[O3S!yB&!{9&_A!sR/2O2S23!sF'fQ22Q!{t%!wX$0!wX$24!|}'!uW$`!sK,!|A%Q!x|$g00_^S25g00`fS26f0!y,$amS27O3S28O1!t2$qf0O1!xj&0O1Q2!#<N'!{]$29O2pB0120!xj'i262a!{h%6i271a!s1$7Q!x-$c5S2:!v:&2:!x-+2:Q1S!w:,2:O4S2;!wN0!s:%<!wN$d<S2=!wN,2:!wN$2>O3Q!wI/!vg%28!s+$!vS2aQ16O1S2?O2Q!vO%!vL-!s<$1]!~<'S2@!u[582gh!uP$8i291b!s1$9!#;,&!#8g%MfKO3f0Q!#7`&N!w_&!~_B1!~'-[O3Q!#3a&!#3\$!#3UWS!st%!#3KET!sP%nO3Q!}{1!}u%!}m%!}g%!}_+!}9'!}M7zQ1{f1Q1|!uH'}!wl2!t^<Q!|$%S!|$-AQ!z-5!z$%!y{+Q!yv:2;Q2<f1Q2=!tW&!yE5AQ!xW5!xQ%!xL1!x0JR!x0pT!x0LU!x0|R!x0YT!x0-B!x0hR!x0:B!x0F!}T+QfO!}T%!x;GT!x;pW!x;LX!x;|U!x;YW!x;-C!x;hU!x;:C!x;H!w>PX!w>LY!w>|V!w>YX!w>-D!w>hV!w>:D!w>D!|Q+UfS!|Q/!wIGZ!wIL[!wI|Y!wIY[!wI-E!wIhY!wI:E!wIF!ubJZ!ubY\!ub-F!ubhZ!ub:F!ubB!z'+YfW!z'%!umG\!umY^!um+!ujh]!uj9!tTC_!tT-!v:B_Q1@g00eES2GO1g00fJS2HQ1Kf]f1f0O4S2I!sL$BQ1df3f0O2Q1\f0Q1ff3g00gPS2Jg00h0S2Kf2O1O1O2S2L!#6[$Mfaf1!tG07S2Mg00i9Q1Kf_f3f2f1O!}0%dQ1]f3O2S2NQ1dQ2Lg00jEQ!#U,%!#P<$2O!s6$8O1S2PO2S2QO!#bB$jbf`f_f4f3f2g00lCS2Rf^f`f_!tT$O1f4Q2JQ2K!#Q,$fHfFf1g00mVS2S!#Tg%!tT'!#VF7!s%Tg00ndS2TQ!s%812Q!sA;!sS6!us&U!s,%V!s,%W!#Wy+!s$%S2X!s93!s$UQ!#Wn/d!s5,!v6k!ub@!u7f!#N0$Yg00oIS2ZQ2Kf4O!v<$[!yz%!xv&!s;$O2S2\p-0!#U?$onS2]g010NS2^O1Q1@Q2^O1g011:S2_Q1_f!sX$`g011XS2aQ1_!sE$26S2bg012ZS2c!s;'3ES2dg013dS2eQ2eg014DS2fg014dS2gQ!sQ&Q2dQ!sG$Q!sB$5HS2h!sB;lS2i!tz$16WS2j!}P$]O2S2kg017:S2lg017aS2m!sA$!|\$nO4g018DS2oO7S2pg018dS2q!t27f3O6S2rO7g019HS2sQ2eO1Q2pO8g019j!sZ,fO2S2tg01:LS2uf0f2g01;>S2vQ1jQ1kO2S2wQ1QQ1jg01;Xf0f!~q$kO3dg01<D!u2%f1O3S2xO4S2yi2:4__ffpB212:i2;8__varmap!s8$;i2<5__wit!s5$<i2=4__x1pB012=i2>4__p!s4%>!xA%!#3]+0O2S2zf!{:']!x6%{!#4G,=!s+$>f0!#U;$f7!y=&6!yR%|O2Q2QO2f7f3O3i2?7__arith!tZ$?i2@4cstr!s4$@i2A5ATOPR!s5$AQ!#3h+2YQ2[Q!z1'Q1_Q2]Q!z&2<cS2}!sA$!z0$!{5$~f1g01=AS30!wF$O4S31Q!z?&Q2b!x:7Q!yy9Q!xh:4O6Q!z79Q!z2'=_S32!th$nQ!yx&!#7@%2S33O3Q!z=$>B!sI$!z[$2OO2Q19O3S34O4Q!z@$35O7Q!yp'35O8Q2tQ2y!xd%!xX%!xO%!xG'B4__x!#:d$B!xM1_Q1Bf!#b;%f0!xM$!#8`$!s9&1!z2$2Q!#9y/!xX%B!x^0]f7O2S36Q2|!xP$4!xE%!x=%!x4%O;fGO7i2C2H0!s8$Ci2D2HP!t`$Di2E1H!s1$Ei2F2cs!s2$Fi2G1A!s1$G!#<Z$Q2GO1Q2IQ2MQ!#<V$^f3f2O4!#Ew3F!s+$Gg01>eS37!#lA']!#CC%!#rh%]f[O3S38!s:$!#pc%[O2S39!s8$F!sL0:!s:$G!s5$2S3;Q1H!s2'<O2S3=O2S3>O2S3?O2fVQ37Q38Q3?Q1B!t|&\g01?@S3@g01@LS3A!tc+O4Q1Bg01AcS3B!sQ$Q1fQ3@!#9-2!#;C$!#:q$!s$%S3C!s,%DO2S3Eg01BfS3Ff]O1!s{$Q!svF2UO1S3G!s{/HO1S3IO2S3Jg01D3S3K!sy+g01E?S3L!s~E!s++!#<r$3MO1S3NO!#9i/S3OO2S3Pg01FAS3Q!u0-!t0B2TQ3NO1S3R!sv1SO2S3Tg01GQS3U!sv&!wH&!t}?!ux/!sp%VO2S3Wg01H_S3X!sp%!#eT&!y[+^f\O3fR!zP'Q3@Q!xH'_!xH&!wK&_Q3EQ3Ff`!wb1_Q3JQ3K!s=-L!s=&PQ3Q!s=6TQ3U!s=&!tC%_Q3WQ3X!s:%!to,!t/'`!tF&a!tF1`!tF&a!t/1`!tF&!s=5!tF$a!tF-`!tF&a!tF,!v5+bf`O3f0!t:&b!tQ&c!tQ1c!tQ&d!t:1c!tQ&!s=5!tQ$d!tQ-c!tQ&d!tQ/!t,'d!t,&e!sn1d!t,&!s=5!t,$e!t,-d!t,&e!t,'!uV+ffd!uV-f!t8&g!sy1g!t8&h!s=4!t8$h!t8-g!t8&h!t8,!sU'h!sl&i!sl1h!sl&i!sl-h!sl&!s:$!t|-jfh!t|%!s`$j!sw&k!sw1k!sw&l!sw-k!sw&l!sw'!sS'l!sS&m!sS-l!sS&!s:%!tJ'nfl!tJ-n!s^&o!s^-o!s^&pO1O4g01J3S3Yg01JQS3Zg01K0S3[Q!s1%PS3\g01KlS3]g01LKS3^Q!s%~!s%V]!#3D$_O1S3`O1S3a!#3Y+bO1S3c!#3o2d!s71O1S3e!s95f!s95g!s95hO2S3iO2S3jQ3ZQ1QQ3Zf0Q3hO3i2H1npB012HS3kQ3YQ3ZQ3hQ3kQ2v!s2%O2Q3jg01LjS3l!sB$]O2O6S3mQ3[Q1:g01MIS3n!t%$:!wZ%MeS3ofrg01NmfrQ2Jf0!#Ji$i2I1i!t>$IS3pQ3iO4O2g01P4S3q!sh'!s>&6!tx%!t4%Q3FfqO1O2!u,$S3reQ3r!t~'jQ3kQ!t^'Q!tY1PSS3sg01Q[fs!tW,1!tR't!tR&Q!tM,t!tM8Kfr!tM-ueQ3u!tM'[!s+$\Q3]Q3fO2S3vO2S3w!w20fO3!w,'x!s^'fQ3x!w,'fO2Q3wQ3l!s=$!w$&y!tK$=!uH'=!uH%RaS3zg01Sift!uH6{Q3v!uH/=Q!s9'!uH/=Q3Qfs!uH%fO3S3|eQ3|!th'wQ3xQ!tM7Q!tH$U3fu!tH6}!tH5}!tH8Uft!tH-~eQ3~g01V;S40Q1Kft!#8i%uO1fA!#Wu,Q3EO2S4!#{P$fQ3Eg01WDS4!#y7$5O1S43Q2J!yG,u!tn%O2!#FH+!t0%u!#7C%vO1f>!t00JO2S44!t0'JQ42Q!s{0!sZ$!s{2g01WaS45Q1Kfv!#6G%wO1f;!t$0PO2S46!t$'P!sz'=!sT&!sz%!tu+!ss$w!#5p%xO1f8!ss0TO2S47!ss'T!ss-!sT$!ss137!#6T%w!#?q-yO2S48!#<j-w!w>&yO1O4S49!s@0!vN$!s@&:!#8C+w!uf&!s@&;!s@0!u3$!s@&<!tR,WQ3X!s='=O2S4>O2S4?O2S4@O2fLQ3@Q48f!#^h+Q3@!#^i-Q3@!#P]$!uB+zO!#^j%!wU&XiS4Af{f1!#P;/g01ZGS4BQ!#]0:!#[f%!#F+0!s%%!#E%-S4!#H0$4DO1S4E!#6m14Ff2O2S4GQ1\f2Q1fQ4F!wf$^!s%~3^Q3h!tW1!s$US4HO1S4IO2S4!{n$!$:N$Q!uA13DO2S4LO!u[$Mg01ZnS4NQ4GQ4K!sQ21_f0i2J1xpB012JQ3!vO$OO2S4P!wn$[WS4Q!sa$GQ2vp-0Q4GO2Q1Q!s1%Q4GO3eO3g01\=S4R!#Q\&\!t$$!s{&!s4$!#SX$\bS4SQ1\f1f0O2O1i2K1y!sM$K!sS%S4Tf2f2Q2v!#Ub&4UQ4JQ4Pg01]@S4V!t1'!s%/f!t=0!s19f!sS&!t$$g01]fS4W!tg+^IS4X!#SI$0O2O4O2i2L1m!sc$L!#8f%4YQ4F!yB$vQ1_Q4FO2Q4IQ4Og01^mS4ZQ3Z!tc,2JQ!t[<3Z!sj&!#7I&!us'[Q4HQ3D!sD&3DO2O<OBO<O6f1O4Q4MQ!#Y94Q2`!#XhZ!#XM=!#Ww%4FO2S4\Q2lQ2n!#Wx&4]!saBng01_RS4^Q!#Y6$4\!su&!zY%_O3S4`!st&!#Xk,!tu:!t=EQ!t85!#3B$3H!|E%aO2O3!t?+S4b!#Y|BQ!#50'4F!#50+!|c%!s?,1!s?%1!|\&!t5$!zr$c!#Yv-f0f4f1O2S4d!#^|&M3Ha!#YL$M!#^r%!#6E'!sz/3@!sz-eeO3i2N2Ha!tq$N!s+$7O4Q37Q49Q4@g01`9S4ffx!#8w-fEQ2Rfv!s;$1MfyO1Q3E!#;|3!#9J$2S4gO1O2f`f^!#EA,Z!v+,3Ef0O2S4h!#89+!ss,!$D8$S4i!u%%Q1Mf|!uo%j!#oy-!|]%g01aXS4kQ3ZQ4g!t3$BQ!#>y,!s|,!|0$S4l!#;v%S4m!|?&Hf3Q3hf7O6S4n!se;Q3hO1S4oO2S4pO2S4q!sl&rO2S4s!uQ&!uG'4q!#=t$Af|!#::1Q!#:5'4L!#4G$t!#6H+LQ!t&%uO2S4v!#7;%!sF1!t]$!#:p-3MO1S4wO1S4x!zd%yO2S4zO2S4{!xa%|Q4NQ4tQ4v!st9!#3X+4yO1S4}O2S4~O2S50O2Q4Q!sb$t!#7_&t!#7_+tQ4tO3eO3Q!#7Z<!#70%4UQ4uQ50Q!#6y^4Y!u+$L!#69&LO!$>@&!s=$O3eQ4pQ4~!t3942!t3E!sJ$Q!#8-&Q!#8%&Q4XQ42!#7|+!sT$!#7w%Q43!y9$!sW%3O2S51Q4oQ4}Q!#7rM4[Q3hQ4y!sn'yO2S52O<OBS53!#7b-|Q!#7b~!#7b/4`!#7W/!#6=M`g01b4S54Q!#8Q+!v8$5!s4'yO2O3S56!#6N,!#7g'!#6VOL!#6V,!{V$Q!#650Q!#6,&!#5~/4ee!#Ng%!#5W%i2O2B2!sD$OQ4gf7O6Q4nQ4s!}t44s!#3&3z!#3Z&57O2S58!|~$1Q4r!sM1!|a$9!sP$!|d$1Q41!|d'1!|d,1Q41!|d3d!yM0d!s=&4SQ1d!#A;&!sC$!#A6&5:Q4qQ59!|}c3EQ3E!#?-&EO2!|n&53OBQ2Q!s%$!#?h$!ut$;!}D&!s@$O3eS5<!zw'S5=Q58Q4B!#P02|O1O2S5>Q3f!$3c%!|7$5>O1S5?Q1aQ17O1S5@O3S5AQ4R!|a'QQ3ZO1!|`$Q!zS%3Z!#S?$bW!sn+f1!sI$f0O1!t+%3Z!vN$3g01c4!vY&3!vY1BQ5>Q5?!uP&5?O2Q3fQ5@!s7'@O2S5CO<f7O4S5DQ5A!uM4Qf}!uM%E!uM3EO1S5FQ!uE%G!uE@5BQ5EQ5!#DW&5F!tW+!tL$9O4S5HQ5G!tL1:Q3Kf~!tL%IQ3h!tL0IO1S5JQ4yO3S5K!tLDIQ5J!tL'JO2!#4P%52O<f;O4S5LQ5K!tL4Fp+01@!tO%M!tO3MO1S5N!tO&O!tODMQ5N!tO'N!tO1=O4S5PQ5OQ2!uo,p+01A!tI%QO1S5R!#SN%2JQ5Q!s>%S!sV'=Q3Up+01B!s>%TO1S5U!sV-T!s>%V!t--!uQ$C!s>%WO1S5X!sV-W!s>%Y!t--Qp+01D!s>%ZO1S5!$&&,5Z!s>%\g01cWQ2OQ2PO2S5]Q1\!sI$OO2S5^!sW'PO2!s?'!#w>'S5_!s/'`!sN'!s\$ag01d?S5bg01d[!t&%f1!{N$00!~?%NS5cQ5aQ5b!s`'!#x=0NS5df1Q2vg01e?g01ee!t-'O2Q5^eO1S5eQ5_!#yK%!#Jl~!#Jl,kQ2lQ!#|<'4_O3S5f!#Jo&5gQ2rO7S5h!#9A'5g!#9AB!s+$!$%02Q1ff0!#K,$5iO2f!wp$j!sB,1!sB&k!#{i5>f0Q57Q3@f<O3!#Hx&P6__sat7!s6$Pi2Q!s6%6!s6$Q!s<'R5cstr!#9|$Ri2S!s5$1!s5$Si2T!s5$!#If$T!s+$@i2U2L!s8%U!s+5i2V2B!sD%V!s+$A!s+$O!#Hb/4!#QT$H!#;46!#7Z$!#59$!#3q$!~Q%!}-%5RQ5SQ5UQ5VQ5XQ5YQ5[Q5\Q5]Q5`Q5cQ5dQ!y9yr!y<A!y6%5fQ56O3!yG$!$%|'5l!#?N,5l!y3Rf!#=d&5i!#>3+O!$e=&5k!s;,!y+841!y+0!xd%!s+$Q!s2-!$-}$S!s+$!xU&!xC/!s+4!xI1!#@I$O;f_O7Q37Q4:Q4?Q!#O4&!#`k&fA!#O44!#d26!#O4$5m!#O4AJf0O2S5n!#O4+JQ!#N}'!#Nt6Q!#No$5m!#No&!#e`-!#N`'5o!#N`'2Q3hf6O6S5p!sV4pO2S5!#NM%5rO2S5!#NM&!t`'5!#NME!#^3%IO2S5tf2O2S5u!#MB'5t!t5&vO2S5w!#NX$!sF2zO2S5xO!s`$yQ4NQ5uQ5w!sL3~O2S5z!#D/$5uQ5u!#D/%5u!#D/'!s=$!#MmL5vQ5z!#Cnb5tQ5t!#<X&t!#Mm'!s=$!#Mm+!#KP/5yQ!#8F~!#8F/!#[F2!wl${O3S5|!#KiY5|Q!#KCd5t!#KC+!xi%!#KCZW2B!~t%WQ5mf6O6Q5pQ5!#KC45s!{e4!#46+S5}Q4NQ44Q5r!sJ1!z4$~!#K@+4Q44!#K@&4!#K@+4Q44!#K@B5:Q5qQ5~!#JxcJQ3!#E3&3J!#Jx6!#J[,60Q5}!#:#~!#:#A!#?8,!#@-N!za$61!y{'!#9cN!#?T1IO2S62!#9N91!#]C4!#F-,IO!#tv0Q3@fBO3S6!#9}|W!#8v/5o!#8C%!{96!xG~!xGH!#?H_61!#?H564!#3S,64!#?HZ!#EW$IO2!#?O562!#?OB4!#?O~B!#4U,!#?O,;Q4>g01fFS65!#?T$!#y#&f=!#?T4!#{^0!#?N$66O1!#?L-f!#?L0!%-6$67!#?L+P!#gT'!#?PB66!#?P&!#}0/!#g;$!#>y$68!#?T'1Q3ff5O6S69!sZ5Q3fO1S6:O2S6;!sa&<O2S6!#8g&!tp'6;!#?\KOO2S6>f2O2S6?!#>n'6>Q!t5%@O2S6A!#?\$!sF15!sA$BO!s`$CQ4NQ6?Q6A!sL2!#6{,5@O1S6DO2S6E!#8[$6?Q6?!#8[%6?!#8['!s=$!#?lL6@Q6E!#8bb6>Q6>!#8b%6>!#?l'!s=$O3eQ6:Q6D!#e+R!#Y$'S6F!#@M,6CQ!#@M~!#@M?!x]$GO3S6H!#@MY6H!sr&!xo%I!#@Xb6>!#@X+!ye%!#@XZX2B!$O,$XQ66f5O6Q69Q6=!{f46=!|i35@!#@X+6JQ4NQ46Q6<!sJ0!zx%K!#@X+6Q46!#@X&6!#@X+6Q46!#@XE6;Q6K!#@XcP!~w$!#@X$PO2!ze&6F!#@X7LQ6J!#@X~!#@Xx!zl%M!#@Xe!{b$N!#:W6Q!#?x}X!#9J/68!tp$H!zY7!wg~!wgH!#?x`MQ6I!#?x3O!#?x-O!#?x`OO2!}_/!#?x&N!s;,!#?x86!#?x~B!#3u,!#?x,<Q4=Q!#?s&!$9Z&f9!#?s4!$;^0!#?s%P!#?s?T!#?s$Q!#?s+T!#?sLP!#?s&!$=0/!#?s/R!#?s'0Q3ff4O6S6S!sZ3!#>\$T!sY&UO2S6!#4y$BQ!th'6T!#?kKSO2S6W!#?k$X!#>}+W!t5&YO2S6Z!#?k%!sF0!#9z$[!#7_$\Q4NQ6XQ6Z!sL2!#7a$]!#?[%XQ6X!#?[&X!#?[+XQ6X!#?[MYQ6]!#?[cWQ6W!#?[&W!#?[+WQ6W!#?[+!#>z0\Q!#>z~!#>z?!wl$^O3S6_!#>zZ_Q!#>oeW!#>o,[!#>o^Y2B5!sD$YQ6Pf4O6Q6SQ6V!#>o4V!{e3!#>o/`Q4NQ47Q6U!|11!z4$a!#>o+7Q47!#>o&7!#>o+7Q47!#>oFTQ6a!#>ocT!~O$!#>o$T!#>oBbQ6`!#>o~!#>oy!za$c!#>oe!{W$d!#>o~!#>o6Y!#>o0R!#7g%!zY6!wg~!wgH!#>o`c!#>o6e!#>o-e!#>o`S!#>o8d!#>oB7!#>o~B!#3u,!#>o$fL!$P~+f8Q!#5>'3W!$P`0WQ!$P`%Xfz!$L~%!#>-%!$PV4!#<P3VO2S6f!#<P$g!#;b+fQ2JQ3dO1S6hO2S6iO2S6j!#<X%!sN1?O2S6k!#5H$lQ4NQ6gQ6j!sL2!#3w,2?O1S6mO2S6n!#<h%gQ6g!#<h&g!#<h+gQ6g!#<hMiQ6n!#<hc!uJ%!#<h$f!#<h+fQ6fO3eQ6hQ6m!#UERdQ2!$11&2?!$L#16lQ!#=N~!#=N?VO2O3S6o!#=KZo!$}r&?!$Jc/!#=SXf!#=S,k!#=S\O4!s$,!|b%!s+$X!s+$W!s+$Oi2Z2L!sD%Zi2[2L!~0%[i2\2L!$$y$\i2]2L!$$v$]!$lk'qfoO3ei2^2C6!t=$^i2_2C5!s2$_!$6y$n20010!s#$12!s/&!sF$Ei2`2C4!s2$`!sR+1!sR;a2C!uO%a!sREb2C!#Hi$b!sREc2C!$<F$c!sR=Q37Q39Q3>Q!$~,/gdS6pg01i2S6qQ2Gg01iRS6rQ3sQ1]O1O1!{/$GO1O3S6s!$`-$!se,jWS6tQ!s`'kjS6uQ3z!s`6v!s`3loS6w!s`+n<S6x!tB$c!s`3y!s`3oAS6z!s`%Q!s[$g020QS6{!s`3|O!$|E+6{!sX+g021c!#6=%!sW1}!$wH+!%&K%\O2fN!sk&^Q6pQ!uy1_Q6tQ!uR1_Q6wQ!u'1_Q6zQ!t\-_!t\$!t;-!sO'`!su5`!su5`!su2`!su/!u0+`O2f0!sH&b!s~5c!s~5c!s~2c!s~1!sM'd!s`5d!s`2d!s`,!t^+d!t^-f!si5g!si2g!si/!sK'h!sK2h!sK'!t4+h!t4-j!sT2k!sT'S6~!$hS+k!xD5k!vM'S70!s<0!u'%S71!s<0!t3%S72Q6~O2S73O2S74O2f@!t%%f!#5i-p!#=~/6p!#=~%6s!#=z+g022hfo!#=|<a!$gI5!$fv375f2O2S76!#=I'75Q2JQ3aO1S77O2S78O2S7!%OU%!sN11aQ14O1S7:O2S7;O!sp$<Q4NQ76Q79!sT3!#;a+7:O1S7=O2S7>!#>G$76Q7!#di&7!#di+!s=$!#>GL78Q7>!#>Gb75!uz$vQ1_Q75O2Q77Q7=!#>8RaQ7:!sk':!#>817<Q1!$c9~!$c9475O2S7?!#>,Y7?!sm':!$aj07@!#>0'7@!#>0L75!{E,!yM%!s?,!$`y'!s?%!#>FD!|@+!$a[-6p!tz%2O2!#>d3Q37Q70Q74f@!}x%f9!ti,6t!}01t!}0'v!}004H!}0A!$qJ4!}9,C!}1'A!}B3B!}B%C!|D,BQ!$q:%!%&j$7DO2S7EO2S7F!}G&!sS01a!%B%&7G!}D%H!}D$CQ7F!sQ3!zx-!s\&1S7IO2S7J!}I&CQ7C!}I'C!}I,CQ7C!}INEQ7J!}IdB!v%$!|\%BO2Q7DQ7I!}IS!ve%!ue'!su&!vQ+O<S7K!}[/HQ!}[~!}[8BO2S7L!}[[L!$lT,!xs&M!}c0N!}c,N!}cNB!}c-G!}c/B!}c-G!}cPt!}c1t!wL-!}h<1Q73f@!#<L$f5!tn,6w!}h1w!}h'y!}h05e!#;rR12Q4D!}Y1O1S7O!}[%P!|[,O!}[$bO1S7QO2S7RO2S7S!}V&!sN043O2S7T!}Q%U!}Q$PQ7S!sL2!zu/3O1S7VO2S7W!}L&PQ7P!}L'P!}L,PQ7P!}LNRQ7W!}LdO!ur$!}L%OO2Q7QQ7V!}LSbQ43Q51O<S7X!}5/UQ!}5~!}58OO2S7Y!}5[YQ55!|}0Z!|},Z!|}NO!|}-T!|}/O!|}-T!|}Pw!|}1w!zF$!|x=2Q6~f@!#F0$f1!ti,6z!|x1z!|x'|!|x07D!|xM!#;b1!%-U14w!}%%[!}<3!}F/\!}F%]!|P,\Q!}>%^O2S7_!}>&!sF0!}>%`!}>%a!}>$]Q7_!sL2!}-%b!}-&]Q7]!}-']!}-,]Q7]!}-N^Q7b!}-d\Q7\!}-'\!}-+!|M1a!|M~!|M9\O2S7c!|M[c!|M3d!|M,d!|MN\!|M-`!|M/\!|M-`!|MPz!|M1z!|M=f@!#PK$f!$_f,6{!|D1{!|D'}!|D08b!|DP12Q!#Dn4e!{q%f!{',e!{q&gO2S7h!{q&!sF0!{q%i!{q%j!{q$fQ7h!sL2!{q%k!{q&fQ7f!{q'f!{q,fQ7f!{qNgQ7k!{qdeQ7e!{q'e!{q:j!{q~!{q9eO2S7l!{q[l!{q3m!{q,m!{qNe!{q-i!{q/e!{q-i!{qP{!{q1{!{q=!s$'i2d2G!#dU$di2e2G!#d5$e!#daDf2G!sz%f!sREg2G!#d5$g!#d5Dh2G!#d5$h!#d5A:Q3=Q1v!%~$5v!%~$1_!%~$'fMf!%&8$3Q!#`g+g02:BS7nf`!}W%o!#bu1;G!#bF'O1S7p!sE-of`g02<OS7q!$1E%1!sD'r!sc%=VS7r!&Op$O1Q6sO3!s$$4!wy$!xz$2z!xs$g02>_!~F%s!th&a!|y$fQ7nfbf4O2S7tg02?fS7uO2Q42g02@oS7vf1O2S7wO2g02B9S7xfbg02CIS7y!s0$DVS7zf4!sq$uQ7wO2S7{!y/%!%hd&i2i1k!yx$i!v5'!sU$o!%Eh6!%z5/S7|O2!#g%&2E[Q3fg02F`Q3f!$3i$!#ep'7!#bd3`Q7nfaf3O2S7~!vW&!v~2aQ7qf2!vy5Q7r!&#r%!vt6!v`+b!v`,cf5O2S80Q!v[$7wO2Q7xfcQ7yfcQ7zf5Q!v23!v,0`!sm$~Q!ud$!u@%g02GkS81!#c;$bf`f4f3O5!#f/,80!uK9cQ7qf4!uK94!uKDe!uK,ff8O2!uH1fQ7yffQ7zf8!uHAc!sj&df6O2S82!uQ/!tA3f!tA,gf9O2S83!tD1gQ7yfgQ7zf9!tDAd!sm&ef7O2S84!tD,Q!vh'ffdf8f7!vh$!tS/h!tS,if;O2S85!tS1iQ7yfiQ7zf;!tSAg!sm&hf:O!un-!#gv+gQ85!x%9iQ7qf:!x%9:!x%2S86!x+5i!u<,kf=!x+/S87Q7xfkQ7yfkQ7zf=!u<+S88!u?1S89!uB/85!u<$S8:!u?$S8;O2f<Q85Q86!#T<-7nfjf<O2S8<f0O2S8=!#A0'8<!#A0&!um7jQ7q!&hQ$!um5;!zp31!#Ao,I<S8>fkf1f=f<f;!#Ax97nflf>O2S8?f!ue$@!#@m'8?Q2JQ3eO1S8AO2S8BO2S8C!zb%!sN11aQ4xO1S8DO2S8E!vW%FQ4NQ8@Q8C!sT3!#@<+8DO1S8GO2S8HO2Q4SQ8@O1S8I!#AaG8BQ8H!#Aab8?!u`$vQ1_Q8?O2S8JQ8AQ8G!#T_ReQ8!%Mc&8!%Mc28F!sk'!#BM1!&#P\!#AmA2lQ3!#Ab&S8K!$%=A3!#BE+2n!#C4%!u;$3S8LO!$$U3!tb:!t5X1c!#jZ08M!$49GB!w_'BQ1d!&$-$S8N!#Ba&f0!u5$S8O!#;>&1d!&$@$S8!#\B'f1!tK%!s<$Q!$4O3Bf0f4Q7nfnf@O2S8Rf1O3S8S!#D4,C!#D4$O!$%1$E!s+$!#V+%89Q8;Q1_Q7sf>Q87Q88f3!#B7$!u,+!{v$EQ!%c9$3CO1S8T!tr%UO2S8V!#M7/8V!}E$gO1S8W!u+%Q8>fmf1f?f>f=!$4C<1fQ8R!v-$Q42Q8Tf4!ui%X!t:%Y!}R,XQ8WO2S8ZO2S8[!~H&!sF1T!vO'\!~=$YQ8[!sI2!~=/TO1S8]O2S8^!~=&YO1!~:IZQ8^!~:dXQ8X!}J'XO2Q8WQ8]!~7SgQ8!$CO&!uu$!~70\!sn,6qQ2^g02J[S8_g02KGS8`Q1_g02L0S8aQ1_Q3aO2S8bQ!s?+YS8c!s1%MB!t0'S8dQ!sU&_O2S8eO3!s6'!vj$fO3O3g02MkS8g!#D2%^Q8_!s|%!sQ'`O2S8h!s:'c!s+$!s~+!#pI%2S8iO3Q!sx%Q!ss$!#4P%!s7$!#O{'!&5J$~f1!&5O%3O2S8jO4S8k!$6U|8LQ!%J:-!v8%l!&54%!&+e&2S8m!#>1$!#5J0!#48L8nQ8l!$6k6!#77nkQ2lQ8m!tkH8mQ4^!#ns+2TQ!#`x$S8oO2!tu58MO8!#61Hi2j4__x!#PL$!t,%!#6B+!}t$OQ!#4%$!#y+08p!~V+Q1BQ2NQ1\f3Q!t]$!#6[&2!y&%q!sA%1ff2!#6['!#6X'!#6^1!s+$jf0f6!#6f$pfBO2f1f5O5!#6bB!u+0!#?<$!#NY%Q7v!#5,$rO2S8s!#BK$t!#6D+sQ!#6<'1Mfm!#9-$u!tk-7e!t'&!s\1!#C%-!#Bx$lg02NWQ7yflQ7zf>Q!#OL$8r!#5x&v!#C<0!s[+O^Q!sB<Pe!sB4!#R-%Qk!s@%1!s@4S3!s@4!#SG%T;!s@,!#Ou'!s$-!#D^'Q!uyM7xflQ8v!%pr-!sd3O4i2k2Hk!wr$!s+%if<Q8:Q7!#a9/!#F{$!#Gf$!#t\08!#t\&7!#aD,Q!#FNE!xz&!sy$x!xw%y!#:;+x!$]|$8zO2S8{!#:~%!sF05@!x+'|Q4NQ8yQ8{!sI26DO2S8}!#:n%y!#:nJzQ8}!#:ncxQ8x!#:%&x!$VR/!#:0+|!s}&!#EA~!#EA+!#CT17|!#Dc$~!#73Z~!$]M9!#DEV!#D7$!x{$90!#5$/90!xX+Q!#D%6Q!#CmF!#`U$l2A!#6O$li2m2A!#_U$m!#_UDn2A!#_U$n!sR?212!sX%!#aw$6i2o2a!|a%oQ3:eQ37Q3;Q3<Q1v!&]K5v!&]K1_!&]K'fI!#_w+~Q1=!s%$!#[e,~!#4I/ag02UJS91!#[X2u!&~w$!#\Y'9!#IB$1Q!#@b$VQS93g02VoS94Q1<!~C%aQ2VO1S95O2S96g02WYS97!t%$3O2i2p2w!$qr$pO2!tl6aQ7t!tl0bQ91!'-J$O1Q!tP/Q96Q97!sA$3!$k1%pg02XfS98!#[~'4f0!t,0cQ82!t,0dQ91!'/&%!t,85!t,%!sh,dQ84!sh0eQ91f6!vX3!#7<2!s|+3Q!vK%1O2Q95O2Q97!sd$3Q98!#ZC'4!$CV,83!t=0gQ91f8!t=33!t=C4!t=-9O1O3g02Z8!wD3hQ8<!t<0jQ91!#WH&S99!v@7;!wG/f5!#[57!#[+&91!#[+2uf5!u11S9:!u455!u4-:O1O3!#Y}$9:!#}A'!#Yj<99!t:,6!vE2!#YJ-ZR!#9w@!#Y44cO1S9;O2S9<O2S9=!#Y492TQ1!&^H$9!'AF%S9?!#Y6%9=!#Y6<9>O1S9@O2S9AO2Q!#Y-I9<Q9A!#Y-h8JQ9;Q9@!#MjRcQ9!%1z&!uh$!#Mj-9?Q!#:`q!#W?W!tf$!#W?,9B!#:''9B!#:'R!#WA/9!'Fr,!#W5/!s?'!#:/Yf0!#:1$q3H!#6?%qi2r1!$iM$r!#s4B!}T&!#:'512J!#:''i2s2Hb!sR$!&Y>$!t7%9Q3;e!&xtC1!&oh11QQ25Q26!#5a$7O3fI!&n5$f0O4Q1Bg02\2S9C!#:2$1^f2O!'?H&!#EU$4!w$,2{!w$&!sE$!&gh%O2Q1Qg02]4S9Dg02^>S9Eg02_HS9F!#kG$f!~9%`SS9Gf1O1O!'Di$2a]S9!#jW+1^f6O1f3!#St$1=Q3z!t[$2]Q1=O1S9IO3S9J!#hD%dQ1]f!tK$!xI$aQ1bO1S9K!~7%L!#M%0i2t1v!xT$ti2u1o!s1$u!y4%!uq%a!'B;'r!uh8p!u_&Q9DQ9EQ9F!#lS$!tP$!uK-Q!uF%!#o+$^f7!uF&!u+$!tc3!t^%!tY%g02bbfcfaf5f4O4f0!te&c!'DN'p!wO=8!wO-!tn,hf:!tn<!#n+$^f:!tnKQ37!t`&d!uN&!tJ&7!#6P$M!tl=9!tl'S9N!to0if;!to2S9O!tr5;!tr%S9P!veHd5!wG$!tv,9Mf1fLO!#R-$_Q9NQ9O!&v#$!{j+!t@&iQ!t2/!s>,j!tX&<O1f4!z\/3O1Q9I!#tu&!#Tb&!zB%!se5=O1f5!se/4!se0!{8%4O2S9QQ1\f4!so&O2f0!sp&l!sp&>O1f6!sp/5!sp66!|&%6!t^'37!sl&m!sl&@O1f8O2S9R!so,7!so&S9S!sr%36Q1\f7!sk&f1!sj&nQ9RQ!sJ'1!$y[%Q1^fAO1f9O2S9TO!$'z&1fQ9!%27,!t:+8!u''!&Fz+Q3Zg02eCS9Uf0!sV39!tj+V!{S'1>g02e[S9WQ1Kfqg02f[S9X!tZ$!t]$CO1f;O2S9Y!%2s+!#BT$gZS9Z!t-0:!t-&f1O3O!'VO+12IO2!um&o!s}&BO1f:O2Q9V!#FY$!uw$9Y!ui/!sO%DO1f<O2!ut6;!ut8Q!uo7<!sQ+S9[!uo'Q!uj%tQ!ue/FO1f>O2S9\!ue0Q!u`2=!vh+]!uc8!u;2EO1f=!u;%9[!t|;9]!w[,!tj&u!tj0GO1f?O2S9^!tj@>!tj+_!tj5!wM&sQ9\Q9]!wB+fQ!s{$!tX'_!vrF@!t5+`O2S9a!u12x!u10JO1fBO2S9b!u1@A!sz+c!u15g02h8fwfv!sz&IO1fAO2S9dQ9`f:Q2Rfu!sE%MfxO1Q9d!w6$aO1f_f]!#6X%1dQ9bf0O2S9e!#H7'9bQ7DO!#Gf&iYfzf1fLfKfBfJfI!#nr=^fLO1fDO2S9!$|:$9!${D+9f!s{$S9hO2S9iO2S9jQ1BQ!sI1!$T^+9kO2S9lO2S9mQ4NQ9gQ9i!s+$lQ4SQ9gO1S9n!#GaHhQ9!$<Lc9!tn$!#F|%fO2S9oQ7D!$Y7'!$X}/9m!v6$!{X-MO1fEO2S9p!u|&!%o<%9r!z-'p!ur/s!sD&t!%4b@9qQ9s!uOdpQ9p!uO'pO2S9u!uO3!%4j&;O<f5O4Q9t!t:06!#o11!#p8%Q8e!#nc/!sM3!#oM'i!#o2J!&}\,4O2f2Q!&}T'f1Q8jO4!#^k~!&}8&4O2S9vO3S9w!#^nY9wQ!$\|/!#n{|9v!tkH9vQ4^!#oP+!#~ss8m!ud-!#o_'uf0f2Q2wQ2x!%$3%!#NR;!s+$ji2v4__x!$Ak$!$c7$!s%+!#aq'!#Ca$x!#ap0x!$_;0Q1BQ!#AJ%!'uq$Q1BQ!#om-!#|\$!#olB!s+$vf0fG!#Ep%OO1O1f5Q1^fOO1f2fEO6!#Oh,O!s+$!$Dt&!#6E29jQ!#5@1!#69-IO2S9yO2Q!#5JMy!#5Jh!#5?$7I!#5:69rQ!#4SE!#56$7IO2!#4[h!#4P$!t`&!%B7,!#4K3!#W32!#{@~8mQ2nO3S9z!~u[z!~u;!~G@ng02k9g02k`!sx&!|}/!#XAG!|m%!wV-!|\'2!#>Y$!$LX09{!|\3QQ1_f1g02lCS9|!#yM$!#@;/!#y31!|/'5fG!'0y$!|1:!t#%CQ9|f1Q1^fK!tA$3Q4kQ1_f!':P$!#Of,|fNO!u$$Q9GfDO1O3i2w1z!uT$wfAQ9|f2!#@3%!sN$!}R%EO9!sH$!$Nl%!uv&!#AE0!#D9+c!#D9$!un%Mfzf!'Gu1ef5f1O;O6i2x2_!'40$xi2y2B!#mO$y!#ZJ&1!#m{9!s+$V!#muAEf0O4i2z2Hv!sV$zi2{2Bt!s2${!#[z11!sb27i2|2Hc!sR$|i2}2H!%wl$}!s+$!sj%uO4i2~2H!y0%~i303HWrpB0130!ti=i312!&9|$3!uc%ki322H!s^%!'Ld%!s+$1Q3<e!$Ru,332TC!s^$3i342WG!sX$4i352WA!s2$5!vUCi362DJ!sR$6!sRE72WR!sR$7!sRE84Hres!sT$8!w]Ci392HW!sR$9i3:2WM!s2$:i3;2MU!s2$;i3<2S!y/$3<i3=2G!tX%=!#`yBi3>2A!sR%>!sRE?2GL!sR$?!sRE@2CX!sR$@!sREA2WF!sR$A!sREB1!v%%Bi3C2m'!s2$C!sC$Li3D2s!z&$3Do").
Qed.

Lemma rmrep_put_meta_frame : forall st m m' g mr',
  rmrep st m -> meta_slot st g ->
  munch [(conc st g, conc st g + META_SIZE)] m m' -> wmono psegs m m' ->
  rw_cells psegs m' (conc st g) (meta_cells st mr') ->
  rmrep (put_meta g mr' st) m'.
Proof.
  intros st m m' g mr' MR (a & ar & k & Ha & Hk & Eg) MU WM CH.
  pose proof MR as (WF & CX & GL & AR & GR & SH).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC). atop_facts.
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RFa). destruct (rreserved_disjoint _ _ RFa) as [_ DRa].
  pose proof (round_up_pg_ge (r_len ra)) as RU.
  (* the write interval lies inside area page [conc st a, +4096) at offsets [24+40k, 24+40k+40) *)
  assert (Hconc : forall q, conc (put_meta g mr' st) q = conc st q) by (intros; reflexivity).
  assert (Hpw : forall q, pw (put_meta g mr' st) q = pw st q) by (intros [q|]; reflexivity).
  assert (Hmc : forall mr, meta_cells (put_meta g mr' st) mr = meta_cells st mr) by (intros; unfold meta_cells; rewrite !Hpw; reflexivity).
  assert (TC : forall A cs, rw_cells psegs m A cs ->
            (A + Z.of_nat (cells_size cs) <= conc st g \/ conc st g + 40 <= A) -> rw_cells psegs m' A cs).
  { intros A cs H HD. eapply rw_cells_transport; eauto. cbn. split; [lia|exact I]. }
  split; [|split; [|split; [|split; [|split]]]].
  - exact WF.
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|].
    destruct CX as (C1 & C2 & C3 & C4 & C5 & C6). unfold rmrep_ctx. unfold RCTX in *.
    assert (L1 : length (actives st) = 48%nat) by (unfold actives; rewrite map_length, seq_length; reflexivity).
    assert (L2 : length (usages st) = 48%nat) by (unfold usages; rewrite map_length, seq_length; reflexivity).
    assert (L3 : length (unmap_seqs st) = 32%nat) by (unfold unmap_seqs; rewrite map_length, seq_length; reflexivity).
    assert (L4 : length (bouncess st) = 32%nat) by (unfold bouncess; rewrite map_length, seq_length; reflexivity).
    split; [|split; [|split; [|split; [|split]]]].
    + apply TC; [exact C1 | cbn; lia].
    + eapply u64arr_transport; eauto. cbn [disjoint_from]. rewrite L1. split; [lia|exact I].
    + eapply u64arr_transport; eauto. cbn [disjoint_from]. rewrite L2. split; [lia|exact I].
    + eapply u8arr_transport; eauto. cbn [disjoint_from]. rewrite L3. split; [lia|exact I].
    + eapply u8arr_transport; eauto. cbn [disjoint_from]. rewrite L4. split; [lia|exact I].
    + apply TC; [exact C6 | cbn; lia].
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]]; (apply TC; [assumption | cbn; lia]).
  - intros a' ar' Ha'. cbn in Ha'.
    destruct (rarea_conc st a' ar' WF Ha') as (ra' & Hra' & Ca' & Sa0' & Sa1' & SaL' & NK' & _).
    destruct (decide (a' = a)) as [->|NEa].
    + rewrite Ha in Ha'. inversion Ha'; subst ar'.
      destruct (AR a ar Ha) as (HD & SL & PD). unfold rarea_rep. rewrite !Hconc, Hpw.
      split; [|split].
      * apply TC; [exact HD| cbn; lia].
      * intros k' Hk'. rewrite Hmc, get_meta_rec_put.
        destruct (Z.eq_dec k' k) as [->|NEk].
        -- rewrite <- Eg, aptr_eqb_refl.
           replace (conc st a + 24 + 40 * k) with (conc st g) by (rewrite HG; lia). exact CH.
        -- replace (aptr_eqb (aadd a (24 + 40 * k')) g) with false.
           2:{ symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn. rewrite N.eqb_refl. cbn. apply Z.eqb_neq. lia. }
           apply TC; [apply SL; lia|]. unfold meta_cells. cbn [cells_size csize Nat.add length]. unfold AREA_HDR, META_SIZE. nia.
      * apply TC; [exact PD| cbn; lia].
    + assert (PG : fst a' <> fst a \/ (fst a' = fst a /\ (snd a' + 4096 <= snd a \/ snd a + 4096 <= snd a'))).
      { destruct (N.eq_dec (fst a') (fst a)) as [E|NE]; [right|left; exact NE]. split; [exact E|].
        assert (snd a' <> snd a) by (intros E2; apply NEa; destruct a, a'; cbn in *; congruence).
        Z.div_mod_to_equations. nia. }
      assert (DD : conc st a' + 4096 <= conc st g \/ conc st g + 40 <= conc st a').
      { rewrite Ca', HG, Ca. destruct PG as [NE|[E PG]].
        - pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (rarea_lr_lo st a' ar' ra' WF Ha' Hra').
          destruct (DJ (fst a') ra' (fst a) ra Hra' Hra NE); lia.
        - rewrite E, Hra in Hra'. inversion Hra'; subst ra'. lia. }
      eapply rarea_rep_ext; [exact Hconc| |].
      { intros k0 Hk0. rewrite get_meta_rec_put. unfold AREA_HDR, META_SIZE, NSLOTS in *.
        replace (aptr_eqb (aadd a' (24 + 40 * k0)) g) with false; [reflexivity|].
        symmetry. rewrite Eg. unfold aptr_eqb, aadd. cbn [fst snd].
        destruct PG as [NE|[E PG]].
        - rewrite (proj2 (N.eqb_neq _ _) NE). reflexivity.
        - rewrite E, N.eqb_refl. cbn [andb]. apply Z.eqb_neq. lia. }
      destruct (AR a' ar' Ha') as (HD & SL & PD). split; [|split].
      * apply TC; [exact HD| cbn; lia].
      * intros k0 Hk0. apply TC; [apply SL; exact Hk0|]. unfold meta_cells. cbn [cells_size csize Nat.add length]. unfold AREA_HDR, META_SIZE, NSLOTS in *. nia.
      * apply TC; [exact PD| cbn; lia].
  - intros b gh Hb. cbn in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & _).
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8].
    apply TC; [exact R|]. cbn. rewrite Cb, HG, Ca.
    assert (NE : fst b <> fst a) by (intros E; rewrite E, Hra in Hrb; inversion Hrb; subst; congruence).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group rb Kb).
    destruct (DJ (fst b) rb (fst a) ra Hrb Hra NE); lia.
  - intros rid r' Hr' Hk'. cbn in Hr'. eapply rshadow_rep_ext; [reflexivity|].
    destruct (SH rid r' Hr' Hk') as [HWr HB]. split; [eapply wr_at_transport; eauto|].
    intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
    eapply bytes_at_transport; eauto. cbn. split; [|exact I].
    assert (NE : rid <> fst a) by (intros E; subst; rewrite Hra in Hr'; inversion Hr'; subst; congruence).
    pose proof (rarea_lr_lo st a ar ra WF Ha Hra). pose proof (lr_lo_group r' Hk').
    rewrite HG, Ca. destruct (DJ rid r' (fst a) ra Hr' Hra NE); lia.
Qed.

(* ====================================================================== *)
(** ** §3 Replacing the ctx block *)

Lemma rmrep_ctx_frame' : forall st st' m m',
  rmrep st m -> munch [(RCTX, RCTX + 928)] m m' -> wmono psegs m m' ->
  s_regions st' = s_regions st -> s_metas st' = s_metas st -> s_areas st' = s_areas st ->
  s_groups st' = s_groups st -> s_shadow st' = s_shadow st -> s_statics st' = s_statics st ->
  rmrep_ctx st' m' -> rmrep st' m'.
Proof.
  intros st st' m m' (WF & CX & GL & AR & GR & SH) MU WM ER EM EA EG ES ERs CX'.
  pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (Hconc : forall q, conc st' q = conc st q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  assert (Hgm : forall q, get_meta_rec st' q = get_meta_rec st q) by (intros q; unfold get_meta_rec; rewrite EM; reflexivity).
  assert (Hsh : forall rid, get_shadow st' rid = get_shadow st rid) by (intros rid; unfold get_shadow; rewrite ES; reflexivity).
  assert (TC : forall A cs, rw_cells psegs m A cs -> (A + Z.of_nat (cells_size cs) <= RCTX \/ RCTX + 928 <= A) -> rw_cells psegs m' A cs).
  { intros A cs H HD. eapply rw_cells_transport; eauto. cbn. split; [lia|exact I]. }
  unfold RCTX in *.
  split; [|split; [exact CX'|split; [|split; [|split]]]].
  - exact (rregions_wf_restatics _ _ ER EA EG ERs WF).
  - destruct GL as (G1 & G2 & G3 & G4 & G5). unfold rmrep_globals, RMLOCK, RNEED_LOCKS, RPAGE_SIZE, RGOT_SSP, RSSP_GUARD in *.
    split; [|split; [|split; [|split]]]; (apply TC; [assumption | cbn; lia]).
  - intros ak ar Ha. rewrite EA in Ha. eapply rarea_rep_ext; [exact Hconc| intros; apply Hgm |].
    destruct (rarea_conc st ak ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
    destruct (WR (fst ak) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    pose proof (round_up_pg_ge (r_len ra)).
    destruct (AR ak ar Ha) as (A1 & A2 & A3). split; [|split].
    + apply TC; [exact A1| cbn; lia].
    + intros k Hk. apply TC; [apply A2; exact Hk|]. unfold meta_cells, AREA_HDR, META_SIZE, NSLOTS in *. cbn [cells_size csize Nat.add length]. lia.
    + apply TC; [exact A3| cbn; lia].
  - intros b gh Hb. rewrite EG in Hb. eapply rgroup_rep_ext; [exact Hconc|].
    destruct (rgroup_conc st b gh WF Hb) as (rb & Hrb & Cb & Kb & Sb0 & Sb1 & SbA & RB0 & RBC).
    destruct (WR (fst b) rb Hrb) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    pose proof (round_up_pg_ge (r_len rb)).
    destruct (GR b gh Hb) as (w8 & R & Hw8). exists w8. split; [|exact Hw8]. apply TC; [exact R| cbn; lia].
  - intros rid r Hr Hk. rewrite ER in Hr. eapply rshadow_rep_ext; [apply Hsh|].
    destruct (WR rid r Hr) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [_ D].
    destruct (SH rid r Hr Hk) as [HWr HB]. split; [eapply wr_at_transport; eauto|].
    intros o v Ho Hc. destruct (HB o v Ho Hc) as [Bt Hv]. split; [|exact Hv].
    eapply bytes_at_transport; eauto. cbn. split; [lia|exact I].
Qed.

(* ====================================================================== *)
(** ** §4 Pure bookkeeping: del_group, slots, components untouched *)

Lemma rmrep_del_group : forall st m p, rmrep st m -> rmrep (del_group p st) m.
Proof.
  intros st m p (WF & CX & GL & AR & GR & SH). pose proof WF as (Hres & WR & DJ & WA & WG).
  assert (Hconc : forall q, conc (del_group p st) q = conc st q) by (intros; reflexivity).
  split; [|split; [|split; [exact GL|split; [|split]]]].
  - split; [exact Hres|]. split; [exact WR|]. split; [exact DJ|]. split; [exact WA|].
    intros b gh Hb. cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [_ Hb]. exact (WG b gh Hb).
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)].
  - intros b gh Hb. cbn in Hb. apply lookup_delete_Some in Hb. destruct Hb as [_ Hb].
    eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity|exact (SH rid r Hr Hk)].
Qed.

Lemma rmrep_set_slots : forall st m v, rmrep st m -> rmrep (set_slots v st) m.
Proof.
  intros st m v (WF & CX & GL & AR & GR & SH).
  assert (Hconc : forall q, conc (set_slots v st) q = conc st q) by (intros; reflexivity).
  split; [exact WF|]. split; [|split; [exact GL|split; [|split]]].
  - eapply rmrep_ctx_ext; [reflexivity|exact Hconc|exact CX].
  - intros a ar Ha. eapply rarea_rep_ext; [exact Hconc|intros; reflexivity|exact (AR a ar Ha)].
  - intros b gh Hb. eapply rgroup_rep_ext; [exact Hconc|exact (GR b gh Hb)].
  - intros rid r Hr Hk. eapply rshadow_rep_ext; [reflexivity|exact (SH rid r Hr Hk)].
Qed.

Lemma rmrep_del_slots : forall st m p s c, rmrep st m -> rmrep (del_slots p s c st) m.
Proof. intros. rewrite del_slots_eq. apply rmrep_set_slots. assumption. Qed.

Lemma rmrep_active_read : forall st m sc a, rmrep st m -> 0 <= sc < 48 -> a = wa (RCTX + 80 + 8 * sc) ->
  ov_read_bytes psegs m a 8 = Some (le8 (pw st (active st sc))).
Proof.
  intros st m sc a (_ & (_ & C2 & _) & _) Hsc ->.
  eapply u64arr_read; [exact C2 | apply actives_nth; exact Hsc | lia | reflexivity].
Qed.

Lemma rmrep_usage_read : forall st m sc a, rmrep st m -> 0 <= sc < 48 -> a = wa (RCTX + 464 + 8 * sc) ->
  ov_read_bytes psegs m a 8 = Some (le8 (wz (usage st sc))).
Proof.
  intros st m sc a (_ & (_ & _ & C3 & _) & _) Hsc ->.
  eapply u64arr_read; [exact C3 | apply usages_nth; exact Hsc | lia | reflexivity].
Qed.

Lemma rmrep_bounces_read : forall st m i a, rmrep st m -> 0 <= i < 32 -> a = wa (RCTX + 880 + i) ->
  ov_read_bytes psegs m a 1 = Some [b8 (bounces st i)].
Proof.
  intros st m i a (_ & (_ & _ & _ & _ & C5 & _) & _) Hi ->.
  eapply u8arr_read; [exact C5 | apply bouncess_nth; exact Hi | lia | reflexivity].
Qed.

Lemma rmrep_seq_read : forall st m a, rmrep st m -> a = wa (RCTX + 912) ->
  ov_read_bytes psegs m a 1 = Some [b8 (c_seq (ctx st))].
Proof.
  intros st m a (_ & (_ & _ & _ & _ & _ & C6) & _) ->.
  apply (rw_cells_read_at psegs m _ _ 0 (C1 (b8 (c_seq (ctx st)))) 1 _ C6); reflexivity.
Qed.

(* unused in this slice, removed at assembly: rmrep_fmh_read *)

(** the 8-byte word at a live group's +8: only its low 5 bits are constrained *)
(* unused in this slice, removed at assembly: rbytes_at_cons *)

(* unused in this slice, removed at assembly: rmrep_group_word8 *)

(** address bounds packaged for lia *)
Lemma rmeta_slot_bounds : forall st m g, rmrep st m -> meta_slot st g ->
  0 < conc st g /\ conc st g + 40 <= ATOP /\ (conc st g + 40 <= AddrP.img_lo \/ AddrP.img_hi <= conc st g) /\ conc st g mod 4 = 0
  /\ conc st g mod 4096 >= 24.
Proof.
  intros st m g MR (a & ar & k & Ha & Hk & Eg). pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rarea_conc st a ar WF Ha) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  destruct (WR (fst a) ra Hra) as (_ & _ & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  assert (HG : conc st g = conc st a + (AREA_HDR + META_SIZE * k)) by (rewrite Eg, conc_aadd by (rewrite Hra; eauto); reflexivity).
  unfold AREA_HDR, META_SIZE, NSLOTS in *. atop_facts. pose proof (round_up_pg_ge (r_len ra)).
  rewrite HG, Ca. repeat split; first [lia | Z.div_mod_to_equations; nia].
Qed.

Lemma rgroup_bounds : forall st m b gh, rmrep st m -> (s_groups st) !! b = Some gh ->
  0 <= conc st b /\ conc st b + 16 <= ATOP /\ (conc st b + 16 <= AddrP.img_lo \/ AddrP.img_hi <= conc st b) /\ conc st b mod 16 = 0.
Proof.
  intros st m b gh MR Hb. pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (rgroup_conc st b gh WF Hb) as (r & Hr & Cb & Kr & Sb0 & Sb1 & SbA & RB0 & RBC).
  destruct (WR (fst b) r Hr) as (_ & RAL & _ & _ & RF). destruct (rreserved_disjoint _ _ RF) as [D1 D2].
  atop_facts. pose proof (round_up_pg_ge (r_len r)).
  rewrite Cb. repeat split; try lia. all: apply base16_mod; assumption.
Qed.

(* ====================================================================== *)
(* ---- from kitB5.v: MallocKit_B part 5: the free-side footprint predicate [rfree_fp] and munch -> rpres_except conversion ---- *)


(** Everything [free] may write before its final munmap: its stack frames
    [lo, sp), the ctx block, every NON-group allocator region (meta areas
    live there), the first 8 bytes of every live group (the nested-group
    header store [g->mem->meta = 0]), and the allocator-owned (Known) in-band
    bytes of group regions (the freed chunk's header p[-3..-1]).  NOT the
    errno cell ([__libc_free] saves/restores it around munmap; nontrivial_free
    never touches it) — [          ] errno dropped (was: [ralloc_fp]).  (The
    unmapped region of the final munmap is accounted separately.) *)
Definition rfree_fp (st : mstate) (lo sp : Z) (a : Z) : Prop :=
  (lo <= a < sp
   \/ RCTX <= a < RCTX + 928
   \/ exists rid r, (s_regions st) !! rid = Some r /\ r_kind r <> RKGroup /\ lr_lo r <= a < r_base r + round_up_pg (r_len r))
  \/ (exists b gh, (s_groups st) !! b = Some gh /\ conc st b <= a < conc st b + 8)
  \/ (exists rid r v, (s_regions st) !! rid = Some r /\ r_kind r = RKGroup
        /\ r_base r <= a < r_base r + round_up_pg (r_len r) /\ cell_read (get_shadow st rid) (a - r_base r) = Known v).

Lemma rfree_fp_stack st lo sp a : lo <= a < sp -> rfree_fp st lo sp a.
Proof. intros; left; left; assumption. Qed.
Lemma rfree_fp_ctx st lo sp a : RCTX <= a < RCTX + 928 -> rfree_fp st lo sp a.
Proof. intros; left; right; left; assumption. Qed.
Lemma rfree_fp_region st lo sp a rid r : (s_regions st) !! rid = Some r -> r_kind r <> RKGroup ->
  lr_lo r <= a < r_base r + round_up_pg (r_len r) -> rfree_fp st lo sp a.
Proof. intros; left; right; right. exists rid, r. auto. Qed.
Lemma rfree_fp_group st lo sp a b gh : (s_groups st) !! b = Some gh -> conc st b <= a < conc st b + 8 -> rfree_fp st lo sp a.
Proof. intros; right; left. exists b, gh. auto. Qed.

Lemma rfree_fp_meta : forall st m lo sp q a, rmrep st m -> meta_slot st q ->
  conc st q <= a < conc st q + 40 -> rfree_fp st lo sp a.
Proof.
  intros st m lo sp q a MR (ar & arr & k & Har & Hk & Eq) Ha. pose proof MR as (WF & _).
  destruct (rarea_conc st ar arr WF Har) as (ra & Hra & Ca & Sa0 & Sa1 & SaL & NK & RB0 & RBAL & RBC).
  assert (HG : conc st q = conc st ar + (AREA_HDR + META_SIZE * k)) by (rewrite Eq, conc_aadd by (rewrite Hra; eauto); reflexivity).
  pose proof (rarea_lr_lo st ar arr ra WF Har Hra).
  unfold AREA_HDR, META_SIZE, NSLOTS in *.
  eapply rfree_fp_region; [exact Hra | exact NK | lia].
Qed.

(** monotonicity along the free cascade: fewer groups, same regions/shadow, lower sp *)
Lemma rfree_fp_mono : forall st st' lo sp sp' a,
  s_regions st' = s_regions st -> s_shadow st' = s_shadow st ->
  (forall b gh, (s_groups st') !! b = Some gh -> (s_groups st) !! b = Some gh) ->
  sp' <= sp ->
  rfree_fp st' lo sp' a -> rfree_fp st lo sp a.
Proof.
  intros st st' lo sp sp' a ER ES HG HS H.
  assert (Hconc : forall q, conc st' q = conc st q) by (intros q; unfold conc, get_region; rewrite ER; reflexivity).
  destruct H as [H|[H|H]].
  - left. destruct H as [H|[H|H]]; [left; lia| right; left; exact H |].
    right; right. destruct H as (rid & r & H1 & H2 & H3). exists rid, r. rewrite <- ER. auto.
  - right; left. destruct H as (b & gh & H1 & H2). exists b, gh. rewrite <- Hconc. auto.
  - right; right. destruct H as (rid & r & v & H1 & H2 & H3 & H4). exists rid, r, v.
    rewrite <- ER. unfold get_shadow. rewrite <- ES. auto.
Qed.

Lemma rpres_except_of_munch' : forall C W m m',
  munch W m m' -> wmono psegs m m' ->
  (forall lo hi, In (lo, hi) W -> forall x, lo <= x < hi -> C x) ->
  rpres_except C m m'.
Proof.
  intros C W m m' MU WM HW. eapply rpres_except_of_munch; [exact MU | exact WM |].
  intros a _ HC. eapply outside_of_cover; eauto.
Qed.

Lemma rpres_except_of_munch_cov : forall C W m m',
  munch W m m' -> wmono psegs m m' -> ivs_covered C W -> rpres_except C m m'.
Proof. intros. eapply rpres_except_of_munch'; eauto. apply ivs_covered_In. assumption. Qed.

(* ====================================================================== *)
(* ---- from kitB6.v: MallocKit_B part 6: ctx component replacement lemmas ---- *)


Section CTXFRAME.
Variables (st st' : mstate) (m m' : word -> option byte) (W : list (Z * Z)).
Hypothesis MR : rmrep st m.
Hypothesis MU : munch W m m'.
Hypothesis WM : wmono psegs m m'.
Hypothesis ER : s_regions st' = s_regions st.
Hypothesis EM : s_metas st' = s_metas st.
Hypothesis EA : s_areas st' = s_areas st.
Hypothesis EG : s_groups st' = s_groups st.
Hypothesis ES : s_shadow st' = s_shadow st.
Hypothesis ERs : s_statics st' = s_statics st.
(** W lies inside the ctx block *)
Hypothesis WIN : forall lo hi, In (lo, hi) W -> RCTX <= lo /\ hi <= RCTX + 928.

Lemma rctxW_avoid : forall A n, (A + n <= RCTX \/ RCTX + 928 <= A) \/ (forall lo hi, In (lo, hi) W -> A + n <= lo \/ hi <= A) ->
  0 <= A -> A + n <= 2^64 -> agree_on m m' A n.
Proof.
  intros A n HD HA HB a Ha. apply MU. rewrite wa_unsigned by lia.
  clear -WIN HD Ha. induction W as [|[lo hi] W' IH]; cbn; [exact I|]. split.
  - destruct HD as [HD|HD].
    + pose proof (WIN lo hi ltac:(left; reflexivity)). lia.
    + pose proof (HD lo hi ltac:(left; reflexivity)). lia.
  - apply IH.
    + intros lo' hi' Hin. apply WIN. right; exact Hin.
    + destruct HD as [HD|HD]; [left; exact HD| right]. intros lo' hi' Hin. apply HD. right; exact Hin.
Qed.

Lemma rmrep_ctx_frameW :
  (rw_cells psegs m' RCTX (rctx_head_cells st') \/ (rctx_head_cells st' = rctx_head_cells st /\ forall lo hi, In (lo, hi) W -> RCTX + 80 <= lo \/ hi <= RCTX)) ->
  (u64arr psegs m' (RCTX + 80) (actives st') \/ (actives st' = actives st /\ forall lo hi, In (lo, hi) W -> RCTX + 464 <= lo \/ hi <= RCTX + 80)) ->
  (u64arr psegs m' (RCTX + 464) (usages st') \/ (usages st' = usages st /\ forall lo hi, In (lo, hi) W -> RCTX + 848 <= lo \/ hi <= RCTX + 464)) ->
  (u8arr psegs m' (RCTX + 848) (unmap_seqs st') \/ (unmap_seqs st' = unmap_seqs st /\ forall lo hi, In (lo, hi) W -> RCTX + 880 <= lo \/ hi <= RCTX + 848)) ->
  (u8arr psegs m' (RCTX + 880) (bouncess st') \/ (bouncess st' = bouncess st /\ forall lo hi, In (lo, hi) W -> RCTX + 912 <= lo \/ hi <= RCTX + 880)) ->
  (rw_cells psegs m' (RCTX + 912) (ctx_tail_cells st') \/ (ctx_tail_cells st' = ctx_tail_cells st /\ forall lo hi, In (lo, hi) W -> RCTX + 928 <= lo \/ hi <= RCTX + 912)) ->
  rmrep st' m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_RMallocKit_B ()) [] "#$~wp%1p%2p%3p%4p'2g00W;S10g00fJS11g00@lS12p,2m'g01?@S13g01@LS14p,2rcp,3st'O2S15O4S16g006US17g00GVS18g003fS19g00eES1:O1Q15Q!sc+2stO2S1;O3S1<g00MUS1=Q1=g02l`S1>g00X`S1?Q!s<$O2S1@g02m7S1A!s9%f1f0O4S1Bp,1WO3S1CQ!u5$O1S1Dg00PSS1EQ13g00NSS1Fg002:S1GQ!s%'g00ndS1H!s1%2_S1IO1!s$/S1JO2S1Kf2O2Q1Df1Q13O2S1LO2S1MpB1000i202hipB1120i212lo!s2$1S1NO2S1OO2!td$1AcS1PQ!vn&Q1Kg01BfS1Q!vd&1O4S1RQ17Q18Q!vR$19S1Sg001\S1TQ!u,-!s%'!t{$S1UO1S1VO1S1WO1S1XO1S1YO1S1ZO1S1[O1S1\Q!t6,!s1$2stO1O3S1]!vi%Q!vZ$Q1DQ!vP$Q1F!t91H!s+'H!tE&O1S1^!vG/_O1S1`O2S1a!vL-KO2S1bO2S1c!vL%!vF%!v@'dO2S1e!v@$Q!v;/ag01D3S1f!v;/g!v;'\Q!s?,!s1$!uD+h!uDRG!uG,S1iO1S1j!xo3kO2S1l!uI-aO2S1mO2S1n!uI7oO2S1p!xc'E?S1q!uN,lg01FAS1r!uN/s!xc+Q1SQ1TQ1V!tI%tO1S1uQ!sT,!s1$!uc+v!ucLHQ1jO1S1w!uQ1xO2S1y!uQ-lO2S1zO2S1{!uQ7|O2S1}!wt&!uL-yg01GQS1~!uL-20!uL'uQ!s?,!s1$!u7'21!wtO^!w_222O2S23!u4-yO2S24O2S25!u4626O2S27!u4&1!u4+23g01H_S28!u4/9!wZ-:O1Q!sD,!s1$!u9+:!u9@_!tx%;O2S2<!tx,23O2S2=O2S2>!tx7?O2S2@O2p,2MRg005HS2A!#63+p,1mO3Q17g0070!#6K/2B!s=%8CS2C!sX3S2D!sD%9T!sA&!{,$2E!s<%:i!sW5F!sA%<<!s<,2S2Gg00=P!s90HO2S2IO2S2JO2S2KO2S2LQ!u++3st'!w5$O3S2Mf0Q2BQ2LQ17Q2DQ2KQ!s:%D!w;$!wa%1m!vf$;O4S2N!s>$P!s>+K!#4q,4S2O!sE2a!~r-4S2P!sE$q!sE+l!|T-4S2Q!sE2y!zb-4S2R!t_-23!xk-4S2SO2S2TO2S2UO2S2VO2S2W!uE%!xE%S2Xf0Q2NQ2W!ub$OQ2VQ!s:%!s1$17Q2PQ2U!s:&!s1$17Q2QQ2T!s:&!s1$17Q2RQ2S!s:&!s1%K!s=$EQ2J!v]&!s1$17Q2FQ2I!s:&!s1$17Q2GQ2H!s:&GQ2Hg01>eS2YQ16!uv$!#9o$!#6`$s!sW$0Q29O2S2ZO2S2[O2S2\!|J&6Q1OQ16f^Q16f0i221HpB0122f0O1!sB$7Q1<Q1N!sF$Q1<g01J3S2]!|\+1;!s1,N!}C/13f1O4!#<F&31l!t#$3Q1Ng00jbS2^p,1m!sR'Q1;fTg02mWS2_!#=~$gPS2`g00h0S2aQ1;!}7%bg02o=S2c!}[02bO2S2dQ13!}O$Q2<!s1$O2!~232d!}r%LO2!}e7e!sV+f3f2f1f0O3S2fQ1M!t='Kf!t1%f2!t;&!tT/`g01LKS2gQ!s%~!s%~!s%Yg01KlS2h!wg%iO1S2jO1S2k!#850!#8?-l!sA;!sI,m!sIEn!sIC!s$F2f4!x>%3!#D>$2oO2f!xY'4O2p-0!y&%g00onS2pg010NS2qO1Q19Q2qO1g01<cS2r!sK$11:S2sQ1=f2O2S2tf1g01=AS2uQ1=!#3r$vg011XS2w!s8$g0126S2xg012ZS2y!s;'3ES2zg013dS2{Q2{g014DS2|g015HS2}Q!sQ&Q2zQ!sG$Q!sB%lS2~!tX%=_S30!s1%7aS3!#=9$IO2S32g016WS33!s9$JO2S34O3S35g017:S36Q!sT&!#Ep%2S37O4g018DS38O7S39g019HS3:Q2{O1g02oWS3;!tb7Q!sR$8d!sB7f4O6S3<O7O8g019j!sJ,|O2S3=g01:Lf0f2g01;>S3>g00SBS3?g00VBS3@O2Q18Q3?g01;Xf0!~:$3@O3dg01<D!w|%L0S3Af1O3O4S3Bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__p!sB%9!y?+!~n%f0!vw&Cf1!#3,,f1!s=&Df2O2f3!#45/7!s+$8!s+$9!zC$f5!zT$f6!#6M%i2:7__arith!tn$:!#7T,2o!tQ,2pQ!z`/Q!z[$Q!zB&f1Q2tO4S3EQ!zB&Q2x!x%8!y|9Q!yw$!y9'H!y9+FQ36Q32O4Q!y:%GQ!y5&Q!y0;<Q3GO7O8Q3=Q3B!wY%!wM%!wD%!w<%!w4%!w+5f1f0!vy$f3Q1Df2f1O2!vnBQ1Kf6O2!vu$!#:=$!vc1n2001000010211000!s'$i2;1o!sQ$;i2<3Hin!sX$<!s+$0!s+$1Q2eeO3!w?5!w9%!w/,!vp@!}F$3AO2S3H!vk$!}W%!#Gk1!#J#'!#Lm1!s%%w!#5G@S3!~`$J!wl&!w@;Q1DQ3AQ3IO2f0!vD%!s9&13O2eg01cW!tg'!#N2$3K!s6$YO1S3LO2S3Mg00KTS3N!so$KO2S3O!s}'LO2Q!s?$g00jEQ3K!s9$S3P!x-'S3Q!s/'R!s['!si$Sg01d?S3Tg01d[!s`%f1O3pB0!wp$=2Ha!wX$=S3UQ3SQ3T!sf'P!y30=S3Vf1Q3>g01e?g01ee!t4'O2Q3OeO1S3WQ3Q!xBb!zn$3JQ!#6`$XQ36g01>B!x^-KO2Q1ZO3S3Y!w\F1EQ3I!#3K%Z!uK$!wg'i2>6__sat1!s6$>i2?!s6%!sF%?!s<%!sj,2bO2!sg$e!#AP$!s2%O5p,2WMO7i2@2HD!vj$@Q15f0O!}F%!#AM$2!|9+0012!s/&!|W600!sC%!|W$Q2YQ1RQ2\Q10Q1RQ1eQ1Rf]Q1Rf!sb-!s=$7Q1]Q1d!sA$Q1]Q2]Q!#XI%2stO1!s3$d!#Vg/K!#EF+!sr$3Q1dg01`9S3[!#EA,!#K8,fPQ2]g01JQS3\Q2nQ3\g030;S3]!sW/g01WDS3^!{F$VO1S3_Q2`f0!#5L$`O4i2A1!~q%AQ2_Q1KQ3^Q!sK$Q2n!sL%aQ!#F0/KQ3aO2S3b!#F0/K!#F063b!#F0$b!#F073c!sV,2fQ1!t3+a!#E~,K!#9w'3b!#@},!|^$d!#@}'a!#@}/!{\5v!#8|`!{n%2!#5&&`O2S3eO3S3fQ36Q37!{a+!#9&@!t3G5g01b4!|p-_O2!#6J6i!#5k+gO2O3S3hO3!t\2<!#:>\!#>D%!u`$i!#>D/Q3D!y9&3gO2S3jO2!#>MKK!#>M,!#:]2Q3d!x/=!#>,b!#=u$5!#=u'k!#=uFk!#=u^Q3C!#=v-Q3D!#=wE!|l%jO2!#>#U!sL$;!sL$!#=s03c!#=sd!#=h$X!#<gIZ!#<g4KO2eQ3MQ3RQ3UQ3VQ!#:=lXQ!{a+!#9zJZ!w'$!#9w/!s+$>!s+$!#9c1ZQ3a!#9c-3b!#9c&g01K0S3lQ1[!#[Q,2g031K!s4'6!#:0%!wS$@!#iv,!#:251!#:2?1!#:29gQ2[!}T$gQ1pQ1gf\Q1g!#:20pQ17Q1hQ1o!sA$Q1h!#:2&f!#:2-o!#is0!#:24oQ!#:,/!#]x,fLQ2]Q!#:$&Q!#9{/aQ3`O4!sj$!#9Z$aQ!#9J2a!#9J%m!#9J/a!#9J7m!#9J$m!#9J8nQ!#9J/n!t3'l!#9J,a!#9J+m!#9J,!tP$!#SI+l!#9J~!#9J3kO2S3pO3S3q!#9JsfQ!#8kw!u%$r!#8k0!#P4$`O2S3sQ!#8jOa!#8j?o!#8j~36Q3f!#8j't!#8jFt!#8j`i!#8j0s!#8jHa!#8jtn!#8jj!#JI'eO3S3u!#8xH!#J-%!yE$v!#9'4a!#9'|u!#9'Tv!#9'Nv!#9'2m!#9'&Q!#8~%f!#8~-2a!#8~:f!#8~ssQ2Z!}g$sQ1}Q1sf[Q1s!#8~0}Q17Q1vQ1|!sA$Q1vQ2]Q!#xR%!#8~%u!sD$!#yK-!#8~4|g01fFS3w!#8\,!#o^,fH!#9'&m!#9'3l!#Km&!#9/-lQ2`Q2mO1S3x!#970lQ3xO2S3y!#97/l!#977!#ya%z!#978zQ!#97/{!t3'y!#97,l!#97+y!#97,lO2S3{!#97'y!#97~!#973!uu$|O3S3}!#97sq!#KH,XO1S3~O2S40!#9JuxO2S41!#9J6kO2S42Q3~!#9JMl!#9J?{!#9J~36Q3q!#9J&43!#9JE43!#9J`r!#9J/42!#9JHl!vp%!#9Jnz!#9JspO3S44!#9JO!yE$5!#9J4l!#9J{44Q!{y+!#9JI45!wD$!#9JH45Q3x!#9J/y!#9J/t!$#7,2g0346!#9J:r!#9Jr20Q29Q10!s/$7Q20fZQ20!#9J/27Q17Q21Q26!sA$!s1$]!$0e&!#9J'26!$1I0!#9J326Q!#9E/!$%^,fD!#9E<y!#9E6yQ!#9=2y!#9=$46!#9=/y!#9=646f2O2Q24!#9=747Q!#9=-25!s\&23!#9=,y!#5<'46!#9=,yO2S48!#9=&23!#9=~!#9=222O2S49O3S4:!#9=s}Q!#9&v!u%%;!#9&6!x:$<!#9&Py!#9&>48!#9&~36Q3}!#9&'=!#9&F=!#9&_41!#9&0<!#9&Hy!#9&s47!#9&s|O3S4>!#9&O!yE$?!#9&4y!#9&|>!#9&T?!#9&N?!#9&146!#9&2~!#9&-5O!#9&:~!#9&o10Q29Q2@Q29fYQ29!#8y0@Q17Q2:Q2?!sA$!s1$!$6t+!$:Z'!s8,?!$A@0!#9'4?Q!$6q-!$;G-fCQ2_!s8$`Q2a!$;_,1O1S4@!#8m/23Q4@O2S4A!#8m-2!$6k74A!#8m$=!#8m8BQ!#8m/>!#8m&<!#8m+2!$6a/!tp&l!$1m023O2S4C!#8z'<!#8z~!#8z3;O2S4D!#7x3!#8wc4:!#K6,WO1S4EO2S4F!#92u;O2!#9/5!#9I$GQ4E!#9/L23!#9/?C!#9/~36Q4:!#9/'H!#9/FH!#9/`;!#9/0G!#9/G23!vp%!#9/nB!#9/r!#A3$I!#9/N!yE%J!#9/323!#9/|IQ!{v+!#9/JJ!wD$!#9/IJQ4@!#9//A!$&A1!#8g%!$P`+!#8gfO4!s$'Q!$O_'!$N3-4KeQ4Kg036!#^}$!sD'!#8$%!$Px%38Hp,1Wg01i2S4LQ1@Q!$_R&Q13Q2<O4Q2pQ1@O1S4MO3S4N!#JI,=g039SS4OQ4N!$6c$7g00VbS4!$NA$D!zx%2Q3Nf1Q2<O2O2O1Q3TQ4Op,1Wf2O2f0Q!sT/3!sT%3!sT/p,1WQ19!tT&Qg03:YQ1@Q4Q!tx'>!u/$Bf2O3!sq,!$T++!sq$S4R!#9U6SQ4Of1f8O2i2B3WIN!s?$B!#;U%!t-1Q4MO3Q!sn7g03;;Q4OQ4Mf7O2e!se$B!s\$!$cT%Q4QQ!t;':!~`$!sG$!t-2LQ1@f4f3O3!t7:!t2$!sL$3f2O3f;!sq'!sQ-3f0!tB5=!tB@!xd+f5f4O!tO@2Y!ww+f4f>!wv%>f3!wu&4Of2f>O2f0f4f3g03;WQ18!t104f3O4S4TQ4TO3!tW&4T!x'$3!s3&O2!tO$!x:+!#=]+<!#?%-!u[%LQ2qg02J[S4Ug02KGS4V!$g|$L0S4WQ1=Q2kO2Q!s<$Q!s7&iO2S4X!s4'gQ2hO1!tD%g02MkS4YO2!t%%Q4U!sa1j!sr,!sg+h!u$&!s]$!#4d%!u9%!#4h&!$B:$!s+%s!u}$O2f2!#5$&O4f1!s>&3O2O4!#;-Ag014dS4Z!#;JU!$Bn$UO2S4[Q3!$Bi,!#N3G!#6Q$[Q4DO3S4\!sa&!#@Z,!t~;3<1S4]!t/8!u=W!u2&7!u2I7g01_RS4^Q!u%-O6!u'+!tgn32!tgPQ4^Q3F!tb-O8!#?SHi2C4__x3!s4$Ci2D4__x!#ZQ$DQ!|,/!}`%3!#7F$Df2Q1Ef3Q2;!}f$2!~#+2!~#%!sE$4!sE+g03<US4_!~f%!sS&2!#7L'f4!sj$!sF'!s+2!#@k0C!s+$Df0Q13f5f@f6f1f<O6!#<M,2f!$gG'!#7x&4O3!$YZ$Q2c!#3N27f6O4!s5,2f1O4S4`!#3Z+`f5O3f0O3O!vE%<i2E3hi'!s3$Ei2F3lo!s3%FO1O4!#6Z'!#4<%f>!#7p'i2G2I!$^3$Gi2H2W!s]%!s8%!#B@%!#=b$i2I1pi2J1zn200112I01012112J12Ji2K1!$EO$Kf0p,3WIN!ux&3i2L2_!sw%Li2M2Hx!s2$M!$A~AMi2N1!sQ%Ng03=2p,1WQ4NO2ep,2MU!#QU%p,2ERp,2E!s0$Ap,2EGp,2ESp,3ERsf0O>i2O3CX'!t\$Oi2P2S!t\%Pi2Q2GR!s2$Q!$C\Bi2R2A!sR%R!sRES2GL!s2$S!sRET2C!{g%Ti2U2C5!s2$U!s^EV2C!{}%V!#BKBi2W2C!y@%W!sREX2C!$U8$X!sREY2C!$UV$Y!#CwC!uFDZ2WF!s2$Z!sR?2!sR$[2H!vR%[i2\2H!vR%\i2]2H!v2%]i2^2H!uj%^i2_2H!uJ%_i2`2H!u&%`o").
Qed.
End CTXFRAME.

(** standard return-state post of [nontrivial_free] fragments that reach [ret] *)
Definition rntf_ret_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) (st' : mstate) (a0v a1v : word) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0v a1v a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ rpres_except (rfree_fp st lo (bv_unsigned sp)) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp)
    /\ rmrep st' m'.
End CANSEC1.
