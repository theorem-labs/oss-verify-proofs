(*        (          ; "U-MODEL rows 18 / 19",             's        of         the predicate ZdRdiBlkDefU.dsk_blk
   rides in the arm budget, BudDef.dbud's per-slot fact): what each deflate API model call the ARMS run does to
   [dsk_blk], in the shapes the budget's keep lemmas read (BudApi's shapes, for BudKeepB / BudKeepC's arm lemmas).
   The rows over a plain model call are DU/Zd/ZdRdiSymLoU's last section, used as they are:
     arm 5 tune            ZdRdiSymLoU.blk_tune
     arm 6 set-dictionary  ZdRdiSymLoU.blk_setdict14        (needs dsk_rdi: the slot's Pdef)
     arm 8 set-header      ZdRdiSymLoU.blk_sethdr, blk_reset14
     arm 9 prime           ZdRdiSymLoU.blk_prime14, blk_reset14
     arm 10 deflate        ZdRdiSymLoU.blk_deflate_gm       (needs dsk_rdi and 0 <= flush)
     arm 13 reset          ZdRdiSymLoU.blk_reset14, blk_resetkeep14 (the keep-reset needs dsk_rdi)
   HERE, the three calls whose arm-side shape is not a plain model call:
     arm 4 params          [blk_params_pm]: DeflateGz.deflateParams_pm whole (its inner deflate(Z_BLOCK), then the
                           switch), under ZdCpParamsU.CPRIME_PARAMS's premises without its guard disjunct (ZdNoGuardU
                           gives `dslp_deflate_bad .. = false` from dsk_rdi);
     arm 12 copy           [blk_copy_run]: over a run of Api14.deflateCopy14_m under any hooks (as BudApi.copy_sp3);
     want_def / arm 3      [blk_init2_run], [blk_init2_14_run]: a stream deflateInit2_ returns under the DSL's hooks
                           (as BudApi.init2_sp3 / init2_14_sp3), from [sLM_blk].
   Model level, image free. No Admitted, no Axiom. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees DeflateLz Deflate
  DeflateApi2 DeflateParams DeflateGz DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Prog Api14 DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdDeflResGU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRdiDeflU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdZbTopU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdNoGuardU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRdiLf2U. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zd Require ZdRdiSymLoU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdRdiBlkDefU.
From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_BlkApi () := KReplay.lz_vm "#$RdI47Corelib7Numbers7BinNums1Z00!sD,4Init9Datatypes4list00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface5ZCall!tA?prod!sF>6option!tci<DeflateState=d!s3%_state!ulp4ZRet00I9!sxU7DslSpec7ZHooksD6zgho!w[$!v@15Logic2eq!u/i4Prog1M00C!ssf7!w,&>!w$&Init2_mC!v,gh!s,$!sqhreq_fa!sqg2G0K!xZn1K!}WA1!yog3zev00K!yRn!u,>!~C$1C!sF;3fstK!~`C1!zYW4D17b!uq';ZLogDefInit@!zZ0run!t+p9!yr%_ok!}m:x!~/:3and!};Y!tZ<3ggh!v{<3nat01!{jg:zg_sched32!}Thzg_cfg!v]9or00!yFD2!|4_:ZLiftFacts4logT!t>/!#<A52!sD=8positive!|-/!sK=!spH3!#<=<bool!#7lp6di_badK!tAA2!zrp4gden!zsA!t?ssOK!#4N<sndC!#?fr:zret_of_cs!t&t7ds_strmC!#@bn_OK!#5{pginit_ev!uvX2DU2Zd<ZdRdiBlkDefU7dsk_blkC!#3;66eq_ind!sB87f_equal!#3t75False!#7V94True!#4;3!sB/1!t@89!s{$_indK!#FV~te!#;}X!t/@9!ys$atu!zvuCset_match_available!t3t@!t3,length!t0t?set_prev!t/{:set_insert!t&t=set_lookahead!v:yblock_sta!u6v<set_str!t+yD!yS%x_chain!xN{>set_nice!zf%!t-ygood!t-zB!vD'lazy!t2m9!t2&Lz:clear_has!}tzwindow_siz!#4/g;DeflInitLib3sTI!szW!#IX=tkC56Stdlib6ZArith6BinInt1Z4to_N!u9g!#D>&7cs_init!szpdi_wrap!szo6di_wb9!syo8di_level!w4<3mul!zOt9ds_!zIy8cfg!}Z$!u&t8ds!vI&!u%wgood!t#xnic!w't9cfg!#8}$!#PR?1!yk=sub!ykuMIN_MATCH!t%t>ds_pending_buf!t-tC!t-1!|$l!u;<ou!#?/t:!t-,!t&t7ds!#6Mk!#483gz!#DFw:!t%$index!u,xmetho!u,u=ds_last_flu!#?ru!#8I$bits!t%zmask!t%yindow!}Mx!#Bzq!|I4prev!t#x!|Gx<ds_hash!v-y!t++!zBx!t++!zEx=!v8+hift!zIx!#R#~?ds!#WM~!v>%prev!#Okz!u6+!#Zj|;!#co$!wGy>!u7+!#WPyds!#Y_}>!xL'!yTzC!v<$!#XW~ateA!t3&!#VFp!yY7ategy!|qx!#Y^}=ds!#[m~?ds_dyn_ltree_fc!t/~ree_dl!t/|d!u8~!u8$d!u8{=ds_bl_!u6{!t,/!u4zl!#3,$ode!t,xd!t,}!#=x$!t-};!t-%coun!#9Tt!#EG%p!u+xheap_len!t'}ma!#Ont8ds_dep!#kwvds_lit_buf!#HUw;ds_sym_nex!#W1xsym_en!#U,xopt!yBx=!#z#%ic!t,x:!#D,&e!#T'x!#wfy9ds_bi!#__w;!t%%vali!#Y@xhigh_water!|Pyelf_bl!#Pxx!#W<%!t,w;!#IA&!t'{head!t'xB!#f%1!t2w7ds_s!zPZ!#vR/6BlkApi7sLM_blk".
Local Open Scope Z_scope.

(* ===================================================================== *)
(** ** arm 4: deflateParams as the arm calls it *)
(* ===================================================================== *)

Theorem blk_params_pm : forall (gzh : gz_header) (ds : deflate_state) (z : zstrm) (out_cap level st : Z),
  ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
  0 <= zs_total_in z < 2^64 -> 0 <= zs_total_out z < 2^64 -> -2^31 <= zs_data_type z < 2^31 ->
  0 <= out_cap < 2^31 ->
  DeflateHdrpDef.HDRP gzh ds ->
  (ds_gzhead ds <> 0 ->
     (forall l, gzh_name gzh = Some l -> In 0 l) /\ (forall l, gzh_comment gzh = Some l -> In 0 l)
     /\ (forall l, gzh_extra gzh = Some l -> Z.land (gzh_extra_len gzh) 65535 <= zlength l)) ->
  (ds_gzhead ds <> 0 -> Forall (fun b => 0 <= b < 256) (match gzh_extra gzh with Some l => l | None => [] end)) ->
  dsk_blk ds ->
  dsk_blk (fst (deflateParams_pm gzh ds (mkZCall [] out_cap z) level st)).
Proof.
  intros gzh ds z out_cap level st R4 RD TI TO DT OC HP NUL BYX (LF & SL).
  split; [exact (ZdRdiLf2U.lf2_params_pm gzh ds (mkZCall [] out_cap z) level st LF) |].
  (* the inner flush's result: dsk_rdi (RDI_DEFLATE) and r_symlo *)
  pose proof (ZdNoGuardU.rdi_deflate_bad_false gzh ds z 0 out_cap Z_BLOCK RD) as BAD.
  pose proof (ZdRdiDeflU.rdi_deflate_ok gzh ds z [] out_cap Z_BLOCK R4 RD TI TO DT (Forall_nil _)
                ltac:(reflexivity) OC ltac:(unfold Z_NO_FLUSH, Z_BLOCK, Z_TREES; lia) BAD HP NUL BYX) as RDy.
  pose proof (ZdRdiSymLoU.symlo_deflate_gm_rdi gzh ds z (mkZCall [] out_cap z) Z_BLOCK RD SL) as SLy.
  rewrite ZdDeflResGU.gm_fstG in RDy, SLy.
  unfold deflateParams_pm, deflateParams_pcore. cbv zeta.
  remember (cstrm_of_call (mkZCall [] out_cap z)) as cs eqn:Ecs.
  assert (SL0 : r_symlo (set_strm ds cs)) by exact (ZdRdiSymLoU.symlo_set_strm ds cs SL).
  assert (Z0 : ds_level (set_strm ds cs) = 0 -> ds_sym_next (set_strm ds cs) = 0)
    by exact (ZdZbTopU.sn0_rdi ds z RD).
  destruct (deflateStateCheck (set_strm ds cs)); [cbn [fst]; exact SL0 |].
  destruct (((if level =? Z_DEFAULT_COMPRESSION then 6 else level) <? 0)
            || (9 <? (if level =? Z_DEFAULT_COMPRESSION then 6 else level)) || (st <? 0) || (Z_FIXED <? st));
    [cbn [fst]; exact SL0 |].
  destruct ((negb (st =? ds_strategy (set_strm ds cs))
             || negb (cfg_func (ds_level (set_strm ds cs)) =? cfg_func (if level =? Z_DEFAULT_COMPRESSION then 6 else level)))
            && negb (ds_last_flush (set_strm ds cs) =? -2)).
  - (* the flush, then maybe the switch on its result *)
    subst cs.
    destruct (deflate_core_g gzh (set_strm ds (cstrm_of_call (mkZCall [] out_cap z))) Z_BLOCK) as [y e].
    cbn [fst] in RDy, SLy.
    destruct (e =? Z_STREAM_ERROR); [cbn [fst]; exact SLy |].
    destruct (negb (cs_avail_in (ds_strm y) =? 0)
              || negb (ds_strstart y - ds_block_start y + ds_lookahead y =? 0)); [cbn [fst]; exact SLy |].
    cbn [fst]. exact (ZdRdiSymLoU.symlo_params_switch_rdi y _ _ st RDy SLy).
  - (* no flush: the switch on the call's state *)
    cbn [fst]. exact (ZdRdiSymLoU.symlo_params_switch (set_strm ds cs) _ st Z0 SL0).
Qed.

(* ===================================================================== *)
(** ** arm 12: a copy deflateCopy returns has the source's fields *)
(* ===================================================================== *)

Lemma blk_copy_run : forall {G} (hk : zhooks G) s g a g' dd,
  Api14.deflateCopy14_m hk s g = Prog.MRet (a, g') -> fst a = Some dd -> dsk_blk s -> dsk_blk dd.
Proof.
  intros G hk s g a g' dd E Hs (LF & SL). unfold Api14.deflateCopy14_m in E. destruct (deflateStateCheck s).
  { cbn in E. injection E as <- _. discriminate Hs. }
  unfold sbind in E. apply BudApi.prog_bind_ret in E as ([r0 g1] & _ & E). cbn [fst snd] in E.
  destruct r0 as [[b0 x0]|]; [| cbn in E; injection E as <- _; discriminate Hs].
  apply BudApi.prog_bind_ret in E as ([rw g2] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rp g3] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rh g4] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rb g5] & _ & E). cbn [fst snd] in E.
  destruct rw as [[bw ?]|], rp as [[bp ?]|], rh as [[bh ?]|], rb as [[bb ?]|];
    try (cbn in E; injection E as <- _; injection Hs as <-;
         split; [apply (ZdRdiLf2U.lf2_of_lf4 s); [reflexivity | exact LF]
                | apply (ZdRdiSymLoU.symlo_of_sl4 s); [reflexivity | exact SL]]);
    unfold sbind in E;
    repeat (apply BudApi.prog_bind_ret in E as ([? ?] & _ & E); cbn [fst snd] in E);
    cbn in E; injection E as <- _; discriminate Hs.
Qed.

(* ===================================================================== *)
(** ** want_def / arm 3: a stream deflateInit2_ returns under the DSL's hooks *)
(* ===================================================================== *)

Lemma sLM_blk : forall g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method,
  dsk_blk (sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method).
Proof.
  intros. destruct (scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method)
    as (S1 & S2 & _ & S4 & _ & _ & _ & _ & _ & _ & _ & _ & S13 & _).
  split; [apply ZdRdiLf2U.lf2_bnd; [rewrite S1, S4; reflexivity | exact S2] | exact (ZdRdiSymLoU.symlo_sn0 _ S13)].
Qed.

Lemma blk_init2_run : forall t sc cf zc lvl method wb ml st a g' ds,
  deflateInit2_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> dsk_blk ds.
Proof.
  ltac2:(KReplay.run1z (kr_t_BlkApi ()) [] "#$lLp%1p%2p'2g0000S10Q10g000NS11Q10O1g000nQ!s>$!s%+g002AS12g002aS13g003CS14!sT$4dS15O2S16g0066S17Q14g007CS18g007]S19Q12Q16Q17O2S1:O1S1;g008jS1<Q17g00:Eg00;PS1=g00<[S1>O2S1?f8f7f6f5f4f3g00=bS1@f;f:f9g00>oS1Ag00?OS1BO1O4O9g00@YS1CQ1:g00AfS1D!tF%f2f1O4O2O3Q18Q13Q!u4&BFS1E!s6'Q15f3O3g00BcS1FQ14f1O2!s7$CEQ1=f=f<!tL%!tf'g00DcO;g00F:S1G!t:$6Q1GQ17!uN%FTS1H!tA$;Q!ub$Q1?!sk/g00FoS1If?f>f=g00H@S1JQ1AQ!uI$5S1KO9Q!uG$Q!uB+1f0O4O2S1LO3Q!t,&0g00H_S1Mf0O1f>!s?,!xE+InS1N!sD$=!uI$K9S1O!sL'!uw'!v&01O3S1Pg00KSS1Q!s=$O3S1Rg00L5S1Sg00MCS1Tg00Mag00NFS1Ug00NkS1VO1O1O1S1WQ1Kf0O3O2!t:%g00OPS1Xg00P0S1Y!v&,O5g00QCS1Z!u4,Xg00QcS1[!v?%Q1JO4Q!sG0Q!sB'g00S5S1\Q1JO1!sL<Q1\Q!sJ'1S1]!sOA]O1S1^!sJA^O1S1_!sJ2!vc'PQ!y^$g00STS1`f!xk0O7S1a!zR%!s\%5g00TfS1b!wL4cg00UCS1dg00V_S1eQ1a!xD$X8S1f!{>+7f0Q!yc'!tk$_O1S1gg00YHS1hQ1=!sB%f9f8O6O5O3O2!s$9i202g'pB0120O2i211r!s3$1O2Q!{O4Q!{J5!|9-Q1If@f?f>Q!{@1iO9Q!{%0Q!z|&?!z|3Q!zw&!{=$!zr%RQ1SQ1WQ1i!ys/!wc$Y!tI,O5!x$5!tY'!xD7!sB&!yZ=!sG&]!sB>^!sB>!y=BQ1`f@!vY/O7S1j!y80Q1cQ1dQ1eQ1jO1Q!xj5!t8&gQ!x]%!s5$f:f9!x]A!xW'!xR%g00Z_S1kf4O1f0!xXB!yg%!u%$Q1IfBfAf@!xX2l!xX;A!xX;@!xX6l!xX6!tI+!xX7!tY'!wW7!sB&!xX=!sG&]!sB>^!sB>!xXFB!vY/O7S1m!xX;m!xX8!t8&!xX'!s5$f<f;!xXI!xA?@!th,Q1IfCfBfA!xA2n!#:542!#:5$!xU6B!xU;A!xU,!#9{:2O3S1oQ!#9v'!x|'n!x|6!u++!x|7!u<'!w{7!sB&!x|=!sG&]!sB>^!sB>!x|;o!x|,C!w</O7S1p!x|2b!v42!y3'p!y38!tG&!y3'!s5$f=f<!y3GQ1kf8!~X%!y47!z#%!#9Z%IfEfDfC!y42q!y454!y4<D!y4;C!y4E4O3S1r!y45q!y46!u++!y47!u<'!x37!sB&!y4=!sG&]!sB>^!sB>!y4;r!y4,E!w</O7S1s!y4?4!y4,s!y48!tG&!y4'!s5$f?f>!y4A!xz6C!tf,Q1IfFfEfD!xz2t!xz55!#H[+!xz-1O1fE!xz71!y;'!xzA5O3S1u!xz5tf1!xz4!u++!xz7!u<'!wy7!sB&!xz=!sG&]!sB>^!sB>!xz;u!xz,F!w</O7S1v!xz?5!xz,v!xz31!wz-!xz'!s5$f@f?!xz?Q1kf<!#3$$!x~1!y`%!#:8%IfHfGfF!x~0!x{57f3!x{64O1fH!x{74O1fG!x{E8O3S1w!x{5If!td$!tb0f4!y64!u>+!y67!sh'!x57!sB&!y6=!sG&]!sB>^!sB>!y6;w!y6,!xA&!u6&7S1x!y6?8!y6,x!y634!vN-!y6'!xC%CfB!y6A!x9-5O1fI!x975!xR'!x9A9O3S1y!x97JfIfH!x915!x94!v'+!x97!sh'!w87!sB&!x9=!sG&]!sB>^!sB>!x9;y!x9,JfG!u6-7S1z!x9?9!x9,z!x935!vN-!x9'!s5$fDfC!x9=Q1kf@!~G+!x=$7O1fK!x=78!s?'!x=A<O3S1{!x=7MfLfK!x=18!x=4!#3[%fE!x=7!sh'!w<7!sB&!x==!sG&]!sB>^!sB>!x=;{!x=,M!w9&!u6%7S1|!x=?<!x=,|!x=38!vN-!x='!s5$fGfF!x=?!w{39O1fL!w{E=O3S1}!w{7NfMfL!w{19!w{4!um+!w{7!sh'!vz7!sB&!w{=!sG&]!sB>^!sB>!w{;}!w{,NfK!u6-7S1~!w{?=!w{,~!w{39!vN-!w{'!s5$fHfG!w{;Q1kfD!}8+!x#,;O1fN!x#E@O3S20!x#7QfPfO!x#1<!x#4!yj%JfI!x#7!sh'!v~7!sB&!x#=!sG&]!sB>^!sB>!x#:20!x#,Q!v{&!u6%7S21!x#?@!x#+21!x#3<!vN-!x#'!s5$fKfJ!x#;g00[nS22!#AV/O!tb,Q1@fRfQfP!wG+4O9!sS$8Q1;f0!#A^2JfIO4O2S23O3i221mpB0122fF!sO3Af=!sO%4f9O6!su%Q24!sM3IfH!#BV$g00\JS25!tJ$7!s+$9!sP$7f0!#l#'!s4$f0i231pi241zn2001123000120123124fAf@f@i251ai262bsi271ki284coden101122000410125201261271012810127i291e!uM$!#DT3Bf>O4O2Q23f0!uK&7f>fIO3Q!u0&6!u0-6!u006f0f1!t~8FfEfE!tfE!ta9Cf?!ta$!s=2KfJO4O2f1!tu&6fC!#;]$!s2$DfLO3Q22Q16fE!sX$!}p;0O3!{2%fL!zI-C!~S%kfNO1pB1000i2:2HspB112:!tw$5!sz=E!sz+K!sz-BfMO!#3OCGO3S26!#3O6XfWfV!#3O0C!#3O3TfS!{T%!#3O6!sh'!~N7!sB&!#3O<!sG&]!sB>^!sB>!#3O:6!#3O+XfU!u6-7S27!#3O>GO!#3O'7!#3O2C!vN-!#3O&!s5$fRfQ!#3O8!xZ&f6!wd@HO3S28!wd7YfXfW!wd1D!wd/!su8IO3S29!su7ZfYfX!su1!yk$kfP!#:C'!sy8!{i$!sv5]f\f[!sv1H!|/&!sm8MO3S2:!s8,!t=+f!#8H%fTO2S2;O3i2;1o!{w$;f7!tI'!}L+!sf'!s=%!sa&S!wq$!tJ/!sE'3!s--p-0f0g00\gS2<g00]D!#3H$;000210!s#$!#38$g00]`Q2;f0O6Q!sR$^<Q1kfUO1f0O2i2<1HpB212<!s+$:i2=2_H!sb$=i2>1N!s1$>f!sT$n200!t+&1!t50<f0O1!|{0!zm+!|{7!y#'!{z7!sB&!|{=!sG&]!sB>^!sB>!|{;8!|{,YfV!u6-7S2=!|{?H!|{,=O!|{2D!{e-!|{'!s5$fSfR!|{;!vd-!tV+!vd7!{n'!uc7!sB&!vd=!sG&]!sB>^!sB>!vd;9!vd,ZfW!u6-7S2>!vd?I!vd,>!vd3E!~T-!vd'!s5$fTfS!vd7!~j1!vh$X!t\'!vh7!~`'!ug7!sB&!vh=!sG&]!sB>^!sB>!#Iu:!#3y/LO3!vw,]!us&!uG$O7S2?!vw?L!vw,?!vw3H!#5U,!vw'!s5$fWfV!vw9!u7-^f]f\!vT:!sB&!vT=!sG&]!sB>^!sB>!z>;:!vE,^f[!vG,O7S2@!vE?M!vE,@!vE3IQ1I!tG'!vE'!s5$fXfW!vE5Q1kfT!z</[f`f_f^!vI:af`f_!vI?!sG&]!sB>^!sB>!ywHPO!yw-a!uT&!v^$O7S2A!vX?P!vX,A!vX3LQ1I!tV'!vX'!s5$f[fZ!vX7!u5-bfaf`!v6?!sG&]!sB>^!sB>!v6HQ!v6/bf_!v8,O7S2B!v6?Q!v6,B!v63MQ1I!tV'!v6'!s5$f\f[!v63Q1kfX!yf1dfcfb!v:?efdfc!v::!sB&^!sB>!v:HT!v:/e!u6&!v@$O7S2C!v:?T!v:,C!v:3PQ1I!tV'!v:'!s5$f_f^!v:5!u3-ffefd!uk:!sB&^!sB>!ukHU!uk/ffc!um,O7S2D!uk?U!uk,D!uk3QQ1I!tV'!uk'!s5$f`f_!uk1Q1kf\!x}1hfgff!uo:ifhfg!uo:!sB&!uoHX!uo/i!tk&!uu$O7S2E!uo?X!uo,E!uo3TQ1I!tV'!uo'!s5$fcfb!uo3!u1-jfifh!uM:!sB&!uMHY!uM/jfg!uO,O7S2F!uM?Y!uM,F!uM3UQ1I!tV'!uM'!s5$fdfc!uM/Q1kf`!x<1lfkfj!uQ:mflfk!uQJ\!uQ/m!tM&!uW$O7S2G!uQ?\!uQ,G!uQ3XQ1I!tV'!uQ'!s5$fgff!uQ1!u/-nfmfl!u/J]!u//nfk!u1,O7S2H!u/?]!u/,H!u/3YQ1I!tV'!u/'!s5$fhfg!u/,Q1kfd!wX1pfofn!u3J`!u3/q!t/&!u9$O7S2I!u3?`!u3,I!u33\Q1Ifqfpfo!u3,!s5$fkfj!u3/!ti>a!ti/rfo!tk,O7S2J!ti?a!ti,J!ti3]Q1Ifrfqfp!ti,!s5$flfk!ti'Q1kfh!#TM@c!tm/t!uT&!tq$O!#X<?d!tj+1`fu!tI&!s`$O!#XL3`Q1Ifuftfs!tz,!s5$fofn!tz+!#UQ;eO3!s5,!u>+!#UN'lO2S2KO3!#UI%O!uE,vfs!tg,O7O2S2L!#U_22L!sm&k!u#$25!t9,4!s1,3!s4$4f!#UW$^[g00`<g00aWg00c<g00d^g00f?g00g[g00i:g00j[g00l9g00m_g00o?g010_g012Cg013\g015=Q1>g016QS2MfxQ1JO2S2NO1Q1>Q!s8%!#?V%2S2O!s=/]O2S2P!s8/^O2S2Q!s8/_O2S2RO1g017bS2SQ!t$$2SQ!sq$2SQ!sg$2SQ!s]$2SQ!sS&8@S2Tfu!s2$9TS2Ufr!s2$:hS2VfrO1fqg01<;S2WftO1fpfsOAS2Xg01=PQ1TQ1UQ!$O0$g01=mS2YQ2XO1O2O2O1S2Zg01?Hg01@aS2[Q2ZO1!uW%\g01B;Q2[Q2\!s:']g01CT!s:$]!s:'^g01Dm!s:$^!s:%g01FGS2_O2Q!s'1g01Feg01GB!tf$V!sg%`O2Q!s'%!vA$a!tw$H]Q!s0&J=!s0'Kb!s0'MB!s0'N^!s0'P7!s0'QR!s0'Rn!s0'TI!s0$Q2Y!s8'Uh!s0'WC!s0'X!st+Z9!s0'[!sX+]2!sj&_g01^K!s='_i!s0'aG!s0'be!s0'dD!s0'ed!s0'gE!s0'h!s:+jH!s0'k!sb+m!sN+nc!s0&20!t{'21!u7%!w@$!s8%3!tb'24!uS'26!tb'27f!s0'9!s:+:!sN+<I!s0'=j!s0'?!s:+@!sN+B!sb+C!sv+EF!s0'F!tv+H<!s0'I!v_'2K6!s0'LP!s0'N0!s0'OM!s0'P!vp'2R!ux'2S!vH'2U@!s0'V!up+X!t$+YS!s0'[2!s0'\O!s0']!y#'2_!vJ+`!vf&1!w>'2bL!s0$Osi2?1d!#b7/12?01!#nI&!#52&wft!#54+O7S2bO2Q2K!#p3'4Q2bfl!#7%%!sX$x!#6r%!sZ$O7fm!#cy%!sC$yfv!sE,O7S2c!s?$kf0O1i2@2ds!tO$@g02ce!#3g%y!#4\%d!#3y'y!#4\-e!s=/]O2S2f!s8/^O2S2g!s8/!}A$h!#47%d!s-&e!s-&f!s-&g!s-&!sN$TfvO1Q2UfsO1Q2VfsO1frQ2WfuO1fqftOAQ1kQ2cO1efnf0O6!#df+!#eU0A3_H5!sC$Ai2B2H!$WZ$B!#eWBi2C3_H4!s3$C!sS+1!sS;D3_H!#:E$D!sSEE3_H!$G~$E!sSEF3_H!y9%F!sSEG3_H!s3%G!sSC!s+$=!sLCf0O1!sD-2!s/$!s'$!sf%!s+$:fMf0fIO7!sZ,!wJ%!s0,i2H1E!s1$Hi2I5CASES!sT$I!t|oi2J2E!vx%J!sREK2g!sR%K!sR%i2L1x!sW112L!tQ11!s}7!sL'2129!v/%!s+$!#ld$@!s+$!sj%5i2M2st!s2$Mi2N2ml!s2$Ni2O2wb!s2$Oi2P6method!s6$Pi2Q3lv!sO%Qi2R2zc!s2$Ri2S2cf!s2$Si2T2s!s>%Ti2U1!t2%Uo").
Qed.

Lemma blk_init2_14_run : forall t sc cf zc lvl method wb ml st a g' ds,
  Api14.deflateInit2_14_m (ZHooksD.hooksD ZHooksD.req_fa ZHooksD.G0) zc lvl method wb ml st (ZHooksD.mkG t sc cf []) = Prog.MRet (a, g') ->
  fst a = Some ds -> dsk_blk ds.
Proof. intros t sc cf zc lvl method wb ml st a g' ds. rewrite ZLogCompress.deflateInit2_14_G0. apply blk_init2_run. Qed.
