(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   RE-POINT (             ,                   ;                   ): implMDA_bind_retV comes from its placed AU home                           (Section PureV, the same statement), not from the 11-15 spine text            , which has no AU edition. So the spine branch (A_fr_V0A, A_tr_V0A, A_fr_U0p, A_nsiteS, A_spvnA,       U_frame_hdr / U_tr_U0 / U_tr_V0) is not needed. *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 2 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zi/A_uwGDm.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*        (inflate() G6 cases G / D,           ): the model side of updatewindow entered with the window UNSET, under
   zliftD.
   - zliftD_bind_pureA: zliftD of [m1 >>= k], for a k that calls no hook, is zliftD of m1 and then k's value
     (pc-inflate's zliftD_splitA plus the empty replay). g-residue's top uses it after updatewindow; here it splits
     updatewindow at its one hook call.
   - uw_unset_splitA: updatewindow with no window is [zalloc hk (2^wbits) 1], then uw_core on the fresh window (uw_kfA).
   - case G's twin: the grant's window bytes are junk in memory and zeros in the model. Memory follows uw_twinA, the
     model's fresh state with memory's bytes as its window. SEQ relates the two after the copy (uw_twin_seqA), and
     uw_out over memory's bytes is the twin's window after the copy (uw_out_twinA). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require AVfr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateState Inflate InflateIeq InflateIeqApi HarnessFacts ModelRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_updwinStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_UwB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_UwC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad ZHooksD.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_A_uwGDm () := KReplay.lz_vm "##\=I47Corelib7Numbers7BinNums1Z00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00C!t4k6ZIface3arrI9!szZ7DslSpec7ZHooksD6zghost00!vH,4Init5Logic2eq!s@49Datatypes6option!uXn4Prog3blkC!w`zs_window_blkK!uNC2C!v278eq_ind_rI!ulp1M!w0>4prod!y`u5sbind!s|s2SM!sys4sret!wvD1!tEs6zallocC!|{lh!s,$!x5uhl32K!#5A>!sD>8positive03!}+y8is_wbits!t,y;iset!~5&!t0y?!t0-_!#4K{:iarr_u8_of!x9@1!#3+<bool00C56Stdlib6ZArith6BinInt1Z3leb!xQ~size!tJ=eq!tJz:!wd%have!t/~_wnext!t/~!v^&!~yr8arr_bli!u0z9!#<?'!xg=subC!zp<negb!#7\swrap32!{m>t!{m~!y>~!t,$!{N$!uQ<addC=!tJZ4D17b4DUAU3Tr22Zi7A_uwGDm3ZLB6uw_kfA!uO\6Common3Dsl8Dsl!uF$7aef_bit!#<Nk:zg_sched32!twp9!s{$_ex!tym6zg_cfg!svl7zg_tic!#::l4Prog5mbindK!szp1M01K!#Fg@1K!#LMr1!x~kBytes3m!#BM-!u93list02!#N`k3zev00K!sup2!{-plog!#Sn=N!#?x=4to_N!uQq1!#9c;3fst!sC=sndK!#Ra:!#Jwl<HarnessFacts;uw_core_run!t0y8uw_freshK!#<Rrzhooks!#Ec>unit00K!sFA1!xkq!#L0l7!#<g%<update!#@s$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation inflate_state := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state.

(* ===================================================================== *)
(** ** zliftD and a hook-free continuation                                *)
(* ===================================================================== *)
Section ZLB.
  Context {rc : runConstT}.
  Variable dmalloc : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA (option aptrA).
  Variable dfree : aptrA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PStateA unit.
  #[local] Abbreviation ZL := (ZHooksD.zliftD dmalloc dfree (T:=zt) (H:=zobj)).

  (** zliftD reads its program only at the logging hooks *)
  Lemma zliftD_extA : forall {A} (req garb : Z -> Z -> Z) (m m' : zhooks zghost -> SM zghost A) (d : DS) RNG s Q ms,
    (forall g, m (hooksD req garb) g = m' (hooksD req garb) g) ->
    implMDA RNG (ZL req garb m' d) s Q ms -> implMDA RNG (ZL req garb m d) s Q ms.
  Proof.
    intros A req garb m m' d RNG s Q ms E H. unfold ZHooksD.zliftD in *.
    rewrite ZLiftSplitA.bindD_getD_A in *. cbv beta in *. rewrite E. exact H.
  Qed.

  (** zliftD of a program that calls no hook is its value *)
  Lemma zliftD_ret_pureA : forall {A B} (req garb : Z -> Z -> Z) (k : zhooks zghost -> SM zghost A) (a : A)
      (KD : A -> MDA B) (d : DS) RNG s Q ms,
    (forall st, k (hooksD req garb) st = Prog.MRet (a, st)) ->
    implMDA RNG (KD a d) s Q ms -> implMDA RNG (bindD (ZL req garb k) KD d) s Q ms.
  Proof.
    intros A B req garb k a KD d RNG s Q ms Hk H.
    eapply ZLiftSplitA.implMDA_bindD_fwdA with (Q1 := fun r s1 RNG1 ms1 => r = (a, d) /\ s1 = s /\ RNG1 = RNG /\ ms1 = ms).
    - apply (proj2 (ZLiftSplitA.zliftD_runA dmalloc dfree req garb k d a _ RNG s _ ms (Hk _))).
      cbn [zg_log zg_tick rev ZHooksD.replayD].
      apply AVfr_lib.implMDA_bind_retV.
      apply A_zallocA.implMDA_modify_ret. apply evtF_done.
      replace (sd_alloc_n d (d_alloc_n d)) with d by (destruct d; reflexivity). auto.
    - intros a1 d1 s1 RNG1 ms1 (E & -> & -> & ->). inversion E; subst. exact H.
  Qed.

  (** zliftD of [m1 >>= k] for a k that calls no hook: zliftD of m1, then k's value *)
  Lemma zliftD_bind_pureA : forall {A B C} (req garb : Z -> Z -> Z) (m1 : zhooks zghost -> SM zghost B)
      (k : B -> zhooks zghost -> SM zghost A) (kf : B -> A) (KD : A -> MDA C),
    (forall t sc cf b g, m1 (hooksD req garb) (mkG t sc cf []) = Prog.MRet (b, g) -> zg_sched32 g = sc /\ zg_cfg g = cf) ->
    (forall b st, k b (hooksD req garb) st = Prog.MRet (kf b, st)) ->
    forall RNG (d : DS) s Q ms,
      implMDA RNG (bindD (ZL req garb m1) (fun b => KD (kf b)) d) s Q ms ->
      implMDA RNG (bindD (ZL req garb (fun hk => sbind (m1 hk) (fun b => k b hk))) KD d) s Q ms.
  Proof.
    intros A B C req garb m1 k kf KD HM1 Hk RNG d s Q ms H.
    eapply ZLiftSplitA.implMDA_bindD_congA with (m' := bindD (ZL req garb m1) (fun b => ZL req garb (k b))) (f' := KD).
    - intros Q1 s1 RNG1 ms1 H1. eapply (ZLiftSplitA.zliftD_splitA dmalloc dfree req garb m1 k HM1); [| | exact H1].
      + intros b t sc cf l a g E. rewrite Hk in E. inversion E; subst. rewrite Hk. reflexivity.
      + intros b t sc cf l N a g. exfalso. exact (N (kf b) _ (Hk b _)).
    - intros a d1 s1 RNG1 ms1 H1. exact H1.
    - apply ZLiftSplitA.implMDA_bindD_assoc_revA.
      eapply ZLiftSplitA.implMDA_bindD_congA; [intros Q1 s1 RNG1 ms1 H1; exact H1| | exact H].
      intros b d1 s1 RNG1 ms1 H1. cbv beta.
      exact (zliftD_ret_pureA req garb (k b) (kf b) KD d1 RNG1 s1 Q ms1 (Hk b) H1).
  Qed.

  (** a counter store that keeps the table *)
  Lemma implMDA_modify_keepA : forall {B} RNG (f : DS -> DS) (b : B) (d : DS) s Q ms,
    f d = d -> implMDA RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret b d) s Q ms ->
    implMDA RNG (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f) (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret b) d) s Q ms.
  Proof.
    intros B RNG f b d s Q ms E H. unfold bindD, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify, modifyD.
    eapply (ImplAKit.implMDA_bind RNG _ _ s (fun p s' RNG' ms' => p = (tt, f d) /\ s' = s /\ RNG' = RNG /\ ms' = ms)).
    - apply ImplAKit.implMDA_ret. apply evtF_done. auto.
    - intros a s' RNG' ms' (-> & -> & -> & ->). cbn [fst snd]. rewrite E. exact H.
  Qed.

  (** the same with no outer continuation (g-residue's top, after inflate_hm's pure prefix): zliftD of [m1 >>= k], for a
      k that calls no hook, from zliftD of m1 followed by k's value *)
  Lemma zliftD_split_pureA : forall {A B} (req garb : Z -> Z -> Z) (m1 : zhooks zghost -> SM zghost B)
      (k : B -> zhooks zghost -> SM zghost A) (kf : B -> A),
    (forall t sc cf b g, m1 (hooksD req garb) (mkG t sc cf []) = Prog.MRet (b, g) -> zg_sched32 g = sc /\ zg_cfg g = cf) ->
    (forall b st, k b (hooksD req garb) st = Prog.MRet (kf b, st)) ->
    forall RNG (d : DS) s Q ms,
      implMDA RNG (bindD (ZL req garb m1) (fun b => retD (kf b)) d) s Q ms ->
      implMDA RNG (ZL req garb (fun hk => sbind (m1 hk) (fun b => k b hk)) d) s Q ms.
  Proof.
    intros A B req garb m1 k kf HM1 Hk RNG d s Q ms H.
    eapply (ZLiftSplitA.zliftD_splitA dmalloc dfree req garb m1 k HM1).
    - intros b t sc cf l a g E. rewrite Hk in E. inversion E; subst. rewrite Hk. reflexivity.
    - intros b t sc cf l N a g. exfalso. exact (N (kf b) _ (Hk b _)).
    - eapply ZLiftSplitA.implMDA_bindD_congA; [intros Q1 s1 RNG1 ms1 H1; exact H1| | exact H].
      intros b d1 s1 RNG1 ms1 H1. cbv beta.
      apply (proj2 (ZLiftSplitA.zliftD_runA dmalloc dfree req garb (k b) d1 (kf b) _ RNG1 s1 Q ms1 (Hk b _))).
      cbn [zg_log zg_tick rev ZHooksD.replayD].
      apply AVfr_lib.implMDA_bind_retV.
      apply implMDA_modify_keepA; [destruct d1; reflexivity | exact H1].
  Qed.

  (* ===================================================================== *)
  (** ** updatewindow with the window unset: the hook call, then a pure tail *)
  (* ===================================================================== *)
  (** the model's result for the hook's answer r *)
  Definition uw_kfA (s : inflate_state) (src : arr) (e copy : Z) (r : option (Prog.blk * (Z -> Z))) : option inflate_state :=
    match r with
    | None => None
    | Some (b, g) => Some (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e copy)
    end.

  Lemma uw_unset_hdA : forall (req garb : Z -> Z -> Z) s src e copy g0,
    InflateState.is_window_blk s = None ->
    Inflate.updatewindow (hooksD req garb) s src e copy g0
    = sbind (zalloc (hooksD req garb) (shl32 1 (InflateState.is_wbits s)) 1) (fun r => sret (uw_kfA s src e copy r)) g0.
  Proof.
    ltac2:(KReplay.run1z (kr_t_A_uwGDm ()) [] "##bxp%1p%2p'2g0000S10Q!s%$pB100!s+&S11Q11g000NS12g0024!sK%g003HS13g004ZS14g0054S15g005VS16O1g006hS17f4!s2$8LS18Q16O1O3g008nQ15!s5$Q!s=&!s6,4g009LS19g00:^S1:!sA$2O1Q13O2S1;O1S1<g00;>S1=Q13!sF,!s--6g00<T!sD-O2S1>f0g00=gS1?!s@-g00?<S1@Q12f7O2O3Q!s},:Q16!v6/O2S1AO1S1B!sd/^S1CQ!v+$A5S1Df8f7O2g00BES1Eg00C[S1Fg00D9S1G!sY$D^S1Hf6!te%IQ1FQ1GO1O4S1JQ1BQ!tn0!s-$A!s4'f0!td5!sB/@Q!wp$F=S1Kg00G_S1Lf:!s>$6f!t=$M!tj$IES1N!v-$JfS1OQ1E!tT'Q1Hf:O1O2O3O2O2i201pi211bi221gn2001120000120121122S1P!x6$2O1i231rn101123000210!sR$O3pB0123O5i241x!sG%4!sG'10!x'12Q!wq&KDS1QQ1>g00KdS1Rg00LAS1SQ1Q!u]%M`S1TQ1Sf0O1Q1O!uP$N=S1Ug00O^S1Vg00Q?f0!uU20!uU$2!sX$!s'$f0n010!s#$!uQ$S1WO1S1Xf5O2!wT3@!to$UQ1VQ1KQ1Wg00R`S1Y!{~%T9S1ZQ!se%[Q1Of7g00UYS1\f6Q1XO2Q1XO6O2S1]!tM&SQ1]!t^%O3Q!ue'V6S1^Q1Tg00VTS1_Q1\f5!sD$0g00WkS1`f5Q!s>$Q1Xg00XHS1a!tF&bO2O1S1cO2f5Q1c!uQ3d!sE%e!tN$O1!uVBKQ1WQ!uT$Q1[Q1bf7Q1\f6!v8%d!uA%f!sG'ZQ1f!wP$!sL&Q1eO2Q1e!sM%g!s5&SQ1g!uh,!tL7Q!s+$`g00YgS1h!s7'TQ1a!tf$fQ1_g00[FS1i!s:$!tD$!uO$O2S1jO1!t4$jO1O2!sW$j!w3&j!v'-101S1kO1S1l!sT$k!sT%UQ1k!vx$iQ1l!s{+Q1k!sa1O2O3!s81!t%3m!uR3!|1%O3S1ni252soi261s!{s%5!{s$112600!|:$5f2O6!#49&!#3u'Q!#3#5g00[cS1of7f6f5f4f0O5!}#'f2O6O3i271o!s7$7g00]@S1pg00^US1qf1!sg$_iS1rg00a@S1sf1O!s<%bPS1t!s4$!zX%QQ14Q1<g00caS1uQ1;!s%$uQ1:!td$3O2S1v!s:$QQ19Q1vO1S1w!~&$e5S1xQ1vg00fGS1y!sW%!v3$AO1S1zg00fgS1{g00h9S1|!wG$tf3O1!#5v'!zv$}Q1q!s<%sf3!tu$iJS1~g00ijS20g00k9S21!sb&!sG$lHS22!s4$3O4O4O2Q1xQ!#9P%:g00mXS23!#86124O1S25!uK%26Q1yQ!s4$Q1@Q24!s5$!sY0g00n6S27!tF+S28f8!s4+!tD%{Q!u53Q1~Q!u'$nTS29Q28f9!#4[17!z=%!uy+2Q!uB1!~=01S2:Q1v!#98>g00ocS2;!wG%f0O3S2<!#9KD!~h$Lf;Q1MO2Q1Nf0Q!#9,3;!#9,+!#8v6!{h'!#8n4g010@S2=!tb/>O4!zq$0O4!yh$!#8g%Q2;!uN,!sQ&?!#66$Q1RQ1Xf6!#7ZD!#5#,Of8Q1\f7!#7C/2@!#7C'2@!#7C0Q1^Q1T!#6y$f6!#79$Q1`f6Q1cO2!s,$!#6o12A!zw$2B!#6oY!tn%!uM$2A!tm%C!#6o+2CO1!u<-2BO2Q2B!sM%D!s5%1SQ2D!#6oGQ!#6j42C!#5c&a!t:%!uE%O2S2E!#6e$2E!#6e&2E!vU%2E!#5b12FO1S2G!sT$F!#6e&2F!t$&2G!s{+Q2F!#6ePQ1n!#6?4Q2=!y:4HO1!ye,u!|2$;Q!|;8of8!#6I$Q2<O5Q!zG/O3f!zj$]Q1<!#8+8!~B$!#4j&!s6$!#4j,2IQ1q!s<%s!s,%~Q20Q!#4[$2O1O1Q22!s/$3O4S2J!#3;$4!t;$!#6l-!#6a$x!s/$!#6G'zQ!sW%S2K!~`BQ2<Q!#C9+!}D5!ui-S2L!}53?Q1m!w<:!w&+S2M!w,0!t`7!#:N'!w,3S2NO4O3eg0117Q13g012Yf6Q!#6Z$!vE$S2Of!s4/PO3f5f4f3!xh1!v<$!s4-!#4v,6!#G9$Q2O!#D8$NQ2PQ1OQ1I!#4n$Q1{Q!wu;9Q2!|~$I!#7<2!x$+QO4O3O6!x&?!#9IEQ2OQ2P!xs$!sx$2S2RQ!wW$!v}2RQ!vQ&n0112101!|&%pB2121!tS=!#K{$148!tR$!#Og$!#5<$wQ1pQ1q!#G}$rQ1sf0!z\$1t!s/$3!z;6!{^/0!{^3S!ss+!sp$!{^00!{^'0!#=60!v?H7!sh+S2Tf9!s4+!#<]&!tH;9Q2Tf:f2f!x&+0!#<@:!zS$2i284size!s4$8i295items!s5$9Q16!tt$xQ1:g015QS2UQ13O2!u%$U!w,%6!~z%!v<&!tc5g016Qf!v&5!tN%!s+$!w@$!#<`/5!#70$V!s:'f1O5S2W!~_G!#>/I9!#>/>9!#>/@S2X!#3lG!#3i5!#=f,4!#=fQ6!#MC%!#=f-Y!#=f+Y!#=f=4!#=f+4!#=f$4!#=f5Z!{;%[!#=fY!tn%!uM$2Z!tm%\!#=f,\O1!u<-2[O2Q2[!sM%]!s5%1SQ2]!#=f[\!#=f,\O1Q!uE%O2S2^O!#=f$^!#=f'^!#=f%^!#=f2_O1S2`!sT$_!#=f'_!#=f&`!s{+Q2_!#MMQ2a!#9SB!#5Q/!{Q7o!#Lv%3!#=W6e!#5f&!#\&8!#N-3C!s7$D!#B_$S2bQ!|{,O4S2c!#ZND!{k?!#Xg+!tY1Q1>f0Q!v&:!sY$5f1!#P-6!t_8!v/+!#P%/1O6S2d!v0$7f5O1f0!#:P&g017`Q13Q2b!s^&2f1O7Q!sT$i2:2Hw!sj$:i2;2g!t^%;i2<4copy!s4$<i2=1!#6'$=i2>3src!s3$>!s+$6i2?4garb!s4$?i2@3req!s3$@o").
Qed.

  (** the split: updatewindow's run is the hook's run, then the model's result as a value *)
  Lemma uw_unset_splitA : forall {C} (req garb : Z -> Z -> Z) s src e copy (KD : option inflate_state -> MDA C)
      RNG (d : DS) st Q ms,
    InflateState.is_window_blk s = None ->
    implMDA RNG (bindD (ZL req garb (fun hk => zalloc hk (shl32 1 (InflateState.is_wbits s)) 1))
                       (fun r => KD (uw_kfA s src e copy r)) d) st Q ms ->
    implMDA RNG (bindD (ZL req garb (fun hk => Inflate.updatewindow hk s src e copy)) KD d) st Q ms.
  Proof.
    intros C req garb s src e copy KD RNG d st Q ms Hw H.
    eapply ZLiftSplitA.implMDA_bindD_congA with
      (m' := ZL req garb (fun hk => sbind (zalloc hk (shl32 1 (InflateState.is_wbits s)) 1)
                                          (fun r => (fun (r0 : option (Prog.blk * (Z -> Z))) (_ : zhooks zghost) =>
                                                       sret (uw_kfA s src e copy r0)) r hk)))
      (f' := KD).
    - intros Q1 s1 RNG1 ms1 H1. eapply zliftD_extA; [| exact H1]. intros g0. cbv beta. apply uw_unset_hdA. exact Hw.
    - intros a d1 s1 RNG1 ms1 H1. exact H1.
    - apply (zliftD_bind_pureA req garb (fun hk => zalloc hk (shl32 1 (InflateState.is_wbits s)) 1)
               (fun r _ => sret (uw_kfA s src e copy r)) (uw_kfA s src e copy) KD).
      + intros t sc cf b g E. unfold hooksD in E. cbn [zalloc] in E.
        destruct (aef_bit _ _ _); inversion E; subst; split; reflexivity.
      + intros b st0. reflexivity.
      + exact H.
  Qed.
End ZLB.

(* ===================================================================== *)
(** ** case G: memory's window is the model's with the grant's junk bytes  *)
(* ===================================================================== *)
Import InflateState.

Definition uw_winA (n : Z) (body : list byte) : arr :=
  arr_init n (fun i => bv_unsigned (nth (Z.to_nat i) body (Z_to_bv 8 0))).
(** the twin: the model's fresh state with memory's bytes for its window *)
Definition uw_twinA (s : inflate_state) (b : Prog.blk) (g : Z -> Z) (body : list byte) : inflate_state :=
  iset_window (HarnessFacts.uw_fresh s b g) (uw_winA (shl32 1 (is_wbits s)) body).

Lemma Z_to_bv8_unsignedA : forall (x : byte), Z_to_bv 8 (bv_unsigned x) = x.
Proof. intros x. apply bv_eq. rewrite Z_to_bv_unsigned. apply bv_wrap_small. apply bv_unsigned_in_range. Qed.

Lemma fbytes_winA : forall n m body, length body = Z.to_nat m ->
  InflA_UwB.fbytes (arr_get (uw_winA n body)) m = body.
Proof.
  intros n m body HL.
  apply (nth_ext _ _ (Z_to_bv 8 0) (Z_to_bv 8 0)); [rewrite InflA_UwB.fbytes_length; lia|].
  intros i Hi. rewrite InflA_UwB.fbytes_length in Hi.
  pose proof (InflA_UwB.fbytes_nth (arr_get (uw_winA n body)) m i Hi) as E.
  apply (nth_error_nth _ _ (Z_to_bv 8 0)) in E. rewrite E.
  unfold uw_winA. rewrite arr_get_init. rewrite Nat2Z.id. apply Z_to_bv8_unsignedA.
Qed.

(** before the copy, the twin is SEQX-related to the model's fresh state (whave = 0: no window byte is live) *)
Lemma uw_twin_seqxA : forall gch s b g body,
  InflateIeq.WDW s -> is_window_blk s = None ->
  InflateIeq.SEQX gch (HarnessFacts.uw_fresh s b g) (uw_twinA s b g body).
Proof.
  intros gch s b g body W Hw.
  pose proof W as (Wb & Wsane & Wh & Wn & Wd & Wsw). unfold InflateIeq.WDW in Wsw. rewrite Hw in Wsw.
  destruct Wsw as (Wz & Wl).
  unfold InflateIeq.SEQX. refine (conj eq_refl _).
  repeat (split; [solve [intros; reflexivity | reflexivity | intros; repeat split]|]).
  split.
  { intros i Hi. exfalso. change (0 <= i < is_whave s) in Hi. lia. }
  split.
  { unfold HarnessFacts.uw_fresh, InflateIeq.WDW, iset_window, iset_window_blk.
    cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window].
    unfold iarr_u8_of. rewrite arr_len_init, (InflateIeqApi.shl32_wbits23 (is_wbits s) Wb).
    refine (conj Wb (conj Wsane (conj Wh (conj Wn (conj Wd (conj eq_refl (or_introl Wz))))))). }
  intros _. reflexivity.
Qed.

(** UWK on a state is uw_core's value, at any hooks state *)
Lemma uwk_runA : forall {St : Type} src e copy (x : inflate_state) (st : St),
  InflateIeqApi.UWK src e copy (Some x) st = Prog.MRet (Some (HarnessFacts.uw_core x src e copy), st).
Proof.
  intros St src e copy x st. unfold InflateIeqApi.UWK, InflateIeqApi.UWbody, InflateIeqApi.UWnorm.
  exact (HarnessFacts.uw_core_run x src e copy st).
Qed.

(** after the copy: SEQ from the model's state to the twin's *)
Lemma uw_twin_seqA : forall s b g body src e copy,
  InflateIeq.WDW s -> is_window_blk s = None -> 0 <= copy ->
  InflateIeq.SEQ (HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g) src e copy)
                 (HarnessFacts.uw_core (uw_twinA s b g body) src e copy).
Proof.
  intros s b g body src e copy W Hw Hc.
  set (s1 := HarnessFacts.uw_fresh s b g).
  pose proof (InflateIeqApi.uw_K (St:=unit) (InflateIeq.live_check s1) s1 (uw_twinA s b g body) src e copy b
                (uw_twin_seqxA _ s b g body W Hw) Hc eq_refl tt) as R.
  rewrite !uwk_runA in R. cbn [ModelRel.mrel ModelRel.st_rel fst snd InflateIeqApi.UWR] in R.
  destruct R as ((SQ & _ & Em & Ew & Ef) & _).
  unfold InflateIeq.SEQ.
  replace (InflateIeq.live_check (HarnessFacts.uw_core s1 src e copy)) with (InflateIeq.live_check s1); [exact SQ|].
  unfold InflateIeq.live_check. rewrite Em, Ew, Ef. reflexivity.
Qed.

Lemma uw_out_bs_irrelA : forall wbits wsize whave wnext copy bs bs' dcb, 2 ^ wbits <= copy ->
  A_updwinStmt.uw_out wbits wsize whave wnext copy bs dcb = A_updwinStmt.uw_out wbits wsize whave wnext copy bs' dcb.
Proof.
  intros wbits wsize whave wnext copy bs bs' dcb H. unfold A_updwinStmt.uw_out. cbv zeta.
  rewrite (proj2 (Z.leb_le _ _) H). reflexivity.
Qed.

(** uw_out over memory's bytes (the grant's junk body, then the copied output bytes) is the twin's window after the copy.
    The body's length matters only when the copy does not cover the whole window. *)
Lemma uw_out_twinA : forall s b g body src e copy,
  InflateIeq.WDW s -> is_window_blk s = None -> 1 <= is_wbits s <= 15 -> 0 <= copy ->
  (copy < 2 ^ is_wbits s -> length body = Z.to_nat (2 ^ is_wbits s)) ->
  A_updwinStmt.uw_out (is_wbits s) (is_wsize s) (is_whave s) (is_wnext s) copy body
      (InflA_UwB.fbytes (fun i => arr_get src (e - copy + i)) copy)
  = (is_whave (HarnessFacts.uw_core (uw_twinA s b g body) src e copy),
     is_wnext (HarnessFacts.uw_core (uw_twinA s b g body) src e copy),
     InflA_UwB.fbytes (arr_get (is_window (HarnessFacts.uw_core (uw_twinA s b g body) src e copy))) (2 ^ is_wbits s)).
Proof.
  intros s b g body src e copy W Hw Hwb Hc HL.
  pose proof W as (Wb & Wsane & Wh & Wn & Wd & Wsw). unfold InflateIeq.WDW in Wsw. rewrite Hw in Wsw.
  destruct Wsw as (Wz & Wl).
  set (t := uw_twinA s b g body).
  assert (Lt : arr_len (is_window t) = 2 ^ is_wbits t).
  { change (arr_len (uw_winA (shl32 1 (is_wbits s)) body) = 2 ^ is_wbits s).
    unfold uw_winA. rewrite arr_len_init. apply InflateIeqApi.shl32_wbits23. lia. }
  pose proof (InflA_UwC.uw_out_uwc t src e copy ltac:(change (1 <= is_wbits s <= 15); lia) Lt
                ltac:(left; change (is_wsize s = 0); exact Wz) ltac:(change (is_wsize s <> 0 -> 0 <= is_wnext s <= is_wsize s); lia)
                Hc) as U.
  rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.UpdWin6.uw_core_eq t src e copy) in U.
  2: change (0 <= is_wbits s <= 23); lia.
  2: left; change (is_wsize s = 0); exact Wz.
  2: change (0 <= is_wnext s /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s)); lia.
  2: change (0 <= is_whave s /\ (is_wsize s <> 0 -> is_whave s <= is_wsize s)); lia.
  2: exact Hc.
  change (is_wbits t) with (is_wbits s) in U. change (is_wsize t) with (is_wsize s) in U.
  change (is_whave t) with (is_whave s) in U. change (is_wnext t) with (is_wnext s) in U.
  rewrite <- U.
  destruct (Z_lt_le_dec copy (2 ^ is_wbits s)) as [Small|Big].
  - change (is_window t) with (uw_winA (shl32 1 (is_wbits s)) body). rewrite fbytes_winA by exact (HL Small). reflexivity.
  - apply uw_out_bs_irrelA. exact Big.
Qed.
