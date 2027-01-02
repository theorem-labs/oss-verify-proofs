(* OP_INF_PUSH (arm 20), P / L / R.  A file of its own, after ZArmsInf5 (arms 23 / 24), so that the extra imports
   it needs (ZInfKeep / ZInfKeepH / ZArmsInf2, whose names shadow OIdef's) cannot touch arms 23 / 24.
   inflate_hm's run lemma (inflate_hm_runN): the loop keeps [iko] (ZInfKeepH.inf_loop_h_keepsO); the leave path
   (inf_leave_h_run20) asks at most the window, and only when there is none yet, so the handle either keeps its blocks
   (RSAMEh) or grows by the window (RGROWh).  P / L follow ZArmsInf3's arm 16 (want_inf_lock, zliftD_newK, then
   hd_put_sync and hstore, or hstore_growX with the window pending); R restates the R section with an inflate_hm atom
   (inflate_hm_reqsD: the window request is u32-sized whatever the state). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate InflateApi2
     InfBack.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate InflateApi2 InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLogFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogCompress. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLogDefInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import RSimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import EquivD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFactsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantI. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmGrowP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZArmsInf6 () := KReplay.lz_vm "#$mFI47Corelib4Init9Datatypes4list00!sF=prod!sF/7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees7DslSpec6DState6dstate00I8!sw^Zlib2zt!slf4zobj00C56Stdlib6ZArith6BinInt1Z2leK!v7?2!sD=8positive!sKI3C!wg;6length!wg>N00C!wgj8d_blocks!swd5RSimD3OKH!tjk3d_h!tej6Lz_req!xf<3add!sC<4of_NC:!tWZ6Common3Dsl8Dsl!uP$=DSL_ARENA_HDRC!|&dLz!tmp;DSL_BUF_MAX!wGj7REQMAXD!suj@RSDat_bind_roomR!#5E;6option!|@f8ZArmsGen4infh!ya=sub!wT\4D17b!{m+!t?$R7WOK_inf!u7m8want!syiDslMonad5bindD!svhPrimD4tget!tmm2MDI!wZ[8Zlib!wV$zmodel6ZIface5zstrm00!s~l<Inflate!#3$$i!s3%_!#<-&!#=e;bool00!#9D;4negb!sD=andb!#4-c8zt_in_ok!spd9zt_out_ok!yam3ret!#5uo8DSL_SKIP!#;/d!}H$D6stageD!v\d5SC_IN!smd6K_ZBUF!wHm;dsl_bounded!tleSC_OUT!tlm:dsl_choic!#D&>N!#C]H1!~ml8GzHeader9gz_h!s0$!#:cn6hd_g!|#^!#4l?7is!u%$!#6rr4ZRet!u|f7ZHooksD6zliftD!svmreq_fa!svl2G0!vas6zhooks!#OIe!vc,ghost00!ybl;!yb&Head:!#;O&hm!zj{var_16K!#>^rZCall01!}im;inf_flushes!#>N<unit!#3/n;hd_put_sync!#4,nstore!#;9dK_INFK!#Unh4C!xrr7zr_strm!#:KgZlibD5znote!#CV;3app!#@zjBytes1sK4!#LW%7Strings6!s-%6s!s,$02!sG45Ascii5ascii01K!#F8@!sFC2!tNC1!ufp5sdecZ!zUeWB_OF!thqu!th$!y`[4!z\$Prelim7z!#\Q$!{Us5zr_rc!s|s;zr_consum!#Dle2nl!}Cm7zreport!uhs9zr_outpu!t$t;zs_total_in!t&s<!t&+out!wod4hex8!tqs8zs_adler!urwdata_type!#[a<eqb!tHs6zs_msg!vHtMSG_NULL!#j,?1!tEl8ZApiMisc4zmsg!yTd7zt_ihdrK!#A]@!u6n!#Nl&8gzh_don!#@id9hd_lookup!#Z?gheads!ufztext!t%{ime!t%u:gzh_xflag!v1v6gzh_o!t#v=gzh_extra_len!w7zhcrc!z/eib!tw%!{leib!{loibufs!#3edib_name!sohcomm!#b$j5keep!#b#eK_RAW!#K+<or!#:fs4Z_OK!#=,sZ_STREAM_END!t'\!#g&66DSL!u#_!sz7:DSL_LIBER!#t}25Logic3and!#lx3!sA%2eq00C;!t[Z!#s|/9!y`$Inf63RZ6=!#s1&_RkO6!#@h24Znat3N2Z9is_nonneg!#<`<list01I!#O5&9micromega:ZM!s1';!s~%!u3$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eKind!t<<4kind01!t\F4K!t\L!su77EnvRing5PExpr!sI8!st13Op203!spE2K!#|IB2!v;<8B!u%&C!xd@CZ!sT$Checker_soundK!{M;1!srA=!sr0C!y:<4find!#6uc!$#t$?!$#t1!s}j>!s}%frame_eq!s|j4CL_r!xeE4I!t=i7CapLaws!#bqe!u6'APr!srj6LROOMr!#67v9killZ_Rr6!tzj3RSD!#Wan_killD!#?_j:z!su$_def!sys!$,~f!x]&tget_R!stj5!}U$!xLkeqA!#6gC!#dZ=prod!#n&e!t[%:!#4#$retgK!#?o;!t;k=cl_!}=$_mono!#;oE5!#BS[!}e0;!y|$FactsR8!$&_$!y1l=!$%#,!s{l<!$$6+!twm!#:X,!#9Xk9!yU+!#6Wv:zliftZ_Rk6!xwi!$;m%:runN_reqsN!s~i!u,,6RSAMEh!s}uGROW!s}t?!#|`+_runN!#9kg!$='%p!#g@e<zt_se!#]g&!#_Lfupdate!tgl!#Vbh9ib!tgk7ib!#}Uh!#<5&put_RC!#8i68eq_ind_!#C$j4dmap!#W/<fs!#<od!$P<%4sd_h!#T~jBytes8set_nthNI!#Vxohandle00K!s|w!#=l\4Spec4RSim4rsi!#Lr\3Lib5Nodes5nexi!#B?j2RW!uQa5Monad4mret!zN=s!#Pbk2QW!#CTp!u/$!|:j6d_live!suk7d_arena!ugj7wfield!$]%j8d_h_dmap!#AUjs!swl!#<H'6modify!yHkdsl_note!#F:p!$%c$!szl>!#F:,cp!x\k!#Zj%post!#Zj$!#B<g<!#K3+127keep!#K3f!$<R+op_inf_push!s|nz_stepD_all".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf5.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader InflateHead InflateLeave HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZInfKeepH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsInf2.
#[local] Abbreviation DS := (dstate bptr zt zobj).

(** ** OP_INF_PUSH (20): inflate_hm under the hooks.  The loop keeps [iko] (ZInfKeepH); the leave path allocates at most
    the window, and only when there is none yet *)
Lemma iko_uw_core : forall s src e c, iko (uw_core s src e c) = iko s.
Proof.
  intros s src e c. unfold uw_core. cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
Qed.
Lemma gko_gmodeW : forall s, gko s <-> gmodeW s.
Proof.
  intros s. unfold gko, wlb, gmodeW, gmode.
  rewrite !andb_true_iff, carqb_iff, orb_true_iff, andb_true_iff, Z.eqb_eq, !Z.leb_le. tauto.
Qed.

Section A20.
  Variables (t sc : Z) (cf : list Z).

  Lemma inf_leave_h_run20 : forall flush w, gko (w_s w) ->
    exists s' zr g', inf_leave_h (hooksD req_fa G0) flush w (ggh t sc cf 0 []) = Prog.MRet ((s', zr), g')
      /\ is_self_blk s' = is_self_blk (w_s w) /\ is_head s' = is_head (w_s w) /\ gko s'
      /\ ((g' = ggh t sc cf 0 [] /\ is_window_blk s' = is_window_blk (w_s w))
          \/ (is_window_blk (w_s w) = None /\ g' = ggh t sc cf 1 [gev t sc cf 0 (req_fa (shl32 1 (is_wbits (w_s w))) 1)]
              /\ is_window_blk s' = option_map fst (ggr t sc cf 0))).
  Proof.
    intros flush [s c r] Hg. cbn [w_s] in Hg |- *. unfold gko in *. unfold inf_leave_h. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
    match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
    all: match goal with |- context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
    (* no window update *)
    all: try solve [
      rewrite (ZLogFacts.sbind_run _ _ (ggh t sc cf 0 []) _ (ggh t sc cf 0 [])) by reflexivity; cbv beta iota; unfold ZIface.sret;
      eexists _, _, _; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|];
      left; split; reflexivity ].
    (* updatewindow *)
    all: unfold ZIface.sbind at 1; rewrite (updatewindow_ggh req_fa t sc cf 0 []);
         match goal with |- context [match is_window_blk ?S with Some _ => _ | None => _ end] =>
           change (is_window_blk S) with (is_window_blk s); change (is_wbits S) with (is_wbits s) end;
         destruct (is_window_blk s) as [bw|] eqn:W; cbn [Prog.mbind fst snd]; unfold ZIface.sret.
    all: first
      [ solve [
          match goal with |- context [uw_core ?S ?a ?b ?d] => pose proof (iko_uw_core S a b d) as U end;
          unfold iko in U; injection U as U1 U2 U3 U4;
          eexists _, _, _; split; [reflexivity|]; rewrite U1, U3, U4;
          split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|]; left; split; [reflexivity| rewrite U2; exact W] ]
      | destruct (ggr t sc cf 0) as [[b g]|] eqn:G; cbn [option_map fst];
        [ solve [
            match goal with |- context [uw_core ?S ?a ?b ?d] => pose proof (iko_uw_core S a b d) as U end;
            unfold iko in U; injection U as U1 U2 U3 U4;
            eexists _, _, _; split; [reflexivity|]; rewrite U1, U3, U4;
            split; [reflexivity|]; split; [reflexivity|]; split; [exact Hg|];
            right; split; [reflexivity| split; [reflexivity| rewrite U2; reflexivity]] ]
        | solve [
            eexists _, _, _; split; [reflexivity|];
            split; [reflexivity|]; split; [reflexivity|];
            split; [apply gko_gmodeW, gmodeW_MEM, gko_gmodeW; exact Hg|];
            right; split; [reflexivity| split; [reflexivity| rewrite <- W; reflexivity]] ] ] ].
  Qed.
End A20.

(** one inflate() call with the header record: the balanced answers keep the block list; the growing one names the window *)
Definition RSAMEh (st : inflate_state) (a : (inflate_state * ZRet) * gz_header) : Prop := RSAME st (fst a).
Definition RGROWh (st : inflate_state) (t : Z) (a : (inflate_state * ZRet) * gz_header) (es : list zev) : Prop :=
  RGROW st t (fst a) es.

Theorem inflate_hm_runN : forall st zc flush hd, gmodeW st ->
  run_lemmaN 1 req_fa G0 (fun hk => inflate_hm ivar_16 hk st zc flush hd) (RSAMEh st) (RGROWh st).
Proof.
  intros st zc flush hd GW t sc cf. cbv beta. change (mkG t sc cf []) with (ggh t sc cf 0 []).
  pose proof (proj2 (gko_gmodeW st) GW) as Gk.
  assert (Hc : inflateStateCheck st = false) by exact (OIdef.OI_D_inf (zc_strm zc) st GW).
  unfold inflate_hm. rewrite Hc. cbv beta iota zeta.
  set (s1 := if is_mode st =? TYPE then iset_mode st TYPEDO else st).
  assert (E1 : iko s1 = iko st) by (subst s1; destruct (is_mode st =? TYPE); [apply iko_mode; [reflexivity| exact Gk]| reflexivity]).
  assert (G1 : gko s1) by exact (gko_iko st s1 E1 Gk).
  clearbody s1.
  match goal with |- context [inf_loop_h ?iv ?fl ?x] =>
    pose proof (inf_loop_h_keepsO iv fl x G1) as [KO KG];
    destruct (inf_loop_h iv fl x) as [stop [w1 hd1]] end.
  cbn [fst snd] in KO, KG.
  assert (K1 : iko (w_s w1) = iko st) by (rewrite KO; exact E1).
  unfold iko in K1. injection K1 as A1 A2 A3 A4.
  destruct stop as [|rc]; swap 1 2.
  - (* returned from inside the loop: nothing asked *)
    unfold ZIface.sret. eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
    left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
    unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite A1, A2; reflexivity| intros _; apply gko_gmodeW; exact KG].
  - (* the leave path *)
    destruct (inf_leave_h_run20 t sc cf flush w1 KG) as (s' & zr & g' & E & Sf & Hh & Gs & CASES).
    unfold ZIface.sbind. rewrite E. cbn [Prog.mbind fst snd]. unfold ZIface.sret.
    destruct CASES as [(-> & Wb)|(Wn & -> & Wb)].
    + eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
      left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 0%nat; split; [reflexivity| lia]| constructor| cbn; lia| intros ps bs _; reflexivity]|].
      unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite Sf, Wb, A1, A2; reflexivity| intros _; apply gko_gmodeW; exact Gs].
    + unfold ggr, gev in *. destruct (gden t sc cf 0) eqn:F0; cbn [option_map fst] in Wb; cbv beta iota.
      * (* the window refused *)
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        left. split; [apply mkLogT; cbn [zg_sched32 zg_cfg zg_tick zg_log ggh]; [reflexivity| reflexivity| exists 1%nat; split; [reflexivity| lia]| repeat constructor| cbn; lia| intros ps bs _; reflexivity]|].
        unfold RSAMEh, RSAME. cbn [fst]. split; [unfold inf_blks; rewrite Sf, Wb, A1, <- A2, Wn; reflexivity| intros _; apply gko_gmodeW; exact Gs].
      * (* the window granted: one pending grant *)
        eexists _, _. split; [reflexivity|]. cbn [zg_sched32 zg_cfg fst ggh]. split; [reflexivity|]. split; [reflexivity|].
        right. cbn [zg_log zg_tick rev app length za_ids]. unfold gtk. cbn [ticks].
        split; [split; [reflexivity| split; [apply req_fa_window; exact (proj1 (proj2 (proj1 (gko_gmodeW _) KG)))| exact I]]|].
        split; [cbn; lia|]. split; [reflexivity|].
        unfold RGROWh, RGROW. cbn [fst za_ids app].
        split; [unfold inf_blks; rewrite Sf, Wb, A1, <- A2, Wn; cbn [oblk]; apply perm_swap| intros _; apply gko_gmodeW; exact Gs].
Qed.

(** the header store-back under a pending block: tget / tput keep [MPX] and the handle table *)
Lemma tget_Xh : forall X nb k (d0 d : DS), MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj) (stGv X (fun t d' => t = d_t d /\ MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. eapply resG_stGv; [apply pure_G; reflexivity|]. cbn [fst snd]. split; [reflexivity| split; [exact M| reflexivity]]. Qed.
Lemma tput_Xh : forall X nb k (d0 d : DS) t, MPX nb k d0 d ->
  dspecP (atG X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stG X (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. eapply resG_stG; [apply modify_G; destruct d; reflexivity|].
  split; [| destruct d; reflexivity].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.
Lemma hd_put_sync_Xh : forall X nb k (d0 d : DS) id h, MPX nb k d0 d ->
  dspecP (atG X d) (hd_put_sync (St:=PState) (ptr:=bptr) id h) (stG X (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d id h M. unfold hd_put_sync, hd_put. destruct (id =? 0).
  - eapply resG_stG; [apply ret_G|]. split; [exact M| reflexivity].
  - eapply (bind_stG _ _ X _ (fun d' => MPX nb k d0 d' /\ d_h d' = d_h d)).
    { eapply bind_stGv; [apply (tget_Xh X nb k d0 d M)|]. intros t d1 (_ & M1 & E1). eapply stG_weaken; [apply (tput_Xh X nb k d0 d1 _ M1)|].
      intros d2 (M2 & E2). split; [exact M2| rewrite E2; exact E1]. }
    intros [] d3 (M3 & E3).
    eapply bind_stGv; [apply (tget_Xh X nb k d0 d3 M3)|]. intros t d4 (_ & M4 & E4). eapply stG_weaken; [apply (tput_Xh X nb k d0 d4 _ M4)|].
    intros d5 (M5 & E5). split; [exact M5| rewrite E5, E4; exact E3].
Qed.

Theorem arm20_P : armPZ 20%N.
Proof.
  intros d0 X D L HR. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  apply (armG_specP X 16 d0 _ D L P); [cbv; discriminate|].
  apply armG_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
  hsteps.
  cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
  intros d M E.
  lazymatch goal with |- dspecP _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _) _ =>
    eapply (zliftD_newK _ _ X _ 1 d0 d req_fa G0 (RSAMEh st) (RGROWh st));
      [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflate_hm_runN; exact HOI| |] end.
  - intros [[st' zr] hd'] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
    apply (proj2 (MPX_nil _ _ _)) in M2.
    eapply bind_stG; [apply (hd_put_sync_Xh X [] _ d0 d2 _ _ M2)|]. intros [] d3 (M3 & E3). apply MPX_nil in M3.
    lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armGH X (0 + 2 + 1) d0 H m Q) by exact (G dd M3 (eq_trans E3 (eq_trans Eh E))) end.
    eapply (armGH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
    asteps.
  - intros [[st' zr] hd'] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
    eapply bind_stG; [apply hd_put_sync_Xh; exact M2|]. intros [] d3 (M3 & E3).
    eapply bind_stG.
    { lazymatch type of Hp with _ = Some ?o =>
        eapply (hstore_growX X (za_ids es) _ d0 d3 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
          [exact M3| lia| exact Hs| rewrite E3, Eh, E; exact Hp| rewrite E3, Eh, E; exact Hk| rewrite E3, Eh, E; exact Hn
          | cbn [obj_blks]; exact HPB| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64] end. }
    intros [] d4 M4.
    lazymatch goal with |- dspecP (atG X ?dd) ?m ?Q => enough (G : armG X (0 + 2 + 1) d0 m Q) by exact (G dd M4) end.
    asteps.
Qed.

Lemma tget_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS), MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj) (stQv X (fun t d' => t = d_t d /\ MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof. intros X nb k d0 d M. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. eapply resQ_stQv; [apply pure_Q; reflexivity|]. cbn [fst snd]. split; [reflexivity| split; [exact M| reflexivity]]. Qed.
Lemma tput_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS) t, MPXL nb k d0 d ->
  dspecL (atQ X d) (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t) (stQ X (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d t (D & L & F). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. eapply resQ_stQ; [apply modify_Q; destruct d; reflexivity|].
  split; [| destruct d; reflexivity].
  split; [| split].
  - destruct D as [W LV A H00 HBY HID]. destruct W. constructor; [constructor| | | | |]; cbn in *; assumption.
  - eapply LIX_vm; [exact L| destruct d; reflexivity| destruct d; reflexivity].
  - destruct F; destruct d; constructor; cbn in *; try assumption.
Qed.
Lemma hd_put_sync_XLh : forall (X : list (bptr * Z)) nb k (d0 d : DS) id h, MPXL nb k d0 d ->
  dspecL (atQ X d) (hd_put_sync (St:=PState) (ptr:=bptr) id h) (stQ X (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
Proof.
  intros X nb k d0 d id h M. unfold hd_put_sync, hd_put. destruct (id =? 0).
  - eapply resQ_stQ; [apply ret_Q|]. split; [exact M| reflexivity].
  - eapply (bind_stQ _ _ X _ (fun d' => MPXL nb k d0 d' /\ d_h d' = d_h d)).
    { eapply bind_stQv; [apply (tget_XLh X nb k d0 d M)|]. intros t d1 (_ & M1 & E1). eapply stQ_weaken; [apply (tput_XLh X nb k d0 d1 _ M1)|].
      intros d2 (M2 & E2). split; [exact M2| rewrite E2; exact E1]. }
    intros [] d3 (M3 & E3).
    eapply bind_stQv; [apply (tget_XLh X nb k d0 d3 M3)|]. intros t d4 (_ & M4 & E4). eapply stQ_weaken; [apply (tput_XLh X nb k d0 d4 _ M4)|].
    intros d5 (M5 & E5). split; [exact M5| rewrite E5, E4; exact E3].
Qed.

Theorem arm20_L : armLZ 20%N.
Proof.
  intros d0 X D L HR HX. pose proof HR as (P & HT & HO). unfold z_stepD_allP. cbn [z_stepD_all].
  unfold op_inf_push, note_counters, note_msg, report_ihdr.
  apply (armQ_specL X 16 d0 _ D L P HX); [cbv; discriminate|].
  apply armQ_want_inf_lock; [lia| cbv; discriminate| exact HR|]. intros w H Hw.
  lhsteps.
  cbn -[OI_D] in Hw. destruct Hw as (Hs & Hp & Hk & Hn & Hn64 & HOI).
  intros d M E.
  lazymatch goal with |- dspecL _ (bindD (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _) _ =>
    eapply (zliftD_newKL _ _ X _ 1 d0 d req_fa G0 (RSAMEh st) (RGROWh st));
      [exact M| lia| lia| unfold ARM_TICKS_MAX; lia| exact HT| apply inflate_hm_runN; exact HOI| |] end.
  - intros [[st' zr] hd'] d2 [HB HG] M2 Eh Et. cbn [fst] in HB, HG. cbv beta iota.
    apply (proj2 (MPXL_nil _ _ _)) in M2.
    eapply bind_stQ; [apply (hd_put_sync_XLh X [] _ d0 d2 _ _ M2)|]. intros [] d3 (M3 & E3). apply MPXL_nil in M3.
    lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQH X (0 + 2 + 1) d0 H m Q) by exact (G dd M3 (eq_trans E3 (eq_trans Eh E))) end.
    eapply (armQH_hstore _ X _ d0 H); [exact Hs| exact Hp| exact Hk| exact Hn| cbn [obj_blks]; rewrite HB; reflexivity| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64|].
    lsteps.
  - intros [[st' zr] hd'] d2 es [HPB HG] M2 Eh Et. cbn [fst] in HPB, HG. cbv beta iota.
    eapply bind_stQ; [apply hd_put_sync_XLh; exact M2|]. intros [] d3 (M3 & E3).
    eapply bind_stQ.
    { lazymatch type of Hp with _ = Some ?o =>
        eapply (hstore_growXL X (za_ids es) _ d0 d3 _ K_INF o (ZO_inf (zr_strm zr) st') _ _);
          [exact M3| lia| exact Hs| rewrite E3, Eh, E; exact Hp| rewrite E3, Eh, E; exact Hk| rewrite E3, Eh, E; exact Hn
          | cbn [obj_blks]; exact HPB| reflexivity| exact (HG HOI)| cbv; split; discriminate| exact Hn64] end. }
    intros [] d4 M4.
    lazymatch goal with |- dspecL (atQ X ?dd) ?m ?Q => enough (G : armQ X (0 + 2 + 1) d0 m Q) by exact (G dd M4) end.
    lsteps.
Qed.

(** the lockstep pass: inflate() asks at most the window, and that request is u32-sized whatever the state *)
Lemma inf_leave_h_log : forall flush w t sc cf, exists a g',
  inf_leave_h (hooksD req_fa G0) flush w (ggh t sc cf 0 []) = Prog.MRet (a, g') /\ Forall req_ok (zg_log g').
Proof.
  intros flush [s c r] t sc cf. unfold inf_leave_h. rewrite RESTORE_eq. cbn [w_s w_c w_r]. cbv zeta.
  match goal with |- context [match (if ?b then _ else _) with pair _ _ => _ end] => destruct b end; cbv beta iota.
  all: match goal with |- context [if ?b then updatewindow _ _ _ _ _ else _] => destruct b end.
  all: try solve [
    rewrite (ZLogFacts.sbind_run _ _ (ggh t sc cf 0 []) _ (ggh t sc cf 0 [])) by reflexivity; cbv beta iota; unfold ZIface.sret;
    eexists _, _; split; [reflexivity| constructor] ].
  all: unfold ZIface.sbind at 1; rewrite (updatewindow_ggh req_fa t sc cf 0 []);
       match goal with |- context [match is_window_blk ?S with Some _ => _ | None => _ end] => destruct (is_window_blk S) end;
       cbn [Prog.mbind fst snd]; unfold ZIface.sret.
  all: try solve [eexists _, _; split; [reflexivity| constructor]].
  all: unfold ggr, gev; destruct (gden t sc cf 0); cbv beta iota.
  all: solve [
       eexists _, _; split; [reflexivity|]; cbn [zg_log ggh];
       apply Forall_cons; [cbn [req_ok]; first [exact I| apply req_fa_window_D]| apply Forall_nil] ].
Qed.

Theorem inflate_hm_reqsD : forall st zc flush hd t sc cf a g',
  inflate_hm ivar_16 (hooksD req_fa G0) st zc flush hd (mkG t sc cf []) = Prog.MRet (a, g') -> Forall req_ok (zg_log g').
Proof.
  intros st zc flush hd t sc cf a g'. change (mkG t sc cf []) with (ggh t sc cf 0 []). unfold inflate_hm.
  destruct (inflateStateCheck st); cbv beta iota zeta.
  { unfold ZIface.sret. intros E. injection E as _ <-. constructor. }
  match goal with |- context [inf_loop_h ?iv ?fl ?x] => destruct (inf_loop_h iv fl x) as [stop [w1 hd1]] end.
  destruct stop as [|rc].
  - destruct (inf_leave_h_log flush w1 t sc cf) as (a2 & g2 & E2 & F2).
    unfold ZIface.sbind. rewrite E2. cbn [Prog.mbind fst snd]. unfold ZIface.sret. intros E. injection E as _ <-. exact F2.
  - unfold ZIface.sret. intros E. injection E as _ <-. constructor.
Qed.

(* ===================================================================== *)
(** ** R (generic in the two instances; ZArmsInf5's and ZArmsR's sections are local, so restated here) *)
(* ===================================================================== *)
Section RZ6.
Context {S1 S2 P1 P2 : Type}.
Variables (step1 step2 : node -> Model -> resp -> Model -> list event -> Prop).
Variables (Phi1 Phi2 : node -> Model -> Prop).
Hypothesis sub1 : forall n mo r mo' e, ~ nf_node n -> step1 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same1 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step1 n mo r mo e.
Hypothesis io1 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step1 n mo r mo' e.
Hypothesis sub2 : forall n mo r mo' e, ~ nf_node n -> step2 n mo r mo' e -> nstep n mo r mo' e.
Hypothesis same2 : forall n mo r e, ~ nf_node n -> nstep n mo r mo e -> step2 n mo r mo e.
Hypothesis io2 : forall n mo r mo' e, io_node n -> nstep n mo r mo' e -> step2 n mo r mo' e.
Variables (get1 : S1 -> stdout_st) (set1 : stdout_st -> S1 -> S1).
Variables (get2 : S2 -> stdout_st) (set2 : stdout_st -> S2 -> S2).
Variables (malloc1 : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 (option P1)) (malloc2 : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 (option P2)).
Variables (free1 : P1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S1 unit) (free2 : P2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M S2 unit).
Variable RX : list (P1 * P2 * Z) -> rel S1 S2.
Hypothesis HXget : forall X s1 mo1 s2 mo2, RX X s1 mo1 s2 mo2 -> get1 s1 = get2 s2.
Hypothesis HXset : forall X s1 mo1 s2 mo2 v, RX X s1 mo1 s2 mo2 -> RX X (set1 v s1) mo1 (set2 v s2) mo2.
Hypothesis HXperm : forall X Y s1 mo1 s2 mo2, Permutation.Permutation X Y -> RX X s1 mo1 s2 mo2 -> RX Y s1 mo1 s2 mo2.
(** J3 (e): RSimD's capacity laws, one record (RSimD.CapLaws; True at U / P) *)
Context {RXcap : list (P1 * P2 * Z) -> Z -> Prop}.
Context {CAP : Z -> list (P1 * P2 * Z) -> list (N * (P1 * P2 * Z)) -> list (P1 * P2 * Z) -> Prop}.
Context {LROOM : nat -> Z -> Prop}.
Hypothesis HM : forall X n, 0 <= n <= REQMAXD -> RXcap X n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX X) (malloc1 n) (malloc2 n) (QM RX X n).
Variable CL : CapLaws RXcap CAP LROOM.
Hypothesis HF : forall X p q n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.RSim.rsim step1 step2 nexit nexit Phi1 Phi2 (RX ((p, q, n) :: X)) (free1 p) (free2 q) (fun _ _ => RX X).

#[local] Abbreviation RSDr k := (RSimD.RSD (CAP:=CAPr (CAP:=CAP) (LROOM:=LROOM) k) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation RSDatZ := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat (CAP:=CAP) (T:=zt) (H:=zobj) step1 step2 Phi1 Phi2 RX).
#[local] Abbreviation KILL1 := (z_killD (zkillD_def malloc1 free1) (zkillD_inf malloc1 free1)).
#[local] Abbreviation KILL2 := (z_killD (zkillD_def malloc2 free2) (zkillD_inf malloc2 free2)).
#[local] Abbreviation ARMkO k K := (forall E (w : dstate (P1 * P2) zt zobj) kk, K <= kk -> LROOM (length (d_blocks w)) kk ->
  OKH (d_h w) -> RSDatZ E w (z_stepD_all malloc1 free1 get1 set1 k) (z_stepD_all malloc2 free2 get2 set2 k)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (kk - K))).

Lemma killZ_Rr6 k : 0 <= k -> forall kind p n, RSDr k (KILL1 kind p n) (KILL2 kind p n).
Proof. intros Hk. exact (killD_RG step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm (CL_r CL k Hk) HF). Qed.
Lemma zliftZ_Rk6 {A} K (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) :
  log_reqsN K req garb m -> forall E (w : dstate (P1 * P2) zt zobj) k, 0 <= K <= k -> LROOM (length (d_blocks w)) k ->
  RSDatZ E w (ZHooksD.zliftD malloc1 free1 req garb m) (ZHooksD.zliftD malloc2 free2 req garb m)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - K)).
Proof. exact (zliftD_Rk step1 step2 Phi1 Phi2 malloc1 malloc2 free1 free2 RX HXperm HM CL HF K req garb m). Qed.

Ltac atomZ6 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hput _ _ _ _ _) _ => eapply dsl_hput_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hdrop _ _ _) _ => eapply dsl_hdrop_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hclear _ _) _ => eapply dsl_hclear_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (stageD _ _) (stageD _ _) _ => eapply stageD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (keepD _ _ _ _) (keepD _ _ _ _) _ => eapply keepD_R; hyps
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_get _) (hd_get _) _ => unfold hd_get; grchain_with atomZ6
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hd_put_sync _ _) (hd_put_sync _ _) _ => unfold hd_put_sync, hd_put; grchain_with atomZ6
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (hstore _ _ _ _) (hstore _ _ _ _) _ => unfold hstore; gropen
  | |- _ => gratom_prim
  end.
Ltac fsetupZ6 k := pose proof (CL_r CL k ltac:(lia)) as CLr; pose proof (killZ_Rr6 k ltac:(lia)) as HK.
Lemma want_inf_RkO6 : forall E (w : dstate (P1 * P2) zt zobj) k, 1 <= k -> LROOM (length (d_blocks w)) k -> OKH (d_h w) ->
  RSDatZ E w (want_inf malloc1 free1 get1 set1) (want_inf malloc2 free2 get2 set2)
    (fun w' a1 a2 => a1 = a2 /\ LROOM (length (d_blocks w')) (k - 1) /\ WOK_inf a1).
Proof. intros. eapply want_inf_RkO; eassumption. Qed.
Ltac atompRW6 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ ?w (want_inf _ _ _ _) (want_inf _ _ _ _) _ =>
      let k := gproom_k in lazymatch goal with HO : OKH (d_h w) |- _ => eapply (want_inf_RkO6 _ _ k); [lia| eassumption| exact HO] end
  end.
(** inflate's lazy window: the stream's OI_D (want_inf's answer) bounds it (inflate_hm_runN: 1 grant) *)
Ltac atomZp6 :=
  idtac;
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => if ?b then _ else _)) _ _ => destruct b; atomZp6
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.RSimD.RSDat _ _ _ _ _ _ _ (ZHooksD.zliftD _ _ _ _ (fun hk => inflate_hm _ hk ?st ?zc ?fl ?hd)) _ _ =>
      let k := gproom_k in
      lazymatch goal with HOI : WOK_inf (Some (_, _, _, st)) |- _ =>
        eapply (zliftZ_Rk6 1 _ _ _ (runN_reqsN _ _ _ _ _ _ (inflate_hm_runN st zc fl hd HOI)) _ _ k); [lia| eassumption] end
  end.

(**                           SPEED EDIT (no statement changed): RSimD's gpchainR / gpleafR with a DEPTH budget [n] (a nat
    literal), word for word otherwise, so one long room-chain walk can be split over several sentences (each sentence walks [n]
    levels; leftover goals are RSDat or leaf goals, which the next [gpleafRf] / RSimD.gpleafR continues exactly where the
    unbounded walk would). 74% of the walk is its per-step [autorewrite with rdmap] (Ltac profile,           round pr1). *)
Local Ltac gpchainRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta; autorewrite with rdmap;
  lazymatch goal with
  | |- RSDat _ _ _ _ _ _ _ (bindD getD _) (bindD getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind getD _) (bind getD _) _ => apply RSDat_getD_bind; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bindD _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (bind _ _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (if _ then _ else _) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bind (match _ with _ => _ end) _) _ _ => apply RSDat_bind_cps; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (bindD _ _) (bindD _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (bind _ _) (bind _ _) _ =>
      tryif (eapply RSDat_bind_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpchainRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_bind_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpchainRf m atompR leafR atomp fsetup fatom])
  | |- RSDat _ _ _ _ _ _ _ (if ?b then _ else _) (if ?b then _ else _) _ => gpdestr b; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (match ?x with _ => _ end) (match ?x with _ => _ end) _ => gpdestr x; gpchainRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (ret _) (ret _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ (retD _) (retD _) _ => apply RSDat_retg; gpleafRf m atompR leafR atomp fsetup fatom
  | |- RSDat _ _ _ _ _ _ _ _ _ _ =>
      tryif (eapply RSDat_post_roomR; [atompR|])
      then (intros ?w ?a ?HR ?HRa; gpleafRf m atompR leafR atomp fsetup fatom)
      else (eapply RSDat_post_room; [gpatom atomp fsetup fatom| intros ?w ?a ?HR; gpleafRf m atompR leafR atomp fsetup fatom])
  end
  end
with gpleafRf n atompR leafR atomp fsetup fatom :=
  lazymatch n with
  | O => idtac
  | S ?m =>
  cbv beta;
  lazymatch goal with
  | CLh : CapLaws _ _ ?L |- _ = _ /\ (?L (length (d_blocks _)) _ /\ _) => split; [reflexivity| split; [gproom| leafR]]
  | CLh : CapLaws _ _ ?L |- _ = _ /\ ?L (length (d_blocks _)) _ => split; [reflexivity| gproom]
  | |- _ = _ /\ _ => split; [reflexivity| gpchainRf m atompR leafR atomp fsetup fatom]
  | CLh : CapLaws _ _ ?L |- ?L (length (d_blocks _)) _ => gproom
  | |- eqA _ _ _ => reflexivity
  | |- _ => gpchainRf m atompR leafR atomp fsetup fatom
  end
  end.

(** arm 20 (inf_push), by the value-fact route (                       ) *)
Theorem arm20_RkO : ARMkO 20%N 2.
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_ZArmsInf6 ()) [] "#3[Zp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000PS11Q11p,2P!s'$2O2S12g0010S13O2S14O1S15g001NS16Q!sC$2_S17g003eS18O3S19Q13g004mS1:g005IS1;g005gS1<g006LS1=O1O1S1>f0O2S1?p,5LROOMg0071S1@Q11g007QS1AQ14O2S1Bg007oS1CQ12Q17Q18f2O!s@$Df1O2g009@g00:KS1E!sI,3O4O1g00;WQ!tY$<eg00=BS1Fg00=`S1Gg00?;S1H!t^%IQ!s@$@?S1JQ!s;'K!t,$AX!s,$Bgp,2S1p,2S2!vF,p,5step1!s-&2p,4Phi1!s,%2p,2RXp,3CAP!u_'!tn%g00D?S1Lg00DaS1MO1Q13!v[%F0S1Nf4Q1;Q!vK$2g00FMS1Of6f5g00GbS1P!tY'P1p,7malloc1p,5free1p,4get1p,4set1O6S1QQ!sX%2!u%&!sX&2!sX&2!sX%2!sX%2O6S1RQ1LQ1M!va$I5S1S!t?,!u7%!s+$3g00JES1T!sD3O4S1U!s1$LQ1Mg00KTS1V!sj53O5S1Wf1Q1!s%+AQ!z-%Xg00LaS1YO2S1Zg00N9S1[Q1Wf0!sN$XQ1YQ!sb+A!v]$Wf1g00O_S1\Q1Wg00P?S1]g00P]S1^g00Q;S1_f7!uM$RES1`f7O1O2O1S1ag00SPS1b!tt6g00T^S1cO6S1dQ!v'70Q13!x2$g00V4S1e!sI,g00WCS1fg00XJS1gO4S1h!sX,!ss6A!sn%YRS1i!sD5Hg00ZhS1jO6S1k!sT$!sj=\0S1l!sD3g00]ES1mg00]cQ1<Q!}K'nO1S1oO5S1p!s~9g00^HS1q!t'%_fS1r!u_0a7S1s!vr$3Q1q!tg8!wv%[g00bUS1tO2S1uQ1qO2S1v!s}%clS1w!s_3!{M5Q1vg00e<S1xg00fLS1yg00gXS1zg00i1S1{!xV$jCS1|g00kcS1}Q1{f0f9g00mAS1~f4Q1Ff3O1f7O3S20g00nYS21f2O1f1O7i202hkpB0120S22O:Q1v!u6$u!uU$!zJ'[Q1t!zJ&!vQ7ooS2!~;%10OS24!sI/sf=O1f2O4Q23!vN7!s_'1eS25!sD,f;g0136S26g014=S27g015ES28f1!sv$2S29f:O6!s}B6]S2:!sD,!#3A0g017mS2;!sQ%8JS2<g019YS2=g01::S2>g01:YS2?g01;9S2@Q2@Q2?!s+'?Q2@O8S2AQ2=Q2>!s=-!sI4B!sI4@!sI3C!sI'?!s%1@!sI,D!sl-@!si1!sI'E!sl-!tz2!sI'F!t71!sl7G!t74!uH4H!tZ7!sO+!sI$I!uH4!t72!v31!uH2!sF-!s`2!t1+g01;YS2JO2S2KO2!s$81S2LQ!xS'<:S2Mg01=MS2Nf;O1O1!sB%Q2<!t;$!u%%C!uR1!u22!uR$O!sI$!vi%!vL%HQ!tR21S2P!t+'MQ21f8O1O1S2Q!tA7!yZ%B!sj$S2RO2S2S!sj%T!u4+>TS2Ug01?gS2VQ13f:O2S2W!u:9!xN2!u41X!vx1!sI7Y!sI$E!uK/1S2Z!t9'UQ1Ff9!uG%[!tN:!xE/!yv1\!sI$X!t'&S2]!t+%^!vM+g01A4S2_f2!t1%`!t17O!u<1?!u<6a!sI$!x>5!t`4b!w@&c!ud/d!ud-NQ2Wg01BJS2e!td$2O1g01CfS2fO3!s$5S2g!s,%hO5!#4TADjS2i!#4T:!ui'!y7+!uF+D!wh'!zG5J!zG0!uD&jQ2_f3!u+$F<S2kf3O1O7!tj?Q!#6;<!wV7!s+%bQ!zx$!tC&l!va+g01GVS2mQ28f4O1!}2;b!xC-!~M/!wr-n!ui'!ws0o!t8/I2S2p!t8BY!t8'@!yU<q!sI$!y~%!ya%\!~D6r!}X+JOS2sg01KUS2t!tMBq!ue4!|82?!#5Z+E!tP'!zb$u!tM1v!|D/LnS2w!tH0!z\4S2x!zQAQ1\Q!#FM523O5S2yg01NKS2zg01NhS2{Q28f5!}\%|g01P?S2}O2S2~!yTX!#8<1!wU030!sI$G!sO-?!w~831!sx-!|A%n!s2-a!|/$S3!x5/!vn+!vO$S33O5S34Q!}NE!u3-!tn/31!}<11S35g01QXS36g01R6S37Q2|O1S38O7n010!s#$20101!wbA!#Kr723Q!#KX%\Q2yQ!wd$SMS39f0O1Q36O2S3:Q!#It523g01TVS3;O6S3<!tF:2!~iVJ!un'=!sG1!#>w$!{d%\!vC,1S3>!|5=!x,+u!vp/?!{`/U6S3@g01VQS3Ag01W\S3B!uu%!u|$O2S3C!#3|@!~A%!#A,1!#8v/3D!#3|03E!tQ/XfS3FQ!t4CAQ!yB&!uB0G!#4m-ZAS3H!so=3!#8I$C!#4:+1S3I!tX/[\S3J!tX>!vn%G!sg0K!sg/]9S3L!tPD!#5p'R!uA/M!uA/^RS3N!tX>!x}%XQ2]!sg,O!tX/`2S3P!sg+!#<Z7!#54/3Q!#54>23Q1L!#QU'2yg01aMS3Rg01bWS3Sg01cbS3Tf1!yO%1!#SG%3U!~jQ!{M3!#=F'a!v]-b!sD-Y!#=L6!v0+VQ36f0O7S3WQ3<i211xi222bsn10112100021112200!urPdlS3XQ3SQ3Tf2!uh%2!|9%YO1S3Z!ukjB!uY'!{_$!#6w8S3[!u[+\Q3<!uP:!u72f5S3]!u7&3!u7%3!u7%^O1S3_!u7j!#GW$nQ!#84'30!wv;1S3`!u?+a!u?8pB0000O8!s-3!#8U,001i231tpB0123S3bO8S3cQ!#Dw@g>S3d!ue/!#VS2g01hLS3eQ2kf7O1!#SF%!#[Z6Q1\!sz%iSS3fQ2zQ2_f8O1g01j0S3gO2!s:0kES3hO2O2g01lbS3ig01n6S3j!uI00S3kO6!ut;!s-9S3l!s95mO8i241pi253st'i262zrn2001124000121125126i271ri283hd'!sF&7!sF'4128!v}$7O8i292hd!s4$9O8i2:2fl!s4$:O8i2;2oc!s4$;O8i2<3inb!s5$<O8S3n!w|3=2p0i2>4sloti2?2hn!tH&=!tH'>12?i2@1z!u%3=12@i2A1ii2B2st!sE&A!u$-BS3oQ1di2C1w!yo%C!yo'A!yo$123!vF$12CS3p!#cn&!yL&!#dP$!#>u+13Q!#cd$!s?/O4S3q!s1$LQ1M!#D8%!s`13O5S3r!#b{%ZQ1[Q3r!#c?-!sB+AQ13!s4&\Q3rQ1a!z,&!sv2Q1cO6S3s!tv8!#b\'Q!#bW$!sD'fQ1gO4S3t!#bM1!sd1!#dj$i!s?5HQ1jO6S3u!#aC+!s`7l!s?5oO5S3v!s];q!s]$r!s?/!#ak3!sX1v!sX$w!s?3!#i@4!sQ$xQ1yQ!#`<3!wG+[Q1t!w9&!t95!#O=%4!tk1!#`23!sZ75!s?,f;Q26Q!#_h2!s[7:!s?,!#kL0Q!#Rv0!sb7i!sb=!#R%&Q!#Q|4!tTRx!tTB!#Ly'!sB2O5S3wQ!#LS'!t'8!#Jc$x!u@?35Q36Q!#Iy>!tb7!~&823Q!}m&\Q3wQ!#Ie'!sg3!#I`$y!t,:2!vM@!#B:0!sb6!#=5,3wQ!#Ak'!ss9!#@c+zQ3y!#@X>!t8EZ!t8@!#?@+{!t8=!sw1_!sw@!#=x+|!sw8!#=xH!#=s&}O8S3~!xb@!#=n$!t['!~v4!#=i7!y813Q!#<kU4!s961O8!#<Y6!#<M>!#<G&!#<A&!#<;&!#<4'42!v81!#;x6!#;s6!#;h743Q3s!#;cC44Q19Q!#z5%1oNS45g01oiS46Q13f1f0O3S47!#zw+DQ1Nf7Q1>!#Co$i2D2a2!ss$Di2E2a!x=%Ei2F2w'!s2$FS48g020Cf6f5f4g021eS49Q!#|r+4:Q1:Q36Q1KO2S4;Q49Q1G!sD+<!sD'IO2S4=!ty$22HS4>g022hS4?O1Q10Q4?O1g023T!u0$O2S4@g0242S4A!{8$g024PS4Bg0254S4C!s;'5_S4D!|_%g026>S4Eg026^S4FQ!sL&Q!sG'Q!sB$7BS4G!tV%7mS4H!v_$>O2S4Ig028PS4Jg029!#?A$=O2S4KO4Q3;O7S4Lg029ZS4MQ2!t#$!t28Q!t,$Q!t$&!#~c&S4NQ4JQ!ss+O8g02:<!sg,EO2S4Og02:^f0f2g02;PS4PQ1\Q2?O2Q46Q1\g02;jf0f2O2Q2?O3dg02<V!|%$6f1O3O4S4Qi2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x!xk%J!u'$?Q1:!u1'f1O2pB1000pB112Jf0f7f6O2i2K7__arith!sn$Ki2L5cstr0!s5$Li2M4cstr!s4$Mf2f1O6!zn$!#CV$!zT,@Q1BQ!$+l-1O4O2S4RQ1Nf6!v`,O2Q1Of1!xe$=5S4Sp!#Ik%!#3,$1!#3`%!$'uW!s+$!#:9$Nf8!w|/Tf:f3Q1UQ!#E$/Wf3Q3oQ1d!}[;S4!$&=+Q3rf3Q!~2@S4V!~&+Q45Q!}l4;!}l+!}f%!}`%!}Z'Wg02>LS4X!v1r!ut/g02?bS4Y!t#0RXcap!sd1p,2CLQ4TQ4:Q4;Q4<Q!~U$Q4>Q!~K/Q4@Q!~:&Q4B!|V9LQ!|xN36O2S4ZQ!}u$@nS4[!sB$KQ4NO3S4\!}-+Q4OQ4Q!|'%!{w%!{n%!{f%S4]!{i,36Q1Nf1!x~/^!{t1S4_f0f;f:O2!{l%!{c%!{[%!~B$AQS4`!vS5g02BbS4a!s@/!wK04TO5g02CnS4b!s;/2!s=$E<S4cQ1Nf9!tk,!w804]Q!ti$<f;!ti82!u\$LQ18!$/=%2FZS4d!yWZQ!u?>1Nf<!v`/eO5!#>W'g02GeS4f!tE'P1g02I7S4!$72'!#U[6O4g02JJS4h!sLAf2f1f0O7S4iQ!t2%!#?7%!t,%!#?r:O4Q!t$%!sG=!t$,jO?i2N1n!x}$N!s+$4i2O4kind!s4$Og02K]S4k!vyy:!vy/lO5S4m!#6E%<f5O>g02LkS4n!tK\m!#5w,7f<f5!~l+N8S4o!st,!sN+O5S4pOCei2P2H!z3%Pi2Q3CL!#8Z$Qf1OEQ19Q1!#5;+4RQ4lO2!#6]&Of0O1Q!u+\!vD%!#De+13f?f4!#7b+!#UL,!$9eBQ1\Q1WQ1]Q1^Q1_f:O1Q1`f:!#e'%4qQ1dQ!#Y82!#D&JS4r!#D,6!#9M7!#9A+!#WZT4qQ3sQ!#ExZS4s!tt8!#:l6!#:c@@!#:c=OCi2R3HRa!|C$Rf5!xw%g02OCS4tQ1Mf0!w9%u!uv,4u!y;pBf7!y001!y0O<!y0%<!y0'v!y0_!y,9!xe-1!xeGv!xe_!tQ9!xM?C!xM@!xF&!v}+OQ!xD$g02OeS4w!s=%f1f0O4O2O!wA/!sP&Q!sK+0!$J?$!#3%qGf<!x^O?!x^%?!x^'xQ!$DiBQ!$DEEQ!$Cx@Q!$C?:!#`C/!s?'sf:!$C0>!#`C,!s?/!$Bh7!#`C%1zQ1{O1Q1|Q!$BJ&<Q20Q!$B0+!x]$0S4y!$B&V!#V%%!$Ax2@!#`l%3m!#Tgt!|'Y!}4GxQ!#g4C!#fwF!#f\A!#fDQ:!#fDq!xV4!#fD^!xV'!#Z?v!xV[!#5G>H!#5GF2!#4u:!s/$XQ1Y!#5K$f5!#5O,!~J%!sX=0f2O4f7!#5\uLfA!#5N@B!#5N$B!#5N&z!#5N~!#5NZ=!#5N~!#5N$?Q!$Pm-:O3!#5[5{!#5[mC!#5[~!#5[C!#598z!#59~!#59Z=!#59r{!#59mC!#59~!#59C!#4}@M!#4}I!#4KA!s/$A!#hP&4f5O4f:!#52&!#3L&C!#3L$C!#3L&|Q1\Q4PQ1\f0O2S4}!#cv$!sW,D!sW%D!sW%f0O3!sX$!sK1F!sK%F!sK-!#5rnSfH!#5d$f1!#5K~!#5KZB!#5K~!#5K$D!#5K/?!#5K7~!#5KmH!$^zDQ!$^u/@!#}n%?!$^X@!$CSEL!$<q'Q2Nf@!$<k$!$R0$50O5Q!$1L4!~0~!~0$!#6t$f1!#6s~!#6sZB!#6sr~!#6smH!$+LR!y\8!s[7!$#O<!y:$40!y:~!y::!#80>T!#YwAS3HeqpB112Sf1!#6[2E!#6[$E!#7Y%51Q2?O3g02PES52p!#6dkRfGQ1c!s%$!uB?S!#ox>53g02QWS54!u<$3!sw%O3S55!#t#=GO4O2S56Q1NfP!#xc$57O2S58Q4P!sl%O2S59g02R2S5:!u`0!#oq;!sv+!#e~'5;Q57!#p-ng02SGS5<!sM9!#pJ?ZQ4JQ!#p:+IO3S5=!#{7&5>!sdA5=!sd$!#pj'!#plD5?!vf$?Q45!#po/!w2$@O2S5AQ1:Q5@Q4^!xJ%!#pz,5Bf0fSfRO2S5C!#o:4fEO;O4Q45Q55Q58O2eOD!#>>o!zX$dQ3sQ53OCe!uI$S!|5&51Q2@O3Q!#z5q!#?6,3Q5;!tQ%h!#8/4!#>'0!#?CuA!#?C~!#?C$C!#?C/>!#?C65D!#?CmG!#?CR?!#8e%>!#?Cq?!#?C/E!#?C~!#?C'S5F!#>b~!#>b6A!#>bq!x{4!#>b^G!#>bR!x{8!s[7!#>b=E!#>b~!#>b'S5GQ53Q!$+Lq!yR&!#4B/!$+LJ5;!$$:4Q!#7y6O8Q!$%s6!#{Z>5;O5Q!$%i,5;O2O5Q!$%d$Q!$%dATfS!$%dFQ!$%_zT!#>d-H!$%_,Q4iQ4jO?!$#M-!$#E'S!$#ByR!t\/IO5S5J!$Q&$fTfIO>!#<J\Q5J!y]2!s-&fTfI!yb'!$#B5!sK%O5OCe!$#>$!$#7%E!$#7%!sF%!$#<-5IO2!#=&r!#<,$3!#E[%!v@,KfUf2Q1k!#65/!t:$!#<h_C!#<h~!#<h$EQ1~f5!#<h&@!#<h7L!#<hmI!#<hRA!#6k%@!#<hqA!$k[-!%-&'!%,v'T!$l6'Q!%,F$;O2S5M!sY,!%+<'!%+0'!%'H'!%'7'!%%z05MQ!%%u+!$l<=S5N!#>F~;S5O!#=rnC!#=rrL!#=rmI!#=rR!z,8!s[7!#=r=N!#=r~;S5P!#R}@V!#R}?Q!#>LrAQ!#5U/!#>GKK!#<u7VfU!$AF8!#>LTK!#>L1K!#>L&5H!tI8WfV!#>@~!#>@CW!#9H-R!#>@JUF!t\yU!t\/SO5S5T!x`'HQ1jfWf4O@!#>F^T!#3{,AfWf4!yW'!#><5AO5S5U!#>:20!#>:%A!#>5/S!#>5~fV!v5/VfXf2Q1p!#61/!t:$!#=n@E!#=n~!#=n$GQ1~f7Q1Ff4O1fB!#=n7W!#=nmK!#=nRC!#6g%B!#=nqC!#=nQ=O2S5X!#=n5UQ1Ff:!st/!#=wCX!#=wJY!#=wwS5Z!#=POE!#=PrW!#=PmK!#=PR!yg8!s[7!#=P=Y!#=PwS5[!#=H@Y!#=H?\!#=Hu!#4h-!#=HKV!#;}7YfX!#=HjV!#=H1V!#=H'R!tI8ZfY!#=H~!#=HCZ!#8[-]!#=HJV[!t\yX!t\/^O5S5_!x`'ofZf4O?!#=E^_!#;S,AfZf4!yT&!#=,J^!#=,t!#5'$3!|P&!ur,`f[f2!#<c3GO1O3S5a!#5]3!s?&b!#=#~0fIQ1~f9Q1Ff6O1fD!#=#$3!#=#0c!#=#mM!#=#RE!#6>%D!#=#qE!#=#7MQ21!%XR$!#=0;?O2S5d!#=0:<!#=0Od!#=0Je!#=0oS5f!#<Nnc!#<NmM!#<NR!y68!s[7!#<N=e!#<NoS5g!#<F@\!#<F?h!#<FrqQ!#4%%5aQ5b!#<FL`!#:{7\f[!#<Fj`!#<F1`!#<F']!tI8]f\!#<F~!#<FC]!#7t+O5S5i!#<FHWoS5j!t_y[!#9U-kO5S5l!xc'7!~?$qf]f4!$x:,!%DE5qQ3AQ!%S\%1sfJ!ss%mO6!zN$3S5n!s`,!#310qQ!sM/o!#S$7qO5S5pQ!$mB\!uH'f]f4!#lO`!v9/7!v6-4pOCe!$l+$g02YDS5q!t2\!y%'1qf_f1!vx1K!vx%r!#WE`!t0,!t3'!xC95rO6!w|;rO6Q5!$o7$T2a3!x0$T!#4,$OH!w%h!z9,!#@G5!zY%UQ5nO8!#9z7!sG$3qQ5oO8!tw%!tcr!#Ba1I!#Q#$!#B^1!s<%5pOCS5seQ5s!#D}8q!#D}/k!#D}t!#=$$3Q1N!#92%!~Q,t!s3,f^f2!#D<dKQ1~f;Q1Ff8O1fF!#D<$5O1f2!#D<+uO:S5v!#>bR!s\$w!#DukO!#DuRG!#>e%F!#DuqG!#Du<;!#Du?AO2S5x!#Du:>!#DuOx!#DuJy!#DugS5z!#CvkO!#CvR!x78!s[7!#Cv=y!#CvgS5{!#Cn@_!#Cn?|g02ZU!vg$!}{%!|9+g02\4!s?:]LfJO1g02^c!s/&`:fJQ1~f:Q1Ff7O1fE!}m%4O1f1f?O5O8!~{$5t!%4/o!$Bz]N!$B<%!sSBN!$BiQ!wP$!$Bf-!$0#'!%=R+!$Bc5f0f_f^!#E/6f0O;!xP$v!#82-!#7-$^!t,/!#DD'2!{{,!$C,nbf3!#65hR!#65RJ!||&I!#65qJ!#65<>!#65?DO2S5}!#65:A!#65O}!#65J~!#65a!#6%hR!#6%R!x'8!#6%Q~!#6%a!#5x@c!$Tm?f!{Y+!vO'!|cof!%/B%!|U'0!|UMTO1f3!|UOL!wP&K!|UrL!|U=@!|U@FO2S60!|U;C!|UO60!|UJ61!|UN!|300!|3M!wa4!|3C!wa8!|3Q!uO$!|3K!{wAg!{wD!{n%S!{n`!#K%1!uW%!#K%'g!#:y6S62fif:!{q4UO1f4O4S6!wQ5!sA+!|7NM!wT&L!|7rM!|7=A!|7@GO2S65!|7;D!|7P5!|7K6!|78S67!{=M!vg8!{=R6!{=8S6!#7{Aj!#Fu>69!#ceq23Q!zY&63Q64!#ceK62!%T>~!%T>1!$br-\!%T-$6:!%T-J6!yZ$!%T-,Q4!#ET,S6<!#FN0S6=f0fjfi!#e}i62!#e}062!$Q5+Q1Nfh!#356!vz06;Q!tb$kfj!#f>~!#f>BQ1Nfk!#528>O5S6?!yh,!#fN;Q2zQ1sfW!&<0&6@Q1\Q1\!#]7]!tF/23fmf>Q1\Q2yf0Q!&<k>!s?6!&>3,g02aZS6A!sJ3g02biS6Bf0g02d7S6C!#c$,ZO1f9O3O2S6DO5S6!}j%3O8!t>EQ!t98eBS6F!t9$fPS6GQ3T!t9'[O1g02g[S6H!&1`%!s?,O2f:O2!tV%IO5!tS%S6JO8S6K!#<I'!$y?4wf0Q!%u[>!s?6!%vb-!u8%!sE0!u}%L!u}5!skP!u:-MO8S6N!u::!#j^523O5S6OOCf0Q!#he\!{|Dj!{|9PO5S6Q!tY+flf=Q3;!#i6_!su-!sx+<Q3yQ6OOCeQ!#p7\!t#1!t&'!zsTQ6Bf0Q!{|0YO1f8!zL%R!x8,SO8S6T!x}W!sk-UO8S6V!|lXQ6Ff0Q!|b0ZO1Q!|]3Z!|]$9!|]'W!tJ'!#=c+X!{<Z!sq6YQ6O!x1g!tI%!x1'UQ3qQ6SQ6UQ6O!#sP]!t,'flf=!#sP_!tv/17!ts-!#sP0hdS6Zp!}i{l!}i9[O5S6\!wj'Dfnf1!$5v_!sr+!wW%nf1Q6EQ6L!}f%i2U2a4!xu$U!#Kj%H!~{q6TQ6V!~{&19Q23!yv_\!yv3nf1!yv'JQ6M!yvb!t,&!w:$>!w:g!yv%!ts,!yv-Q!yq~n!yq9]O5S6^Q!#4+:\!#4+5\O1O2f;!#4+&_fp!zMc^!y80pf1!#5q7_O5!#4b7!s>$!zw%V2a!#4n$Vi2W3w'!%ym$W!z~a!|;6KQ6N!tB%!|5~!#DT<6TQ6X!#|U8!sG&VQ6YO8!v5'X1bn0112X01!&9l$pB212X!t|^!z,Di!z,9`O5S6a!u`0kf<!#GA$Q6@!#GB]!#>5HX!&{i$O2S6b!#;1+Q!#=BiY!|<6Y!|<$8!|<'c!#<O2!#Fs8!v&$!#Ftp!uf8!shP!u2E!#7y$!{k^!y15!#]12WO1f6O4!#]-3!s>'6OOCS6deQ6d!$'a08!$'a$23!#rU-6`!$'as2!#_^&6Pflf2!#^H0OQ26Q27Q28f3O1f4O2S6efNO6S6f!#[10!sP$!sB'g!z`:2!#^uWO!#^u<C!#^u?IO2S6h!#^u:F!#^u7MQ2_!&nb$!#^~9hQ2e!sG$!#^~Bi!&o3A!&[G>jQ2_f5O1Q2kf5!&ude!&uD+Q!&u?$6O!&r^/!&tR+Q!&tM$!sF2!&sP%Q2sQ!&sF$!sF2!&rI+Q!&rD$!sF+!&rD46j!&rDD2yQ2zQ!&qz$7O1O1S6kQ2}O2S6lQ!&oe@!&L$%7Q6kO1S6m!&o'O!&]`@Q!&][@!&Fk%9!&]VEQ!&]Q':O1Q!&]L,!s5$hO2O2Q3iQ!&]=36n!&GPR!#M/+oQ!#6E82!#eYCi!&Rpb!{09!tTRj!&RpD3wQ6lQ!&R8F!y-?!t&6!&Lsf9!&Ls@!xI_p!#j&@m!#j&?q!#j&u!#9A$6fQ6g!#j&LP!#f-7mfl!#gjN6Q!#gM/P!#gM&6>!t+8nfm!#g4~!#JL1!$Mx>j2S6rQ16p!#35+O3S6sg02jPS6tQ12!sA-g02k\!tW,O2S6ug02l9S6v!%S@+4g02mFS6wg02n\S6x!uF$fQQ1E!sr-Q!t'3Q6uf4O6S6yO4S6zg0302S6{!u;$6Q4t!s/$7!'&>%f6O2S6|O2fPO4S6}O4S6~O5O6Q6sg031HS70!vZ/!vP1g032PS71Q71!v[1Q1!}H$6sO2S7!s4'!v<%2!v<+73O2S74g033YS75!wi9!#IvGm!#Iv776O5S77!vl&of5O:S78g034cS79!t=$Q72Q4w!ty%Q3;f0O4O3Q!sC%2Q74!sC&73Q3;Q6v!u6-!w=,!s7&g035l!xB07:f5O6S7;Q6wQ!x+'R!x+&!sm'7;O4Q!wd86O1f7O2O2fQO4S7<O4S7=O5O4O3g036IS7>!vQ=!um'Q!#FZ$oQ6OO<S7?O>i2Y1!&nQ$YQ6rQ73!u@4Q7:Q!zF0!u6/Q!u62!sc6!z<$7@O4S7AQ!yi$7B!yi$73Q!yd?Q!y_77!wM$78Q!wx9!{d7!u305!wC7!|I?5O6O4Q7<O4O!s1$!x~<!yC'?O>!vm,10!t;'O1S7CQ!'Xl-4O4S7DQ7C!u|~!u|Hf0!uV&S7E!uY@!y1D5Q!zQ$6!v$+i2Z1!&u9$Z!yt$CQ!uh~!uhM!wN05!xNI!us8!vO,!xe'Zg037!#O:Z!#[6-fnf4!#3m$!}1<7D!|^$O5S7FQ4PQ1!&-W$3Q15O2S7GQ10Q1BO1S7HO2S7IQ4wQ7GQ7HQ4w!sM%g038eS7J!zT0g03:4S7K!s;0O4!%fE/!s8$S7L!&^3$!t%7Q!s|-Q7FO4Q!sx-!s7$!sy1!s9'7LO3S7MeQ7Me!t&%g03;DS7N!vi,!sX,5Q!s>5f4O5O3eOBQ7Ag03<SS7O!#4D7O6Q6zQ!sC+!#;w0O6!#8017@Q7BO5g03=cS7P!sx6Q7BO7!s^+!su+yQ6~O5Q!sY+!t6/Q6~!sY$!{w[!#;m=!#gd,4O:g03?4S7Qp!#L426s!t~1f0!#5y=f0!|;+!#5;$S7RQ6yO6Q!t$%!v113!v`1!t$92!t$<SQ7@O6Q!#:v>!#dN2Q6OO<O>e!#eIn4Q!vT67RO5!uj8S!#g7&!tQq!#Zg/QQ26Q6|fPO6!#ZV0!s?/6OOCS7TeQ7T!$a]7!#\z1[!#\z|76fof2!#[pSQ!#[p<E!#[p?KO2S7U!#[p:H!#[p<6!#[p<7UQ2e!sG$!#[pA7VO5S7W!#R[>!sI%!#{l,!yp02!#\>H7!#T4$7!#\>v8!#\>A8!#\>A8!#\>A8!#\><7Y!#\>P!'Z{$7Z!#\>$7[!#\>J7ZO1S7\!#\>~!#\>7;!#\>O<!#\>0<!#\>@7]!&|hS7^Q2!#[R^!zD9!sp7!{u>Y!#[RG7[!#[RG!xB?!t&6!#[Rf;!#[R@!w]W_!#[J@p!#[J>7`!#[Jt!#7i%7WQ7X!#[JK76!#ZD7pfo!#[JN77!#[J-76!#[J']!t+8qfp!$CX~!$CXFq!#V}8a!%@EI3@ES7b!tlW4sub!sC$ame1p,3io1!s;%2!s;&2!s;$2!#5k0!|U1!xu&5HXget!s-$set!ujEo!uj9cO5S7d!{r'H!#8W&!#>#0S!#>#<G!#>#?MO2S7e!#>#:J!#>#<8!#>#=eQ2e!sG$!#>#Bffqf4OL!#Cn]!v8+!#Cn$qf4!#=D>7fO5!#6F?f!#EQ%S7geQ7g!#C|E7c!#C||!y-%p!y-9hfrf2!#@sD9!#9U$9O1O7S7i!#:-D!sW1jQ2!#AOp:!#AOA:!#AOA:!#AOA:!#AO=k!#AOP;!#AO$l!#AO%m!#AOKlO1S7n!#AO~!#AO7=!#AOO>!#AO0>!#AOAo!#<pJS7p!#>N?!}5?k!#@UHm!#@UHn!#@U~!#@U7=!#@UA!vcNq!#@M@s!#@M?r!#@Mu!#3v$7iQ7j!#@MLh!#?G7sfr!$]]i7h!$]]07h!#@j&7a!tI8tfs!#@j~!#@jFt!#7v8s!#@jJAWS7tp!#@j~!#@jtr!uj9uO5S7v!#@j,jQ2_f;!#9x$;O1ftf4ON!#>]^v!#>]/tf4!#;xD!tM,O7!#;uD!sT0!#>y$weQ7w!#>yFu!#>y~!#3+%!w=7xfu!#\;G!#=S3<!#=SA<!#=SA<!#=SA<!#=S=yO5S7z!#95?!sI${!#<7?!#=y1=!#=y$|!#=y%}!#=yK|O1S7~!#=y~!#=y7?!#=yO@!#=y0@!#=y@80!#:<BS8!']FA!#=5$}!#=5H~!#=5~!#=57?!#=5@!uwG2!#=,@v!#=,>83!#=,u!~&%7zQ7{!#=,Lx!#;b7vfu!#=,jx!#=,1x!#=,'s!tI8wfv!#=,~!#=,Fw!#6&6!#=&GQ!#Vi~!#Viwu!#8f784O5S85!#<},!#8U9>!#8UA>!#8UA>!#8UA>!#8U<86fw!#V1a85!#>R/w!#V1@86!#V1@!sF$6OOCS87eQ87!#>6E84O2g03BkS88!~m`!#>31fxf2!#;#2?O1O1S89!#;#$8:!#;#J89O1S8;!#7I2S8<!#84%8:!#84G!si7=!#;m~eQ2kfA!#;mOB!#;m0B!#;mA>!#8t:S8?!#:a~!uP7!#:a3!tk>!'7LAy!#:Y?AQ8:Q1\Q!'$@'!yx+!%?9%}O2!'$<0!sG+B!zA%B!sJ,!}r\!{]323f|f!t<%yf1!{BK!te%C!#3k$S8C!#?n3!%#^$1!{GI!se69!tj%!w,$6Q2!'mz&8!&kmop+01@f2!|W~2kfG!|WPH!|W1H!|WBE!zj5!|K~!uD5!|K4!t_8!|B>p+01A!%Bz?!s<9i2[4Heq!%7A$[!&yy'!|@+A!|a+S8F!&yu%3DAS8G!yT`!#P:5N!~X&!#>L6Hf{f5Q34Q3x!{90!{,qf~!{&~!{&$F!{&PG!{&1G!{&BI!yI3S8J!{,~!{,$F!{,B!tb6K!{0F!'\e>S8LOCS8M!sB9N!#LFt!z<0!#LFJ8H!#J{7|f{!#LF8S8O!#LIS8H!#LI08HO2O5S8P!%A2+z!|^7!th8}f|!#Le8S8QQ!#Lh~!#Lh/}!~^9!&TDHS8S!#Ln~!#Lnx{!uh9TO5S8U!|X'HQ33f}f7!#K3`U!vb,2!su$!{:&!#JQ$VeQ8V!#JQ03!#JQ7TO2Q!'1\$23f1f1O3S8WQ8MQ4P!s8$O2S8XQ!#Jnq~f2Q3cQ3~Q8JQ8KQ8L!%zer!%1&%!w]&|!w]9Y!#8r$UQ3qQ3bQ3}!#:,}p+01B!#:0?!#9iFH!#9iOI!#9i0I!#9iAZ!#8,+!#9?aH!#9?A!t80!#94AC!#A>SS8[!&:3r7Q!yC0!#9-KY!#7D6!#H/$~!#^Qi8Y!#9-1Y!#^Q&8R!tL;A!tQ$!#^W~!#^WE!#Fc%!#^ZZ!'}gyQ1Nf~!#358\O5S8]!tj%!u3$!&82a!sr'!s+$7!sx&!%<k-!#[86!'}K08\!~<%!+a^$!%U{$8^!#SV2!+_:$!sD$!#SQ339f4!sB/!#SImp+01F!#SL-!+lK^!+l3'!+kk'!+kC,Q3@!&:\%5O1Q39f5!wx%_!#aD,!+jG,Q3FQ!sB1!+ir+Q3H!sB2!+iM+Q3J!sB2!+i$+Q3L!sB2!+hS+Q3N!sB2!+h-+Q3P!sB+!+h%D8`!+h%NQ3R!%8B%6!v5%6!v5%aO1S8bQ3W!+ck<!t-J!+f8&7!t-%7!t-%cO1S8dQ!+dsJQ!+dn'8!sm%8!sm%eO1S8fQ!+cI_!#Yi+!+P~X!w71!sb61!+Ns/8bQ!+PYd8dQ!+P4K8fQ!+Og_!#A$~+01I!#A$cO!#A$OP!#A$0P!#A$Ag!#A$kO!#A$Ag!#A$MJ!#[@W\4Heq1pB112\!#[@-!+nN$!#8i%hQ2?O3Q!'V,h!#83'Ef5Q3;Q3;!yd~p+01H!yddN!ydPO!yd1O!ydBi!ydlN!ydBi!ydNI!#Yt?j!#Gi:k!#O|'!xI%O3S8l!x?sEf5!x?bKO1O6S8m!xBLL!xB1L!xBB!%7R'S8oO8S8p!xHb!t~&q!xK>!tA-rO8S8s!xQDF!xQ$S8tO2S8u!x>9vOCS8w!#U+$Q3;O2S8x!$82~!#Nz&!#Go6y!xj'8mQ8qQ8oQ8rQ8v!#`{u!t82!#NvKy!#MP:F!sw$!#a+:z!#N|Ty!#N|1y!#a+${!#a+'p+01D!#a/Jp+01G!tv$!#a5:|Q!#OF~!#OF2G!#OF[S8}g03EXS8~!toW!#35+!}?2!#3G&!yO'6HXperm!wrG!uL+E!{=890O5S91!x</90O2p,2HMf1p,2HF!~c&MO1!v;$f7!%`$_91!#<w2Gf7!#65HMO1O6!#4`H!sQ%!%b2%!#b,B90O2S92Q!'nNm!#>7'!#7n0N!#7n0N!#7n@93Q93Q8jQ!'nO'!s8$O3S94Q8u!'mu%93O2Q!'mmJ1D!y#,F!}V88!&Qy~!&Qy'!'m:H!&1v+!&1xD95!w@$?Q45Q!'l}'6<O!&Q@1S96!#3w$I!wi$!#3w6f0!'m$&!w,$!'m$s!y2+!#>8793!&g{9!sA&8jOCei2]4HR1!%s]$]i2^3a1!+ji$^i2_3w!s@&_OJQ8we!uC%8lQ8w!uCo!#Gp0<Q3yQ8kOCS97eQ97!%l:$!#ZR&8h!'oOv!#Rg%!#;y-!#Z1j4!#U'$4!#5{$8!#Z1<!sB1!#Z10!sB1!#Z10!sB1!#Z10!sB1!#Z10!sB1!#Z10!sB'!#Z1D99O5S9:!#VC>!sI%;Q2!#ZWT!#]f-O1S9<!#ZTh8aO1S9=!#ZAO8cO1S9>!#Z-PS9!$9q=2!#Wt29<!#Y5e9=!#Y5L9>!#Y5PS9@Q8k!#F#~9:Q9;Q8zQ8{Q8|Q8}!#{K~!#{KW!#?]'!$HW'!~gJ!#bc/9A!~g>A!~g>A!~g>A!~g>A!~g>A!~g>A!~gLB!#C[&L!#C[s!#72=9B!$I~@!sF$6OOCS9CeQ9!#CL:Q92!#}|l!u2+Hf2!#504!#3O$D!#4x:S9E!}\3D!~u;S9F!#5OQeO1S9G!#hjU9!z|%9!z|%HO1S9I!#5bHS9J!#4mNG!#4mMI!#4mHS9K!#`%~+01K!#`%cQ!#`%OR!#Iu0R!#IuAL!#`%kQ!#`%@!t81!#ZVAL!$$iT9MQ9D!xt-O1S9NQ4PQ9Nf0O2S9OQ46Q9N!|v$e!+N#&!yK,!sC+!{;%:!{;%:!{;%P!+N2o!~c+Lf6!|c1f1!#@T;!{F0f1!#>M;!{4x!u$+O!{4<!#3Z6!vi%>!vi%>!vi%QO1S9R!#3mU?!sm%?!sm%SO1S9T!#3mB!#3aKR!#3aMT!#3aB!#3X~+01R!#3XcX!#3XOY!#3X0Y!#3XAU!#3XkX!#3XAU!#3XMS!#sAU!#sW:`4Heq2pB112`f1!#3H:;!zn%;!zn%VO1Q4!+@j'!#4@$WO3Q!$P/xp+01K!#_r8Xp+01Mf7!$Yn?V!,Al$7S9Y!$YF?!sN,Z!#4#~+01P!#4#O!~}%[!#3l:S9\!#3o=@!x#%@!vN%]O1S9^!#3o:S9_!#?/&`!#3uM[!#3u:S9a!sU6^!#3x:S9b!tM'c!#3~~!wI$S!#3~cYO1O6S9d!#4%KZ!#4%0Z!#4%AeO6S9f!#4+i!t{&g!#4/=!t>$h!#42KT!#@dUiOCS9j!sB9!#Suu!~},9YQ9Z!#rvK9X!#q':!up$MO!$Bqh9X!#rs09X!&o&/!#Di%!#rpLO!tp$O!$C5~!$C5HO!#7S8lO5S9m!we,!$zo=!%8n~!%8nu!y+$!uk9nO5S9o!|u'H!#9\%!#EU%9!%8k_!s}+!#FO,9!#;PD3!%8e@!sK,!#VL$peQ9p!#VL05!#rr7n!$Uy$8WQ9jQ!$Ucn!#;}/9\Q9aQ9`Q9cQ9iQ9[Q9NQ!#L}+XQ9]!#L};!#I:&B!#;Z$B!wh%q!#L}xT!#L}6!#=X:r!#M$4!#<A:s!#@&~+01W!#Zj4!#?2&F!vV%!+w^%S9t!#?/:!#>12t!#>1:!#={~+01Z!#={c`!#J{Oa!#=x0a!#=xAu!#J{k`!#J{Au!#J{M[!#=oUv!#J~<a4Heq3pB112a!#J~4!}I'C!yq%C!}I%wO1Q!#Jo~!#MY$!#7U6xp+01U!#JoA[!#JG'y!#6H?!sN,z!}k~p+01X!}k=G!vx%G!}k'{!}kK{!}k~!}k?[!}kda!#Fk$|!}nLb!}n1b!}nB}!$<i'9~O8S:0!}tb!t~%:1!}w>!tA,:2O8S:3!}}D!'w6$S:4O2S:5!}m8:6OCS:7!sB98OCS:9!sB9:!#Hzu!}0+9yQ9z!#HzLx!#G5:V!sw$!#HzjxO5S:;!#H}/x!#H}3T!#3[7:<!tq;W!tv$!tq7S:=!#I'~!#I'5W!u29>!%DqI!#I$~!#I$yU!uh9?O5S:@!}2'H!#7m%!#AR%!#I$`!s}+!#BL,9!#9aD3O7S:A!#9aD!sN$B!#I-$:CeQ:C!#I-E:?!#I-':9Q8XQ9{!#Gy0!#9?&H!#9?$H!#9?$!#H19!sS'J!sS%J!sS-!#;9q\!#H-6!#]n9:D!#H-4!#\r9:E!#:}~+01_!#:}ce!#EjOf!#:z0f!#:z@:F!#Ejke!#Ej@!t81!#:kA`!$^&Wb4Heq!#4P$b!#EQ4!zi'K!zi%K!zi%!#EN~p!#H+$!#3{6Gp+01]!#ENA`!#D~&:H!~k@!sN,I!{3~!w^$!{3df!#A2$J!{6Lg!{61g!{6BK!#Ao+L!{9d!t{&M!{<>!t>-N!{?Fa!#C+%OO2S:P!#BL8QOCS:R!sB9S!#Bht!zJ,:HQ:I!#BhK:G!#@u:^!sw$!#Bhi:GO5S:T!#Bh-:GO2S:U!#Bk1\!|x9V!tt;_!ty$O2S:W!#dp~!#dpG_!u29X!#Bk~!#Bk~!#BkD]!uh9YO5S:Z!#Bk,`!#Bk'_!#BkbZ!#?92_!#BkA`!#BC'[!#6~D!sN$\!#Bk%]eQ:]!#BkFY!#Bk+RQ8X!$eQ~!w=$!'~07S:^!#8'&:JQ:MQ:LQ:NQ:Q!#3su!t82!#3sK^!}};a!sw$!#3sj^!#qY0:^!#OZ&:!#s&;b!tT$!#q=~!#q=Ib!xJ7!#3HH!$d|~!$d|Y`!zh9_O5S:`!wj0_!$d|7h!$d|$bf4!$d|_:`!#3<2bf4!#@yHh!$d|Lh!$d|9!%kV7:_O!$dysc!$dy4i!#BW0i!#BWAaQ:a!#A5Cd!$yl>:b!$e^+!su$O3S:cQ:P!$e^%:a!$e^Ya!ya7Q:O!~0095Q!$c@&d!v0$O!$c@?!tg$!$c@wc!$c@;:a!$c@;!sA$:bOCei2c4HR18!vs$ci2d3a1!&j>$di2e3w!s@&eOJQ:R!$c@&WQ:RO2ei2f4HR1!+Fd$fi2g3a!$co%gi2h3w!s@&hOF!#U4r!#EU+:SOCS:deQ:d!$ch$bi2i2l!$eS$i!->@$!#O70I!#O7$IO!#O7$4M!#O`&O1S:e!%-Vt[!%-V~!%-V,^!#N'cd!#V8Oe!~O1e!~OBf!#V8kd!#V8Af!#V8M!+EE?:g!#u#9:hQ54Q!%-Ht[f5Q:0Q:3Q!#kB$iQ!%&=~!%&=%Y!#<$8j!t_'9|Q:1Q9~Q:2Q:6!#Cju!t82!#CjKj!#BA:\!sw$!#Cj8S:k!#CmTj!#Cm1jO2O5S:l!#P_/Z!vf9m!tt;]!ty$!#D78S:nQ!#D:j!#L7-!%%_<:o!#C\~!#C\6:TQ:U!#Bh5c!#Bh$]!%$fa:T!#9'6!#5^Gc!#Zf$p!#4=H!sT&q!%$lJ:G!#Bnt^!#Bn4d!#7E0d!#7EArQ:rQ:g!#B1,rQ:rO3S:sQ:5!#B1&r!#B1P:VQ:4!#Am4Q!#Y96!#Ab,sQ:5!#Abw^!#Ab<r!#Ab<rO6Q:g!'iD&f!#@o$!#@h$S:tOJQ:i!$}i+:i!$}iw[!$}i':hOCS:ueQ:u!#A#'j1o!#nj$j01!#nj$Z01f0O!'i@$b!s+$jQ:9!#CF,9O2ei2k4HR16!sm$ki2l3a1!+iP$li2m3w!s@&m!#CFt!#}_+::!vw'ai2n2l!'nR$n!#C?-!$1{&A!#C?$A!#6V$vO1Q!#C5vS!#C5~!t6-V!$0b<E!u_%!,|R&:w!$0bI:w!$0b~!$0b=Y!#EQc_!#EQO`!#520`!#52Ax!#EQk_!#EQAx!#EQMZ!#EQ?y!#EQ:z!s?;{!#Ejo!{v0!zf49qO1S:|!#|@<}!zY3|!#|A<~!z\~!|x+!z\`\O1O6S;0!z_L]!z_1]!z_A;1!#rt';2O8S;!&/ib!t~&4!zh=!tA/5O8S;6!znDW!#t:$;7O2S;8!zB8;9OCS;:!sB9;OCS;<Q8xQ:|!$+q29w!$+4$S;=!$+d4:w!sA%>!{AsWf9Q:DQ:EQ9v!-Eq%!#~G49tQ9WO3S;?!#~5}V!#JZ7;@p+01Xf:!#X:&8!#N<t!t23!#N<J;@!#LF:Y!sw$!#N<9;A!#N<S;@O5S;B!#N?-;@O2S;CO5S;DQ4cQ:>!t[;Z!t`$O2S;E!#M~7;FQ1!#k:~!#k:$:m!%P|H;G!#wC~!#wC{X!z|9HO5S;I!#3z&!#wC/Zf<!#wC_!s}+!~&+Zf<Q:[Q!#vQ&;JeQ;J!+$qE;H!#vQ+7!#vQ}!#X4&2!#YF~!#YF/!t8':kQ:lQ:nQ!#U9~!#U9Y4!#U9s4Q:pQ!#T;70OEQ!#Nm$7!#Lv,7O2!#KE$!016$!'aA$mS;K!#Lct!#7o-OCS;LeQ;L!#O&%!s+$n!#h}6D!#J'$!-WY%Q:eO3S;M!#LdrVf8!#Ld%:z!#cbxVf8Q;3Q;6Q!#>d$N!#cb}:<!t@+0Q;4Q;2Q;5Q;!+duu!t83!#cCK<Q:=O8S;!&H1T:<!#bl1<O2O5S;PQ4cQ:?!#;P:Xp+01W!#bM9;!&Gvl!#7A-!#;0=R!#4:~!#4:6;BQ;C!#4:5^!#4:$Xf:!#4:_;B!~M7!#J|G^!#H|$S!#IRH!sT&T!#5856!#;#7@!#bMtY!#bM4_!#L`0_!#L`AUQ;UQ:y!#bM+!s8$O3S;VQ;!-S/&;U!#bMQ>Q;7!#bM5!#D&6!#bM+!t@$!#bMwY!#bM;;U!#bM;!sA$:y!#^T&!#:51WOJQ;N!#bM+;N!#bMwVf8!#bM&zOCS;XeQ;X!#:I%!#bHE;<!tp-<!tpxS!#d?+{!#ax'!ti>a!ti&!tUr!$y&+!#ad~!%2n$:}Q:~Q!#SN$Y!#Sj8ZOCeOGQ9jeQ9j!#@t+9jO2ei2o4HR!$'c%oi2p3a1!sk%pi2q3w!s@&q!#A/t!%/I+9k!wr'`!s+$Z!#A$-RQ9H!#fSyK!#fS~!#fS,Nf!%I%T=!#Cg$!#MK%[O1S;\!%I%O9QO1S;]!%Hnj;\!%HnL;]!%Hn~!%HnEQ!#`jcW!#<>$!'h5$!#`jFX!#;00X!#;0A_!#_O+`O8S;a!#`ja!t~&bQ!#`j<!tA-cO8S;d!#`jCR!#`j%eO2S;f!#3b8!$/3:;h!s?;i!#h`xK!&6n;!|s79PO1S;j!%/C;;k!|c9VO1S;l!|cAS;mO8S;n!|iLj!%0G;;o!sU6l!|lAS;pO8S;q!|r~!#5'@!|rKT!#r<OU!|o1U!|oBr!#r<kT!#r<@!t81!|`BO!%-eT;sOCS;tQ8x!%:;uKf5Q;kQ;oQ;mQ;pQ;sQ;j!%:;3V!$q0:;\!$psvOf9Q9rQ!%9'~!t6$R!#|Z6:vO1S;u!#|JI;u!#|J~!#|J=U!}4d[!}4P\!}41\!}4Bv!}4l[!}4Bv!}4NV!}4Vw!$rH:pB!%8k79R!$r'~p+01N!#jv8x!#K?$:!$/h%;Z!#rtu!t22!#rtK!%/U;Q!sw$O!$^vh;!'Lo1;!%/R'9l!tO;R!tT$!tO7S;y!$^y~!$^y5R!xG9z!$kF~!$kF~!$kFDP!uh9{O5S;|!~C'!%/3/R!#s%b|!#8T4<Q:AQ!%-A&;}eQ;}!#s%F{!#s%';YQ8X!$$N+!$$<0!$$/v6!$$/>!$#yv!#~N&7!$#Z~!$#Z%!t2';AQ;DQ;FQ!#{F~!#{FY!#z_;9!#z_s9!#z_/~eQ;~!$r24!#tGx7!#tG-<0eQ<0!#tG4!#s|v5!#s|~!t0&!#s|,<1!#s|~!#s|%5!#s|~!#s|/!t8+OQ;PQ;QQ!#pe~!#peY7!#pes7Q;SQ!#og73OEQ;WOJQ<1!#hO+<1!#jAy5!#jA-<2eQ<2!#jAMY!#eu+;Y!$#k&o!s+$p!s+$!#e_u!#Dc-!#jS'!s+$Z!$MG6<!#bx$<!$#a,!~`sN!$#^'!#Oh~!#a^$9_Q9b!#Nl~+01T!#NlcZ!#NlO[!#Nl0[!#Nl@<3!#NlkZ!#Nl@!t81!#NlAU!$L8><4!#No9<5!s?;6!#bVxNf8!#VD4;[O1S<7!$L8;<8!#VG1<7!$L8;<9Q;hOCS<:Q8xQ<7!#Z=/;]!#Z889^!#Z8vRf<!#EP%;w!$FY;;u!#R`~!}m$!#JU7<;p+01Sf=!#Dn&;!#<Qt!t23!#R`J<;!#Q7:T!sw$!#R`i<;O5S<<!#Rc-<;O2S<=!#Rf$;z!tU;U!tZ$O2S<>!tX6!#Rfl!%VK-!#R&~!#R&p:;!#4r&!#Ie/Uf?!%=c`;!|o3Uf?!#Ie-<?eQ<?!#@\0;!%zf7x!#QC+:!$EF~!#E9%2!#FK~!#FK/2!#FK~!#FKi4!#FKs4!#FK;0!#FK&;:!#DY,:!#DY~!#DY,!#6\-OCS<@eQ<@!#Oz-!#D`-9T!#DKwQf;!#DK%<5!#P,xQf;Q;aQ;dQ;gOCS<A!#P,}9l!t@+^Q;bQ;`Q;cQ;g!%nku!t82!%nkKlQ;y!#:':9m!%mt/l!#eH&;{!#9`:Sp+01RO!%E@~!#6X0!%D_~!%D_O<<Q<=!#3N5Y!#3N$Sf=!#3N_<<!}d79dQ9g!#3N59!#9=6<;!$C\tTf2Q9eQ9eQ<4!$Bw+!s8$O3S<BQ;f!'$1&e!$BwP;zQ;e!$Bw5!#@Q6!$Bw+!t@$!$Bww!u`$fQ9hQ<4!#SN&!#760JQ<A!#W%,A!#W%wQf;!#W%%<5OCS<CeQ<C!#W%L<:!tp-:!tpxN!$D6'<6!$BD~!$BDA!$%3+!$=U~!$=U$<8Q!#O-%!#yD8eOGQ;teQ;t!$Fb,t!wDxK!#]9';i!$An'!wD>`!wDyHf2Q9EQ9F!wD~!ue%2Q;nQ;qQ;s!wD?!uUv!$9E;9EQ9J!$Ar>9FQ9KO8Q9M!wh']!s+$^!s+$_OJ!t}sE!$;D>9:Q9?!t}@;Q9@O8!'1O$<DeQ<D!u+%\!,tq0!yj+\!s+$X!u<sBf!+B&&8^!'e%~!'e%'1!#d:$1!#W#$E!&~5<!sB1!&~50!sB1!&~50!sB1!&~50!sB1!&~50!sB1!&~50!sB'!&~5D<F!'e%SYO1S<G!'dni^O1S<H!&n$U!'6V-O1S<I!'dXf!yk$!'dYX!vg1!sb6!#aD1G!'2Je<H!$N0L<I!'dY~!'dYcEf2Q8pQ8sQ8!&HC;ei2r4HR!%>i%ri2s3a1!%=N$si2t3w!s@&t!#6;p!+'6-[!#9@$8M!#TH+8MO2ei2u4HR!$Xe%ui2v2a9!s2$vi2w3w!s?&wS<J!#T`p!+74,8NOCS<KeQ<K!#7@$[Q!'Ai%F!'Ai$!#f+s!+8[%!+QnGBO1S<LO7S<M!+I3D!sO%NQ!+:`}<MQ<NQ8OQ8PQ8QQ8S!#bp~!#bpW!+5H/!+M:0DO!+M:$<Of}f7!#c#_!+5_5!x>D<O!&_QA!sL,!#cj$PeQ<P!#}H4!{sx!xG&!{s$QeQ<Q!{s&!#@59[!#@5tfxf2Q8<Q8=!#62}f{!#yg?!+HneC!#z-OD!#z-0D!#z-AR!#xt+!#z6E!+HkeC!#zUA!t_8!#z]=f|!&=QU!#KKl!xr%x!xr?8<Q8?!vu?8=Q8@O8Q8AOCei2x4HR!'UR%xi2y2a!%q7$yi2z3w!s?&z!#<Hk!u7%u!u7?7zQ81!u7?7{Q82O8Q83!u7${4HR!#>M%{i2|2a!%rd$|i2}3w!s?&}!u7rr!u7@iQ7p!u7@jQ7qO8Q7r!u7$~3HR!#>t$~i302a6pB0130i312w!s>$31!u5ro!u5@WQ7^!u5@XQ7_O8Q7`OCS<SeQ<Sei323HR!yQ$3!{j%Vi332w!s8%3!u6rl!u6?6fQ6o!u6?6gQ6pO8Q6qOCei343HR!yI$3!-S+%i352w!s8%5!u/rif:!u/>3Q67!u/@4Q68O8Q69!u/$62z!}U$36i372i!{P$37f1f0O2!-zt'1!-zt$A12@!u@pef6!/4OZS!/4ORK!-u~%J!#7q%!s[<!#URB!,M}1K!#SP,!,M}1?!sA/!,M}3EO2S<T!sG,!,M}0B!sb/!-ygB<T!-ygI<U!/&xZ!/4,MS!/4,R!wa8!s[7!#SH=UO!/&xjf!#=3?ei381g!|4$!#;&$4!|:94138!|:paf2!/=q/1!|H[Q!|HSI!we&H!|HrI!|H==!|H@CO2S<V!|H;@!|HPV!|HKW!/=qn1!|j[Q!|jS!x'8!|jRWO!/=q~b!|~C93HR!#@]$9!#<J&:2w!s8%:!#<Jq!&3V9!/YR$5vQ5z!#<J8!sG&wQ5{O8Q5|OCS<XeQ<Xei3;3HR5!t|$;!u6$Ti3<2w!s8%<!u6r!&xw9!/ya$5aQ5f!u6:!sG%bQ5gO8Q5h!w?$=3HR4!tu$=!wa%i3>2w!s8%>!u/rX!u/:!0PE&5Z!u/:!0I%&5[O8Q5\!u/$?3HR3!tu$?!yd%i3@2w!s8%@!u/rU!u/@kQ5O!u/@uQ5PO8Q5Q!u/$A3HR!{m$3Ai3B1a!s1$Bi3C2w!s=%C!u4rRfG!u48!#fz%13Q1hQ5F!u9:!sL,3tQ5GO8!0m4-!#Y'9S!#Y'o!u<%OfDQ1\Q1WQ4|!1,u~!1,uZ>!0@~~!0@~$@!0mX/;!0@~6<Y!0&}mD!#?+R<!#:#%;!#?+q!0%~%!0mX$<Z!1,u~!1,uAQ4|!1,v~!1,vZ>!0@tq!y]4!/WQ^D!#@^R!y]8!s[7!#@^=ZO!1,v~!1,vU57!#A5:S<[eQ<[!#6Q$Ri3D2z!#TQ$!sN%N!#KC8N12@!$GP$!#6cmJf!1FI,!'FQ$!1LM0@O1Q1`!'^U$O1S<\!#71~!#71Z;!#71~!#71$=!#71/8!#717]!#71mA!|R&!1LM~!1LMI2!#5`%<\!#5`~!#5`Z;!#5`r]!#5`m!x4'!1LM~!1LMZK!#Na@!s/$R!s+$@!s+$!#Xb;!#4EuEf:!w9$!1hJ&2!#4S/!1Yz3=!#4S$=!#4S&^!#4S~!#4SZ8!#4S~!#4S$:!1hJ7<_!#4Fm>!#4F~!#4FC!t@3!1hJ32!#4h/!#CJ&<^!#4h~!#4hZ8!#4hr_!#4hm>!#4h~!#4hC!xV9!#4|>F!#4|KA!s+$!#4|<A!#4|s@f5!wM$!1|6+!2$w:!1zp/!2#N9!u}@A!u}M!u]$1OQ4MQ1!/j?$!1K|n>f3!1K|F?!$}G?`Q54Q!1Ki?3O4O2S<aQ!25l$>O2S<bO2S<cQ59!$[_K<aQ4eQ<b!$[_/5?Q5Bf0f?f>!$bX6f1!1H+,<c!1H+t!v`$dQ3sQ<`!x%+!$Sz1A01f3!zlr=f!23>'W!zw20!#='/!1~OA8!#='$!-Ce%S<d!2+/t!226?5!|]00!#8u/!1zA8<d!2+Os!223T>!#jXBE3HR!#}t$Ei3F2a!#PI$Fi3G2w!s>%G!#b-q:f!#Zy71!2IZ$UQ4U!#b%9!sG$3qQ4VO8Q4W!{++i3H2HR!tz$H!s+$B!s>$COK!u-p6!$WG81!2ix&3Q1QQ3!$0_9!sL/RQ44O8Q48!-h:_!tp9g03G3S<!3Lo,!#C{4!#^q0O6Q<!2im,!#>Q4!#Xi0O6!u/|HIS<f!u/MQ1mQ1<!s%$n!$EG&gO7Q<f!uDMQ!sX$!uG$i3I3HLzpB213Ii3J3HO!{r%Ji3K3HR!s3%Ki3L3Hkk!s3$Li3M2!s2&Mi3N2w!sK%Ni3O2E!s2%Oo").
Qed.
End RZ6.
(** J3 (e) (d): arm 20 at the instance (the arm interface field carries the OKH premise) *)
Theorem arm20_R : armRZ 20%N.
Proof. unfold armRZ, z_stepD_allP. instZkO @arm20_RkO 2. Qed.
