                                                                                                                      
                                                                                                               
                                                                       
                                                                                                                   
                                                                                                                      
                                                                                                      
                                                                                                    
                                                                                                                    
                                                                        
                                                                                                                         
                                                                          
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokCapsA MokCapsKitA MokPutLibA MokDefLogA MokRunA MokRunB MokWantD2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
Import ListNotations.
Import ITree.Exc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_MokArmsDef2 () := KReplay.lz_vm "#$F@C;9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3ASU4MokA8MokPrimA;ARM_T_of_DB!t&nCapsA4CAPSK47Corelib7Numbers7BinNums1Z02!sD=8positive!sKI3!t6@1!sD>N!t/I!si-4Init9Datatypes4list01I46Stdlib9micromega:ZM!s1';ZArith!vt$00I!srA0K!sr56VarMap1!t8$!ua>0I!sb?!t$75Tauto8GFormula04!sh6=Ring!uC+7!sQ'0C!su;5eKind!u^=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op2!y`/!u'81!uj<8B!t\&C!xy@CZ!sT$Checker_sound!tB25Logic2eq!x[/!t\3bool00K!sFA!sf3!t$,0!ttA=!tt0C!yk<4findC5!sE&6!{M%6BinInt1Z2le!u7=prod00C9!#3|ZSpec8AsanCtrl4aptr!#4pi9Mok!vF$A;dspecT_bindI8!t'Z7DslZlib2zt00!sld4zobj!#3I=6option!vw^7Dsl!vz$ZArmsGen4defh!sum8want_defI!sy[3DUA6ModelA7PStateA!uf^!st-8amallocD!ssg6afree!sqipsa_so!sqg:set_so_psa!xAeDslMonad5bindD!svhPrimD4tget!tmm2MD!#;{=N00I:!t9Z8ZlibSpec6zmodel6ZIface5zstrm!s~n<Deflate!{S$=d!s3%_state00C!#6a;negb!sD=andbC!#4>b8zt_in_ok!spd9zt_out_ok!y_m3retC!wK[6Common3Dsl8Dsl!wB$8DSL_SKIP!trd6ZArmsD6stageD!v\d5SC_IN!smeK_RAW!wGm;dsl_bounded!tkd2Lz!sjd6SC_OUT!uXm:dsl_choice!~Ml8GzHeader9gz_h!s0$!#=gn6hd_g!|#^!#4L?9ds_gzhead!#6Tr4ZRet00!u,l9!u,&Gz:!#6P&gmK!#8YrZCall01!#GJ;4of_N!xJm;def_flushes!yHostore!#3efDEFK!#G'h3C!wrr7zr_strm!wr<3lor!#;xdDEF_USE!#AfhZlibD5znote!#>$;3app!#;LjBytes1s!#SS'7Strings6!s-%6s!s,$02!sG45Ascii5ascii!#YE>bool!se6!t-21!uFp5sdecZ!{DeWB_OF!thqu!th$!y@[4!{K$Prelim7zlength!|Ds5zr_rc!|B=sub!tAs;zr_consum!#?<fnl!}@m7zreport!uhs9zr_output!#7{l=note_counter!#8{m8!s~$msg!#GJj5keep!#GId6K_ZBUF!#5}<orb!{,=eq!{,t4Z_OK!s{s<Z_STREAM_END!#Ljo6DSL!u#_!sz7:DSL_LIBERR!#oBr2DBI!z?dD!up%d!#Sq%!#d}73and00!u5tHR!zK=add!#csmWantD22WDC<!szh;Mok!}o$ef28!s/';!#a,&_at!vJs8VMP_tget!u7~25FW_vm!#h2s6!#h2$K!#fOB!#Ai=prod01!x'~2!#j#&fac!#9wd5OIdef4OI_DI4ELinuxProcessSemantics?!s<25!}=$5Model!#mJ^LibA5ExecF9footprint!sta8ITreeAU23alw!y3t4DINV!xG~26WD_oid!t1~27ret_end!#wID3!#wIH4!#sv<ge!#3ar9VMP_sta!t$u;VMP!#^Y'!t&r:VMP!#]'%!xI~2!t5$!#\;a!t5$!~y'9Z!t%+push_fact!#Epd7LibInvD8def_blk!sxe:ZDefStatus4dleg!#5ji3dsz!wv~2<store_same_T!#<swnot!z0~f27CAPS_vm!#E[o;!#Nr$_line!#Qats_total_in!#Ias!t&+out!#M5c4hex8!tqs8zs_adler!urwdata_typ!w{t6zs_msg!v'tMSG_NULL!t#l8ZApiMisc4zmsg!#9<w!#Wv%!t%r7keep!$>su5LOGOK!#40~3FLCC!#Om66eq_!$:S4!sB%5Fals!#PN:4True!$713!sB/1!t?89!s{$_ind!sE83not!#JtC2!#[=l>op_def_push_r!t#n;z_stepD_all".
Open Scope Z_scope.

Section ArmsDef2.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

  #[local] Notation DS := (dstate aptr zt zobj).
  #[local] Notation MD := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  #[local] Notation DINV := (D17b.ASU.MokA.MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=zt) (Hd:=zobj)).
  #[local] Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation VMP := (D17b.ASU.MokA.MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  #[local] Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  #[local] Notation capsp := D17b.ASU.MokA.MokCapsA.capsp.
  #[local] Notation flaws := (D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).
  #[local] Notation KILLD := (z_killD (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)).
  #[local] Notation FW Xdrv w := (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokWantD2.WD w d).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis CVM : D17b.ASU.MokA.MokCapsA.CAPS_VM.
  Hypothesis CSET : D17b.ASU.MokA.MokCapsA.SET_LAW.
  Hypothesis CCLR : D17b.ASU.MokA.MokCapsA.CLR_LAW.
  Hypothesis CZL : D17b.ASU.MokA.MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : D17b.ASU.MokA.MokCapsA.ARENA_LAW REQOK.
  Hypothesis INIT_DEF : forall Xdrv (d : DS) lvl wb ml st a g, CAPS Xdrv d -> D17b.ASU.MokA.MokPrimA.HR d ->
    deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st
      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> D17b.ASU.MokA.MokWantD2.IDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).
                                                                                                                        
                                                                                                               
                                                                                 
  Definition CDF (Xdrv : list (aptr * Z)) (a : option deflate_state * Z) (d : DS) : Prop :=
    match fst a with
    | Some dd => snd a = Z_OK /\ OIdef.OI_D (ZO_def zstrm0 dd) /\ capsp Xdrv (LibInvD.def_blks dd) d
    | None => CAPS Xdrv d
    end.
  Hypothesis COPY_DEF : forall Xdrv (d : DS) z ds a g, CAPS Xdrv d -> D17b.ASU.MokA.MokWantD2.TB d -> OIdef.OI_D (ZO_def z ds) ->
    Api14.deflateCopy14_m (hooksD req_fa G0) ds (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> CDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).

                                                                                                                     
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_acct. exact HB. Qed.
  Lemma FLC : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Proof. intros Xdrv. eapply D17b.ASU.MokA.MokCapsKitA.flaws_CAPS; eassumption. Qed.
  Lemma CAPS_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. destruct (FLC Xdrv) as [Hv _ _ _ _ _]. exact Hv. Qed.
  Lemma FW_vm : forall Xdrv w, D17b.ASU.MokA.MokPrimA.vstable (FW Xdrv w).
  Proof.
    intros Xdrv w d d' [HC HW] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. destruct Hv as (_ & _ & _ & Hh & _). cbn in HW |- *. rewrite Hh. exact HW.
  Qed.

                                     
  Lemma dspecT_fact {X} (Pp : Prop) (m : MD X) (P : DS -> D17b.ASU.MokA.MokLogicA.tassn) Q :
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros HPp Hm d s mo RNG A k HP. exact (Hm (HPp _ _ _ _ _ _ HP) d s mo RNG A k HP). Qed.

                                                                       
  Lemma WD_oid : forall Xdrv slot hn z ds d, CAPS Xdrv d -> D17b.ASU.MokA.MokWantD2.WD (Some (slot, hn, z, ds)) d ->
    OIdef.OI_D (ZO_def z ds).
  Proof.
    intros Xdrv slot hn z ds d HC HW. cbn in HW.
    destruct (D17b.ASU.MokA.MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [_ Ho]; [rewrite HW; reflexivity| exact Ho].
  Qed.

                                                                           
  Lemma store_same_T : forall slot hn z ds z' ds' hn' Xdrv kb c,
    LibInvD.def_blks ds' = LibInvD.def_blks ds -> OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB Xdrv kb c (FW Xdrv (Some (slot, hn, z, ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
           (fun _ => DB Xdrv kb c (CAPS Xdrv)).
  Proof.
    intros slot hn z ds z' ds' hn' Xdrv kb c Hb Ho. unfold hstore. apply D17b.ASU.MokA.MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & (HC & HW) & H1 & H2). split; [exact (D17b.ASU.MokA.MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
    split; [apply (D17b.ASU.MokA.MokPrimA.DINV_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD); reflexivity|].
    split; [| split; assumption].
    cbn in HW. destruct (D17b.ASU.MokA.MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [Hi _]; [rewrite HW; reflexivity|].
    apply (CSET Xdrv [] [] d slot {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} HC Hi).
    - intros Hk. cbn in Hk. discriminate Hk.
    - exact Ho.
    - intros bs [E|E]; discriminate E.
    - unfold D17b.ASU.MokA.MokCapsA.slotA. rewrite HW. cbn [h_p LibInvD.obj_blks]. rewrite Hb. apply Permutation_refl.
  Qed.

  Lemma VMP_hd_get : forall id, VMP (hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold hd_get. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_tget|]. intros t. apply D17b.ASU.MokA.MokPrimA.VMP_ret'.
  Qed.

                                                     
  Ltac vstep F HF :=
    lazymatch goal with
    | |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (bindD ?m _) _ =>
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
        [ first [ exact (D17b.ASU.MokA.MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_u32 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_flag NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_tget NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_bounded NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_stage NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ _ _ F HF)
                | exact (VMP_hd_get _ _ _ _ F HF) ]
        | intros ?]
    end.

  Lemma ret_end {X} (a : X) Xdrv kb c F : c >= 0 -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof. intros Hc HF. apply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| exact HF]. Qed.

  Lemma want_def_at : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (want_def DMAL afreeD psa_so set_so_psa)
           (fun w => DB Xdrv kb (3 + match w with Some _ => 1 | None => 0 end) (FW Xdrv w)).
  Proof.
    intros Xdrv kb. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (D17b.ASU.MokA.MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR INIT_DEF
                Xdrv kb 3); lia| |].
    - intros d s mo RNG A k HB. exact HB.
    - intros w d s mo RNG A k (HD & (HF & _) & H1 & H2). split; [exact HD| split; [exact HF| split; assumption]].
  Qed.

                                                                                                                     
                                        
  Theorem ARM_T_11 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 11%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_query.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    destruct (deflatePending14_m ds) as [[rc0 pending] bits].
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    apply ret_end; [lia| intros d [HC _]; exact HC].
  Qed.

                             
  Theorem ARM_T_13 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 13%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_reset_r2.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
                                                                                                                               
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E.
    destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) ds' zr E Ho) as [Hb Ho'].
    cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u].
    vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.
                                                                                           
  Theorem ARM_T_9 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 9%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_prime.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [exact (D17b.ASU.MokA.MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros bb].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [exact (D17b.ASU.MokA.MokPrimA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros value].
    cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    destruct (deflatePending14_m ds) as [[r0 pending0] b0]. cbv beta iota.
    destruct (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:Er.
      destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) dsr zr Er Ho) as [Hb1 Ho1]. cbv beta iota.
      lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) dsr hn Xdrv kb 4 Hb1 Ho1)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m dsr (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2.prime_facts dsr (Z.of_N bb) value ds2 rc2 Ep Ho1) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
          [apply (store_same_T slot hn z ds (zr_strm zr) ds2 _ Xdrv kb 4); [rewrite Hb2; exact Hb1| exact Ho2]| intros u].
        vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
    - cbv beta iota.
      lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds hn Xdrv kb 4 eq_refl Ho)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m ds (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2.prime_facts ds (Z.of_N bb) value ds2 rc2 Ep Ho) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds2 _ Xdrv kb 4 Hb2 Ho2)| intros u].
        vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.

                                                                           
  Theorem ARM_T_10 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 10%N.
  Proof.
    ltac2:(KReplay.run1z (kr_t_MokArmsDef2 ()) [] "#%Cyp%1p%2p%3p%4p'2g0000p,4NMAXp,2rcp,4RESVp,2B6p,2L6p,2B8p,3NL0p,3NA0p,2N0p,2Y0p,5K_SECp,1Hp,4OWNAg001LS10g002aS11g003?S12Q!s%$g003dS13O1O1S14!s,%5g004IS16g004gS17!sO%5ES18!s]$!sU$!sR%9g005jS1:g006JS1;O1g0076S1<Q!s3'VS1=g0084S1>!s8$8RS1?Q!s3&90S1@g009TS1A!s;':?S1Bg00:^S1CQ1Cg00;>S1Dg00;^S1EQ1>g00<IS1FQ1>Q16O2S1Gg00<lS1HQ1GO4g00=SS1IO7g00>3Q!t'&Q1DO2S1Jg00>Uf0f2g00?GS1Kg00?aS1Lg00@AS1MO2g00@aS1NQ!s;$A;f0f2O2Q1MO3dg00Ag!tI%f1O3O4S1Oi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2g00BFS1PQ16!u7$f0i237__arith!sI$3Q1:!vd$Q!vl&Q1=!u;&!v]%Q1@!uN,BQ!vI$Q1DQ!v?$Q1GQ1HQ!v@&5O2O4Q1IO7Q1JQ1O!ts%!tg%!t^%Q!tY&5O2f0!tN'<g00BbS1Qg00CBS1RQ1>O2O1!wG%DNS1S!zk&g00EkS1Tg00G1S1Ug00H9S1Vg00H[S1W!sZ'Ijg00K=S1XQ1Rg00LK!{M/O2S1Yg00MXS1Z!s?$!x~$NcS1[g00OnS1\O6Q1VQ1W!s@$Q=S1]Q!ss$Q1TQ1U!s+$>g00RM!s=/O4S1^!s1$VQ1Wg00S\S1_!s_1>O5S1`f1Q1Q!s%%g00TiS1a!uk$S1bg00UGS1cO2S1dg00V_S1eQ1`f0!sV$bQ1cQ!sg+a!w>$!s4$LQ1`g00XES1fg00XcS1gg00YAS1hf7!u>$ZKS1if7O1O2!s6$[VS1j!tm2g00\dS1kO6S1lQ!um3<!xv&>g00^:Q!v~'_IS1mg00`PS1nO4S1o!sQ,!sh2a!sc%aW!s=/g00bmS1pg00d1S1qO6S1r!sR$!sd9e9!s=17Q18!s%$!#3<%S1sO5S1t!si5g00fNS1u!sn%glS1v!u<+i=S1w!v=$3S1xQ1u!w%$eg00j]S1y!v~%l4S1zf0f8g00mRS1{f3g00njS1|f2O1f6O3S1}g00oHS1~f1O1O4!u=4C!tM$10^S20!s@%f7g011oS21g0136S22g014>S23f0O1f1O2S24g015VS25f6g0163S26O2O6!su$!t/97=S27!s@'[Q1\g018MS28!sE%8jS29g01:9S2:g01:ZS2;g01;9S2<Q2<Q1MQ!s/+!s2$O8S2=Q2:Q2;!sC&!sI8>!sI&!s=-!sI3?!sl,!s%/!sx'O8S2@!sl,!s%+!sO-O8S2A!tZ6!sI2B!t70!sl8C!t73!so/!sI%D!tZ6!ut-O8S2E!uH3!t73!v30!uH2!sF-!s`2!t1,g01;YS2FO2S2GO2!s$81S2HQ!xN'<:S2Ig01=MS2J!{?$1!sB%Q29!t;$!u%%?!uR0!u22!uR%K!sI$!vi%!vL%DQ!tR21S2L!t+'IQ1~f4!t>;;Q!wO/!uy7!vX1!tX0M!tF&S2N!tC%O!ue+>TS2Pg01?gS2QQ1>f6O2S2R!tS>!wN9S2S!tv3!sI5T!sI$A!u|/1S2U!t9'PQ1|f5!ux=!xs/!y;0S2V!sI$S!t$,1S2W!vx+g01A4S2Xf!#5?$2Y!t-7!wu%!}<%!xL4!t@5Z!t:$S2[!uA/\!uA+g01BJS2]Q2Rg01BgS2^!tL$2O1g01DCS2_O3!s$5S2`!s/$5!#4O=EGS2a!#4O-!u>'=!u84@!w7'!zG5F!zG0!u6&bQ2Xf!tq%FYS2cf2O1O7!tZ>H3S2d!tZ13f3O1!u7@IKS2e!s[34!s[BJ^S2f!s@'YQ!#?k,1KlS2gQ2c!yR$!#8%$!#=82Q1L!sm%M4S2hg01MQS2iQ2Xf6!si$MnS2jO2Q!s:/OCS2kO2O2g01P`S2lg01R4S2mn010!s#$20000O6pB!s-$8!s-AS2n!s9,S2oi241xi253ds'i262zrn2001124000121125126i273gzhpB0127O8i282fl!s4$8O8i292oc!s4$9O8i2:3inb!s5$:O8S2p!tw01i2;2p0i2<4sloti2=2hn!tA&;!tA'<12=i2>1pi2?1z!sD&>!sD';12?i2@1di2A2ds!sE&@!sE'>12AQ1li2B1wn10112B00021!sJ%i2C1t!tk$CS2q!v%$12Bg01SLS2r!#Mp+!#MdWf1f0Q15g01T_!xf+O3S2sg01V0S2tQ10f2f0!x<$VKf0O1O2!tQ$@O?S2u!#F8&Q!tYe2f1g01W^S2vQ11!#BA+S2w!t4%Q1>f0!sA$3O1Q16!vJ/0!vJ$O2S2xQ2sQ!u-%3!u-&X;S2yf1f!sF$z!u6'S2{O?S2|!vo%Q1>!u:iQ16!vR$O1O?!{$'}g01YO!tP%!vP+!#K0'!||'T!}#$^Q2qQ2|Q1T!t^f3f2Q2vQ!v`/1!v`B!v],4!vO%~Q2y!xq%!xh,!uO%!vRi3f2!vR&3!vR,g01[7!wTg2xQ2{g01\PS3!{0&O@!w2$!#MN$1^2S31!wP2!uMg4f3Q!zK/5!xk$!z=,O?!wZ'!#N,&dQ!#N;KQ1fQ1gQ1hf8O1Q1if8!#;j$Q1lQ!#4n2!#4Z6!#4P6!#4E9!#4@4!v>i5f4!xe&5!xe,O7f1!v2$!v,'!wax6f5!{|'!{q%O2S3!{_-7!wq%yg01_JS33Q1Wf1O!{i2!wy]9!wy%9!wy{!vAg7f6!wd&7!wd00!uj$!ub+!wgz:f9Q!wW/;!wW&Q!wR$g01_lS34!wE%f2f1O4!wd8!wVJ;!wV%;!wVe!uti;f:!wB&;!wB/pB112@f0!uN$!uF+!wK}>f=!wK0?!wK0Q!wF'!s/$bQ1cf3f2O4!wS<!wE'2!wE3=!wE%=!wE,!#[P;Q!#[3AQ!#Zh<Q!#Z@6Q1u!sA$!#Z6%Q1wf5O1O3!#Z-'Q1y!tz$zf0f6Q1{f3Q!#Yr%7O3Q!#Yj'2o!#EZ6!#ES&!#EM&!#EG&!#E@&!yzE!x7i?f>!yf&?!yf5!s+$?f0!yf13!#54'O2S35!x[5!s/$aQ1>!xd,f0O4!#@m$35O1g01`!#JZ%b4S36Q22!}`$2O1S37!xr3?!xr%?!xr~!xrN4!xr<5Q1}Q!#_Q?Q!#_L':Q21Q24Q25f9Q!#^}@Q!#^x0!#Rl&H!#X2+2Jf:!#U8$!#RG&!#M,-!z<e!y}fBfA!#36/C!#36A!yY,5f4O4f3O4f2!#3C6!{jgCfB!{j&C!{j,Q2sQ1Xg01c@g01d6g01eD!t>iHfG!v'0If0O2S38!v-H;f:O4f9O4f8O4O2S39!v1/f5f4f3f2f1f0OEQ2tg01fOS3:!u&b!zO%fIf6!t0,ODQ2t!u9+6!x>&9f6O2O2!s>$PQ2vf1Q32O2fHO2Q1PfH!t''!#Xo$Q!~[%:f9O2O1f0Q!txkKf8f7!t|'!tx/Lf9!z8J>f=O4f<O4f;!z8$9!uN14!uN%K!uN%K!uN2!t>+Mf:!t>J?f>O4!tB'O2f:!t>15!t>%L!t>%L!t>/!vd&>f=!vd&!tI%Of<!tIJAf@O4f?O4f>!tI$<!tI+0fPf=!slJBfAO4!sp'O2!s^%!u5'9!u5%P!u5%P!u56BfAO2O1pB1000f0Q10fRf?!tJJEfDO4fCO4fB!tJ$@!tJ/<!tJ%S!tJ%S!tJ/g01gefUfGfFfEfDfB!{@$8i2D3_H0!|c$Di2E2HW!s2$Ei2F2HC!s2$F!#Tb$n20!#6+&12!s/&i2G2!sd&G!sL=!sF%i2H2_H!s2$H!sREI1k!s1$Ii2J1A!s1$Ji2K3RNG!s3$Ki2L2mo!s2$Li2M1s!s1$M!~}%Q37!#<F+@!#<F$@!#<F&LQ1L!#D\xEfD!#5G/F!#5G$;!xHH8f7O4f6O4f5!#5G$<!#8R2L!#M|%!#>W~!#>W9x!#>H78!#D</9!#D<-!#>U@=!#>U+<!#>Uf=!#>U~!y2iFfE!#<k%F!#^T,3=O7f0g01iHS3>!w1$kfDfC!y]0E!y]%?!y]H7!yY'f4!#?-+S3@!y]%S3A!$,V_g01jlS3B!tx$F!v8$wO2S3C!$,i&!#VJ&O3g01kOS3DQ1G!$,{Ag01l6S3EQ32!$/[%!$-$%2sQ3@!|Z+1!#5y%<!s0$10fGf2O2!#6?$Hf3!#=-'4O2f1!#3n$!s+$!#4n60!#3t-!|p&8!#bl4!#H?~!#H?26O1O3S3F!|x87!|x08!|x-S3G!|{B<!|{,;!|{g<!|{WS3HO8S3I!}%%S3J!}+'S3K!}/'!|tf!|I&3AO?!wv+!#7~q3;Q2y!#g>$!#jd'3LO?S3M!#g8nEfD!#36%E!#g8/lR!#DgcmQ1n!#3k03?Q2y!#mA$!uJ'Q30fDf2O2OB!{`,!|-3!{a'3KQ3MQ1a!#5~i!#5S-G!#MX%!#gb$!w8,NO?S3O!w8&3=g01ml!v8dpQ1q!x\'3LQ30fEf3!uy%a!ut;tQ3JQ3O!utiGfF!ut0H!ut'6!ut1PO?S3Q!z-oGfF!z-&G!z-0oH!vtds!xC'3NQ30fFf4O2OA!vq8uQ1>Q3FQ3HQ3QQ1u!#Q<r38Q2y!#iR$!#wi,3R!vhoHfG!vh&H!#>$-Sg020c!#88%!xW'3PQ30fGf5!#7<$uQ3G!#8K'O2S3TQ1KQ3T!xt$1NQ3TQ1zf1!#BW$4Q1|f3!#BW+2O!#\o$3!#95,!sY'3f:Q1{f6!$/L%f;!sY%4!sY+!#G6wLfK!{40M!{4';f!#dJ4!#;6%f1!#:mA@!#:m+?!#:mf@!$2S-!$5h08!sA/O!$31+!$4\$:O2S3U!sG,!$3R09!sb/!$2m'!$2\'!$1d+Q2]Q3UQ!$1Z+Q!$1U8!#<]I!x$iMfL!{&&M!#d]-i2N2EdpB112Nf1!y{36f=Q1{f9Q1|f8O1f>!y{%7O1O4Q34!sU%f1f0O4O3g022Jf7f>Q1{f:!vP&f?!sY%8O1!#Zz$f<O8!yS$NQ1<Q1aO1g023eS3Vf2O1Q3Vf>O1O3Q2tg0257S3W!$3I$26HS3X!{y$!#U8&!sh+Q3Vf3!s,%?!sc&Q3W!s9%Xf3O1O2!{uyQfP!{u0R!{u'@!{u3!{g@C!{g$2!$5D%f4O2Q25fB!{rgC!{r=;!{r@=O2S3Y!{r;<!{r8IQ2X!$?[0!{{2YQ2^!sG$!{{D!uj<!$:J1bQ2Xf5O1!$7W&!$9U;Q!$9P46!$8s>Q!$9K47!sVA!$9F6Q!$9A$8!$9AAQ2h!$8{%9O1Q!$92,!s5$k!{X%lQ!$8{Z!s-,!t:$!{]dRfQ!#3R%R!#|52!}J05!s,%A!}J-6!}J%6!}J$!#>k3!{}1F!{},6O1f7!{}%E!{}$S3ZO6S3[!|'`F!|'=>!|'@@O2S3\!|';?!|'=7!|'>\Q2^!$Uq&!|'>S3]O5S3^!|1Q8!|1%8O1O7S3_!|4N9!|4R:O1O5S3`!|7X;O1O6S3a!|:H<!|:1<!|:@S3b!|='S3c!{x'S3d!s1,eO8S3f!s4'g!s?,h!s1,i!|MfTfS!#9+/U!#9+&C!#FD2jQ1C!t?fUfTQ11Q14O1S3k!tA$O1O?S3l!uM%!vt$!t4i6!t++!vP'mg027S!#hs%C!~'+Q3Z!v#%kf1f0O<!x`$!~n83^Q3hQ3l!v&iVfUQ!uz%V!uz%n!uzoVfU!uz&V!#N2-29<S3o!t'bp,3IORp,7OWNA_soQ1pQ3]!w=$!xC+g02:US3p!wI$D!vr>_Q3gQ3n!vriWfV!tQ&W!vr%q!vroWfV!vr&W!#{',!vmwg02<9!#6/43!yK1Q3p!xL$!v}>!#9s8!$Uv-!s+%ZQ2NO!$S6%!#8['g02=R!#6x&!$We9Z!$VQ%!$]:1!$VQ,3r!$TV&!$VR,!t2/>n!t2B!$YV$!$U]$!$Wu-V!$\f3!sd%g02@Kg02AQ!t#B=!u93!$Y{1!$\x-A!tG'!tA8Q2Ig02Bj!t?0!#<$3S3sO5Q3eQ3q!{ViXfW!x}&X!{V%t!#5C&u!{YiXfW!{Y&X!#6I-v!{\xQ3s!}x1Q3p!|y$!#3F>`Q3dQ3t!vniYfX!tL&Y!vn%w!uh'x!vniYfX!vn&Y!$/N-ig02DGS3y!#@F&1g02E^O2!#yI:!ucgZfY!uc&ZO1!#xS%!$tP1CO5f0!#3KK!$h~0!~d2z!sI$C!sO,!sL+!sO2{!sx-MQ2:Q!#3G%M!}7'!$`q42!#F$'S3|O5Q!$a~8!ty-!t\/3{!sy11S3}Q16g02G7S3~Q!w[%<!~3%O7!#CS,101!wPi[fZ!wP&[!#L51!|uy|!{O1Q3p!zM$Dg02HN!t?w}Q16Q!vj+;!vj%!tS9Fi2O1bn0112O01!w+%pB212O!{l73t!~`$xO7e!#3&=aQ3cQ3w!|Em2w!|E+!#?GnZfY!~|&Z!#C;/Ii!t$,!%0pcp,5REQOKg02K!s3+O1p,3AMRp,3RPR!#Lr+!wj$!ud%YO1!%+Nf3C!%+FH2w!#}D+g02LW!tO%N!w0$gQ16O3S40g02N7!s9'>Q1>p-0f!s<$SS41g02O0Q41!yd$?0003!#}>%!s'$i2P1epB012Pg02OLQ16f0O6Q!s^%hQ41f0O2i2Q2H!ti%Q!#}j$g02PGQ40O1eOJ!zC$>!y|$b!y11!vKa3CQ!$$nFQ3E!t@$!$$i110f[f0!s:%012F!$#m&i2R3u''!s5$RO<i2S2u!s4%SO<i2T2a5!s4$TO<!#c-63uf0O1Q3fQ3vO7ei2U2a4!sW$UO<i2V2a3!s4$VO<i2W1u!s3$W!sr:j!#TC83[Q3iO8Q3m!t0$X3Ho!tp%Xi2Y2H!$lv$Y!$&V11!$7L-212V!sL$N!s+$!#~d$5!sX-12>!sX%12@12?f0O!vl%N!s+$>i2Z2a!#RZ$Z!u291aQ!#r6&!v/%IQ3S!t}$[2a!$+N$[O<i2\2a!wG%\O<i2]1a!s3$]O<!#556i2^2H!$9+$^O7i2_1W!s?$_!s9$!$9^$?!s+$=!s+$<!uH%i2`1n!uM3`!sQ'>!um9>!sFE!$1L%!uV%!$2]&!$h~,6O2S4!#V:&2~Q2yg02P`S43Q1WO!s|$O2S4!y5%@!{sbB!{y&1GO3!{~L4!$1i444!#X8%5!$1i&!t}'!$1n%6!$1n+7!$1n&!sI'!$1s[i2a1o!$e~$a01!$e~&!sq%CO<!s-$B!z$92ug02QB!#]>61[Q1\O6Q2}O7e!sb<R[!sb<Q19O7!se%i2b2k!|i%bi2c4Xdrv!s4$cODo").
Qed.
                                                                                              
  Lemma CDF_vm : forall Xdrv a, D17b.ASU.MokA.MokPrimA.vstable (CDF Xdrv a).
  Proof.
    intros Xdrv [[dd|] rc0] d d' HI Hv; cbn [CDF fst snd] in HI |- *.
    - destruct HI as (Hr & Ho & HC). split; [exact Hr| split; [exact Ho| eapply D17b.ASU.MokA.MokCapsKitA.flaws_vm; eassumption]].
    - exact (CAPS_vm Xdrv _ _ HI Hv).
  Qed.

  Theorem ARM_T_12 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 12%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_copy.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (D17b.ASU.MokA.MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR
                INIT_DEF Xdrv kb 3); lia| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [[HC _] _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & ((HC & HW) & _) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 4 (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokWantD2.TB d)).
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [apply (D17b.ASU.MokA.MokRunB.zalloc_G NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR SIZEOF_z_stream Xdrv kb
                  4 (CAPS Xdrv) D17b.ASU.MokA.MokWantD2.TB); [lia| exact (FLC Xdrv)| intros p d Ht; exact Ht]| |].
      - intros d s mo RNG A k (HD & ((HC & _) & Ht) & H1 & H2). rewrite D17b.ASU.MokA.MokWantD2.kinc_stream, Z.add_0_r.
        split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Ht].
      - intros a d s mo RNG A k ((HD & HC & H1 & H2) & Ht). split; [exact HD| split; [split; [exact HC| exact Ht]| split; assumption]]. }
    intros ok. destruct (negb ok); [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokWantD2.ZLA NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK RPR _ req_fa G0 _ Xdrv kb 0 4 d0
                   (CAPS Xdrv d0 /\ D17b.ASU.MokA.MokWantD2.TB d0) (fun _ => 0) (CDF Xdrv) (Z.le_refl 0))| |].
      - intros [HC Ht] ans gh E. cbv beta in E. destruct (COPY_DEF Xdrv d0 z ds ans gh HC Ht Ho E) as [HL HF].
        pose proof (D17b.ASU.MokA.MokDefLogA.deflateCopy_nlarge _ _ _ _ _ _ E) as Hn. rewrite <- D17b.ASU.MokA.MokPrimA.nlarge_rev in Hn.
        split; [exact HL| split; [lia| split; [lia| exact HF]]].
      - intros d s mo RNG A k (-> & HD & (HC & Ht) & H1 & H2). split; [reflexivity|]. split; [split; [exact HC| exact Ht]|].
        split; [exact HD| split; lia].
      - intros ra d s mo RNG A k HB. exact HB. }
    intros [od rc0]. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { exact (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so Lz _ Xdrv kb (0 + 0) _ (CDF_vm Xdrv (od, rc0))). }
    intros u. destruct od as [dd|]; cbn [fst snd CDF].
    - lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b eqn:Erc end.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
        { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := fun d s mo RNG A k =>
              (rc0 = Z_OK /\ OIdef.OI_D (ZO_def z dd)) /\ DB Xdrv kb (0 + 0) (capsp Xdrv (LibInvD.def_blks dd)) d s mo RNG A k);
            [| intros d s mo RNG A k (HD & (Hr & Ho' & HC) & H1 & H2); split; [split; [exact Hr| exact Ho']| split; [exact HD| split; [exact HC| split; assumption]]]
             | intros ra d s mo RNG A k HB; exact HB].
          apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros [_ Ho'].
          eapply D17b.ASU.MokA.MokPutLibA.hput_lib_caps_DB; first [eassumption| lia| discriminate| reflexivity| (cbn [LibInvD.obj_blks]; apply Permutation_refl)]. }
        intros slot2. apply ret_end; [lia| intros d [HC _]; exact HC].
      + apply D17b.ASU.MokA.MokPrimA.dspecT_false. intros d s mo RNG A k (_ & (Hr & _) & _). cbn [snd] in Hr. rewrite Hr in Erc. discriminate Erc.
    - apply ret_end; [lia| intros d HC; exact HC].
  Qed.
End ArmsDef2.
