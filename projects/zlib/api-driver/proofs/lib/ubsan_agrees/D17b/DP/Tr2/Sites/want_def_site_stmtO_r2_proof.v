(*                           (api r2          PLAIN, pin                     , lps         ): THE PROOF of the site
                                          (         ,         ) at the concrete instance librep := Tr2/LibRepP.librepP srep_def
   srep_inf trep tfp, hp := hpP (        R7,    ;                     ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites.want_def_site_stmtO_r2_proof (   ).                 11-15 proof w2
   D17b/DP/Sp/A_wantdefO.v (want_def_siteO, the plain-tactic source), the same steps: first pass by                   with
                             , then the edits marked "r2:" in place. r2 changes:
   - the r2 vocabulary Tr2/{PSpFrame, ArmStmtP, LibRepP}, the r2 libraries Tr2/Sp/{P_aflag, P_mut_lib, PA_fr_lib, PA_lib, PA_minv,
     PA_model, PA_sites, PA_hnO} (       /       , built in      ), the r2 walk Tr2/Sp/H_wantdefP (              );
   - V at SPF + 520 (11-15: 536), V's end SPF + P_LOCALS_OFF = SPF + 1168 (11-15: 1184), the hn cell SPF + 280 (11-15: 296), the
     band in two pieces (pconsts_transport's r2 form,    ), pactx_ok's seventh conjunct (           C1);
   - the shared lemmas not built for r2 enter as R3 site hypotheses: PA_zsite.zalloc_siteP -> sites/zalloc_siteA_r2;
     PA_grow2.minvc_close_grow2P (librepGP) -> sites/zinl_close2O_r2 (librepG,       's LibRepGrant_r2); the tail WD_TAIL_O ->
     sites/want_def_tail_stmtO_r2; TW (towrite_stmt) enters with zalloc_siteA_r2's premises (11-15 PA_zsite's Section had it).
   Section hypotheses: the 11-15 A_wantdefO.v l.176-186 ones (srep_def_frame, srep_inf_frame, trep_frame, trep_fp, MALLOC) and the
   R3 sites above (want_def_tail_stmtO_r2 for 11-15 WD_TAIL_O l.187, zalloc_siteA_r2, zinl_close2O_r2) and TW. *)
(*                    (G2 ORIG_S): IMPORT EDITION of the draft below (no proof line changed), by                       and
   orig/drafts/rules/imp_fix_<stem>            the Require sentences put in the mover's per-module form for the modules
                        ab8704f8 named: PSpMD is SHARED (DP.Sp, image free); LibRepP / ZKillPend are Orig/DslSpec twins. *)
(*                    (G2 ORIG_S, the want_def site family, INLINED-FRAME EDITION, DRAFT r0, NOT COMPILED): THE want_def
   SITE in the ORIGINAL plain image, A_wantdefO_stmt.want_def_site_stmtO from want_def_tail_stmtO (A_wantdefOT). Made from the
   lead tree's DP/Sp/A_wantdefP.v (       , 589 lines): its first 247 lines (the model facts, pieces_lo, choices5) by
                         and                                             (every rule's count checked; the Orig/ imports, the
   names *O, V's end by P_LOCALS_OFF, want_def_mP_unfold moved here from the statement file); the theorem written by hand
   (orig/drafts/work/A_wantdefO.thm.v) with these edits of P's proof:
     - want_def is called at sp = SPF, its frame at SPF - 80 is the only frame below SPF; the saved s0 is the arm's x8;
     - the hn word at SPF + 296 is carried from the site's entry to the tail (hget: the footprint below SPF and V's cursor;
       dsl_zalloc: its presP; the inlined new_stream and choices: their footprints) and, on a hit, stored through
       (H_wantdefP.wdp_hitN, sp <= hn): the common close POST takes the footprint W as a parameter, with the hn interval
       when hn <> 0;
     - the window is hnWinO: presP_arm's winVP widened (PA_hnO.presP_weakenO), the hit's store by PA_hnO.presP_storeO;
     - the band (PCONSTS_any): carried by PA_minv.pconsts_transport over each munch and by the presP of dsl_zalloc, and
       handed to minvc_close_arm / minvc_close_grow2P / the refused path's hand-made MemInvPc.
   OPEN for the compile: unit-d's PA_zsite.zalloc_siteP Orig/ edition (its post's shape is taken as on P; the band is
   passed by goal in case it asks for it), u0's mover row for H_wantdefP (Require A_wantdefP_stmt -> A_wantdefO_stmt). *)
(*         (Part D,           ): THE want_def SITE P, proved: A_wantdefP_stmt.want_def_site_stmtP from want_def_tail_stmtP
   (the create tail, a named hypothesis as U's WD_TAIL), in A_wantdef's shape. Machine: H_wantdefP (the plain walk),
   P_mut_lib.tr_hget (dsl_hget), PA_zsite.zalloc_siteP (dsl_zalloc); relation: PA_fr_lib's frames, PA_minv.minvc_close_arm
   (hit), PA_grow2.minvc_close_grow2P (create, the ruled librepGP premise); model: ArmD.A26D's runs, PA_model.u8_sim, and the
   kit's circular scan vs V's (P_mut_model.hscan_mscan, restated). The relation is librepPx (LibRepP) with its ten laws. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Keeps F_fmt_fp_lib Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.   (* shared, image free: the mover's form *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag P_mut_lib PA_fr_lib PA_lib PA_minv PA_model PA_sites PA_hnO H_wantdefP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ArmKitP ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 zinl_close2O_r2 zalloc_siteA_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import want_def_site_stmtO_r2 want_def_tail_stmtO_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_want_def_site_stmtO_r2_proof () := KReplay.lz_vm "##g5I47Corelib4Init9Datatypes3nat00C!sE;7nat_ind!sf,7Numbers7BinNums1Z00!t+<4list00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees6Common3Dsl8DslState6handle00I8!swU7DslZlib4zobj!u&?prod00C9!t1YSpec5VmRep6hs_rel!t725Logic2eq!w<>6lengthK!w{@2!sEA1!tF83and00C56Stdlib6ZArith6BinInt1Z2leK!xX?1!s`>t!s`@2!sD=8positive!sKI3!x$<6option!xJ/!tX4N00C!zLj5hscanC!zI^2Lz!vo<4to_N!sD,N!sD+Nat1N6modulo!w9>N02C<!tiU4D17b2DP3Tr22Sp9P_mut_lib5mscanK!wBC1!sHD!zv3!{w,!yt==mod_pos_bound!t1<!#3u$1I4!sm&9micromega:ZM!s1';!t&%!v-$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eK!#7%/!ul3uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sou!vG?bool00K!sFA1!t@A=!t@0C!y7<4find!{7<!}v&!sF<3ad!sc44Znat3N2Z3inj!~x<!s`$!|p78eq_ind_r!#3y<of!#3y-!sD2?add_mod_idemp_l!{dF7!y<I!#:I85False!#:K4!u}%Z2N2id!wE6;ZifyClasses7rew_iff!wM=of_nat!smB5mkrel!vs87iff_sym!ts85Nat2Z7inj!tS7!sI-9is_nonneg!tX69SatDivModCZ!wF$!sP%!sW'!uQ;7div_mo!xz93not!z:=mul!sC=div!#7M@neg!#7M$!sM+5!u>$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!#9&74True01!#C0V3Lib9LiaTuning9zify_done!#8]?2!{YF8!sJF5!{}I3!#7,D!t`G3!#3N;!zX$mod!sGA!#485!x|,eqb!#B,j6h_kind!sufBytes4nthN!tjk7h_empty!#6t;4succ!#BNo3hk!}r-5Lists7ListDef3nth!#5&<to_nat!#L-^7VmCells5hzero!uk<!t8'!#6<@;!#7'%_re!#3@<3max!#7+Dapp!sK68ZifyInst@!#7t$_!te%_eq!sS+!{?/7N!sD$Z!t=B3inj!t;?7Inj_N!sm8!sJ1Z_Z!#M0?3!v3=rem!}RAiff!u=B6!vT$2!smArem!#MI<!#N8+!#PF<8max_spec!#RK8or!sb>9quot_rem'!sI<4quo!#8w=Arem!#9i$_pos_pos!sRL!#<0>3opp!soHneg!tCLneg!tC0!sR4<!v,$!#;cDrem!sL+!#;Gc<!#;G'_qr!#>p76!#Dl$!xp=eqb!xp7!#\9,reflect!#CX:N2Z8inj_succ!#OHA!#;=6!#OH:2!#<[C5Psatz06!sOK!sxL4!#=W=3Pol!#M\7!u>;!sRO3!tpK5!sOK7!#AO?3!#ZVF!#PdE6!sIE!#AKE5!#AKE6C=!#=B`5SitesLwant_def_site_stmtO_r2_proof4Scan<!#a;$_kindW!|h3Peano2lt!{w8!#J9$6inj_l!#=d_8KitFacts8nthN_nth".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** small model facts (A26_model / A_wantdef / A_lib / A_keep restated: those files are bound to the UBSan image)  *)
(* ===================================================================== *)
Lemma upd_pr_updW : forall (d : DS) p1 r1 p2 r2, upd_pr (upd_pr d p1 r1) p2 r2 = upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pcW : forall (d : DS) p r, d_pc (upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rngW : forall (d : DS) p r, d_rng (upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_feW : forall (d : DS) p r, d_fe (upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_transW : forall d1 d2 d3, prstep d1 d2 -> prstep d2 d3 -> prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_updW.
  rewrite upd_pr_pcW, upd_pr_feW in B2. rewrite upd_pr_rngW in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma choiceD_prstepW : forall n d, prstep d (snd (choiceD n d)).
Proof. intros n d. unfold choiceD. pose proof (u8D_prstep d). destruct (u8D d); exact H. Qed.
Lemma zgrant_mfW : forall (d : DS) p t, d_pc d <= d_fe d -> mf 0 d (zgrant d p t).
Proof.
  intros d p t LE. unfold zgrant. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.
Definition pwordW (slot : N) (hs : list (Z * Z * Z)) : Z := snd (fst (nth (N.to_nat slot) hs (0, 0, 0))).
Lemma pws_pwordW : forall c slot, nthN slot (pws c) 0 = pwordW slot (mv_h c).
Proof.
  intros c slot. unfold pws, pwordW. rewrite nthN_nth.
  rewrite <- (map_nth (fun x : Z * Z * Z => snd (fst x)) (mv_h c) (0, 0, 0) (N.to_nat slot)). cbn [fst snd]. reflexivity.
Qed.
Lemma fresh_apartW {rc : runConstT} : forall st (LB LA LBL : list block) (b b' : block) m,
  RHEAP st (LB ++ (b :: LA) ++ LBL) m -> In b' (LB ++ LA ++ LBL) ->
  blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b.
Proof.
  intros st LB LA LBL b b' m HP Hb'.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND' : List.NoDup (map blk_id (b :: (LB ++ LA ++ LBL)))).
  { eapply Permutation_NoDup; [| exact ND]. apply Permutation_map. apply Permutation_sym. apply Permutation_middle. }
  cbn [map] in ND'. inversion ND' as [|x l NI ND'']; subst.
  assert (NE : blk_id b <> blk_id b') by (intros E; apply NI; rewrite E; apply in_map; exact Hb').
  eapply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [apply in_or_app; right; left; reflexivity| | exact NE].
  apply in_app_or in Hb'. destruct Hb' as [H|H]; [apply in_or_app; left; exact H|]. apply in_or_app; right; right; exact H.
Qed.

(** the kit's circular scan vs V's (P_mut_model.hscan_mscan, restated: P_mut_model is an old-design file) *)
Section Scan.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Lemma hs_rel_kindW : forall dh mh i, hs_rel hp dh mh -> (i < length dh)%nat -> hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.
  Lemma hscan_mscanW : forall k i b kind dh mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan DslZlib.Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof.
    ltac2:(KReplay.run1z (kr_t_want_def_site_stmtO_r2_proof ()) [] "#&`&p%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000OQ!s-$10S11Q!s%$g001NS12g001nS13g003?S14O1O1S15Q!s@$4BS16Q16!sY%O2!s'$S17O1S18g004bQ14p,2hpf1f0O4S19g005kS1:!t?%6ES1;Q13Q14O1f2O2g006eS1<Q!s%Og007DS1=!tj%>O1S1?O1S1@O1S1AO1S1B!sA%CO1S1DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO3S1Lg007cS1Mg008>S1Ng008ZS1Of5!tv$98S1Pf5g009TS1Qg00:2S1RQ!s%7g00:WS1S!tU%TO1S1UO1S1VO1!s$'S1WO2O2S1XQ1NQ1Of7O2S1YQ1:g00;<S1Zg00;^S1[O1g00<<S1\Q14g00=JS1]f9g00>IS1^f8!sG$>gS1_Q1^f7!s5$?GQ1VO1S1`O2S1af6f5O7Q1Z!x%$ZQ!s|&?eS1bf9f8f7f6f4O5g00A8S1cQ1[Q1^f0O!xO$dg00AZS1e!s^$i201xi211sn10112000021012100O3pB1000!s+5i222mhpB1122i232d!s2%3i244kind!s4$4i251b!s1$5i261i!s1$6S1fi271kpB0127Q!zr'Q15Q18Q19Q1LQ1XQ1Yg00B<S1g!uY'Q!u%&O2Q1:!s;,\Q14Q1]Q1=Q!v^%Q!v@9Q1bQ1=!v<,Q1d!sx'!uq7ei282I0!tt$8i291B!s1$9i2:1L!s1$:i2;1R!s1$;!s+$2!s+$3!s+$4!s+$5!s+$6Q10Q1f!uaBVS1hf7Q1Q!xZ&ig00C=S1jg00C]S1kO1Q12Q1k!x[$DIS1lQ11!s3%gS1m!s3'EES1ng00EiS1o!s;'FTS1pg00G3S1qQ1qg00GSS1rg00H3S1s!#3;$H^S1t!to$OO2S1ug00IAS1vQ!s<&iO2S1wO4g00IhS1xO7S1yg00JHQ!t9&Q1rO2S1zg00Jjf0f2Q1gg00K\S1{g00L<S1|!x-&!s6$\f0f2O2Q1|O3dg00MH!tM%f1O3O4S1}i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>Q1PQ1O!tx&~f0i2?7__arith!sG$?S20O3Q1M!}^%g00MgS21f7!sY%2!tZ$PQ22!s6$O2Q1hg00NGS23f8f9O2S24Q1iQ!sl0Q21Q!s=$O2S25!sh&5!sh&g00NdQ1_g00OAS26Q!~7%9O1Q!~,$27Q1^f:!}R$28!s:&9Q1^!s|$3f9f:O2S2:!t,&;O1S2<g00O^S2=Q11Q21g00P<S2>Q28O1S2?Q2>Q1`O1S2@O2!vn$:Q11f0!s>$!s~':f;O2S2A!s~&BO1S2CO1S2DO3i2@1z!zy$@Q!t3&3Q2>Q27O1S2E!sn%!u&$1S2F!t2-Q2!t5$@O2S2GQ2DO3!sl11!sa&9!sa%HQ!tp0!th&!tv&f;!sK%IO2!sM%!su3f9!s`2Q2GQ!sU>:!sU41f:!t{&Jf0!s^;Q2;!s_4Jf;!sU&f0!sT=f0Q2B!sE+1g!sE%O2!tM,9!wD$f:O!z-%g00PZf9f:Q1iQ1jQ!~R/Q!~M&Q!~H,QC!},,pQ!~6$Q1rQ1n!s=9s!tg$wg00QgS2KQ1uO4Q1xO7O6S2LQ1zQ1}!|u%!|i%!|`'!vV%iQ1OO3S2Mg00RN!#8U$S2Nf0!|f%O4O6!y9$<!ti$RkS2OQ2;g00SGS2P!sl$0Q!#>n,7O2S2QQ1KO3!t1%g00SnS2RQ2QO1S2SQ1iO3S2Tg00TNS2U!sf$!vx%0O1Q2R!s]%O1!s?$0g00U3S2V!wo'Rf1!sL$f0O1!t1&0f1f0O3g00UP!s1$2O3i2A1y!wh$A!s+$0S2WQ2QQ2S!ww'SO2Q1K!uw$!s7$!|>%XO<f4O4S2YQ!tq$V3S2Z!uV/8O2S2[O1S2\!#3+&RQ2[!~F%]g00VXS2^f;!sv&_!#>w%!}K$`!sX&!sA%a!#3l'f=!#3[%!#<z-S2bQ2^Q23f<f=O2S2c!s^&d!s^'cO2Q!sl-Q23f>f?O2S2e!sQ&f!sy3gg00WIS2hQ23f=f>O2S2i!sS&jg00WjS2kQ2MO1S2l!w9'eQ23g00XCS2mQ1ig00X`S2nQ!t5&O2Q2fO2!#?<&S2oQ1h!sC'S2pQ1~!#6Q03f?f!}T$q!sI&r!#6Z%r!u}0S2sg00Y=S2tQ!sQ+uQ1P!zs&2S2v!t#$!s7$!t#%@fAO2S2w!sT&xO2Q1NQ2x!sV$!t#,yg00YdS2zQ!sQ+{Q2M!ug'nQ23fAfBO2S2|!sF$!|3$!sd'}g00ZJS2~Q!sD&S30!sd-!tW$BfCO2S3!ym&32Q31!sg+33g00[0S34g00[LS35Q!sO+6eS37Q36Q2hfC!s:&8Q!wR'fDQ23Q!wL$Q2nfD!wF+1!s2+!t4,9Q1h!s=&S3:!wL2fE!s?&;!wB%3;!wB13<Q2t!sK+=Q!w11fF!s?&>!w#%3>!w#13?Q2z!sK+@!vy/fG!vo43AQ2~!s>&S3B!vi/fH!s<$fH!sS,CQ34Q35!s@&S3DeS3EQ3Dp-!#3N$!#6]0g00\XS3FQ11f1O2S3G!#6g,]6S3H!#6S6g00]ZS3I!#7-Uug00^>S3Jg00^eS3K!s<$SO2S3L!#7>%S3Mg00_HS3N!sp7f3O6O7Q1eQ1qO1Q3MO8!#7k:i2B4__x1pB012Bi2C4__p!s4%CS3O!v1'!xe&f0O2S3Pf1!w{%1O!v0%Q!#3%'12B!s+$CS3Rf0!}I$!{3$JfKO2S3S!w8&T!s-&UQ3TfAO3!#8x$!~?0IfJO2S3V!sP&WO2S3Xei2D3H12!sV$Di2E3H11!s3$Ei2F3H1!#9j$Fi2G2H9!s2$Gi2H2H8!s2$Hi2I2H7!s2$Ii2J2H6!s2$Ji2K2H5!s2$Ki2L2H4!s2$Li2M2H!tl%Mi2N2H!tH%Ni2O2H!tG%Oi2P6__sat!s6%Pi2Q!s6%!sR%Qi2R4cstr!s4$Ri2S2L!tt%SO2O6Q2FQ2Of:Q2YQ2TQ2\Q2]Q2_Q2bQ2dQ2gQ2jQ2oQ2pQ2sQ2uQ2yQ2{Q2}Q30Q33Q!~H%38Q39Q3:Q3<Q3=Q3?Q3@Q3AQ3BQ3CQ!{B$!{?6Q!{0,Q!{'9Q3M!y[H!yS%Q11Q3PQ!x|1f0fKfCO!v&%!xP&fJO2e!s7$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!v{&HQ2Of9!v{~!v{%3OQ!{V&fJQ1WO2fJfD!{=1fI!uk~!uk1Eg00_lS3Y!#Jm-O6Q2?g00`MS3ZQ!#Jz,!#B|%9O1Q3YQ!#K/%O6O3i2T2H!zi%Ti2U1!tn%UQ1:Q1[Q1_Q26Q1a!#Sa%O2!s^$!#Jd+7f8!#F:%O1O3Q2=!#Vj$Q25O1S3[!s4$!#TZ,{!#WU,`nS3\g00aKS3]!#X[$bZS3^!#Ax'0f7g00cgS3_!s7$O4O2!t=%cQ1[f0O2!#US'f<g00e7S3`!#K_'Q27f8f7O7S3an010!s#$20000!#Um2!tc%!|-$\g00eUS3bg00ffS3cQ17g00gBS3dQ2;O1S3ef6g00gbS3fO4O1S3gf8O2S3h!te$!#IW%1bf<Q23f:Q1QQ1SO1O2f9f8f6O5!tZ3!#W'=S3iO3i2V1n!}1$V!v}$!v;%Q3c!s1'g00hlS3jQ3[O1S3kf6Q!vO+!sU+!wK8Q3\Q!wA$f0!vx/Q2<O2Q!vT4!t[%W1h!t[$Wg00iLS3!#?W$0Q3d!xb&mQ3kO3S3n!#IL'j7S3oQ1OQ25O2S3pQ3pO3Q!#IG>2WQ3mQ3pg00jTS3q!sM$!sS%1Q3dQ11f!#Z7$0!s\$1Q!t-$f0O!#Yx$0S3rg00k9S3sQ25Q25!#IB&!tO$tO<Q3kQ3pQ3q!z_$!t$+j!|2$R!t--g00kfQ3[!sT'1!sW$!#Zc$^!tV0>Q3r!s@'!uo&lCS3u!sW%g00lf!#_k&4!t~%Q3u!sW%g00mJS3vf0O4O2O3S3wf0!u%&!sP1Q3vQ1O!sL$2S3x!sJ=Q!t7%!sN%y!sN;g00mnS3z!sS/{i2X1pn0112@0003001012X!s'$!v|'|!vt&3tO<O<O<Q!#OG%!#36'_!#_q'`O2S3}!#UJ&2S3~!s:%40Q3[!#Oa,nLS41Q23Q4!x<'!#3_&!s5&9!#Z,$!s7$pO3S42!yY$[!w7'[O!#V[$!#Oz&[!{0$!#Ou'>!#Ou$>!#Ou,[!#Ou'ni!#Ou&!#Op/43Q40Q!te,rf8O1S4!#[0%45Q3rf9O1S46O2S4!#\1$g00oJS48!tO&!yD,1!v:$>!s%&41g0100S49Q3~Q47Q!sX826!sX,23Q3ZQ3}Q45Q!t,FQ49!wJ'44!zyM!z8$3xg010QS4:Q3!#Rz$Xf0O1Q4:Q3{!s6,!y:@4;f8f8!z7%f8O2O<Q1`Q1iQ2XOB!#:P&46!thG4;f9f9!sq&9O2O<OB!ss/3[Q3rQ25O1!stI!z{0f0O4Q42!#>z-g0116S4<!#E|+;f<!z:&S4=O2g011XS4>!#LX&OQ4=O!#c[$!|s'4=O2S4?Q4=O3O2!#H$%4=Q1O!sO+4?Q1OO3!{=$!#5v%1Q!#Tk&4!#^V%!tT$f>O2Q!t=-f>O2S4A!t?/!s9%Bf>!t=,f!#N&$S4C!t?'B!t?2f?O2S4D!t6,?!t62!sF$E!se'Df?!t+-?!t+&F!sE+!t+3@O2S4GQ11Q2^!#R`&!#Is&|!#W94CfDO2S4!#Nm%4I!#W90Q2h!#R[&!#RD'Q4H!#RE-Q!sb&O2Q4I!#R?+Q1h!s@'!#V`5DfEO2S4J!tD&KO2Q1PQ4K!sp&!tK'tQ!sI&Q!#VJ4EfFO2S4L!si&M!u\%4M!#RI/Q2zQ!sI&!#V?2FfGO2S4N!tq&!#RN'Q2~Q!s<'!#V41GfHO2S4!#[h%4PQ4!s\,34Q35Q!sB+QeQ4Qg0122S4R!#4x$!#id&4Sf9O2S4!#Nf%4U!vu'T!vu+g012US4VQ!sK&O2Q41!s3,O3S4Wg0133S4X!t'&8!st&Y!#c]'S4Z!w@$!w=%!sK$!#d#$S4[f;O2S4\!|2+1O!#6o'f!#ij%4]f<O2S4^!s5&_!wj&_!tS&!y=/S4`g013_S4aQ4\!sW&b!tL&4^!}6&MQ1Pg01!xT%1S4c!tB,!#_v%4df!}x$!#]3%4f!xC&f!xC0!tB'gg014hS4hQ!ts+i!y?$!uF%e!uT8<!sP&j!}r%k!s5&l!uT&lQ4c!t85mg015TS4nQ!ti+o!t8&4k!uT-Q1i!t8,!#al$S4p!~/%!#^a%4r!uJ&r!uJ8sg016@S4tQ!ti+u!zE,4VQ!sn&!#Z?-4vg016gS4w!sD'S4x!s[-!t_'>!sB&y!#3&$z!so%4z!so,{Q34g017MS4|Q!sG&S4}eS4~Q4}Q4Rf?!s:%50!t'%f?!~i,4V!sD&!zl$!s2+O3S51Q4Xf@!sa&2!zT+fA!wi1fB!sI&3!wT%53!sj&!vB054Q4af!#pP%55!st%fB!wM/!yq$!#`/&56!w8%56!w8757Q4h!tG+8!yV+fC!tj2!#`9%59!tj&9!y@75:Q4n!tG+;!st%fD!#7[$5<!y</!#`L&5=!tm&=!tm8>Q4t!tJ+?!xy/!sg&!xx/5@Q4w!t#+A!xr/!#`}%fF!sS,BQ34Q4|!#a?&5CeS5DQ5CQ1!#Wu?!#_G?3LQ2KQ!#_2'!#W{D!y]%0!#r/$!#W{%LO!#[5$?!sD&KfKO3ei2Y3H2!#UN$Yi2Z3H2!#XH$Zi2[3H2!sZ%[i2\3H2!#Sa$\i2]3H1!#]C$]i2^3H1!#]D$^i2_3H1!#]E$_i2`3H1!#]F$`i2a3H1!#]G$ai2b3H1!#]H$bi2c3H1!tP%c!s+$!#VmXT!s+$Ui2d!#]c$!t,%di2e2z!t+%!#Ws$Mi2f2z!u[%!#|y$Ni2g2z!u`%g!s+$!#WU$!#WI%i2h3ES!ur%hO4Q3ng018\S5EQ10Q3eQ1!}n%!#QJ<!#R@,f0f8Q!#U[-!{`$!#Qa$CO2S5F!#U_+=Q!#UZ$;O!y,$_!#Uf%!#K;$5Gf9f8O7S5H!#UiLQ3b!tZ$7Q3dQ2BO1S5If7Q!#UU$f9O2S5J!#UR&BO2Q1bf=Q23f;!#UR,:f9f7!#URP5K!#KT%VQ5E!{7$g!zd'!vS7f0!v4$5FQ!uR4!sp+@g0198Q!#WX$g019ZS5L!}N&!s;$3Q3hO2Q5JQ1{Q!sA,!uv-4=O1f8!us':!#M`%!t_4f1!wf&!#[o%!#sA%5MO1S5NO2S5O!wy,@!wy&>O1O1S5P!w|&=!w|+Qf<f;O7!wyJ!tJ&1Q5M!wT%@Q23f>!wT,S5Rf=f<f:!wWPO3f1!v/7@O1f9!v/';O3S5!#y0$!tf&5OO2i2i1E!wH$if0O1Q2kQ5SO1Q!#Y3%!vD$5RO1S5TQ5PO3S5!#Bh&!#J6$5RO2S5VQ23Q4B!u>/W!#Y>%!#Rc:43Q5TQ5V!#M-F3|Q5RQ5R!#V&%5RO2O<Q5PQ5W!#Xv&!se'3`!#Pu%11Q23f0!ta,!#Y'&1:=!x@&Q4B!tLIf>f>!#OJ%>O2S5X!#VY85Q!yA'2S5Y!y7&ZQ5N!#VJ&Q!#VE1=O!#V4%4BO!#VO-!y5$S5[O3S5\!vdDZ!#U]/=O1S5]!{:&^Q3rf>O1S5_O2S5`!t<&!#TQH5YQ5`!#USJ5QQ5^!#USM=O1Q5]!#SiI=f=!wE&=!#T\5>O1Q5_!sqJ>f>Q5XO<S5a!#TX05NQ3rQ5M!#TXK5MQ5M!zP'MO2O<O<f5O4Q5\Q!$,'6<O2S5b!$,',Q2RQ5bO1S5cQ1iO3S5d!#bXB5bQ5c!tB'cO!$+'&2XO<f9O4Q5dQ!$'p0=O2S5eO1!#LO&RQ5eO1S5fO2!#S^%AO2S5g!#Sa/AO!#V//!sI%hfA!#Sh,AQ!#V+,5h!#Se'S5i!s[&BO2S5jQ!#Tn&Q23fC!~~/k!#T~0Q!s7$!#3`/kO2S5lQ5k!#WM,5k!tG0l!#U-1Q23fD!t4,O!#WN+Q4K!t?2!#SV$!t?-4KO2S5mQ4K!#Xf-K!t?0m!t?3!#SY$!#WK&F!#WK1F!vh2FO2S5nfF!vh-F!t-0n!t-2fG!t,%!$/k$HfIO2S5o!#FQ%!xA$5o!#WU-3TO2S5p!#GD-Q2hQ!#zc%!#WD+3S!#WD/!#{]%O2!sg$!#WD-!s@&!#WD5KfLO2S5!#Mb%5!$-~%5!$-~0Q2tQ!sI&!#WD5LfMO2S5s!si&t!uK%5tQ!#WD2!sI&!#WD2MfNO2S5u!tq&!#WD/!s<'!#WD1NfOO2S5v!sC%5v!#WA1!s?&S5weQ5wQ!#W<%S!|V%x!t6&!wq%x!#O;-Q!sC&!#W&$!s3+O3Q!#Vz%Yf>O2!vi,!#Vm'[f?O2S5yO!#T54]f@O2S5!#Po%5{!w#&{!w#0!u4&4aQ5y!t,/5z!#OQ3!s{$d!~+%!$1j%5}!w9&}!#Mm5Q4hQ!tL&!#V/+5|!tx6j!~L%~!s{%60!tx%60!#Oc5Q4nQ!tL&!s{&5~Q!#Ur7pfCO2S6!$2s%6!~'$NQ62!tx8tQ!tL&!#U]/!sc&!y0/4w!s<+!#UR2yfDO2S6!#SU$Q63!y1/4|Q!s?&S64eQ64Q50Q51Q52Q54Q55Q57Q58Q5:Q5;Q5>Q5?Q5@Q5AQ5BQ5DQ5Cp-0!s%2Q!#;g+!s%<g01:_S65Q1kg01;?S66g01;kS67!sD%<TS68!sR$BO2S69Q!s?'==S6:!s1&fQ11Q3z!#6y&6;Q!sZ&@O2S6<O3S6=!s9'=O2S6>O3S6?O3g01>GS6!sM$AQ!tU$Q66!t2%Q!t,$Q6;Q69O3S6B!s='<Q6>O3O3S6CQ!sa%DQ!u8'?3S6E!sO'!t?%!$Xy$KO1S6FO1S6GO2S6H!sJ1IO2S6I!s:1HO2S6J!tZ4!sC%!sk$KO3!sE:EO2S6LO3S6M!s{1!z0$N!s:'B!sC1?O2S6O!uT&!s$%S6P!s,%QO3!v8+g01?_S6R!s1%@HS6S!sf$!yl$!vy$T!tf:<Q6GO1S6UO2S6VO3S6W!sP:JO2S6XO3S6Y!sH'J!t|1FO2S6Z!s:'L!sn:!{X$[O3S6\!sH'O!sn1AO2S6]Q6=O3S6^!ud%_!uv,`O3O3!xV$O2S6a!y;'!xS16!t[$b!s:'!x8+NQ6O!so%!ym-T!tN1!y6$6UO1S6cO1O2!sD'!un+\Q!te%!tW0d!tW4!uo+HO3S6e!s=4IO3S6f!s='K!vW=NO3S6g!s='9!sF4OO3S6h!xX&i!yB/j!u^9V!s/'X!sr4J!{%6ZO3S6k!s='[!tW=]O3S6lQ!~?%m!tW/n!vJ0o!vJ4!}5+IQ6PO3S6p!u09!z\+!zC5ZQ!y<'S6q!t=0r!t='!~u&Q!#3a+A!sA4!x,5bO3S6s!s='!y:%KO2S6t!s:'L!ui$O!yl?6c!y_,HQ6k!yT2u!tM'!s/>!u4PbQ!#3$/!t]-eQ!|Q2v!sc4!y,+!z\+gQ6h!uX=!yf5[Q!xn,!t7+w!t74sQ!za;HQ!yJ2x!uY7p!uY<!xp1y!vbX!xN+!#3E'MQ6=!u}=H!uM-Z!ur2z!t+'!s/>!tkG!tD+!zF%>O2Q6C!t6&S6{!sM4!}[+]Q6?!t`+S6|!sP'!s/+{!tUO!|a+o!sn4a!snOa!se4o!t14!snG{!sn4!uNY!snk!z/+x!sn4v!snO!~vk!wv5!#:N'!wv~!wv=!v>5!~{+!v>P!zFR!#pM%!#4H&!s$~!s$~!s$U!$TE+1A1S6}!~o$!s+-!$TW$6O2f4!s2&9O2S6~O4f2!sI07O2S70f<!s5&;O2S71O4O4f!sw1!$e4%!sO+:O2S72O4f3!su08O2S73f5!s5&<O2O4O4O4!$MyC!s=91y!$N8+H!$VCT3K!#Gf$AOS74Q74Q1R!#L/$1S75O1O2S76Q3J!$fh+!t<,!$WYTg01B4!vI$wO2Q1v!tL%!tD&74!tG+7!tG%8!tA+!u8?78!tn0O7O8O8!v2C!vky1uQ3JQ76!vIf!sr'!uz+!$Z_9>O6S79!ukI!veA6Q2Kg01BWS7!#R0%C:S7!$nI$w!wp,!y<&!wp&<O1O2O3Q78O3!ul4!wA~!wA4!u&$!xz$!$^D$!{+&2S7=O3S7>!{&P!w2:?O6S7?!|^FQ7<O2S7@!zW~!zWX>!zWn@!}SI@Q1vQ1w!uzP!sxA>Q2K!x]'!z\11RQ!zO,@!zOo!vE\!tg,!#6K%A!$eo&7B!y};@O6S7CO7!yC\2L!s_+!|BF!#7&+!|?&D!u+'TO2S7EO3!w7@7!w7'AO3S7F!xW'!u2Cg01C]S7G!uN9!w6Y1vQ7D!v~+H!#5FE!sV,O7!~kRAO6S7I!t2G!~`/!zKD!v0uA!}_H!x?&UO2S7J!v8$A!v8D!urAA!#5T/S7K!sVBJ!vJ0S7L!vM~!vM>!{N%E!%3v&!#vH'7MO3S7N!vkIL!v`$N!v`bN!#:S0!zG:BO6S7O!vK~!vK>E!#8SH=!v,$E!v,bE!#=Z1!tAE!}0P!svA@!u9$J!tK+!#<{dE!srJ!#=:]!#5c+P!yT;CO6S7Q!tT-!{?G!|2%=Q7M!#<S'O8!s$?!$Aq@i2j4__x!$2Y$ji2k4__x!$9f$ki2l4__x!%@Z$li2m4__x!%@b$mi2n4__x6!s4$ni2o4__x7!s4$oi2p4__x8!s4$pi2q4__x9!s4$qi2r5__x1!$,B$ri2s!s5$!$zk$si2t!s5$!t]%t!s+$Ci2u4__p!s:%ui2v4__p!tq%vi2w4__p!tq%wi2x4__p!tq%xi2y4__p!tq%y!#tLX!$J3%8!#y`0f;O2Q1Nf;!#wO6!$K['9!#y=,f<O2f?!sP3:Q11f9!#|S'f=O2f;O2O3!sk&23f=f5!#x+$2Q1MfBQ1Nf9!tD&S7R!tG8Q23f>f6O2S7S!tQ/:O2Q1P!$TE&7T!t\7Q7!$%l+f?!$C2$!t]&!sm'=O2S7UfE!$$K+N!$#e&A!sb,@O2f>!$&F,!$+a-:O2S7!$fY%f?f:!$+Y%fG!s9'!$+P+!s]%!$][&f>!$]Z+!$]P&!$^f$!sT/!$-z$23f=!#99-WO!$$e%f:Q7W!$-},7W!vn$fJ!t?/!$`+%f<!$_y+!$_o&f<!t?,!s7%@fAO3!v<&@O2S7XQ1MQ7Xf!$-t'f?Q23f@!t^/Y!v9'!s+z!%'k&j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!%+U$!s+$u!s+$v!s+$w!s+$x!s+$y!$|@$`Q1!w$,L!v@$Q1Nf`!zy&!%,9&`faO2S7Z!zB&[!$$K%!$'E-!%2'&S7\fNO2S7!$=@%7^!sP%7!$[^%7_Q4V!sR+`Q4VQ!sQ&Q7\Q2nQ!t4&fHQ7[fJQ7^faf`fNfLf6f7f8f>f?f@fEfFfIfKfMfOfRfYfZO!$}C$!$PB'Q23fM!$6/,3ei2z3H2!$N'$z!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!$OgX!$Oa'{!$Oa$!$Pu${i2|2z!th%|!s+$!$P7$!$Om%!s+$!$Og%!s+$!$Oa5!s+$hO4Q5UQ5EQ1!$I{$3f?!z{/aO!$>;$!%T64fBf0!$Ix%?O!$Ix$f>f=O!%T<4fBQ7Yf?f>f<!%T<CpB012Vf@Q7af>f=f<f;f:f9f8!$ti8>!tH&S7b!tW&O2S7c!s:&d!uH$fO1S7e!$EM44!$Za$Q4DO!$EF/2fO2S7fO3S7g!$EFB7d!sv,5!$cn$S7hQ3rf?O1S7!s5$j!t5&!$D=H7cQ7j!$E?J7bQ7h!$E?M!$DL%5a!$Dd1?O1Q7i!$DdI?f?!$EW%?!$rB47eQ3r!w:$!$rBJfQ2f!$~5&f!$Dh%6O4Q7g!$Dh+5e!$DY-5fQ1iO3S7k!$DQCe!sS$!$DQ$fO!$DQ/:O4Q7k!$DQ1>O2S7lO!$DQ,7lO1!$DN&Q21!%Ch'7m!#9}1!s7$!to%!y^%7mO2S7nQ7m!#9z-mQ!$@q,7!$@q2Q3!$C--fD!$Ay1D!t11fDO2S7ofD!t/'5<!t#'o!t#2fEO2S7p!t%,E!t%2E!tc,pfE!$Br,E!u#0p!s~,5n!wz$^!$o%&!$;M&O!$Bb$3X!#:F-Q2hQ!$C2&!$BW+VQ!$BW/!$Bw$O2Q3W!$BW1!$C9%!#@+$5pQ3U!$B3-!$Bv&!$B3-!$Bb$NQ5!$jT0Q2z!$Bb+!$Aw,!$B3&!$An1!$BI31!$B&'5u!$Ae2!s?%S7qeQ7qQ4UQ4WQ4ZQ4`Q4bQ4gQ4iQ4mQ4oQ4sQ4uQ4vQ4xQ4{Q!$jI$!$<2Q!{[$!%>@^!#LIF!wl%L!#KI0!%>uG!#Ev'!#U4,!#E],!$f4$`fXO!%?1/Q23f_!sW/!#:m$!#<c~!#<c8!$eL/!s+$d!s+$!#<MT9!$^s%?O1O1f0O!$gY$Ui2}2N!$\Z$}f0O1i2~1ri301en10212512~0102111301112Vi312b0pB213!$fL$~!$eV3Q3ef7!$eW-g01DAf7f6Q3ef5Q2=Q10Q1KQ10g01F6S7rQ5I!%6M'VQ1hQ!%b_%!$LR0BO!#C`$!#;x$!|Z+3lQ!sh$Q1!$|}%!#</%BO2S7!|I'!#7H&7rQ2R!$wv$FNQ5IQ7sQ!%8@B3rQ3sQ2B!tH$!#8q$!t&$tO<!#7q,!$\i3G!$h#&2S7u!#>J%vQ2C!$\i:!${F&!s5&;!#Ih$iO2Q7sO3S7w!#>ECv!sy-rf:O1S7!$Le$S7yQ3rf;O1S7zO2S7!$Kx$!#>LKuQ7{!$\eKGQ7y!#>LM:O1Q7x!#>4I:f:!#>4%:!$\e5;O1Q7z!sqJ;f;!sq&;!#?#42CQ3rQ2B!#?#L!y4$7!%2C$2O4Q7w!$\a79O2S7|!$\a17|O1S7}Q!#?6$~!#?6B7|Q7}!zH&7}O!#?6/6O4Q7~!#?61:O2S80!#?6-80!#?6,5M!$[?2M!#<Y'5[Q5M!#>x,5M!#<w-5[!#<w+7fQ!#=m'@!#=m1@!sX+4Gf@!#=m,@!st/4G!#=m,h!t-$gQ5iQ!$]J$2^!%0f+!#=y$H!$Y]-4M!#V^12h!%0S+!%1x'L!#>%/!%00%O2!sd$!#>%-!%0J&!$YZ1!%0-%S81!#3p$81!#4902t!%0Q+!#>D,4P!u'%4P!#>D3!#@D&!#>D/!$\<&!#>D0o!sP23WQ3V!#><1!%X%&82eQ82!#><~!$SH8!#^-P!$3}%!$?6'!$F%'!$Gi'NQ6l!$1Y%!$=I+R!s+$!$O$$Q!$-C+O2S83!$I[$84!sR'!$N,'\!sd083Q69O!$I@'=!$LI,=!#S|$O3S85!tI'!$@2$86!u$'6!tw-i!$>q&87!sE4L!sE/8!uf4I!sN-!sv+!uf4!uC,!$Lq'MQ!tj49!t+&!t5+!t>,6!v'-!t],:!sN':!s`<!uH+!s/?!s\5!t$G9!t:=6!t$Z!$:Ze!#FB'!$8Q470f4Q71!$8@,6~f;!$7o&!$81573f5!sE,!$8#'72f6!s\/O!$7s~!$7s=7J!$/Mf=O6Q7K!$-m~!$-mIJ!u>J7BQ!$5Yh!#|#$F!#r7J!x2y!#Rl$AQ7@O3S8;!x@P!$4LI5O2S8<!$4L~!$4LU8;!u[KC!suA8<!$3zr8;!$/i576O3Q8<!$3mb!$1cP7=Q7D!$1H=74Q1T!$1H&E!#Sa/!tlA!$#Bt=O!#~#G!}&%!sS'!$#B<7IQ!$,%v7HQ7O!tD>Q!$#>F!$2@}!#7J9DO6!#~$G!$':D!t/:E!t/I!$'$l8<Q!%BK0!vdBP!|~D!$&V\!zy+!v;:F!%{|/!vEC!#4;/!$&AY!s+$j!s+$!&F4$l!s+$m!s+$!%lJ$o!s+$p!s+$q!s+$r!s+$s!s+$C!s+$u!s+$v!s+$w!s+$x!s+$yi324__p7pB0132i334__p8!s4$3i344__p9!s4$4i355__p!$&[$35!#JMb!$%R$7!#PA%Mf=Q1Nf:Q!$%J>8!#Px$2`!$%C98!$#$+<!&:x$!$%C-<!$&2$OO2Q!$%2==!#Sf$=!tc%DQ!$$x98=!t:,>O2S8>!$${%!$$^+4Q23Q8>!tU%!sc&!#SM-8!#S1&f=f8!#SL%f!$#~&=Q1OO3S8?O!$#>+7VfH!sL%IQ!s?/fK!s[&9f<!sn'!%B^%!$'u$!$#U->f:O3Q7U!sw$UfPO2Q1P!%U<%!u^/!s+h!$#,f!$##ApB1132!s+$3!s+$4!s+$5!$#?$[!$#?%N!$#$%[f\O2S8!%Ts%8!%5|&PQ1OQ8A!sP$f\!#Wl,fJf\!$#r$[!s<&!#WE$1Q23Q7\fJO2S8!%S}%8CO!$#s&!s1$7_!s4&7\O2Q!$#J$!sR&!$#J%!tV&fHfJQ8CQ8Af\f[!$#H1!$#F&PfTfUO!#g-$?Q1Pf!%bD$!#gc$!$#-~!$#->!#iI-!#iCZ!$#V$UQ2Qf4O6O5O6Q3jQ2<!#iP-Q!%}p+Q3[!%zC-g01G0!sB:O6Q40f0O6i362E!t>$36!xF$!$#]1Q1<!%ON$!&TqC!sN$!&TuLpB012!$:$$!$9x$:!s+$!&T`Ai372IHpB013!$:r$7f0O!sH%7o").
Qed.

  (** dsl_hget's model (ArmD.A26D.hgetD) = P_mut_lib.tr_hget's scan from V's choice byte (both P sites use it) *)
  Lemma hgetD_mscanW : forall (PAY CFG : Z) (d : DS) (c : vmc) (kind : Z), vm_rel hp PAY CFG d c -> vm_wf d ->
    hgetD kind d = (match mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c) with
                    | None => None
                    | Some s => Some (Z.to_N s, nthN (Z.to_N s) (d_h (snd (u8D d))) h_empty)
                    end, snd (u8D d)).
  Proof.
    intros PAY CFG d c kind REL WF.
    pose proof (u8_sim hp PAY CFG d c REL WF) as (U8 & _ & _ & K1).
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    unfold hgetD, choiceD. destruct (u8D d) as [b0 d1] eqn:EU. cbn [fst snd] in U8, K1 |- *. subst b0.
    change (DSL_HANDLES DslZlib.Lz) with 16%N. cbn [N.eqb].
    assert (EH1 : d_h d1 = d_h d) by (destruct K1 as (_ & _ & _ & X & _); exact X).
    rewrite EH1. change (N.to_nat 16) with 16%nat. change 0%N with (Z.to_N 0).
    rewrite (hscan_mscanW 16 0 (u8_val c (to_bytes (d_prog d))) kind (d_h d) (mv_h c) HSR (vw_h_len _ WF) BR ltac:(lia)).
    destruct (mscan 16 0 (u8_val c (to_bytes (d_prog d))) kind (mv_h c)); reflexivity.
  Qed.
End Scan.

(** (definitional check: gs's text, this instance) A_wantdefP_stmt.want_def_mP_unfold, moved here: the Orig/ statement
    file A_wantdefO_stmt holds statements only *)
Lemma want_def_mO_unfold : want_def_mP_r2 =
  (g <- DslPrimD.dsl_hget DslZlib.Lz K_DEF ;;
   match g with
   | Some (slot, e) => match h_p e with Some (ZO_def z ds) => ret (Some (slot, h_n e, z, ds)) | _ => ret None end
   | None =>
       ok <- DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_z_stream ;;
       if negb ok then ret None
       else
         lv <- DslPrimD.dsl_choice 11 ;; bs <- DslPrimD.dsl_choice 8 ;; wrap <- DslPrimD.dsl_choice 3 ;;
         let level := -1 + Z.of_N lv in
         let base := 8 + Z.of_N bs in
         let base := if ((base =? 8) && negb (wrap =? 0)%N)%bool then 9 else base in
         let wb := ZArmsGen.wb_of base wrap in
         mlc <- DslPrimD.dsl_choice 9 ;; stc <- DslPrimD.dsl_choice 5 ;;
         wd_create_kP_r2 level wb (1 + Z.of_N mlc) (Z.of_N stc)
   end).
Proof. reflexivity. Qed.

(* r2: the pure facts about the granted allocation of 11-15 PA_zsite.v l.61-85, proved here under their names (RULING    ; no
   built r2 module holds them); zgrant is zinl_mallocO_r2's, zgrow_c zinl_grantO_r2's (the 11-15 texts word for word) *)
Lemma zgrow_rel : forall hp PAY CFG (d : DS) c p A t,
  vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (zgrant d p t) (zgrow_c c A t).
Proof.
  intros hp PAY CFG d c p A t REL. pose proof REL as RR. unfold vm_rel in RR |- *. unfold zgrant, zgrow_c. dvcbn_in RR. dvcbn. vmcbn_in RR. vmcbn.
  repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. repeat split; try assumption. lia.
Qed.

Lemma zgrow_wf : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 -> vm_wf (zgrant d p t).
Proof. intros d p t WF T0 TL. destruct WF; constructor; unfold zgrant; dvcbn; try assumption. lia. Qed.

Lemma zgrant_fields : forall (d : DS) p t,
  d_arena (zgrant d p t) = (p, t) :: d_arena d /\ d_h (zgrant d p t) = d_h d /\ d_t (zgrant d p t) = d_t d /\ d_blocks (zgrant d p t) = d_blocks d
  /\ d_prog (zgrant d p t) = d_prog d /\ d_cfg (zgrant d p t) = d_cfg d /\ d_sched32 (zgrant d p t) = d_sched32 d /\ d_alloc_n (zgrant d p t) = d_alloc_n d
  /\ d_live (zgrant d p t) = d_live d + t /\ d_pc (zgrant d p t) = d_pc d /\ d_fe (zgrant d p t) = d_fe d /\ d_out_bytes (zgrant d p t) = d_out_bytes d
  /\ d_rng (zgrant d p t) = d_rng d.
Proof. intros d p t. unfold zgrant. dvcbn. repeat split; reflexivity. Qed.

Lemma zgrant_dinv : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 -> dinv (zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold zgrant; dvcbn; try assumption.
  - apply zgrow_wf; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

Section WantDefSiteO.
  Context {rc : runConstT}.
  (** M2's representation predicates and their laws (LibRepP's Section, verbatim) *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).
  #[local] Abbreviation MINVC := (MemInvPc (librepP srep_def srep_inf trep tfp) hpP).
  Hypothesis MALLOC : rmalloc_stmt.
  (** r2: the 11-15 WD_TAIL_O (A_wantdefO.v l.187) and the shared lemmas not built for r2, as R3 site hypotheses *)
  Hypothesis TW : towrite_stmt.
  Hypothesis want_def_tail_stmtO_r2 : want_def_tail_stmtO_r2_stmt LIB hpP.
  Hypothesis zalloc_siteA_r2 : zalloc_siteA_r2_stmt LIB hpP.
  Hypothesis zinl_close2O_r2 : zinl_close2O_r2_stmt.
  Let LR_FRAME := lr_frame_ok srep_def srep_inf trep srep_def_frame srep_inf_frame tfp trep_frame trep_fp.
  Let LR_VM := lr_vm_ok srep_def srep_inf trep tfp.
  (** r2: zalloc_siteA_r2 takes LR_ARENA (its 11-15 PA_zsite Section had it, PA_zsite.v l.96); at the instance it is
      LibRepP.lr_arena_ok, from LibRepP's law trep_arena (11-15 A_wantdefOT.v l.147, LibRepP's Section) *)
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Let LR_ARENA := lr_arena_ok srep_def srep_inf trep tfp trep_arena.

  (** the opened relation rides through a footprint in the stack / V window below [hi] (A_wantdef.pieces_lo on P) *)
  Lemma pieces_loO : forall (F : actxP) (d : DS) (st : PState) (m m' : mem) (W : list (Z * Z)) (c : vmc) (LA LBL : list block) (errv : word) (hi : Z),
    pactx_ok F ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIB m d (pws c) LA LBL ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> rauxv_ok m (ac_ab F) ->
    munch W m m' -> wmono psegs m m' -> wbelow W (ac_lo F) hi -> hi <= ac_sp F + P_LOCALS_OFF ->
    arena_chain psegs m' (mv_arena c) (d_arena d) LA /\ scratch_ok m' d LA
    /\ RHEAP st (ac_lb F ++ LA ++ LBL) m' /\ LIB m' d (pws c) LA LBL /\ allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' d /\ stdout_file m' (ps_so st)
    /\ bytes_at psegs m' (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m' (ac_cfg F) (to_bytes (d_cfg d))
    /\ rw_cells psegs m' RERRNO [C4 errv] /\ stdout_ptr_cells m' /\ prelro_cells0 m' /\ rauxv_ok m' (ac_ab F).
  Proof.
    intros F d st m m' W c LA LBL errv hi AOK CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU WM WB0 HHI.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF in *.
    unfold P_LOCALS_OFF in HHI. assert (WB : wbelow W (ac_lo F) (ac_sp F + 1168)) by (eapply wbelow_weaken; [exact WB0| lia| lia]).
    assert (ABO : arena_blocks_of d LA) by (eapply arena_chain_blocks_of; exact CH).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    split. { eapply (arena_chain_frame st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WB| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| reflexivity| exact HP| | exact MU| exact WM| eapply wbelow_scratchW; [exact WB| exact CE]].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia. }
    split. { apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : 0 <= a < ATOP \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
               - destruct Ha as (b & Hb & Hr). apply In_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wbelow_outside; [exact WB| lia]. }
    split; [eapply allocinj_cells_frame; [exact ALLOCINJ| exact MU| exact WM| exact WB| lia]|].
    split; [eapply stdout_file_frame; [exact SO| exact MU| exact WM| exact WB| lia]|].
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { eapply (bytes_at_block_frame st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WB| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wbelow_disjoint; [exact WB| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame; [exact UP| exact MU| exact WM| exact WB| lia]|].
    split; [eapply prelro_cells0_frame; [exact UR| exact MU| exact WB| lia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
  Qed.

  (** the five program choices of the create path vs H_wantdefP's [wc_*] values (A_wantdef.choices5_sim on P) *)
  Lemma choices5_simO : forall (PAY CFG : Z) (d : DS) (c : vmc), vm_rel hpP PAY CFG d c -> vm_wf d ->
    let P := to_bytes (d_prog d) in
    vm_rel hpP PAY CFG (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))))) (wc_v5 c)
    /\ vm_wf (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
    /\ dkeep d (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
    /\ prstep d (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))))))))
    /\ -1 + Z.of_N (fst (choiceD 11 d)) = wc_level c P
    /\ ZArmsGen.wb_of (if ((8 + Z.of_N (fst (choiceD 8 (snd (choiceD 11 d)))) =? 8) && negb (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d))))) =? 0)%N)%bool
                       then 9 else 8 + Z.of_N (fst (choiceD 8 (snd (choiceD 11 d)))))
                      (fst (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))) = wc_wb c P
    /\ 1 + Z.of_N (fst (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))) = wc_ml c P
    /\ Z.of_N (fst (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 d)))))))))) = wc_st c P
    /\ -1 <= wc_level c P <= 9 /\ -16 < wc_wb c P < 32 /\ 1 <= wc_ml c P <= 9 /\ 0 <= wc_st c P <= 4.
  Proof.
    intros PAY CFG d c REL WF P.
    assert (STEP : forall (n : N) (dd : DS) cc, vm_rel hpP PAY CFG dd cc -> vm_wf dd -> d_prog dd = d_prog d -> (n =? 0)%N = false ->
              fst (choiceD n dd) = (Z.to_N (u8_val cc P) mod n)%N /\ vm_rel hpP PAY CFG (snd (choiceD n dd)) (set_pc cc (u8_pc cc))
              /\ vm_wf (snd (choiceD n dd)) /\ dkeep dd (snd (choiceD n dd)) /\ prstep dd (snd (choiceD n dd)) /\ d_prog (snd (choiceD n dd)) = d_prog d).
    { intros n dd cc R W EP Hn. pose proof (u8_sim hpP PAY CFG dd cc R W) as (A & R1 & W1 & K1). pose proof (u8D_prstep dd) as PS.
      unfold choiceD. destruct (u8D dd) as [b d1]. cbn [fst snd] in *. rewrite Hn. subst P. rewrite <- EP, A.
      split; [reflexivity|]. split; [exact R1|]. split; [exact W1|]. split; [exact K1|]. split; [exact PS|]. destruct K1 as [X _]. congruence. }
    destruct (STEP 11%N d c REL WF eq_refl eq_refl) as (F1 & R1 & W1 & K1 & S1 & E1).
    destruct (STEP 8%N _ _ R1 W1 E1 eq_refl) as (F2 & R2 & W2 & K2 & S2 & E2).
    destruct (STEP 3%N _ _ R2 W2 E2 eq_refl) as (F3 & R3 & W3 & K3 & S3 & E3).
    destruct (STEP 9%N _ _ R3 W3 E3 eq_refl) as (F4 & R4 & W4 & K4 & S4 & E4).
    destruct (STEP 5%N _ _ R4 W4 E4 eq_refl) as (F5 & R5 & W5 & K5 & S5 & E5).
    rewrite F1, F2, F3, F4, F5.
    pose proof (u8_val_range c P) as B1. pose proof (u8_val_range (wc_v1 c) P) as B2. pose proof (u8_val_range (wc_v2 c) P) as B3.
    pose proof (u8_val_range (wc_v3 c) P) as B4. pose proof (u8_val_range (wc_v4 c) P) as B5.
    unfold wc_level, wc_wb, wc_ml, wc_st, wc_base, wc_bs, wc_wrap, wc_b1, wc_b2, wc_b3, wc_b4, wc_b5, wc_v5, wc_v4, wc_v3, wc_v2, wc_v1 in *.
    split; [exact R5|]. split; [exact W5|].
    split; [eapply dkeep_trans; [exact K1| eapply dkeep_trans; [exact K2| eapply dkeep_trans; [exact K3| eapply dkeep_trans; [exact K4| exact K5]]]]|].
    split; [eapply prstep_transW; [exact S1| eapply prstep_transW; [exact S2| eapply prstep_transW; [exact S3| eapply prstep_transW; [exact S4| exact S5]]]]|].
    rewrite !N2Z.inj_mod, !Z2N.id by lia. cbn [Z.of_N].
    set (b1 := u8_val c P) in *. set (b2 := u8_val (set_pc c (u8_pc c)) P) in *.
    set (b3 := u8_val (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P) in *.
    set (b4 := u8_val (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))))) P) in *.
    set (c3 := (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))))) in *.
    set (b5 := u8_val (set_pc c3 (u8_pc c3)) P) in *.
    pose proof (Z.mod_pos_bound b1 11 eq_refl) as M1. pose proof (Z.mod_pos_bound b2 8 eq_refl) as M2. pose proof (Z.mod_pos_bound b3 3 eq_refl) as M3.
    pose proof (Z.mod_pos_bound b4 9 eq_refl) as M4. pose proof (Z.mod_pos_bound b5 5 eq_refl) as M5.
    split; [clear - M1; lia|].
    split. { unfold ZArmsGen.wb_of, wbZ.
             replace (Z.to_N b3 mod 3)%N with (Z.to_N (b3 mod 3)) by (rewrite Z2N.inj_mod by (clear - B3; lia); reflexivity).
             destruct (N.eqb_spec (Z.to_N (b3 mod 3)) 0) as [E0|E0]; destruct (Z.eqb_spec (b3 mod 3) 0) as [F0|F0]; try (exfalso; clear - E0 F0 M3; lia);
             destruct (N.eqb_spec (Z.to_N (b3 mod 3)) 1) as [H1|H1]; destruct (Z.eqb_spec (b3 mod 3) 1) as [G1|G1]; try (exfalso; clear - E0 F0 H1 G1 M3; lia);
             destruct (Z.eqb_spec (8 + b2 mod 8) 8) as [E8|E8]; destruct (Z.eqb_spec (b2 mod 8) 0) as [F8|F8]; try (exfalso; clear - E8 F8 M2; lia);
             cbn [andb negb]; clear - M2 M3; lia. }
    split; [reflexivity|]. split; [reflexivity|].
    split; [clear - M1; lia|].
    split. { unfold wbZ. destruct (Z.eqb_spec (b3 mod 3) 0); [| destruct (Z.eqb_spec (b3 mod 3) 1)];
             (destruct ((b2 mod 8 =? 0) && negb _)%bool || destruct ((b2 mod 8 =? 0) && _)%bool); clear - M2 M3; lia. }
    split; [clear - M4; lia| clear - M5; lia].
  Qed.

  Theorem want_def_site_stmtO_r2_proof : want_def_site_stmtO_r2_stmt LIB hpP.
  Proof.
    unfold want_def_site_stmtO_r2_stmt. intros until fc. intros AOK V REL WF BAND CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST DI PCFE TKR OBR HN FRM0.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_WDHN_OFF_r2, ZD_TICKS_P_r2 in *. unfold wz in *.
    (* r2: the representation is the site's premise itself (11-15: librepPx with its HA) *)
    pose proof (u8_pre_ofA hpP F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (Q1 & Q2 & Q3 & Q4 & Q5).
    set (P := to_bytes (d_prog d)) in *.
    (* ---- the model: dsl_hget K_DEF = the kit's scan from the choice byte ---- *)
    rewrite want_def_mO_unfold. change K_DEF with 3.
    eapply (implMD_run_bind (DslPrimD.dsl_hget DslZlib.Lz 3) (hgetD 3)); [intros st0; apply dsl_hget_run|]. cbv beta.
    pose proof (u8_sim hpP (ac_pay F) (ac_cfg F) d c REL WF) as (U8 & REL1 & WF1 & K1).
    pose proof (u8D_prstep d) as PR1.
    pose proof (u8_val_range c P) as BR.
    rewrite (hgetD_mscanW hpP (ac_pay F) (ac_cfg F) d c 3 REL WF). fold P. cbn [fst snd].
    set (d1 := snd (u8D d)) in *.
    assert (EPG1 : d_prog d1 = d_prog d) by (destruct K1 as [X _]; exact X).
    assert (DI1 : dinv d1) by (eapply prstep_dinv; [exact PR1| exact PCFE| exact DI]).
    assert (MF1 : mf 0 d d1) by (apply prstep_mf; [exact PR1| exact PCFE]).
    assert (PC1 : d_pc d <= d_pc d1 <= d_fe d /\ d_fe d1 = d_fe d).
    { destruct PR1 as (pc1 & r1 & E1' & B1 & _). rewrite E1'. unfold upd_pr. destruct d; cbn in *. lia. }
    assert (HNR : 0 <= hn < 2^64) by (destruct HN as [->|(-> & _)]; clear - ALO CE AL AAB AB47; lia).
    assert (Hhn : zu64 hn) by exact HNR.
    assert (HvA : zu64 (ac_sp F + 520)) by (unfold zu64; clear - ALO AAB AB47 AL CE; lia).
    assert (LO96 : ac_lo F + 96 <= ac_sp F) by (clear - ALO; lia).
    assert (WVH : forall a, winVP F a -> hnWinO_r2 F hn a) by (intros a X; left; exact X).
    pose proof K1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    (* ==== want_def's prologue at sp = SPF; at dsl_hget's entry ==== *)
    apply implM_prefix'.
    eapply (wdp_enter FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) LO96); [exact ST| exact MEMI|].
    intros m1 MU1 WM1 MI1 ST1 WFR1.
    destruct (pieces_loO F d st m m1 [(ac_sp F - 80, ac_sp F)] c LA LBL errv (ac_sp F)
                AOK CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU1 WM1 ltac:(unfold wbelow; repeat constructor; cbn; lia) ltac:(unfold P_LOCALS_OFF; lia))
      as (CH1 & SCR1 & HP1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & ERR1 & UP1 & UR1 & AUX1).
    assert (V1 : VAT psegs m1 (ac_sp F + 520) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU1| exact WM1| rewrite vcells_size; unfold VSIZE; cbn; lia]. }
    assert (PB1 : u8ro psegs m1 (mv_prog c) P).
    { rewrite E1. unfold u8ro. eapply bytes_at_transport; [exact PAY| exact MU1|]. unfold zlength in *. subst P. rewrite to_bytes_length. cbn. lia. }
    (* the frame's slot 0 = &n apart *)
    unfold wd_frameP_r2 in WFR1. pose proof (proj1 (rw_cells_app psegs _ _ [_] _) WFR1) as [N1 WFr1]. cbn [cells_size csize Nat.add] in WFr1. change (Z.of_nat 8) with 8 in WFr1.
    pose proof PRE as (WFc & ALv & VPv & VBv & PLv & PCFEv & FEPLv & PPv & SEPv). unfold VSIZE in VBv.
    unfold P_DSL_HGET'. change AddrP.f_dsl_hget with P_DSL_HGET.
    assert (WFr2 : forall m2, munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24); (ac_sp F + -80, ac_sp F + -80 + 8)] m1 m2 -> wmono psegs m1 m2 ->
              rw_cells psegs m2 (ac_sp F + -80 + 8) [C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { intros m2 MU2 WM2. eapply rw_cells_transport; [exact WFr1| exact MU2| exact WM2| cbn; lia]. }
    eapply (tr_hget _ (ac_sp F + 520) (ac_sp F + -80) 3 c P (Z_to_bv 64 0) m1 FR fc);
      [ exact V1| exact WFC| exact MI1| lia| lia| exact PB1| exact PLv| rewrite E1, E2; lia| exact PCFEv| exact FEPLv
      | exact N1| lia| lia| lia | | ].
    - (* ======== MISS: create ======== *)
      intros m2 y13 y14 y15 y16 NF V2 N2 MU2 WM2 MI2. change (chb c P) with (u8_val c P) in NF.
      change (set_pc c (chpc c)) with (set_pc c (u8_pc c)) in V2.
      apply evt_done. rewrite NF. cbv beta iota.
      rewrite (ret_pc_even P_WD_RET_HGET) by (unfold P_WD_RET_HGET; clear; lia).
      assert (WDF2 : wd_frameP_r2 (ac_sp F) m2 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold wd_frameP_r2. apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8. split; [exact N2| exact (WFr2 m2 MU2 WM2)]. }
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F + -80)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      assert (SI : scr_ivs LA []) by (intros iv []).
      (* ==== dsl_zalloc(V, 112) from want_def ==== *)
      apply implM_prefix'. eapply (wdp_miss FR fc (ac_sp F) (ac_sp F + 520)). apply evt_done.
      change SIZEOF_z_stream with (Z.to_N 112).
      apply implMD_bind_cps.
      assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_lo F, ac_sp F); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
          unfold sub_fp; cbn [outside]; clear - ALO; intros; lia. }
      destruct (pieces_loO F d st m m2 _ c LA LBL errv (ac_sp F + 520 + 24)
                  AOK CH SCR HP LR ALLOCINJ SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX MU02 WM02
                  ltac:(unfold wbelow; constructor; [cbn; clear - ALO; lia|]; constructor; [cbn; clear - ALO; lia| constructor]) ltac:(unfold P_LOCALS_OFF; clear; lia))
        as (CH2 & SCR2 & HP2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & ERR2 & UP2 & UR2 & AUX2).
      (* the band and the hn word at m2 (the footprint: the stack below SPF and V's cursor) *)
      assert (BAND2 : PCONSTS_any F m2) by (eapply (pconsts_transport F m m2); [exact BAND| exact MU02| exact WM02| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).   (* r2: two band pieces *)
      assert (HN2 : hn = 0 \/ (hn = ac_sp F + 280 /\ exists w0, rw_cells psegs m2 hn [C8 w0])).
      { destruct HN as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply rw_cells_transport; [exact HC| exact MU02| exact WM02| cbn; lia]. }
      assert (LR2' : LIB m2 d1 (pws (set_pc c (u8_pc c))) LA LBL) by (apply (LR_VM m2 d d1 (pws c) LA LBL LR2 KH KT KB KA)).
      assert (SCR2' : scratch_ok m2 d1 LA) by (unfold scratch_ok in SCR2 |- *; rewrite KT; exact SCR2).
      assert (AEF2' : allocinj_cells psegs PAEF_BLOCK PAEF_EXT m2 d1) by (unfold allocinj_cells in AEF2 |- *; rewrite KC, KS, KN; exact AEF2).
      assert (PR02 : presP F (winVP F) m m2).
      { eapply (presP_arm F st LA LBL m m2 _ []); [exact HP| exact AOK| exact MU02| exact WM02| | exact SI].
        apply wpres_cons_stk; [clear; lia| clear; lia|]. apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      eapply implMD_mono.
      { eapply (zalloc_siteA_r2 LR_FRAME LR_VM LR_ARENA MALLOC TW F d1 st m2 (set_pc c (u8_pc c)) LA LBL errv (ac_sp F + -80) 112 FR fc);
          first [ exact AOK| exact V2| exact REL1| exact WF1| exact SCR2'| exact HP2| exact LR2'| exact AEF2'| exact SO2| exact ERR2| exact UP2| exact UR2| exact MI2| exact AUX2| exact FRM0
                | exact BAND2| idtac ].
        all: try (rewrite KA; exact CH2). all: try (rewrite KP; exact PAY2). all: try (rewrite KC; exact CFG2).
        all: try exact IB1. all: try (rewrite KC; exact IB2). all: try (try rewrite KC; try rewrite KP; exact IB3).
        all: try exact ST2.
        all: try (unfold P_ZALLOC_STACK, RMALLOC_STACK; clear - ALO; lia).
        all: try (clear - A16; Z.div_mod_to_equations; lia).
        all: try (clear; lia).
        all: fail "WDO: zalloc side". }
      cbv beta. intros [ok d2] st4 ms4 PO. cbn [fst snd].
      destruct PO as (q0 & q1 & q2 & ra0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & q3 & q4 & q5 & q6 & m4 & errv4 & -> & ZC & CASE).
      rewrite (ret_pc_even P_WD_RET_ZALLOC) by (unfold P_WD_RET_ZALLOC; clear; lia).
      pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24). unfold P_V_OFF in FRK4, RP24.
      assert (WDF4 : wd_frameP_r2 (ac_sp F) m4 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold wd_frameP_r2 in WDF2 |- *. apply (FRK4 _ _ WDF2); cbn; clear; lia. }
      assert (PR04 : presP F (winVP F) m m4) by (eapply presP_trans; [exact PR02| exact PR24]).
      (* the band and the hn word across dsl_zalloc: both above SPF and outside V, so its presP keeps them *)
      assert (BAND4 : PCONSTS_any F m4).
      { (* r2: the band in two pieces, band A [SPF+80, +264) and the prime [SPF+272, +280) *)
        destruct BAND2 as (af & rp & PCA & PCB). exists af, rp. unfold PCONSTS in *. split.
        - eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact PCA| exact PR24| unfold P_BAND_OFF; lia| rewrite const_cells_size; unfold P_BAND_OFF; cbn; lia|].
          rewrite const_cells_size. intros a Ha X. unfold winVP, P_V_OFF, P_BAND_OFF in *. cbn in Ha. lia.
        - eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact PCB| exact PR24| unfold P_PRIME_OFF; lia| unfold P_PRIME_OFF; cbn; lia|].
          intros a Ha X. unfold winVP, P_V_OFF, P_PRIME_OFF in *. cbn in Ha. lia. }
      assert (HN4 : hn = 0 \/ (hn = ac_sp F + 280 /\ exists w0, rw_cells psegs m4 hn [C8 w0])).
      { destruct HN2 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply (rw_cells_presP_keepO F (winVP F) m2 m4); [exact HC| exact PR24| lia| cbn; lia|].
        intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia. }
      destruct ok.
      2:{ (* ======== the arena refused: want_def returns NULL, nothing changed ======== *)
        destruct CASE as (Ed2 & Ea0 & V4 & CH4 & SCR4 & HP4 & LR4). subst d2 ra0. cbn [negb]. apply implMD_ret. unfold wz.
        eapply (wdp_znull FR fc (ac_sp F) (ac_sp F + 520) (ac_lo F) LO96 _ m4); [exact ST4| exact MI4| exact WDF4|].
        intros ST5. unfold wdA_postO_r2. cbn [fst snd].
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m4, (set_pc c (u8_pc c)), 0.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { exists LA, LBL, errv4.
          split; [exact V4|]. split; [exact REL1|]. split; [exact WF1|]. split; [exact BAND4|].
          split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4|].
          split; [exact AEF4|]. split; [exact SO4|]. split; [exact PAY4|]. split; [exact CFG4|].
          split; [exact IB1|]. split; [replace (d_cfg d1) with (d_cfg d) by (symmetry; exact KC); exact IB2|]. split; [replace (d_prog d1) with (d_prog d) by (symmetry; exact KP); exact IB3|].
          split; [exact ERR4|]. split; [exact UP4|]. split; [exact UR4|]. split; [exact MI4|]. split; [exact ST5| exact AUX4]. }
        split; [eapply presP_weakenO; [exact WVH| exact PR04]|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
        split; [intros HNZ; destruct HN4 as [E|(_ & w & HC)]; [contradiction| exists w; split; [exact HC| exact I]]|].
        reflexivity. }
      (* ======== granted: the fresh zeroed 128-byte block (p, A) heads the arena; the inlined new_stream ======== *)
      destruct CASE as (p & A & Ed2 & Ea0 & RBR & LIVE & V4 & REL4 & WFd4 & CH4 & SCR4 & HP4 & LR4 & QC4). subst d2 ra0. cbn [negb]. unfold wz.
      pose proof RBR as (BA1 & BA2 & BA3 & BA4 & BA5).
      (* r2: the grant as zinl_grantO_r2's zinl_grantP (zalloc_siteA_r2's true branch is its conjunction), for zinl_close2O_r2 *)
      assert (ZG4 : zinl_grantP LIB hpP F d1 st (set_pc c (u8_pc c)) LA LBL m2 (ac_sp F + -80) 112 st4 m4 errv4 p A).
      { unfold zinl_grantP. split; [exact ZC|]. split; [exact RBR|]. split; [exact LIVE|]. split; [exact V4|]. split; [exact REL4|].
        split; [exact WFd4|]. split; [exact CH4|]. split; [exact SCR4|]. split; [exact HP4|]. split; [exact LR4| exact QC4]. }
      set (c4 := zgrow_c (set_pc c (u8_pc c)) A (16 + 112)) in *.
      pose proof (zgrant_fields d1 p (16 + 112)) as (G_ar & G_h & G_t & G_bl & G_pg & G_cf & G_sc & G_an & G_lv & G_pc & G_fe & G_ob & G_rg).
      assert (EAR4 : mv_arena c4 = A) by (subst c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (EHV4 : mv_h c4 = mv_h c) by (subst c4; unfold zgrow_c; vmcbn; reflexivity).
      assert (FAR4 : rw_cells psegs m4 P_FA_READY [CB 1 [Z_to_bv 8 1]]).
      { pose proof LR4 as [HA4 X]. exact (LibRepP.lux_fa_ready X). }
      (* ==== the model: the five choices (pure D steps) ==== *)
      eapply (implMD_run_bind (DslPrimD.dsl_choice 11) (choiceD 11)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 8) (choiceD 8)); [intros st0; apply dsl_choice_run|]. cbv beta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 3) (choiceD 3)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 9) (choiceD 9)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      eapply (implMD_run_bind (DslPrimD.dsl_choice 5) (choiceD 5)); [intros st0; apply dsl_choice_run|]. cbv beta zeta.
      pose proof (choices5_simO (ac_pay F) (ac_cfg F) (zgrant d1 p (16 + 112)) c4 REL4 WFd4) as CS. cbv zeta in CS.
      assert (EPg : to_bytes (d_prog (zgrant d1 p (16 + 112))) = P). { subst P. f_equal. transitivity (d_prog d1); [reflexivity| exact KP]. }
      rewrite EPg in CS.
      destruct CS as (REL7 & WF7 & K47 & PS47 & EQL & EQW & EQM & EQS & RL & RW & RM & RS).
      remember (snd (choiceD 5 (snd (choiceD 9 (snd (choiceD 3 (snd (choiceD 8 (snd (choiceD 11 (zgrant d1 p (16 + 112)))))))))))) as d7 eqn:ED7.
      rewrite EQL, EQW, EQM, EQS.
      pose proof K47 as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      rewrite G_pg in JP. rewrite G_cf in JC. rewrite G_fe in JFE. rewrite G_h in JH. rewrite G_t in JT. rewrite G_ar in JA. rewrite G_bl in JB. rewrite G_sc in JS. rewrite G_an in JN. rewrite G_ob in JOB.
      assert (ECg : d_cfg (zgrant d1 p (16 + 112)) = d_cfg d) by (transitivity (d_cfg d1); [reflexivity| exact KC]).
      assert (EPGg : d_prog (zgrant d1 p (16 + 112)) = d_prog d) by (transitivity (d_prog d1); [reflexivity| exact KP]).
      assert (IB2g : ac_cfg F + zlength (d_cfg (zgrant d1 p (16 + 112))) <= ac_pay F) by (rewrite ECg; exact IB2).
      assert (IB3g : ac_pay F + zlength (d_prog (zgrant d1 p (16 + 112))) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EPGg; exact IB3).
      pose proof (u8_pre_ofA hpP F (zgrant d1 p (16 + 112)) st4 m4 c4 ((p, A, 16 + 112) :: LA) LBL AOK V4 REL4 WFd4 CH4 HP4 IB1 IB2g IB3g) as (WFC4 & PRE4 & _ & _).
      rewrite EPg in PRE4.
      assert (E1c4 : mv_prog c4 = ac_pay F) by (subst c4; unfold zgrow_c; vmcbn; exact E1).
      pose proof (fresh_apartW st4 (ac_lb F) LA LBL (p, A, 16 + 112) (ac_buf F) m4 HP4 ltac:(apply in_or_app; left; exact INB)) as APB. cbn [blk_addr blk_size fst snd] in APB.
      assert (PBL : Z.of_nat (length P) = zlength (d_prog d)) by (subst P; rewrite to_bytes_length; reflexivity).
      (* ==== the inlined new_stream's hook stores; at the first operand test ==== *)
      apply implM_prefix'.
      eapply (wdp_fill FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) LO96 _ m4 _ (A + 16) c4);
        [clear - BA1; lia| clear - BA4 AH; lia| clear - BA2; Z.div_mod_to_equations; lia| left; clear - BA4 CE; lia
        | unfold P_FA_READY; clear - BA5 BA4 AL; lia| left; clear - BA4 CE ALO; unfold VSIZE; lia| exact ST4| exact MI4| exact WDF4| exact V4| exact WFC4| exact QC4| exact FAR4|].
      intros m5 z12 z13 z14 MU5 WM5 MI5 ST5 WDF5 V5 QC5.
      assert (PB5 : u8ro psegs m5 (mv_prog c4) P).
      { rewrite E1c4. unfold u8ro. eapply bytes_at_transport; [subst P; rewrite <- KP; exact PAY4| exact MU5|]. cbn. clear - APB PBL IB1 IB2 IB3 Q1 Q4; unfold zlength in *; lia. }
      (* ==== the inlined reads 1-3, windowBits, reads 4-5; deflateInit2_'s arguments ==== *)
      assert (EPC4 : mv_pc c4 = mv_pc (set_pc c (u8_pc c)) /\ mv_frame_end c4 = mv_frame_end c) by (subst c4; unfold zgrow_c; vmcbn; split; reflexivity).
      eapply (wdp_chA FR fc (ac_sp F) (ac_sp F + 520) (A + 16) c4 P PRE4 HvA _ m5); [exact V5| exact PB5| exact MI5|].
      intros m6 w13 w14 MU6 WM6 MI6 V6 PB6.
      pose proof (Z.mod_pos_bound (wc_b2 c4 P) 8 ltac:(lia)) as BSR. pose proof (Z.mod_pos_bound (wc_b3 c4 P) 3 ltac:(lia)) as WRR.
      eapply (wdp_wb FR fc _ m6 (wc_bs c4 P) (wc_wrap c4 P)); [exact BSR| exact WRR|].
      intros w13' w14' ewb EWB.
      assert (EWB' : ewb = wc_wb c4 P) by (rewrite EWB; reflexivity).
      subst ewb.
      eapply (wdp_chB FR fc (ac_sp F) (ac_sp F + 520) (A + 16) c4 P PRE4 HvA _ m6 (wc_wb c4 P) (wc_level c4 P));
        [unfold wc_v3, wc_v2, wc_v1; apply u8_pre_next; apply u8_pre_next; apply u8_pre_next; exact PRE4| exact V6| exact PB6| exact MI6|].
      intros m7 MU7 WM7 MI7 V7 PB7. apply evt_done.
      (* ==== frame / stack / the block's cells / the band / the hn word at m7 ==== *)
      assert (WM47 : wmono psegs m4 m7) by (eapply wmono_trans; [exact WM5| eapply wmono_trans; [exact WM6| exact WM7]]).
      assert (MU47 : munch [(A + 16 + 64, A + 16 + 88); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m4 m7).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU5]| eapply munch_trans; [eapply munch_weaken; [| exact MU6]| eapply munch_weaken; [| exact MU7]]];
          unfold sub_fp; cbn [outside]; clear; intros; lia. }
      assert (MU57 : munch [(ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m5 m7) by (eapply munch_trans; [exact MU6| exact MU7]).
      assert (WM57 : wmono psegs m5 m7) by (eapply wmono_trans; [exact WM6| exact WM7]).
      assert (ST7 : stk psegs m7 (ac_lo F) (ac_sp F + -80)).
      { eapply stk_transport_disjoint; [exact ST5| exact MU57| exact WM57| cbn; clear - ALO; lia]. }
      assert (WDF7 : wd_frameP_r2 (ac_sp F) m7 (Z_to_bv 64 0) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold wd_frameP_r2 in WDF5 |- *. eapply rw_cells_transport; [exact WDF5| exact MU57| exact WM57| cbn; clear - ALO; lia]. }
      assert (QC7 : rw_cells psegs m7 (A + 16) ZdStmtDP.fresh_zstream_cells).
      { eapply rw_cells_transport; [exact QC5| exact MU57| exact WM57| cbn; clear - BA4 CE ALO; lia]. }
      assert (STF7 : stk psegs m7 (ac_lo F) (ac_sp F)).
      { pose proof (stk_release psegs m7 (ac_lo F) (ac_sp F + -80) _ ST7 WDF7 ltac:(clear - ALO; lia)) as X. cbn [cells_size csize Nat.add] in X.
        replace (ac_sp F + -80 + Z.of_nat 80) with (ac_sp F) in X by (clear; lia). exact X. }
      assert (BAND7 : PCONSTS_any F m7) by (eapply (pconsts_transport F m4 m7); [exact BAND4| exact MU47| exact WM47| unfold P_BAND_OFF; cbn; clear - BA4 CE ALO AL; lia| unfold P_PRIME_OFF; cbn; clear - BA4 CE ALO AL; lia]).   (* r2: two band pieces *)
      assert (HN7 : hn = 0 \/ (hn = ac_sp F + 280 /\ exists w0, rw_cells psegs m7 hn [C8 w0])).
      { destruct HN4 as [E|(E & w & HC)]; [left; exact E| right; split; [exact E| exists w]].
        eapply rw_cells_transport; [exact HC| exact MU47| exact WM47| cbn; clear - BA4 CE ALO AL E; lia]. }
      (* ==== the relation for d7 at m7, the representation still at the list before the grant (PA_grow2) ==== *)
      set (c7 := wc_v5 c4) in *.
      assert (EAR7 : mv_arena c7 = A) by (subst c7 c4; unfold wc_v5, wc_v4, wc_v3, wc_v2, wc_v1, zgrow_c; vmcbn; reflexivity).
      assert (EHV7 : mv_h c7 = mv_h (set_pc c (u8_pc c))) by (subst c7 c4; unfold wc_v5, wc_v4, wc_v3, wc_v2, wc_v1, zgrow_c; vmcbn; reflexivity).
      assert (IB2d : ac_cfg F + zlength (d_cfg d1) <= ac_pay F) by (rewrite KC; exact IB2).
      assert (IB3d : ac_pay F + zlength (d_prog d1) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite KP; exact IB3).
      (* r2: the 11-15 PA_grow2.minvc_close_grow2P (librepGP) is the site zinl_close2O_r2 (librepG over the representation) *)
      assert (MC7 : MemInvPc (librepG LIB) hpP F d7 st4 m7 c7).
      { eapply (zinl_close2O_r2 LIB hpP LR_FRAME F d1 d7 st st4 m2 m4 m7 _ (set_pc c (u8_pc c)) c7 LA LBL errv4 p A 112 (ac_sp F + -80));
          first [ exact AOK| exact IB1| exact IB2d| exact IB3d| exact ZG4| exact MU47| exact WM47| exact MI7| exact STF7
                | exact V7| exact REL7| exact WF7| exact EAR7| exact EHV7| exact JA| exact JH| exact JT| exact JB| exact JP| exact JC| exact JS| exact JN| exact BAND7| idtac ].
        all: try (clear - ALO; lia). all: try (clear; lia).
        all: try (unfold wgrow, VSIZE, P_V_OFF; constructor; [right; right; cbn; clear; lia|]; constructor; [right; left; cbn; clear; lia| constructor]).
        all: fail "WDO: grow side". }
      (* ==== D-side facts for d7 ==== *)
      assert (DIg : dinv (zgrant d1 p (16 + 112))) by (apply zgrant_dinv; [exact DI1| clear; lia| exact LIVE]).
      assert (PCg : d_pc (zgrant d1 p (16 + 112)) <= d_fe (zgrant d1 p (16 + 112))) by (rewrite G_pc, G_fe; clear - PC1; lia).
      assert (DI7 : dinv d7) by (eapply prstep_dinv; [exact PS47| exact PCg| exact DIg]).
      assert (PC7 : d_pc d7 <= d_fe d7). { destruct PS47 as (pc7 & r7 & E7 & B7 & _). rewrite E7. unfold upd_pr. destruct (zgrant d1 p (16 + 112)); cbn in *. clear - B7 PCg; lia. }
      assert (MF7 : mf 0 d d7).
      { replace 0 with (0 + (0 + 0)) by reflexivity. eapply mf_trans; [exact MF1| eapply mf_trans; [apply zgrant_mfW; clear - PC1; lia| apply prstep_mf; [exact PS47| exact PCg]| clear; lia| clear; lia]| clear; lia| clear; lia]. }
      assert (TK7 : d_alloc_n d7 + 5 < 2^31) by (rewrite JN, KN; exact TKR).
      assert (OB7 : d_out_bytes d7 + 239 < 2^63) by (rewrite JOB, KOB; exact OBR).
      assert (HP5 : RHEAP st4 (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) m5).
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MU5| exact WM5|]. constructor; [| constructor]. right; right.
        exists (p, A, 16 + 112). split; [apply in_or_app; right; left; reflexivity| cbn; clear; lia]. }
      assert (PR45 : presP F (winVP F) m4 m5).
      { intros a Ha HC.
        assert (INbL : In (p, A, 16 + 112) (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
        split; [| intros X; apply WM5; exact X]. apply MU5. rewrite wa_unsigned by lia. cbn. split; [| exact I].
        unfold pclient, winVP, plib_w, GLOBALS_TOP, PRELRO_LO, P_V_OFF in HC.
        destruct HC as [[H1 H2]|[HC|[HC NU]]].
        - clear - H1 BA4 CE ALO. lia.
        - destruct HC as (b' & Hb' & Hr'). pose proof (fresh_apartW st4 (ac_lb F) LA LBL (p, A, 16 + 112) b' m4 HP4 ltac:(apply in_or_app; left; exact Hb')) as D.
          cbn [blk_addr blk_size fst snd] in D. clear - D Hr'. lia.
        - clear - HC BA5 BA1 BA3. lia. }
      assert (PR57 : presP F (winVP F) m5 m7).
      { eapply (presP_arm F st4 ((p, A, 16 + 112) :: LA) LBL m5 m7 _ []); [exact HP5| exact AOK| exact MU57| exact WM57| | intros iv []].
        apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      assert (PR07 : presP F (hnWinO_r2 F hn) m m7).
      { eapply presP_weakenO; [exact WVH|]. eapply presP_trans; [exact PR04| eapply presP_trans; [exact PR45| exact PR57]]. }
      (* ==== the tail ==== *)
      rewrite <- EAR7 in QC7 |- *.
      unfold P_WD_RET_INIT', P_DEFLATEINIT2'.
      eapply (want_def_tail_stmtO_r2 F d d7 st4 m m7 c7 (d_arena d1) p hn (wc_level c4 P) (wc_wb c4 P) (wc_ml c4 P) (wc_st c4 P)
                x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ _ _ _ FR fc);   (* r2: the 11-15 WD_TAIL_O *)
        first [exact AOK| exact MC7| exact DI7| exact PC7| exact TK7| exact OB7| exact PR07| exact MF7| exact WDF7| exact HN7| exact JA| exact QC7
              | exact RL| exact RW| exact RM| exact RS| exact FRM0| idtac].
    - (* ======== HIT: a live K_DEF stream in slot [slot] ======== *)
      intros slotz m2 y13 y14 y15 y16 FD. cbv zeta. intros V2 N2 MU2 WM2 MI2. change (chb c P) with (u8_val c P) in FD.
      change (set_pc c (chpc c)) with (set_pc c (u8_pc c)) in V2.
      apply evt_done. rewrite FD. cbv beta iota.
      set (ev := nth (Z.to_nat slotz) (mv_h c) hzero) in *.
      destruct (mscan_range 16 0 (u8_val c P) 3 (mv_h c) slotz FD) as (SLR & HKD).
      set (slot := Z.to_N slotz) in *.
      assert (SLT : (slot < 16)%N) by (subst slot; lia).
      set (e := nthN slot (d_h d1) h_empty) in *.
      assert (Ee : e = nthN slot (d_h d) h_empty) by (subst e; rewrite KH; reflexivity).
      assert (LDH : length (d_h d) = 16%nat) by exact (vw_h_len _ WF).
      assert (HRe : h_rel hpP (nth (N.to_nat slot) (d_h d) h_empty) ev).
      { subst ev slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia. apply hs_rel_nth; [exact HSR| rewrite LDH; lia]. }
      rewrite <- nthN_nth, <- Ee in HRe.
      assert (HK : h_kind e = K_DEF).
      { rewrite Ee, nthN_nth. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
        rewrite <- (hs_rel_kindW hpP (d_h d) (mv_h c)) by (try exact HSR; rewrite LDH; lia). exact HKD. }
      assert (INe : In e (d_h d)). { rewrite Ee, nthN_nth. apply nth_In. rewrite LDH. clear - SLT; lia. }
      destruct (lr_kinds_ok srep_def srep_inf trep tfp m d (pws c) LA LBL e LR INe) as (KD & _).
      destruct (proj1 KD HK) as (z & ds & EO).
      rewrite EO. cbv beta iota. apply implMD_ret.
      destruct ev as [[ek ep] en] eqn:EEV. unfold h_rel in HRe. rewrite EO in HRe. cbn [hpp hnn fst snd] in *.
      destruct HRe as (EK & Hp & EPR & EN).
      cbn [hpP] in Hp. assert (Hp1 : 1 <= ep < 2^64) by (clear - Hp; lia).
      rewrite (ret_pc_even P_WD_RET_HGET) by (unfold P_WD_RET_HGET; clear; lia).
      assert (HE : nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := h_n e |}).
      { fold e. destruct e as [ek' ep' en']; cbn in HK, EO |- *. subst ek' ep'. reflexivity. }
      assert (PWE : nthN slot (pws (set_pc c (u8_pc c))) 0 = ep).
      { rewrite pws_pwordW. unfold pwordW. subst slot. replace (N.to_nat (Z.to_N slotz)) with (Z.to_nat slotz) by lia.
        cbn [mv_h set_pc]. change (nth (Z.to_nat slotz) (mv_h c) (0, 0, 0)) with ev. rewrite EEV. reflexivity. }
      pose proof (wf_h c WFC) as HWF. pose proof (wf_h_len c WFC) as HLc.
      assert (HNV : 0 <= en < 2^64).
      { assert (INv : In (ek, ep, en) (mv_h c)) by (rewrite <- EEV; apply nth_In; rewrite HLc; unfold NHANDLES; lia).
        pose proof (proj1 (Forall_forall _ _) HWF _ INv) as X. cbn in X. destruct X as (_ & _ & X). exact X. }
      assert (ENe : h_n e = en) by (symmetry; exact EN).
      (* want_def's frame at m2 *)
      assert (WDF2 : wd_frameP_r2 (ac_sp F) m2 (Z_to_bv 64 en) x23 x22 x21 x20 x19 x18 x9 x8 x1).
      { unfold wd_frameP_r2. apply (proj2 (rw_cells_app psegs _ _ [_] _)). cbn [cells_size csize Nat.add app]. change (Z.of_nat 8) with 8. split; [exact N2| exact (WFr2 m2 MU2 WM2)]. }
      assert (ST2 : stk psegs m2 (ac_lo F) (ac_sp F + -80)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
      assert (SI : scr_ivs LA []) by (intros iv []).
      assert (WM02 : wmono psegs m m2) by (eapply wmono_trans; [exact WM1| exact WM2]).
      assert (MU02 : munch [(ac_lo F, ac_sp F); (ac_sp F + 520 + 16, ac_sp F + 520 + 24)] m m2).
      { eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]]; unfold sub_fp; cbn [outside]; clear - ALO; intros; lia. }
      assert (PR02 : presP F (hnWinO_r2 F hn) m m2).
      { eapply presP_weakenO; [exact WVH|]. eapply (presP_arm F st LA LBL m m2 _ []); [exact HP| exact AOK| exact MU02| exact WM02| | exact SI].
        apply wpres_cons_stk; [clear; lia| clear; lia|]. apply wpres_cons_V; [unfold P_V_OFF; clear; lia| unfold P_V_OFF; clear; lia|]. apply wpres_nil. }
      (* the common close: from a final memory m3 reached through the footprint W (the hit's, and the *hn store when hn <> 0) *)
      assert (POST : forall (W : list (Z * Z)) (m3 : mem),
        munch W m m3 -> wmono psegs m m3 -> wbelow W (ac_lo F) (ac_sp F + 1168) ->
        disjoint_from W (ac_sp F + P_BAND_OFF) 184 -> disjoint_from W (ac_sp F + P_PRIME_OFF) 8 ->   (* r2: two band pieces *)
        mem_inv psegs m3 -> stk psegs m3 (ac_lo F) (ac_sp F) -> VAT psegs m3 (ac_sp F + 520) (set_pc c (u8_pc c)) ->
        presP F (hnWinO_r2 F hn) m m3 -> (hn <> 0 -> rw_cells psegs m3 hn [C8 (Z_to_bv 64 en)]) ->
        wdA_postO_r2 LIB hpP F d m hn x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 (Some (slot, h_n e, z, ds), d1) st
          (MS (mkR x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9 (Z_to_bv 64 ep) (Z_to_bv 64 en) (Z_to_bv 64 (ac_sp F + -80)) y13 y14 y15 y16 x17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m3 (seg_rom psegs))).
      { intros W m3 MU' WM' WB DJA DJB MI3 STF V3 PR3 HC3. unfold wdA_postO_r2, wz. cbn [fst snd].
        assert (WA : warm W (ac_lo F) (ac_sp F + 1168) []) by (apply warm_of_wbelow; exact WB).
        assert (SO3 : stdout_file m3 (ps_so st)) by (eapply stdout_file_frame; [exact SO| exact MU'| exact WM'| exact WB| clear - AL CE; lia]).
        assert (SCR3 : scratch_ok m3 d1 LA).
        { eapply (scratch_ok_frame st (ac_lb F ++ LA ++ LBL)); [exact SCR| exact KT| exact HP| | exact MU'| exact WM'| eapply wbelow_scratchW; [exact WB| exact CE]].
          intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
        assert (BAND3 : PCONSTS_any F m3) by (eapply (pconsts_transport F m m3 W); [exact BAND| exact MU'| exact WM'| exact DJA| exact DJB]).
        eexists _, _, _, _, _, _, _, _, _, _, _, _, _, _, FR, fc, m3, (set_pc c (u8_pc c)), ep.
        split; [reflexivity|]. split; [exact FRM0|].
        split. { eapply (minvc_close_arm LIB hpP LR_FRAME LR_VM F d d1 st st m m3 W [] c (set_pc c (u8_pc c)) LA LBL errv
                          V REL WF CH HP LR ALLOCINJ PAY CFG IB1 IB2 IB3 ERR UP UR AUX AOK BAND3 MU' WM' WA SI MI3 STF SO3 eq_refl SCR3 V3 REL1 WF1
                          eq_refl eq_refl KA KH KT KB KP KC KS KN). }
        split; [exact PR3|].
        split; [exact DI1|]. split; [eapply mf_mono; [exact MF1| clear; lia]|].
        split; [intros HNZ; exists (Z_to_bv 64 en); split; [exact (HC3 HNZ)| cbv beta iota; rewrite ENe; reflexivity]|].
        split; [exact Hp|]. split; [exact SLT|]. split; [rewrite ENe; exact HNV|]. split; [exact HE| exact PWE]. }
      destruct HN as [HN0 | (HNe & w0 & HC0)].
      + (* hn = NULL: return s *)
        eapply (wdp_hit0 FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) Hhn LO96 _ m2 _ ep); [exact HN0| exact Hp1| exact ST2| exact MI2| exact WDF2|].
        intros ST3. apply (POST _ m2 MU02 WM02).
        * unfold wbelow. constructor; [cbn; clear - ALO; lia|]. constructor; [cbn; clear - ALO; lia| constructor].
        * unfold P_BAND_OFF; cbn; lia.
        * unfold P_PRIME_OFF; cbn; lia.
        * exact MI2.
        * exact ST3.
        * exact V2.
        * exact PR02.
        * intros X. exfalso. exact (X HN0).
      + (* hn = &the arm's u64 at SPF + 280 (r2; 11-15: 296): *hn = n; return s *)
        assert (HC2 : rw_cells psegs m2 hn [C8 w0]) by (eapply rw_cells_transport; [exact HC0| exact MU02| exact WM02| cbn; lia]).
        assert (HP2 : RHEAP st (ac_lb F ++ LA ++ LBL) m2).
        { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU02| exact WM02|].
          constructor; [left; cbn; clear - CE; lia|]. constructor; [left; cbn; clear - CE ALO; lia| constructor]. }
        eapply (wdp_hitN FR fc (ac_sp F) (ac_sp F + 520) hn (ac_lo F) Hhn LO96 _ m2 _ ep en w0);
          [clear - HNe ALO AL CE; lia| rewrite HNe; clear - A16; Z.div_mod_to_equations; lia| exact Hp1| exact HNV
          | right; clear - HNe; lia| right; clear - HNe; lia| exact ST2| exact MI2| exact WDF2| exact HC2|].
        intros m3 MU3 WM3 MI3 ST3 HC3.
        apply (POST [(ac_lo F, ac_sp F); (ac_sp F + 520 + 16, ac_sp F + 520 + 24); (hn, hn + 8)] m3).
        * eapply munch_trans; [eapply munch_weaken; [| exact MU02]| eapply munch_weaken; [| exact MU3]]; unfold sub_fp; cbn [outside]; clear - ALO HNe; intros; lia.
        * eapply wmono_trans; [exact WM02| exact WM3].
        * unfold wbelow. constructor; [cbn; clear - ALO; lia|]. constructor; [cbn; clear - ALO; lia|]. constructor; [cbn; clear - ALO HNe; lia| constructor].
        * unfold P_BAND_OFF; cbn; clear - HNe; lia.
        * unfold P_PRIME_OFF; cbn; clear - HNe; lia.
        * exact MI3.
        * exact ST3.
        * unfold VAT in *. eapply rw_cells_transport; [exact V2| exact MU3| exact WM3| rewrite vcells_size; unfold VSIZE; cbn; clear - HNe; lia].
        * eapply presP_trans; [exact PR02|]. eapply (presP_storeO F st (LA ++ LBL) m2 m3 _ hn (hn + 8)); [exact HP2| exact AOK| clear - HNe; lia| exact MU3| exact WM3|].
          intros a Ha. right. split; [clear - HNe ALO AL CE; lia| exact Ha].
        * intros _. exact HC3.
  Qed.
End WantDefSiteO.
