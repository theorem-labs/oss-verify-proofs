(*         (P4, the DP lift at hp <> 0):       's DU/Zi/ZiInflRHU.v ported to the plain build by renames (               ), then the P patches (                 ). *)
(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): THE R CASE's machine side at hp <> 0, as
   ZiInflProofU's RPost does at hp = 0. J6U's frame now also lists the header's writes (ICall6hp.hregs6: the struct
   and its present buffers). Each of them is one of the header's ranges (hregs_in), so             's H2 places it:
   a client range, off the image, below ab. The heap, the client frame (zi2X's header clause over the call's exit
   record hd', with J6U's frame narrowed to hd': F3,                    , a named premise until            lands it),
   the image side and the output's tail carry over as at hp = 0. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP U2Kit. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *) From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZtRepP.   (*      ZtRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require RDriver_iface.   (* P's relro bounds PRELRO_LO / HI *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiInflLiftP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* implM_getD' / _prefix' / _ret_then / _modify_ret' *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CkP Require Import BridgeKit RegsFull.   (* evt_of_msteps_mkR, rfull_mkR *)
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require StoreOk ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require ICall6hp InflHdSp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepQ.   (*       's keeps of the requested pair on the hooked row *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiInflHdXP ZiInflProofP ZiInflCarP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeqH InflateIeqHW InflateIeq16 InflatePHead InflateInvApi InflateInvC InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import HookRawP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require H_updwinP ZiInflWP ZiInflTwfhP ZiInflDP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require ICallN6hp InflCtx6p Infl6Bp Infl6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require ICall6Bhp ICall6Bp InflRod6p.   (*          the G case at hp <> 0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateIeq16D InflateHpTie.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflRHP () := KReplay.lz_vm "#%:|I47Corelib4Init9Datatypes4prod00!sF,7Numbers7BinNums1Z00C46Stdlib5Lists4List2InC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees4D17b2DP5U2Kit6fm_ivs!so\3J6P8ICall6hp6hregs6C?!td]2Zi9ZiInflRHP8!s0'4Case6RPostH6Narrow8!t:$_in!vw25Logic2ex!vq/!s@-3and00C<!tq]3Tr22Sp6ZtRepP;head_rangesK!xRA1I!w+V8ZlibSpec6zmodel8GzHeader9gz_h!s0$00C!t#f<InflateState7is!t'$!v{:q00C!ub;3fstC5!zm&6ZArith6BinInt1Z3add!s`=snd!s`<2leK!|1?1!{r_=RMalloc_iface@rclient_write_ok!u$=appC9!tFU6!t=%<!s,%Blocks5block!uv>t!zsf7ZtHrepP3hfp!xJ9or00!w/@2!sD=8positive!sKI3!sKG1C!tu78eq_ind_r!xdm=!xd'!~&$C45stdpp9bitvector;definitions;bv_unsigned!vK>N02!y4W3Lib3Mem5wr_at!#82_DPImg5psegs!yTf9ZiStmt2DP;zi_hook_pre!wIm5RHEAP!sv\7DslSpec7LibRepP7lbl_rel!wJW!sr'6DState8d_!}U$s!~L^8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7_5VmRep>!uP$inj_cells!zje:PAEF_BLOCK!sse8!ss$EXT!}<[4Step8rw!uTe:!{O&Rep6RERRNO!#>k<list02I!u&Z5Cells4cell00K!skf2!txB!#<h_;!v6&Tree8rauxv_ok!#63^7mem_inv!sj[5Frame3st!tT\8RunConst4ATOP!#6ue8!#6u$DP:ZI_STACK_P!#B@<pow!sC<6moduloI!#:{?2bv00!#;F@7Z_to_bv!{xj4RATP!w5[2FP4frm0!#84e9d_sched32!ssi!#:y$n!#<ho9ZI2_TICKS!#CF+!#O{$7ListDef6Forall0!v0g5d_cfg!so_7Arm!sw$ids_okK!#CT63and01!#PE~!#PE'>rcr!#IN'_h!{#j5RLIBC!{tlCTX!srj:RSSP_GUARD!sxj8RGOT_SSP!#Lfj8blk_addr!swpsizeK!#LO:1!s@<2!s@9ex01!#Yy69in_or_app!sD+9micromega9SatDivModCZ_mod_nonneg!s,&!#7J;>pow_pos!sN&!#Nd74True00!sj<:pow!t6C7div_mod!#Mv73no!#Ts=mul!sC=div!sC<=mod!uR$bou!#UB=!sM$neg!sM25!vu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!xM:q01!#`-;:comparison!w8>7!sL%eI!xv5:ZM!s1';!s\%!{C$!#]63!#B620K!sr56VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!w@8!sI22!t?D3Op2!#XO-!ur81!sF<6option!t78!ut35!wG<8B!sJ&C!zt@CZ!sT$Checker_sou!w|?bool!#\1-!sF81!t@A=!t@0C!zl<4findK!sq@!}%0!w^E5Psatz06!sOK!#M3<3nat!sEC1!u2N!zXF1!z5I5!yKF6I!z9C0C!#W#U!#Mt$9frame_mo!#8Q<3sub!#nS_7FlGen6p2wz!snh7i!#[G$K!ssg5iptrs!#S@X!#k~?8is_wbits!#R]`5munch!#H_~!#H_'3wl0!t{bwmono!zLW7StoreOk9mem_growsC;!ui`6ZiRepP;srep_inf!#f=^!#cT24bmap!#^R_ZRepP8z!tk$hz!sqfgzh!#I0$!vTa4IS6P;is6_scalars!#]LWJ6S8ISLayout7is_!|pz9iset_head!ulg:is6_array!}hX2E16MemRel5!#c$[!ud36ZIface7arr_len!v_w_window!t|sget!}vi:isk!#}i%!swi=isk!#mW%!}0iHOOK_HDR!tmi6isk_wr!ssi9isk_apar!wSj7isk_inv!stjIS_SIZE!#RT8iff!zSg4Prog3blk!|Kt=!|K+_!t,w8is_wsize!t$ynext!t$yhave!#kvc7ATOP_lo!}V`U2KitBmunch_of_!#Fh+!#GT[7outside!zq,!#fn03map!#Gn;8eqb_spec!#IF;7reflect!#X'=3eq!#H[h;FL_ISTATE_N!#KrH!#LdE4!~&86!$+P$!y'[6M!ys$<!$'l&_lit!tYE7!#MpE7!smE5!#a'75False!#X_7!#PB:3!#Q}J4!tc>3Pol!#W1-!$225!t6L5!sOK!vhG3!zRh4ip_p!splw!#gM67map_appI!#8]t!s3%_state00I!#B0l4ZRet0!#NY[8PropExec4getr!#|{amkRK!#zQC!#lC8!#jH$1!#zm@4BvWf!#Edm5zr_rc!ukW4!ss$Prelim7zlength!tgn9zr_output!{WcInf6p7FL_IREP!|Lh9izs!$06a!tj3MSGA!v\n;zr_consumed!s}n7zr_strm!#>`V<ExSmall!z5%hold!#PVa4cell!uSn<zs_data_typ!#E+t;is_self!#G3j:!t'&Ieq3SEQ!syW2DU!#K4$SeqR3rqp!$TG=N!$'&`7LibInvD8in!ux$!$<,`ZRepP5zmsgP!xnn6zs_msg!#o/C1!}^ps_total_in!{1r!s}%out!s~n8zs_adler!#HN<op!#@0`8InflHdSp5hrep6!$9Jn;ZSTRM_SIZE'!tr\!$HH3fp!#5i$!swo!|0$!#iI~!#iI&<infl_regs_Rh!$7co<!$MM'ost!t$p4zi2X!$8?e:s!$:U'!#~a'7Sorting;Permutation!s2/00!#Zzh8!#k=&!v8p:zi_curso!#hfY!$G415!$[S;6!#Cu%!#DeZ5Stdio8to_bytes!$CK<to_na!$[Tn4hrep!#Spa2MS!shb6ret_pc!#Kxc7seg_rom!#<<_!$QC$RAUXV_CELL!yQg1!$;$]9!$<o'2wz!vA[3Mem8!ys$_at!sk\Arr4u64!#@<_!$O]-:!$O]$list!uO_3le8!#ayc6SECRET!}2=of!}2$!#9}~!#9}&:infl_fm_Rh!$/h5;ZifyClasses7rew_iff!u,<4of_N!skB5mkrel!#_r77iff_sym!t-34Znat3N2Z7inj!tO7!sG+9i!$@^&!#Fbd;grant_at!#qAg<o!su/!#?E~!#?E'!#g6%_app2!#YP`!#h%'!#KLe4o!#NCY!uw'>!$fJ/PGRHEAP!#v4$!#w3$_proof!t1_!$gU0<r!t'-!zw89False_ind!xH~!xH,;!xH+ll!t?~!t?,=infl_image_R!$1f~!$1f+C!tA$post_R!#p+%h!#Hd~!#Hd1heap!ua~!ua0!v|%rpres!tA~!tA0>!v|/Ph!#G~a<!t8%!s_$P!t%%out!#`3%!t%a:!t%%HdXP;dp_hrep_of6!#Yh\8ZiHdKept4hrel!snf6hshortC>!w}~H3wl!#Lkb8HookRawP9!$vO&!$+Db9H_updwinP:P_UW_RA_ZA!u~~stH!#@:-!t7~tH!#5H0I!#ROd6d!#q2%!x5c!t|%WP?!#SH+_sel!#R'f5HookP<HOOK!$ln'!w+~tH!#6j0!#zk7proj1!#@L`9stk_split".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.

(** an interval off the image misses every image address / image range *)
Lemma outside_offimg : forall (W : list (Z * Z)) a,
  Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W -> AddrP.img_lo <= a < AddrP.img_hi -> outside W a.
Proof.
  intros W a FW Ha. induction FW as [|[lo hi] W' Hx FW' IH]; cbn [outside]; [exact I|].
  cbn [fst snd] in Hx. split; [lia| exact IH].
Qed.

Lemma disjoint_offimg : forall (W : list (Z * Z)) A n,
  Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W -> AddrP.img_lo <= A -> A + n <= AddrP.img_hi ->
  0 <= n -> disjoint_from W A n.
Proof.
  intros W A n FW H1 H2 H3. induction FW as [|[lo hi] W' Hx FW' IH]; cbn [disjoint_from]; [exact I|].
  cbn [fst snd] in Hx. split; [lia| exact IH].
Qed.

Local Ltac inlk := cbn [In]; repeat (first [ left; reflexivity | right ]).

Lemma ibw_head : forall s h, ZiInflHmU.ibw (iset_head s h) = ZiInflHmU.ibw s. Proof. intros [] h; reflexivity. Qed.
Lemma ibw_len : forall s l, ZiInflHmU.ibw (iset_length s l) = ZiInflHmU.ibw s. Proof. intros [] l; reflexivity. Qed.
Lemma length_length : forall s l l', iset_length (iset_length s l) l' = iset_length s l'. Proof. intros [] l l'; reflexivity. Qed.

(** the leave's pre-state commutes with the head *)
Lemma lv_pre_whd : forall w h, InflateHmBridge.lv_pre (InflatePHead.whd w h)
  = (iset_head (fst (InflateHmBridge.lv_pre w)) h, snd (InflateHmBridge.lv_pre w)).
Proof.
  intros [s c r] h. destruct s. unfold InflateHmBridge.lv_pre, InflatePHead.whd, RESTORE. cbn [w_s w_c w_r]. cbv zeta.
  cbn. destruct (_ && _); reflexivity.
Qed.

(*               (G10 speed, ed.2: infl_D_core_h's Qed;      ENGINE-QED; proofs only): equations the kernel would otherwise
   find by conversion over the walk's big terms (              bisection: 0.8 s per `reflexivity` between two zr_strm of
   zret_of_icall at different return codes, 2.3 s for the infl_D_P_h argument whose type names the cursor record's
   projections and ZIface's zlength). Each is proved once over variables. *)
(* `cbn [fst snd] in H` changes H's printed type only: the kernel redoes that conversion at H's uses, comparing
   `snd (a, b)` with `snd (lv_pre (mkW ..))` by reducing lv_pre (1.0 s at EZ, 0.9 s at BR / ESN). These rewrites leave
   proof terms instead. *)
Lemma pair_fst_eq : forall (A B : Type) (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Lemma pair_snd_eq : forall (A B : Type) (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
Lemma zr_strm_rc : forall c r1 r2, zr_strm (zret_of_icall c r1) = zr_strm (zret_of_icall c r2).
Proof. reflexivity. Qed.
Lemma zr_output_rc : forall c r1 r2, zr_output (zret_of_icall c r1) = zr_output (zret_of_icall c r2).
Proof. reflexivity. Qed.
Lemma zr_strm_zret : forall c r, zr_strm (zret_of_icall c r) = zstrm_of_icall c.
Proof. reflexivity. Qed.
Lemma izs_norm : forall pv S F M pv' S' a b oo oc (o : list Z) s z1 z2, pv' = pv -> S' = S ->
  izs_cells F M pv' a b (oo + ZIface.zlength o) (oc - ZIface.zlength o) s S' z1 z2 ->
  izs_cells F M pv a b (oo + zlength o) (oc - zlength o) s S z1 z2.
Proof. intros * -> -> H. exact H. Qed.
Lemma dt_norm : forall pv M pv' v, pv' = pv -> MemRel.cell DPImg.psegs M (pv' + 88) 4 v -> MemRel.cell DPImg.psegs M (pv + 88) 4 v.
Proof. intros * -> H. exact H. Qed.

(** F1 at hp <> 0, the NAME / COMMENT length tie: a hooked call's NAME / COMMENT exit has its header loop's length
    (pc-inflate's InflateHpTie.hm_exit_len), which M1's hlenq ties to J6U's header loop's *)
Lemma hltie_hp : forall flush ist sT zc hd hp {St} (hooks : zhooks St) (g g' : St) x,
  InflateIeqHW.IDISP_HL ivar_16 flush -> InflateCarDef.CAR ist -> InflateInvCall.zcall_ok zc ->
  zlength (zc_input zc) + 4 < 2 ^ 32 -> InflateIeq.SEQ ist sT -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 -> hp <> 0 ->
  Inflate.inflateStateCheck ist = false -> InflateHead.inflate_hm ivar_16 hooks ist zc flush hd g = Prog.MRet (x, g') ->
  InflateIeq.hlen_live (is_mode (fst (fst x))) = true ->
  is_length (fst (fst x)) = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
    (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall zc))) hp, hd))))).
Proof.
  intros flush ist sT zc hd hp St hooks g g' x IDH CARi ZC N4 SQ HL H0 HP0 Hc E HM.
  destruct (InflateHpTie.hm_exit_len ivar_16 hooks ist zc flush hd g x g' Hc E HM) as (stop & w & EL0 & EL & EM).
  rewrite InflateHmBridge.went_W1M in EL0.
  (* zlib 1.4 (                 ): hloop_model_j6u relates the exit records at SOME total_in tq (the lead's 1.4
     statement); the length clause does not look at it *)
  destruct (InflateIeqHW.hloop_model_j6u flush ist sT zc hd hp IDH CARi ZC N4 SQ HL H0 HP0)
    as (_ & _ & (tq & HW & _)).
  destruct HW as (_ & (_ & _ & (_ & HLQ & _))).
  rewrite EL0 in HLQ. cbn [fst snd] in HLQ.
  assert (ETS : forall w0 t0, w_s (InflateInvC.wpad (InflatePad.tin_set w0 t0)) = w_s (InflateInvC.wpad w0))
    by (intros [? ? ?] ?; reflexivity).
  rewrite ?(ETS w tq) in HLQ.
  rewrite EL. symmetry. apply HLQ. change (InflateIeqH.hlenM (is_mode (w_s w)) = true). rewrite <- EM. exact HM.
Qed.

Section ZiInflRH.
  Context {rc : runConstT}.

  (** the free stack across a denying hook entered at sp - 272: its rpres keeps [sp - 272, sp), wmono the rest (a
      lemma of its own so its lia calls see a small context) *)
  Lemma stk_after_hook : forall (m0 m1 m3 m4 : mem) LBc lo spv,
    stk psegs m0 lo spv -> AddrP.img_hi <= lo -> lo <= spv - 272 -> wmono psegs m0 m1 ->
    rpres LBc (spv - 272) hook_X m1 m3 -> stk psegs m3 lo (spv - 272) -> wmono psegs m3 m4 -> stk psegs m4 lo spv.
  Proof.
    intros m0 m1 m3 m4 LBc lo spv ST HI L1 WM1 RP3 ST3 WM4.
    assert (ST1 : stk psegs m1 lo spv) by (apply U2Kit.stk_wmono with (M := m0); [exact ST| lia| exact WM1]).
    pose proof ST1 as (L0 & L2 & STW1).
    assert (ST3h : stk psegs m3 (spv - 272) spv).
    { split; [lia|]. split; [lia|]. intros a Ha.
      destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
      assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
      destruct (RP3 a ltac:(lia) ltac:(left; lia) NXa) as (E3 & W3).
      split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
    apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
    exact (stk_merge psegs m3 lo (spv - 272) spv ST3 ST3h ltac:(lia)).
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).
    Variable hp : Z.

    (** the statement's implM goal at hp (inflate_stmtP's conclusion; ZiInflProofP.infl_goal at hp) *)
    Definition infl_goal_h : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).

    (** ZiInflProofP.infl_R_shape at hp: the model run keeps the ghost, the machine runs to ra, the post at every exit
        register file *)
    Lemma infl_R_shape_h : forall (x : (inflate_state * ZRet) * GzHeader.gz_header) (R' : bvmap 5 word) (m' : mem),
      InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
        (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (x, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
      OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                   (@OP.mkst (OP.mkFP FR fc) R' (ret_pc ra) m' (seg_rom psegs)) ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         let '(ir, hd') := x in let '(ist', zr) := ir in
         zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
           (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
              /\ srep_inf m' L' HA pv (zr_strm zr) ist'
              /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                               (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
              /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                     CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
              /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
              /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hd')
              /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
           (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
      infl_goal_h.
    Proof.
      intros x R' m' RUN MS' POST. unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
      apply implM_prefix'.
      eapply (evt_of_msteps_mkR psegs _ _ FR _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact MS'|].
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      destruct x as [[ist' zr] hd']. exact (POST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER).
    Qed.

  Section RPostH.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte) (hb : InflHdSp.hbufs).
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis HP0 : hp <> 0.
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W hp.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].
    (* the header (inflate_stmtP's hrep at hp,             's H2) and the buffer pointers J6U's hrep6 files *)
    Hypothesis HR : ZtHrepP.hrep m HA (is_head ist) hd.
    Hypothesis HAH : HA (is_head ist) = Some hp.
    Hypothesis PX : ZtRepP.obuf_ptr HA (ZtRepP.hkey (is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdSp.hb_x hb).
    Hypothesis PN : ZtRepP.obuf_ptr HA (ZtRepP.hkey (is_head ist) 2) (GzHeader.gzh_name hd) (InflHdSp.hb_n hb).
    Hypothesis PC : ZtRepP.obuf_ptr HA (ZtRepP.hkey (is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdSp.hb_c hb).
    Hypothesis HH2 : forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) ->
      rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
      /\ (fst r + snd r <= AddrP.img_lo \/ AddrP.img_hi <= fst r) /\ fst r + snd r <= ab.

    Ltac open_pre := pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

  Section Narrow.
    (* the call's exit record (J6U's hd'):                     F3 narrows J6U's header frame to it (          ); a
       named premise of the case until F3 lands *)
    Variable hdx : GzHeader.gz_header.
    Hypothesis HREL : ZiHdKept.hrel hd hdx.
    Hypothesis HSH : ZiHdKept.hshort hdx.

    #[local] Abbreviation LH := (U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdx)).

    (** J6U's write list at hp = 0, as the post reads it *)
    Definition wl0 (nout : Z) : list (Z * Z) :=
      [(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
      ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))]).

    (** each header write of the narrowed frame is one of the header's ranges, at the entry record and the exit one
        (a buffer the exit record still has kept its length: hrel with hshort) *)
    Lemma hregs_in : forall iv, In iv LH ->
      exists r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) /\ In r (ZtRepP.head_ranges HA (is_head ist, hdx))
                /\ iv = (fst r, fst r + snd r) /\ 0 <= snd r.
    Proof.
      intros iv Hiv. unfold U2Kit.fm_ivs, ICall6hp.hregs6 in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as ((w & n) & <- & Hin). cbn [fst snd].
      pose proof HR as (_ & (s & HS & GC) & OX & ON & OCm). rewrite HAH in HS. injection HS as <-.
      destruct GC as (S0 & S8 & S256 & _).
      pose proof (ZiHdKept.hrel_short hd hdx HREL HSH) as (KX & KN & KC & _).
      destruct Hin as [E|Hin].
      { injection E as <- <-. exists (hp, Z.of_N GzHeader.SIZEOF_gz_header).
        split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. rewrite unsigned_lit by lia. split; [reflexivity| lia]. }
      apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| apply in_app_or in Hin; destruct Hin as [Hin|Hin]].
      - revert Hin. destruct (GzHeader.gzh_extra hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KX. try rewrite El' in KX. destruct KX as (l & El & EL).
        assert (PX' : HA (ZtRepP.hkey (is_head ist) 1) = Some (InflHdSp.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepP.obuf_cells0 in OX. rewrite El in OX. destruct OX as (p & Hp & _ & P0 & PB & _).
        rewrite PX' in Hp. injection Hp as <-.
        exists (InflHdSp.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El', PX', EL; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. rewrite unsigned_lit by lia. unfold ZIface.zlength. rewrite EL. split; [reflexivity| lia].
      - revert Hin. destruct (GzHeader.gzh_name hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KN. try rewrite El' in KN. destruct KN as (l & El & EL).
        assert (PN' : HA (ZtRepP.hkey (is_head ist) 2) = Some (InflHdSp.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepP.obuf_cells0 in ON. rewrite El in ON. destruct ON as (p & Hp & _ & P0 & PB & _).
        rewrite PN' in Hp. injection Hp as <-.
        exists (InflHdSp.hb_n hb, Z.of_nat (length l)).
        split; [| split; [| cbn [fst snd]; rewrite unsigned_lit by lia; unfold ZIface.zlength; rewrite EL; split; [reflexivity| lia]]].
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
          unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
          unfold ZtRepP.obuf_range. rewrite El', PN', EL. left. reflexivity.
      - revert Hin. destruct (GzHeader.gzh_comment hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KC. try rewrite El' in KC. destruct KC as (l & El & EL).
        assert (PC' : HA (ZtRepP.hkey (is_head ist) 3) = Some (InflHdSp.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepP.obuf_cells0 in OCm. rewrite El in OCm. destruct OCm as (p & Hp & _ & P0 & PB & _).
        rewrite PC' in Hp. injection Hp as <-.
        exists (InflHdSp.hb_c hb, Z.of_nat (length l)).
        split; [| split; [| cbn [fst snd]; rewrite unsigned_lit by lia; unfold ZIface.zlength; rewrite EL; split; [reflexivity| lia]]].
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
          unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity.
        + unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
          unfold ZtRepP.obuf_range. rewrite El', PC', EL. left. reflexivity.
    Qed.

    (** a client range of the caller is a write the heap allows (ZiInflProofP.rcr_write_ok at the range's end) *)
    Lemma rcr_write_ok_h : forall LB' A n, rclient_range LB' (bv_unsigned sp) A n -> 0 <= n -> ATOP <= bv_unsigned sp ->
      rclient_write_ok LB' (A, A + n).
    Proof.
      intros LB' A n [H|[H|(b & Hb & H1 & H2)]] Hn AT; unfold rclient_write_ok; cbn [fst snd].
      - left. lia.
      - right; left. destruct H as (H1 & H2 & H3 & _ & H5 & H6). repeat split; lia.
      - right; right. exists b. split; [exact Hb| lia].
    Qed.

    (** the facts of each header write the post reads: an allowed heap write, inside the exit record's hfp, off the
        image, below ab *)
    Lemma hregs_facts : forall iv, In iv LH ->
      rclient_write_ok (LB ++ LBL) iv /\ (forall a, fst iv <= a < snd iv -> ZtHrepP.hfp HA (is_head ist) hdx a)
      /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) /\ snd iv <= ab /\ fst iv <= snd iv.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHP ()) [] "#%WRp%1p%2p%3p%4p%5p%6p'2g0000g000PS10Q10O2S11g000nS12Q11f0g001Eg002Np,2hpp,2hbp,3hdxO3O1S13O3S14g003[f1f0O2g005IS15Q11Q!sr$5cS16Q!su,6>S17p,2HAg007TS18Q10g0084S19g009MS1:p,3istO1p,2hdO4O2S1;O3S1<Q!sr,Q!sm&Q!sh$Q19Q!s^/!tq$!s_$=O3S1>Q16g00:fS1?Q11f2!s\'0g00;@S1@!s4%f0O3S1Ag00;]S1BQ!s1$<:S1C!sF/DO2S1EO4S1FO3g00<WS1Gg00=3S1HQ!sE%IO2O2O2i201rpB0120O2Q!v6'!u=$!uC%>!s+$!tc$3Q1FO3Q!sa'!s\%!u/%=QS1Jp,2rcg00>lg00?IS1Kp,2LBp,3LBLO3S1Lf3O3!sv$0!s+$GQ!uN+4O3S1M!wh&@WS1Nf0Q!uL+!sD$OO2!sD$A3!vv&!vm2f1O4S1PpB1000i211apB1121!tp%BBS1Q!tA$!s{'!y2$Rg00B\S1Sg00C:S1TQ!s%Og00C_S1UO1O1S1VO1S1WO1S1XO1S1YO1S1Z!sA%[O1!s$,S1\!s/']O2!tb$S!t<JDDS1^!s4$^Q!s/,!tN&_!t3/!s$9S1`!w:,!uw$aO2O2!wT'Rp,2ab!tb&aQ1R!xX%O2O2f0!y-<5!y-1!{j,1Q1;!x_&!s6'=!s6&!s_$6!{L+!tc,1O3S1bQ1BQ1b!wr,!s<$cO2O4O3!tk$HQ!s5$!t='!z:%Q1Lf7!yx;8O3S1df!{M$!ys0!s?$e!sq%!yT&!yO+Q!yJ27O3S1fQ!w~+!vl-!sA$g!vl/f!vl/gQ1f!vl12!|b&!vA04!vA29!vA-M!v4$MQ!{p$!v#-O!w>35!sk2:!w-65O3S1h!sx$h!uV,!s<$i!t,1i!w+6;!w+;<O3S1j!w+6!s?$k!w+I;O3S1l!w+8!sA$m!w+/l!w+/mQ1l!w+67!v/2=!v/-d!uz$dQ!xq$!um-e!t3+!sY$>!vb69O3S1n!sf$n!u4,!s<$o!ss1o!v`4?!v`;@O3S1p!v`6!s?$q!v`I?O3S1r!v`8!sA$sO2S1t!vc,r!vc/sQ1r!vc1!ux$@!ux-m!uk$!w4&4O3g00DiQ11!sI-j!sI$jQ!xc$4S1u!sE$4!v0'!tx'>O3S1v!v=42!v=3a!v0-R!u{I2O3S1w!u{8!sA$x!y]/w!ux/xQ1w!ux,!#9H&23Hiv!t<$2i232ivpB0123!yz%Q1uQ13!x`,!tS'=O3O2p,3HH2f>f:!t?$g00EGS1yp,2LBg00F_S1zg00GIQ1ZO1S1{p,2spO2S1|!u&,!vH$}Q1vO4!sj%GgS1~g00HiS20p,1mQ!sE,!v&'B!s:&2S21!v$0}!us%GQ21!up&O!#3L+!th%Q1|!x{&!sx%~Q!t5'!s;-!t5+!yL%S22!t5&t!t,&2!t,-!xS1!yC-p!si$pQ1qO2S23!|I%!|+7AO3S24!xz-BQ24!w4,!sE$5!t;'!y7:23!v$0p!xu-23!xu/pQ23O!{o0!v7,24Q25!v74!tu'BO3S26!tf,!s6$7!vQ226Q27O2S28!t^/26!w`+8!vY3!t75CO3S29!t7,!s6$:!t739Q2:O2S2;!t709!t7+;!t7+!wh<!t?'DO3S2<!s|$<!tE,DO3O2S2=!x#=EO3S2>!x#1>!sg,!sE$?!x#C=!u60<!x#/=!x#-2<Q2=!x#1!vX+2>Q2?!zz3!ts'FO3S2@!td,F!uM%A!tE0@!vU+A!vU1!su4GO3S2B!su,G!su%C!su0B!su+C!u9+!wJBHO3S2D!va$D!t+,H!t+%E!wJ=IO3S2F!wJ1F!sg,I!sg%G!wJAE!u40D!wJ/E!wJ/DQ2E!wJ1!sf%G!sf0F!ut'!vV/JO3!td,J!#6?$!t#$p,3PREg00J1!v=$p,1dp,2st!#K/,p,1mp,4errvp,2rap,2spp,2tpp,2fcp,2lo!su%=!#6E$K!w1%!sn$Q1!sf$O4S2H!sD%LZg00Mkg00O7S2Ig00P@S2Jg00QAS2Kp,1dO4S2L!#LT%2S2M!s_%RDQ2JQ2KQ20g00SUg00Tb!tk%1dO7S2N!sN%Um!zY&g00W3S2Og00XAS2Pg00XaS2Qg00Yf!uH&O1g00ZkS2RQ2QO1O3O4S2S!so%[K!v2'm!uV%3S2T!sA%\\!t2&O2S2U!s:%]`!s:&!v0$Q1|O4S2V!x9%g00^bS2W!sw$O1!sH$O2S2X!yh'B!s9$g00_hO2Q1|O2S2Y!sC'|!wt&S2Z!s9%!s6$g00a?S2[!#L[&!#K{$2\!s6$^!s%-!sB'!#Kz'2]O2S2^O2S2_!sw$?!#Rv$a\S2`Q1|!sh$XO1S2aO2S2bQ1!|/$c!sR%g00b<Q1{!u=$tpg00b_Q1{g00cEO2O3S2d!s{+Q2`Q1zQ1{!yP$O2S2eQ2\O2S2f!s{&g!v[%dQS2h!yf$O!|&%!up%Hg00eQQ2I!xi%!y3'i!}#$Q2iQ2[Q!uh&YO1S2jO2S2kO2O2S2l!sk/f^!sk4!x&$n!sK$N!}p$mg00gkO2!s{-!ve/!v~&o!vc'pO2S2qO2S2r!u:%iB!#3^&!tF&f0O2S2s!~z&SQ1[O1O2O2i241bpB0124g00ic!ti2O3S2tg00jlQ2LQ!tv%uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2!yJ$}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38!t}$!#5t>MO3S39Q1BQ3!#;_,MO!sy$:!#5t<NO3S3;!#5t/3;!sg,NO!#>J%!#5q;3:!#51-39!#5q,3:!#5q,39Q3:!#5q/2HQ!uO%2MQ37!uXDQO3S3<!to$!#<r,Q!uX%!#<r=RO3S3!#<r03!#<r,R!uXE!#<o/3!#<o-3!#<o-3<Q3!#<o0!uO+2NQ36!uXDUO3S3?!to$?!to,U!uX%@!uX=VO3S3A!uX1A!sg,V!uXE@!uX0?!uX/@!uX/?Q3@!uX1!uO'2SQ35!uXDYO3S3B!to$!#>`,Y!uX%C!uX=ZO3S3D!uX1!#>C,Z!uXE!#?e/3B!uX/C!uX/BQ3C!uX1!uO'2TQ34!uXD]O3S3E!to$E!to,]!uX%F!uX=^O3S3G!uX1!#O<,^!uXEF!uX0E!uX/F!uX/EQ3F!uX1!uO'2UQ33!uXDaO3S3H!to$!#OX,a!uX%I!uX=bO3S3J!uX1J!sg,b!uXEI!uX0H!uX/I!uX/HQ3I!uX1!uO'2VQ3!#E@DeO3S3K!to$K!to,e!uX%L!uX=fO3S3M!uX1M!sg,f!uXEL!uX0K!uX/L!uX/KQ3L!uX1!uO'2XQ31!uXDiO3S3N!to$N!to,i!uX%O!uX=jO3S3P!uX1P!sg,j!uXEO!uX0N!uX/O!uX/NQ3O!uX1!uO'2YQ30!uXDmO3S3Q!to$Q!to,m!uX%R!uX=nO3S3S!uX1S!sg,n!uXER!uX0Q!uX/!#h8-3QQ3!#h80!uO+2ZQ2~!uXDqO3S3T!to$T!to,q!uX%U!uX=rO3S3V!uX1V!sg,r!uXEU!uX0T!uX/U!uX/TQ3U!uX1!uO'2_Q2}!uXDuO3S3W!to$W!to,u!uX%X!uX=vO3S3Y!uX1Y!sg,v!uXEX!uX0W!uX/X!uX/WQ3X!uX1!uO'2cQ2|!uXDyO3S3Z!to$Z!to,y!uX%[!uX=zO3S3\!uX1\!sg,z!uXE[!uX0Z!uX/[!uX/ZQ3[!uX1!uO'2dQ2{!uXD}O3S3]!to$]!to,}!uX%^!uX=~O3S3_!uX1_!sg,~!uXE^!uX0]!uX/^!uX/]Q3^!uX1!uO'2gQ2z!uXCp+01BO3S3`!tr$`!tr+!s?&O2S3a!u^<p+01CO3S3b!ua1b!sm0C!udEa!ud0`!ud/a!ud/`Q3a!ud1!u['!#OA+2y!ukGFO3S3c!t|$c!t|0!#\-$3d!uk@GO3S3e!uk1e!sm0G!ukEd!uk0c!uk/d!uk/cQ3d!uk1!ub22lQ2x!ukGJO3S3f!t|$f!t|0J!uk%g!uk@KO3S3h!uk1h!sm0K!ukEg!uk0f!uk/g!uk/fQ3g!uk1!u['2nQ2w!udGNO3S3i!tu$i!tu0N!ud%j!ud@OO3S3k!ud1k!sm0O!udEj!ud0i!ud/j!ud/iQ3j!ud1!u['2rQ2v!udGRO3S3l!tu$l!tu0R!ud%m!ud@SO3S3n!ud1n!sm0S!udEm!ud0l!ud/m!ud/lQ3m!ud1!u['2tQ2u!udGVO3S3o!tu$o!tu0V!ud%p!ud@WO3S3q!ud1q!sm0W!udEp!ud0o!ud/p!ud/oQ3p!ud1tQ2ug00l7S3r!u`DYO3S3s!tq$s!tq0!s?$tO2S3u!uc@ZO3S3v!uc1v!sp0!sH$wO2S3xO2O2S3y!ul2S3z!uo-u!uo0s!sY%{!ur'u!ur&S3|!s6$sQ3uO2S3}O2S3~O2S4!$2O$lRQ1L!sE$t!t#&1|!st$!s4$!u<%!$01G!#b_&TQ!$/tDS41!t2&!t{&Q1`!s4&!uR&g00nFS42!uW&Bg00oS!tX7!tC$!#`9&!s$-2S43!v4&!vR02O!sy'Q2O!sw$V!sT%4!sT6g010_S45!sY+45!sY$WO1S46O2S47!s\+!sY,21S48!sY,8Q!sQ%9!sQ&!s$,Q15Q1K!s%$!$,V$Kf0p,2LBO3S4:!v;%g013AS4;f0O1Q3v!{3&x!t$$!s;$g014RS4<f0!u>%!#\'%!#bS$!t4%y!{<$|Q3vQ3wO4p+01G!xX'vO2g015cS4>!s9&!zs/[O3S4?!x{/41Q!s7%6!uV'?!{'0[!~W$4@!x@24@Q!x;'43!sh$!sD2!w^'44!sD7!wI'47!sD+!sA+!w1&49!sA&!s$,S4A!w%7Q1LO3S4B!uH'!vz%!um/\O3S4C!x1,C!uY0!sD$DO2S4EQ!w5%S4F!w8/f0O3i251H!s9$5!t,%!v_-3!$';&!x8%!{a1x!vG/3v!v%13x!vG/!sD6!vG-!sD'!sA+!vG,!sA%O!zG9!z8'!v7'!x]%!w2%!ys6QQ!w+24:Q!v,/!z=,4CQ4DO4f0!ya-C!v$+4E!yI3E!yI0C!ub14E!yI0!sD5!yI/C!v$-4E!yI0C!v$1g016=S4!|,'!y'/]O3S4HO!{r2HO!{r/H!y?0!#`?$4I!uO3I!uO0H!u12I!uO0!sD5!uO/H!uO/I!uO0H!uO1S4J!wl1!{e>^O3S4KO!{e+K!uL0!sD$LO2!{b+M!x[,S4NO2Q4>Q4JQ4Nf0O3O3!{k/!y}?H!u2&I!y}4!yu4!t@+!ys-KQ4L!ys%!t,8!uV/`O3S4!#8V+4O!uV0`O3!uS+!wA&2Q1Kf1!#7A%!s~,1!s~2aO3S4P!s~,P!s~0a!s~$!#7^$1O1Q4<f1!#s+$O!|3-!sv/bO3!sh0bO3!uX%!t^$3!t^44!t^2dO3S4Q!t^,Q!st0d!t^-4!t^%4!t^,!sz'5!sz2eO3S4R!sz,R!sz0e!sz-5!sz%5!sz%!uX9f!uX2f!uX'!tJ$7!tJ2g!t+%!$%$/p+01h!sl2h!tT-8!tT%8!tT&!~88iO3S4SO!~82SO!~8/S!t00!#ck$4T!~83T!~80SO!}r1T!~80!sD5!~8/!sD&!sA+!~8-!sA$!s$,S4U!~8LjO3S4V!x+,V!uL0j!{`0!|p%S4WO2S4X!vZ%4UQ4Xg016WS4YQ1KQ4Wf9Q3r!zQ&9Q1L!zO/9O!vf'!u;$!wX%!s;$<f9!z&'g0171Q!$Qh/f9Q4>!sz'!{M+!s5'!$R2$f5O3O5g017OS4ZQ1|Q2aO2S4[!uR$HQ1|!u]&H!s?$!s1'bO2S4\!#G|'000S4]g018@S4^Q2\Q2jO2S4_Q1N!sV$\O2S4`!sd'jO2!s?'k!$@+&S4a!s/'b!sN'!s\$cg018hS4dg019DS4e!t,%f1O3pB0000i262Ha!w-$6S4fQ4cQ4d!si'!t-+pB1!sF$gQ!to&]O2S4hQ!td,]!td,^!td,i!s/'j!t#&!tO&]!tO,!tI'k!tI1^!tI3l!tI'pO2S4m!tI-p!tI,q!tI,n!s/'o!tI1p!tI5p!tI1q!tI3qQ4ZQ!$+z&4r!sN'eO2Q4c!s4'fO2S4s!xC1tg019hS4u!sd,vg01:IS4w!$-1&\!$,q$4xO1!s9'eQ1Bg01:bS4yQ2\g01;?S4z!sk,{O2!t?$O3!t8'|g01;\S4}!sK,~!vA$6Q4sQ1NQ2f!s=$!v>+50g01<CS51!sX+5!ve$!t_%!~s%!s4$2f!zx%!$/k$!sh-3g01<jS54!sh,5Q4x!u<&4{!uO$!sS'6g01=PS57!sS,8!sS,2fQ2e!sS,9!sd$!s=$10Q4u!|h+5:Q!vX,a!vX%5;!vX+1|!~>$yQ2aQ4z!s\,<O2!}+$!t0,=Q4}!sF,>!yV'!s4$?!vT$\!uu$b!s:$!uj,@Q51!s^,A!sJ$a!vO0a!t8$!vO$b!vO2BQ54!sc,CQ5;!u-&5<!vJ0DQ57!sN,E!sN,2bQ1|!sN,F!s_$!s=%0f5g01>6S5Gg01>PS5Hg01?6S5I!uP'O2Q5?eO1S5JQ16Q!$2I&!sA%S5Kf=Q5GQ5HQ!sY&!yE$Q4`eS5LO1S5M!#:%&Hf8!}%$f8!sK&S5NfBQ!sL%OQ4nfE!s3&PQ4ifH!s3&QQ4a!#87$!s%&2Rg01?WS5RO1g01@CS5SQ!s3'cS5T!v:$TQ10g01AAS5UQ10f4O2f2g01A_S5VQ10O1O4f1Q!sC%3O2S5WO4g01B=S5X!sF$g01B[S5Yg01C?S5Z!s;'CjS5[g01DIS5\Q5\g01DiS5]g01EIS5^Q!sQ&Q5[Q!sG$Q!sB%mS5_!tc%FXS5`!s1%G;S5!uU%!$:`%2S5bQ!s9&^!s9+cO3g01G^S5dQ!sa$!sI'UO2S5e!s4'VO2O3!u=$HES5fO7S5gg01HeS5hQ5\O1Q5Y!tm7Q!u+9Q!u#$Q5eQ5dQ5bO4Q!sz%iQ!su&g01IGS5j!sc9iQ5gO7O8O8g01Ik!sK,]O2S5kg01JMf0f2Q!z;$K?S5lg01K_S5mO2Q1?Q!s6$L?f0f!zD$mO3dg01Lk!ub$Hf!$@X$5ni274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#>r$;i2<4__x!#Ip$<i2=4__x4!s4$=!zC01GQ1Bf1f!{,$oQ1Bf!y\$!}y$!s='p!{`%f2!yv%q!s[&3f4O2Q1Bf2f!$Q'%!#8M-pB112:!s+$;!s+$<!s+$=f0Q4<fUO1!#A--2EO3!#A\-!s6$4;fUO1fLfMO6i2>7__arith!us$>i2?7__sat23!s7$?i2@!s7&1!s7$@i2A!s7%19!s7$Ai2B2H0!s2$Bi2C2H7!s2$Ci2D2r!s[%Di2E2q!sJ%Ei2F3H1!s3%Fi2G2H!so%Gi2H2H8!s2$H!si'I2H6!s2$Ii2J2r!s\%Ji2K1q!s1$Ki2L2H5!s2$Li2M2H4!s2$Mi2N2H!u:%N!tj%!s+$5i2O!u5&!tu%Oi2P!s7&!tI%P!s+$Ai2Q!un&!tB%Q!s+$@i2R!s=&2!s7$R!s+$?i2S!s=&!tM%SO4O4O3O3i2T2H!yS%Ti2U2H!ym%U!$s?$n20010!s#$12!s/&!sF$Bi2V2H!$AV$V!sRC!#FM$!sL%i2W1x!sQ112W!sQ+f0O1n21!sD'211000!s'$!sF/!s8%!sF2+01KQ4[Q4]Q4_Q4bQ4fQ4gQ4hQ4jQ4kQ4lQ4mQ4oQ4pQ4qQ4rQ4tQ4vQ4|Q4~Q50Q52Q53Q55Q56Q58Q!#<}15:Q5=Q5>Q5@Q5AQ5BQ5CQ5DQ5EQ!#:00Q5JQ5KQ5MQ5NQ5OQ4nQ5PQ4iQ!#8X12PQ5Rg01MJg01N6S5r!#6P$N_S5s!s1%OHS5tQ5tg01OgS5u!#e5$Q!sP$Q!sK$Q5tQ!s>$2!s6'uO2O3O3g01PFO2Q2RQ5RO1O3Q!#9[%!#9P$!#9-%!~E$vf!s;+!#9O$f3Q5WO4O4Q!#9@%!#6tX!#85,2oO2S5wg01Q2S5x!ux$SQ1\O1S5yO2O3!#7G/Q!#8;ew!sr4iO8O8Q5kQ5n!{i$!|m%!|b%9!#6J$!#6B$!#6:$Q!#6%12Q5yO2f1!#5x&3O2Q5q!#5P@f0!$Pu&Q!$Pe'fufyO!~n%>!}R%!}o%!~4%!s+$!~h%L!s+$D!s+$E!s+$!#3{%!s+$I!sJ-M!s+$J!s+$K!s+$!#3X$T!s+$U!sz-!tF%O!s+$!#3N%!s+$!#3C%!s+$!#38%!s+$SO6Q3rQ3zQ4!v%$3yQ4Y!${t,>!#AR&Af2!#AR$2Q1E!#Q{,!}M$[!#Q]&1!s4%!$nU'GQ4?!vp%Nf1Q4@!s]$+01S!}~~!}~u!|p%!|n3!|d$WO4S5z!|UD!#?f<!{P@bg01QU!|w'eQ5cO3!{]&O7S5{!{b,{!{`Z6Q1Gf0!wi,1B!#@Z$!#>g$6Q5p!xb&B!{x%!#>K/!{s4!#>8/7O3fM!#>:/7O3fLO!#:>$!|%~!|%l4O!#B7$6!s+$1!|7${Q3~!z{~!z{q!zx?!#K%&S5|!z}Bg01R<!#8m[eQ5bO3S5}Q5dQ!#8h%]O2!#7d'!si@!sU%`O2!sc$e!{b-~!{b,~!{bI!{Y'Q!#8>%!{\$S60!#~%,f0O!#aP+5o!s@/1!{`9!{Z25O3S6!#aM/!s9%2p!#we$!td$!{a~!{ak!{Q$|Q3}!#7N~!#7N~!s-$z!#@m`!zp%c!#Pc&63!z1+63!#?O[6!#P9$!yv$f3!#6K>p,2abQ61Q!yT%Z!#67~!#67p!#5v~!#5v~Q!#5aC!#4]GH!#4]%!#Fl4!#FUE}!#5:&!#5&OG!#Vl$!#F8$Q5o!#4Y9!yc+g!#49~!#49pO4!s$%i2X3IDS!un$Xi2Y3CFG!s3$Y!#QT11!#QT15i2Z3AN!#RU$Z!sSE[3AN!s3%[!sS+1!sS;\3SC!$,a$\!sSE]3FRM!s3$]!sSE^3RAE!s3$^!sSE_2TP!s2$_!sRE`4SP1!#@a$`!sTEa2A!#U5$a!sREb4SP!sT&b!sTEc4LOS!u+%c!sTEd3ATL!s3$d!sSEe2ST!s2$e!sREf2MI!s2$f!sREg3AUX!s3$g!sSEh3ERR!s3$h!sSEi8ALLOCINJ!s8$i!sXEj3LB!t,%j!sSEk2H!w0%k!sR?!#]4$l3R!x3&li2m2RO!s2$m!s_'1!|G<n2_!{q%n!t_Eo2RC!s2$o!t_B!$cq<}Q21O4S6!$C_:!sQ-sQ22O4S65O3f!$Ck+!#C>%Q65!$FH$!$FF;!sP,4O3S66!$Cc-!t<+!sB%7O!$'h+66!$Fb,67Q66O!$#?'ei2p2R!v,%p!s+$2fAf0f@O7!vA%!v5+!w5<q3Hr'!s3$q!sSEr2H!%R-$r!sRC!s+$0!w\7!#`U$i2s1e!wa$s!u-%!s+$3o").
Qed.

    (** J6U's frame_mod at hp <> 0 as the post's write list: wl0, then the header's writes *)
    Lemma infl_fm_Rh : forall (m' : mem) (nout : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m'
        (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdx) ->
      0 < pv -> pv + 112 <= 2^64 -> 0 < outp -> 0 <= nout -> outp + nout < 2^64 ->
      munch (wl0 nout ++ LH) m m' /\ wmono psegs m m' /\ StoreOk.mem_grows m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHP ()) [] "#'/[p%1p%2p%3p%4p%5p%6p%7p'2p'3g00b<S10g00GIS11g00C:S12Q!s%1g00C_S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g01R`S1;Q10Q11Q15O1!s^%<pB1000g000PS1=g01SBp,1mf1g00>lS1>g0000S1?Q1:Q1=O2S1@g00XAS1AQ!s1$7TS1B!sD%g00b_S1CQ19g01TFS1Dg00F_S1EQ19p,2spO2S1Fg00B\S1G!uI5DDS1H!s4$HQ!uR'IO1S1J!u$%!u-'KO2S1LO2S1MQ1KO4S1NQ!t_$Q!tZ'Q!tU$p,2pvO2S1OQ!t=3H!t2/P!t#'QO1S1RO1S1SO4S1T!s|:4out!uB$Uf0O4g01Tcg01Ukg01W8!tC$p,1Sp,1WO3S1Vg00a?S1W!tS'!tD&Xg01XES1Yp,2sTO1O2S1ZO2O1S1[O3O3O3g002Np,2hpp,2hbp,3hdxO3S1\!sD&@WS1]g00=3S1^!ud&g00<WS1_g00;]S1`!s=$Q1SO2S1aQ1WQ1X!tW$!y7$bO2S1cO2Q1]Q1^!uP+Q1_Q1^f4!s?&`!s?&f5O2Q1cO2p,3PREg00J1p,2rcp,1dp,2stp,2LBp,3LBLp,1mp,4errvp,2ra!xo$p,2tpp,2fcp,2lop,2abO=g005cS1dg00KJ!sw&2stQ!z>$?I!s{-O3p,1mO4S1eQ!sV$LZg00Mkg00O7S1fg00P@S1gg00QAS1hp,1dO4S1i!se&2S1j!s_%RDQ1gQ1hg00HiS1kg00SUg00Tb!u/%1dO7S1l!sS%UmQ1kp,1mg00W3Q1Ag00XaS!s6$Yf!u\&O1g00ZkS1nQ1mO1O3O4S1o!sg%[K!vF'm!uj%3S1p!sA%\\!t&&O2S1q!s:%]`!s:&!vD$Q1FO4S1rQ1dQ!xF$^bS1s!sw$O1!sH$O2S1t!sE%!wt$2log00_hO2Q1FO2S1u!sC'F!tM%2S1v!s9%!s6$!y,-H!s%-!zj,w!s,%xO1S1yO1S1zO2S1{O2S1|!u%%:fS1}!~d%a\S1~Q1F!sv$6O1S20O2S21Q1^O3S22!tG$}Q1:!x|$!|c%g00cEO2O3S23!sF'=Q1~Q!#3C&raO2S24Q1XO2S25!sr&6!tK%dQS27!ym$O1!sd$!uc%^g00eQQ1f!xY%!x{&28!{=%28!um-7O1S29O2S2:O2O2S2;!sk/f^!sk4<O2S2=!sK$]Q1`Q2<g00gkO2!vj4PO1S2>O1S2?O1S2@O2S2AO2S2B!u3%iB!ua$=!t?+f!vM$CQ1]f0!#4g,8!wJ$2DO1O2O2i201bpB0120g00ic!to2O3S2Eg00jlQ1iQ!t|%FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2X!u@$1Y_S2YQ1>Q1?!uI%O2S2Zg01ZcS2[f8!|0$1ES2\Q1\O1S2]!~-%f9O3!sh%\LS2^!{b&f9O3g01]PS2_!s6&2O2O2f0Q1eQ!tB$Q1jQ2WQ1dQ!tF%2ZQ2[f<O1Q!t%+=!t%$Q!s|,=O3Q!sw&=!sw,!sn'1lQ2V!sw3@!sw/A!sw3A!sw,A!sw,!sn'1oQ2U!sw3D!sw/E!sw3E!sw,E!sw,!sn'1pQ2T!sw3H!sw/I!sw3I!sw,I!sw,!sn'1qQ2S!sw3L!sw/M!sw3M!sw,M!sw,!sn'1rQ2R!sw3P!sw/Q!sw3Q!sw,Q!sw,!sn'1tQ2Q!sw3T!sw/U!sw3U!sw,U!sw,!sn'1uQ2P!sw3X!sw/Y!sw3Y!sw,Y!sw,!sn'1vQ2O!sw3\!sw/]!sw3]!sw,]!sw,!sn'1|Q2N!sw3`!sw/a!sw3a!sw,a!sw,!sn+2Q2M!sw3d!sw/e!sw3e!sw,e!sw+!sn,3Q2L!sw3h!sw/i!sw3i!sw,i!sw,!sn+6Q2K!sw3l!sw/m!sw3m!sw,m!sw,!sn+!#8a'2J!s~3p!s~/q!s~3q!s~,q!s~,!su3;Q2I!s~3t!s~/u!s~3u!s~,u!s~,!sn+=Q2H!sw3x!sw/y!sw3y!sw,y!sw,!sn+BQ2G!sw3|!sw/}!sw3}!sw,}!sw,!sn+EQ2F!sw2p+01A!sz-p+01B!s}2!s:'!t$%!s4%!t'+EQ2Fp,3SAtg01^Vp,1mg01_hQ!#C<,2`p,2HA!#H&&zp,2sT!#H3&p,2hpO9!#98$a6!#;y,H!#Ib,2!#@g,R!#Jn-!s$,!#JD3!si+!s5/Q!sc9O1!uR$!#It,zO6S2a!te%bA!u7$g009M!#If%!u,%3S2b!sI%c!#GY%1Sg01d\!sp'WO2g01eg!ui&2hpO2O4S2c!s\%gB!s\'!s}%3S2d!s@%:IS2e!#B#$p,1W!#Ah%fO1S2gg01hQ!wc',!#Ka%3O1g01OHS2hg01OgS2i!s8$iUQ1=g01jhS2j!#Ks+2kg01lCQ1=Q!s=-O7!#Pc$S2!#Gb$1mVS2m!sE&!s8%ngg020;Q!xC$!x5,O5S2n!sH$21F!vj&!xS0pvO5S2!#Gx$22S!#N#/!t/%4S2pg023c!t#13S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!{D6F!{D2G!{D6G!{D0G!{D,aQ!sz&bQ2x!t'6J!t'2K!t'6K!t'0K!t',!sz+cQ2w!t'6N!t'2O!t'6O!t'0O!t',!sz+dQ2v!t'6R!t'2S!t'6S!t'0S!t',!sz+lQ2u!t'6V!t'2W!t'6W!t'0W!t',!sz+!z6+2t!t26Z!t22[!t26[!t20[!t2,!t%3nQ2s!t26^!t22_!t26_!t20_!t2,!sz+oQ2r!t'6b!t'2c!t'6c!t'0c!t',!sz+pQ2q!t'6f!t'2g!t'6g!t'0g!t',!sz'!#O,&p,1SQ1GQ15O1S2zO2S2{!#4?%|Q!#No%!#W$$1SO2S2}g00BBS2~!#R0&1Sg0251O2S30!#7M6!s%'2D!#78-S3!s/+2!#W|%!sa=!s%0!#9#'JO1!s$AS33!u+%O2S34O2S35!uE$_Q30Q1{O2S3!#Q\$26?Q2f!v1$;g026XS37O1g027e!yb&g01HeS38Q37O1O3S39O2S3:!w=$g!vE'_Q1^Q!#[{-3;!s;$!s8'!uY$x!s@%<O2S3=!wO,2kQ1ZO3S3>!w;2WO2S3?Q!w6-WQ2kO2S3@Q!vY'!u^$!sO$AO2S3BO2S3C!s?$@!u^&DO2S3EO2S3FO2S3G!#8X%3!#?s$~!tS%g029DS3I!t}+^O3S3J!u['!tv$!sD,2kO3O!tO$dQ2eQ3JO1S3K!v#%g02:^S3L!sR'!s\+!t~$g02<8S3M!sD6O2!th%Q3KQ1]Q!sJ8!tX'!t+,!sL'O3!sd%!s+%!xf%NO2S3OO2S3PO2S3QO2S3R!|c6j!|c2k!|c6k!|c0k!|c,|Q!sz%35Q3Q!t'6n!t'2o!t'6o!t'0o!t'+!zs%2}Q34!t'822!t'123!t'5!s:$!t'+2!w~$!w1'f0!t'036Q3P!t466!t427!t467!t407!u9,!sz'3:Q3O!t'6:!t'2;!t'6;!t'0;!t',!}<%fQ39!{<'SQ39Q2f!s5'T!tC9>!tC2?!tC6?!tC0?!vV23SQ!t'+3HQ3N!t46B!t42C!t46C!t40C!uQ,HQ3Ng02=R!#b1%!#5~N!s%DH!s%:!sA>!s%$2?!#6wB!s$YS3UQ!#dk'O2g02>[!v2'GQ1>Q1@!#ld&!#mk'!#lv4Up+02FO4Q!#kq&Q1\O3S3Vp+02EO4!wi&2\Q3V!#J7%+02GO3!wY1GO3!#51%!sR$!tLPG!tL3!t6,H!t63H!x}&!yK1H!yK2I!yK6I!yK0!#\++!u#VI!u#=J!u#3!#G+%1:g02@0S3Wf0!t;QL!t;4!#7x$<p+02Nf!#Nl%f1!#7u+i211apB1121!uh-L!wf+!vX/L!vX2M!vX6M!vX0!#^e%!uc$Q1:Q!uHUN!uH?P!uH7!uC4OO2g00l7S3X!uH3O!uH2P!uH6PO3S3Y!sv-PO2S3Z!s{$DiS3[g01@CS3\Q2ZO1S3]!t0%g02A2S3^Q1@Q2Z!uP'!#ih$E!#li$;@S3_!ud%f0O3O2S3`Q1`Q3`g00<:S3a!sC/O4i221rpB0122S3b!v`KOO4S3c!vc+S3dO4S3eQ!ti+3bQ1\O4O3S3fQ3]Q2Yf0!ub'QO3!vR3Q!vR2RO3i232MU!w?$3i241l!ts$4g02AN!#T3&2g02B0S3gQ2fg02BSS3h!sB+S3iO2Q3ig01K?S3jQ!sM$!tH,1A!s+$!v_0Q1MO2S3k!vP$kQ1KO2O4S3l!sS:OO2S3m!sS$mQ1S!sS%n!sS:UO2S3o!sS$op+02!sU&p!sU:!#{f$!#G4&q!s^$qg02C0S3r!sa%s!w603^!y&&!ss&!#|U+Q3_!t&%!xc%Q3a!s5-4i252bn!v|$5S3tQ3jQ3]f1Q1n!z;&u!tp2!w$%ZO4Q3uO3S3vn010!s#$20000O4O4!y,%O3!xC0T!xf/!wJ9L!#wG$3w!tA42pvQ1aO4S3x!sB44outp!#|J+!t:%!v@$y!u15S!#Ls%!#=-0!#]2'!#]f1S3z!sp%{!uc&|!{X'}!vG&2Q!v?93@O4S3~!s]%40!vB2!v81UO3!{O%f1Q2fQ3[!v''=!vO$!t'0f0Q1`f0!zZ'41!sF&!z65!z'/!v-$!sP's!tK$S42O3S4!uE$!tW-!t@,!wL+!w9IU!t^%!t4+{!t4&5O!t10VO3S46!~6'61z!z8$6!uk%!xV&!um6!v,$`!s+$KO2S47O4S48!v:;SO2S49O4S4:Q!uX5!tM'!tH1!uI&!tJ-!t-+!uw4!t7&!vx,42O!t5J1S!t2B!zs4!uL'!~U&4;!vw$!t>Cg017OS4<Q1FQ20O2S4=!#RP&F!$,m&!s?$!s1'1O2S4>!#NO-S4?Q4<!u%$2zO2S4@!sR%!#4E$!s^'z!s1,{O2S4A!si1Bg018@S4CQ1XQ1!sm$D!#S3$!$#g$4E!te'!so$!s?%{!#I'&S4F!s/'G!sN'!s\$Hg018hS4Ig019DS4J!t,%f1O3pB0000i272Ha!v&$7S4KQ4HQ4I!si'!t-+!vP$7S4LQ!to%29O2S4MQ!td+29!td+2:!td,N!s/'O!t#&!tO%29!tO,!tI'P!tI0!sk,!tI'Q!tI&!#W/-4RQ4EQ3;!v-'Z!tH,S!s/'T!tH0!sd+!tO5U!ur1ZO2S4V!tR1W!uu'@O2S4X!uu-@!uu,A!tS,Y!s/'Z!uu1@!tL5[!uu1A!uu3\!uu'bO2S4]!tI,1b!x~,c!tI,^!s/'_!uv1b!tI5`!uo1c!tI3aQ4<Q!$//&4b!tq'4O2Q4H!s4'5O2S4c!s_+!tI$dg019hS4e!sd,fQ!#m8&!t\$^O3S4gO1!#[t&4Q1`g01:bS4hQ1Xg01;?S4i!sf,jO2!t:$!#EH&S4kg01;\S4l!sK,m!v<$dQ4cQ1]Q25!s=$!v9,ng01<CS4o!sX,p!v`$!t_$!$2K$!s4$25!}j%!$1s$!sh-qg01<jS4r!sh,sQ4!#\:&4j!uO$!sS'tg01=PS4u!sS,v!sS,25Q24!sS,w!sd$!s=$1=Q4e!#3\,x!vY,2z!vY&y!vY'!#=H%Q4hQ2zQ4i!s^-zO2Q2{!vQ/{Q4l!sG-|!zx'!s4$}!vX$A!vX${!s:$!un,~Q4o!s_,50!sK$z!vT/2z!t:$!vT${!vT151Q4r!sd-2Q4y!vP'z!vP/53Q4u!sO-4!sO,2{p,1S!sP,5!sa$=!t:$=Q4e!#7l'56!vL-0!vL%57!z#+1F!vK'0Q4i!s\,8O2Q21!vJ-59Q4l!sF,:!vI'!s4$;!vI$>!un$1!s:$!uc,<Q4o!s^,=!sJ$0!vH00!t8$!vH$1!vH2>Q4r!sc,?Q57!u-&58!vG0@Q4u!sN,A!sN,21Q1F!sN,B!s_$!s=%=f5g01>6S5Cg01>PS5Dg01?6S5E!uP'O2Q5;eO1S5!#|i$!$8#%!sA%S5Gf=Q5CQ5DQ!sY&!y:$Q4}!sY$HQ!#gZ&f8O2S5IQ1]f8!sK&S5JfE!sc0!}Q%Q4EeS5KO1S5L!sf,@O2S5MQ1]f@!sN&S5NfJQ!sO%OQ4^fM!s3&PQ4YfP!s3&QQ4SfS!s3&RQ4NfV!s3&SQ4F!xn$ng01?WS5TO1Q3\Q5!#j&$AAS5UQ1=f1O2S5Vg01B=S5WQ1=!sE$EIS5Xg01C?S5Y!s;'CjS5Zg01DIS5[Q5[g01DiS5\g01EmS5]!#zh$G;S5^!tH$3O2S5_g02DAS5`g01FXS5a!#hu$Dh!xS$_g01Q2S5b!sW$KO2S5cO3S5dQ5cO3O4g01HES5eO7g01IkQ!t[&Q5\O2S5fg01JMf0f2Q5CQ3jg01K_S5g!#Tl$!s6$L?f0f!xU$gO3dg01Lk!t9$^f!$D3$5hi284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;!sr$}!#Bq&Q1D!#HV%!#H[$!#I:$;f0Q1FO1i2<7__arith!sq$<i2=7__sat58!s7$=i2>!s7&6!s7$>i2?!s7&4!s7$?i2@!s7&2!s7$@i2A!s7&0!s7$Ai2B2H!s2%Bi2C2H5!s2$Ci2D3H1!s?%Di2E2r1!s2$Ei2F2q!s2%Fi2G3H13!s3$Gi2H3H1!t6%Hi2I3H1!sM%I!sk'J2H9!s2$Ji2K2r!t'%Ki2L2q!s2%Li2M2H!uT%Mi2N2H7!s2$Ni2O2H!u[%O!tn'P2H!u\%P!s+$2i2Q1q!s1$Qi2R2H!te%Ri2S2H!td%Si2T2H!tc%T!s+$Bi2U1H!s1$Ui2V!v9%4!tO%Vi2W!s7&!u+%W!s+$Ai2X!va&!sp%X!s+$@i2Y!s=&!tG%Y!s+$?i2Z!s=&!vw%Z!s+$>i2[!s=&!uX%[!s+$=i2\!s=&!tA%\i2]!s7%6!v@%]S5i!#7P+47O3S5jg02EKS5k!#7f&!#Ll8f0O4S5l!#JL2!#N-'!#RA6!#JP%5m!#NI$5n!#NI3!#OT[V!t$%oQ!#OF2W!#R&&!#Le%!t/>3yQ!ta3UO3f!#CF$3Q47f0O!yL%U!#XJ$EgS5p!uP$4=Q4?Q4@Q4BQ4DQ4GQ4KQ4LQ4MQ4OQ4PQ4QQ4RQ4TQ4UQ4WQ4]Q4_Q4`Q4aQ4XQ4ZQ4[Q4\Q4bQ4dQ4fQ4kQ4mQ4nQ4pQ4qQ4sQ4tQ4vQ!#@G2xQ4{Q4|Q4~Q50Q51Q52Q53Q54Q!#=J156Q59Q5:Q5<Q5=Q5>Q5?Q5@Q5AQ!#:U0Q5FQ5GQ5HQ5JQ5LQ5NQ5OQ4YQ5PQ4^Q5QQ4SQ5RQ4NQ!#85,Q!#80-Q5VQ!#7t+B[S5q!#6:+ZQ5[!s%$\Q5X!s=9]!tU$a!s+$_Q!#7E$3zO2O3g01G^S5rg02G3S5s!sI$!#7e$XO2S5tQ11Q1yO1O3S5uO4Q5eO7Q38Q5[O1Q!tUX!t+%^O2S5vg01QUS5wQ5_!t&&S5x!t,'g01IGS5y!t2VvQ5r!sz,!sSB_Q5wQ!uq&tQ19O3S5z!sa&O7S5{O8S5|O8Q5fQ5!#8;$!#41$!~c%:!#92$S5!~U%_!#T{%zO2Q1{!#LQ&f1!#Av%_Q1^f2O2S5~Q1]f!$['$!#Aw'6!#KI%!#9`$S61f0p,1Sfvf{O!#4f$<!#48$!#4U$!#4r$!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#6T$I!sJ-J!s+$K!s+$L!s+$M!s+$N!s+$O!sz-!#7x%!s+$Q!s+$R!s+$S!s+$!#7a%!s+$U!s+$V!s+$!#7F%!s+$!#7;%!s+$!#70%!s+$!#6}%!s+$!#6r%!s+$\!s+$]O2O6Q3oQ5p!#4b&!#3-~!#3-~!#3-j!s%;AQ5Tg01MJS62g01N6S63!#CW$N_S64!tC$h!s%'iO1O1S65O1S66O2S67Q!sT$Q!sO%65O2S68!s4&2iO2S69O3O3g01PFS6:O2S6;!#4b&O3S6<!#Eq,@cS6!tb$!s+5!#F1$8O2S6>f9g01A_S6?!}^$O4f2Q!s2,9!sR&4O2S6@O4f1!so66O2f3!s[0!sJ&!s8%f5!sT09O2S6Af7!sW,!s$%!#6g&!#53;!s=8g02GVS6B!#5fZ20O2S6CQ5`Q5v!#4&&6S6D!#6j+!sk@!#Hq$PO2S6E!sk$!#Hg%H:!ux$C!sH'xO2O3!s3'HQ14O1S6FO2S6GO3S6H!tI'8S6I!#85`!t1%!ye$J!uM0S6K!#97e3UO2S6LQ5r!t9'wO2S6M!t3+N!t3avQ5w!t$&2>O2!s}+O!s}`6G!v%2P!ttaa!w1-IO2S6Q!#<N&GQ3!~3$RO2S6SO3Q5rQ6E!#=Wf6M!sr$Q!#>Kg!#?z'!u:%!~>$TO3!wC$z!t0hv!t|$T!sr4|O8!s$,S6U!s/%!#=z@i2^4__x2!s4$^i2_4__x!#G/$_i2`4__x4!s4$`i2a4__x5!s4$ai2b4__x6!s4$bi2c4__x7!s4$ci2d4__x8!s4$di2e4__x9!s4$eQ!#8-;=Q57g02H]S6!#fi%S6W!#Qr%5!#[i'!#5;$Xf6!#[_+!sJ&!#Z,$S6YQ1_Q3U!#6W$Z!#@:%!s\$[!sP&9!sP$!#@f%8Q6RO2f9O2Q1_f8f!#j[&`f7f8O!#@[$!#@r%!sk$\Q6[!#A,+:!sT$f:!#A&/!s+\12;!s+$^!s+$_!s+$`!s+$!$,r$b!s+$c!s+$d!s+$ef0f:!$Qy$1Sf9!$qY$lo!$4S+p+03>!$w$&?f[fhf{p+02Hp+02Tp+02Xp+038p+039p+03:O!#AH$!#Bt~!#Bt~!#BtmmQ5p!#x,$!#Nz~!#Nz~!#Nz~!#4M%!#Nud1S!#=X$r!#5v6!#KkD6!sz$1_Q49!}c%!#K82^f0!$[4$+03;p+03<!#K?~!#K?~!#K?tkQ5pQ1L!#K;~!#K;~!#K;~!#K8$Q62!#JX/2hQ66O1S6_O!s?+7Q!#J[$Q!#JV$`!#Kr&2I:S6a!sL%g02IfS6b!s1%JO!s-%K0!%%[$2S6cQ!#L22!s%$6_O1S6dO1S6e!#LB$fO1S6gO2S6hO3!tQ'!|W$!sj+6d!|`$69O3S6iO3!u;+g02KN!s-%L7Q!#Hs%!sN&j!u^4gO1S6kO2S6l!#MT0fO2S6m!s:1e!v-08O3O3S6!#^i%!v7$O2!#Mf+O3!#3R'!#M`@7O2f4!#L>+S6of8!#L~,8!sM&2O2S6p!#M[95O2S6q!s^2!#M^03!s6'>f6!#MThQ!#LVK_Q5`Q!#Km/r!#DMB!#K5a!#K&$!#Fm'S6s!t?D!#JBC!#Imb!#GS$!wq$tQ5rQ!#`$i_!u`$t!#IOl6EQ!#KB&!#_s+!wS`Q!#L69!#a[\d!sr'!sSAd!#KY/O7!#J\0u!#J\F!#JT$!#JL$!#JD$!#J<$!#J4$!#J+$!#I|$Q!#6d:!#IZ'1!#IZ+8O2f5!#IW37!#I,'3Uf3!#be'8O2Q6YQ1_f8!#b|%_f6!#IF%Q1`f9!#IW$7!s@%9!#I%$!$d9'Df9!#w}$6v!sx%6v!#IBb!#I<O!#I60p,2ab!#I81Q1F!#I/3Lp+02P!#I9+O!#>I$!#@_~!#@_~!#@_l!$LY1!$L5'!$DY'!$KC'!$Ji:3tQ3u!$IGN3}Q3u!$F\:ei2f2W!#r}$ff0O1Q2gf?!s/$3GQ1dQ3=Q3F!#sx,!u#4!$FZ7U!$FZ0!sP2!$Me0WO2O2S6wQ1`Q6wQ1Z!sb$2]O3S6xO3S6y!#vaO5o!s8'{!s/'~!$B|%S6z!#vW9f0!u_&1dQ3>Q3E!uhTY!u+$!tz3Z!#x]]!u~%!u%3[!u%/!tx$1dQ3CQ3D!u%T]!u%8^!u%^^!u%8_!u%/C!t~$?Q3B!u%Wa!u%8b!u%^b!u%8c!#|`+1!$hv%!u%'!$Op%ZQ1=!u5Te!u58f!u5^f!|w/{!sX41W!$uF%f1!|d+!s$'!tM'g!$#D1!$%l$2!$%r$!$v-&f0O2S6{!$Hu%0126f0Q1Zf9O6!sK,!$FG$6|!#;,$!sn/!$vy$6{!$vm$3A!sk+2Q1Zf:O6!sH'|!sH,!$Gl2!#U<3!#G-%!#F~+!#?aE!#BH'!#>u9Q4Hf!$,-$<O3Q4V!$UO8!$U8Ih!x]+S6}!w9/i!x`^iO2O4S6~!xc@6|!#6A&70O3S71!xa1jO3S72!xd0!$UB9!$Rj'4:Q!u:5!sj9!$TdYh!|'8!t5=!$TdC!ve@!t<$S73!sd';Q6x!|$3!tJ>W!tJB!t#+5m!uh9!#;--!tFF5iQ5jQ!$4?7!$4/4!y3+5mQ!xn%4!xn4!z>\j!u,$!yh3k!$3iL73Q!t^3i!$3i:6wQ5p!w5$!#[G~!#[G~!#[Gep-0!s%%!w\%!s%-!#[G1h!s/'m!#[7/75!sP&75!#X0O6pf5!#W:,!s22!sO/@!sO;!#X@3!#XF-3O2!t/Kq!t/=!#XO[!#8}F!#}K'5O!#</$5eO7S76!#Y1I!#zp,1HQ6FO1O2S77!#YA+78!#wrh77!#UI%!#W<Kx!#X]f2!uJ+9Q5`Q!uP+S7:!#Z-C!$'>V_!$'327;!u=D!s=9!s_/!#Wo9!s=976g02L`S7<!sE7f7O6O7!sb<!sZ98O6!tSR5xg01R<S7=!vcV!yJ+9!yJ&!$'c$2O2S7>!#Z8H!sX%3O2S7?!#\X/O7O7!u];9O6!sG%O!{[b!|d$6J!z&+@!su,{!#[j-!#[cZi2g4__p!$Po$gi2h4__p!#F/$hi2i4__p!#;,$i!#7@;5~!#[C%5!#ZF&!#[3%1!%s+$!$?K+2O!%<;%f6f7O3!s2&4!#\9$!$#O&!$#L+!s<1dQ1dQ5If;O2Q1df<Q!%@F,f6O2!%@A'!#\_%!%@;+f6O!%-k$!%fd%!sx'!s`$7O2S7A!$#'+7!$#'$7!#\gV!#\[Bg!s+$h!s+$if0Q3DQ3>Q3<Q1ZQ2k!#It+p!%Qe%f3f]f`fgfof~p+01PO!#Ys$!#v&~!#v&~!#v&mqQ!$NH~!$NH~!$NHm5}Q!$HQ&p+01K!y:%!$HW~!$HW~!$HW~!$HW~!$HW~!$HWf!#Gy<!s%8!#|W9!#{Q2kO1O1S7BO1S7C!s2%DO1O!s^17DO2Q6m!#Hm'!t+';!s/,6<!#M5$!#HpD>f<!#G>,!$HM-<!#H?5:O2!sV04!#HwC6A!#yf-S7E!$H|/!t27;!t22!$I80<O2!$I5T!$FUD!#GmD!#A`\6J!#H+'!#AUI!#AJ$!#@/,F!#H^D!#@S-!sH:!#GyZ6KO6S7G!sdDN!#GqZG!#Gq[!#DY:>O6S7H!#GoS?!#GoS7@!y0b9!y037F!#G&>@!#G&5!$FF&!#F5b!s+$!#zr/!s+$ei2j5__x1!#YW$ji2k!s5$!#F]$ki2l!s5$!#F^$!%Bp$g!#Fj$!#FbA!s%8!$FP6<O2!$FM/6\!#E>%<!#EN'!#E~'9f<!#E~09!$0g$]!$Ec%S7I!t/&=f>!#GU'<!#G?2_Q3U!$F\$!sF$>!$Ga$7J!#Gb3MfD!#Gb$E!#Gb/?!#Gb-?fA!tb1!%W&%fF!#Gb5>O2S7KQ7J!sc&=!#}t$>!#}t$=!s/%]Q1`f<f=O!$HM/>O2Q7K!#HE+?!#HE$?!$HJh!#Hu`!$Hh5!s+$j!s+$k!s+$l!#IG?f:!#II5!$IM?R!#@7%f?f3f\!#Ik%|!#Im%p+02\p+02hp+02lp+03Lp+03Mp+03NO!#BW$!$IZ~!$IZ~!$IZ~!$IZ~!$IZ~!$IZ_6]Q!$GM/Op+03P!$GM~!$GM~!$GM~!$GM~!$GM~!$GMc!#;-'!#;1B!#Ht$!$G'%Q!$F~&!$Ey27B!$Ey$!$Et-Q!$EZ17C!#J:+lQ!$D{Yof9!#H=,9Q!$DU5!#JK'5!sP1!s2/!sI%!s8%f3Q7E!#HjIr!#FXe!#ErDs!#Er~!#ErP;!#f`U<!#EoW!sr9=!tN$7H!#Dv4u!#Dpz!#DC4i2m4__p!$dh$m!|IK!$AA06X!$A:/7AQ6Y!#B~+6Z!sR&:!#CB%L!#CB2!#A[$<!#B;&df?!#CI/;O2f@O2!&JT&!t4'IQ7LQ1_f:!$B&'8!#dm$_Q1`f;!$d[/;f<O!$B&0;!$B&$7M!#CL$7M!#Bzn!#BbZ!#BP/!s+$m!#BV%B!#BY+!#BS4!$Bj<`!#BF6`p+02d!#BP+O!#;5$!#<'~!#<'~!#<'ki2n2P!tJ%ni2o2W!u:%oi2p3W4!%9B$pQ2kf9O!$mc$p!s+$oi2q3WP!#NS$qf1f0O2n201100001012!s/$0!sF%U!sF'10!sF9i2r3ALW!s3$r!ssCi2s2_H!s2$s!sR?2121Q2!$EGgv!$EGQ4!%d};!#4;$ff0O1i2t1ei2u1nn10212012201021112t1112u!u:$!u@%2!t4,!%o8/!%p'93c!u70!$/>0g02MDQ1VO1Q3rO4!%g\$Q3hg02NN!s>$S7N!%MV$!%go3Q7N!%k/+!%gh2!vB+4!us0PO!%k+9!$11QPO2O4Q!%if&!u,'iQ3uQ!%iDAQ!wE+!ve-e!ts=!%ra$P!%ra1QO3S7O!so-3f!sd/!sA,!wh0>!wJ$d!&#&$7PO4g02OX!z#-!sA$5!$M3$2\Q7P!%|%+!s}0f5O1Q3XQ3YQ3Zf4f0O4O4i2v2MG!yk$v!{y1!|z&0!{y,i2w2WM!sL$w!s+$3!sR=!|M%i2x2A!#4k$x!t+%i2y3IWP!s3$y!se+1!se5!}`%z3IW!#Z9$zi2{3IW!#ZU${!}n+0!#37@0!t$<|3S4!$zn$|!sSE}2SI!s2$}i2~2S!s>%~!#4dK!s~;302S8pB0130!tR=i312IV!sL$1i323_H!u,$32!uz2!t,633_H6!sS$3!sSE43_H5!sS$4!sSE53_H4!sS$5!sSE63_H3!sS$6!sSE73_H!x`$37!w^D383_H!y$$38!sSE93_H!s3$39!sSC!s+$s!x-?2!sy$:3IDS!sy$:i3;3CF!|X$3;!u]E<3AN!u0%<!sSE=3AN!u0%=!u]E>3SCH!sS$>!sSE?3FR!~0$3?!sSE@3RAE!sS$@!sSEA2T!~D$3A!sREB4SP1!zg%B!sTEC2AB!sR$C!sRED4SP!sT&D!sTEE4LOS!u+%E!sTEF3ATL!sS$F!sSEG2ST!sR$G!sREH2MI!sR$H!sREI3AUX!sS$I!sSEJ3ERR!sS$J!sSEK8ALLOCINJ!sX$K!sXEL3LB!t,%L!sSEM2H!w0%M!sR?!|u%N2O!|:%Ni3O2!{q&Oi3P2O!s2%Pi3Q2P!sJ%Qi3R2!#E/$3Ri3S2F!{G%Si3T4nout!s4$Ti3U2m'!s2$Uo").
Qed.

    (** the heap at the exit: wl0's writes as at hp = 0, the header's by H2 *)
    Lemma infl_heap_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' ->
      rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' -> 0 <= nout <= out_cap ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      RHEAP st (LB ++ LBL) m'.
    Proof.
      intros m' nout MU WM PVR NO OUTR. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
      - constructor; [left; cbn [fst]; lia|].
        constructor; [apply (rcr_write_ok_h (LB ++ LBL) pv 112); [| lia| lia]|].
        { destruct PVR as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; unfold ZSTRM_SIZE' in H|].
          - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; lia.
          - right; right. exists b. split; [apply in_or_app; left; exact Hb| unfold ZSTRM_SIZE' in H2; lia]. }
        constructor; [apply (rcr_write_ok_h (LB ++ LBL) outp nout); [| lia| lia]|].
        { destruct OUTR as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left|].
          - destruct H as (H1 & H2 & H3 & H4 & H5 & H6). repeat split; lia.
          - right; right. exists b. split; [exact Hb| lia]. }
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd];
                      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia]|].
        constructor.
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (bmap_In _ _ _ _ LBW) as INW.
        constructor; [| constructor].
        right; right. exists blkW. split; [apply in_or_app; right; exact INW| cbn [fst snd]; unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia].
      - apply Forall_forall. intros iv Hiv. exact (proj1 (hregs_facts iv Hiv)).
    Qed.

    (** the client frame: wl0's writes as at hp = 0; the header's inside zi2X's header clause (the INPUT record's hfp) *)
    Lemma infl_rpres_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' -> 0 <= nout <= out_cap ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) m m'.
    Proof.
      intros m' nout MU WM NO ESB EWB. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
      - constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; left; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; right; left; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left|]; [| constructor].
        exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia].
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        constructor; [| constructor].
        left; cbn [fst snd]; intros a Ha; right; left. exists bw, blkW.
        split; [unfold inf_blks; rewrite <- EWB; cbn; tauto|]. split; [exact LBW| unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *; lia].
      - apply Forall_forall. intros iv Hiv. left. intros a Ha.
        right; right; right; left. split; [exact HP0| exact (proj1 (proj2 (hregs_facts iv Hiv)) a Ha)].
    Qed.

    (** the image side at the exit: every write off the image (the header's by H2), so the     / errno cells, the aux
        vector, the pristine segments and the stack carry over *)
    Lemma infl_image_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' -> 0 <= nout <= out_cap ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      pv + ZSTRM_SIZE' <= ab -> outp + out_cap <= ab ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegs m' RERRNO [C4 errv]
      /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).
    Proof.
      intros m' nout MU WM NO PVI PV0 (OP0 & OUI) PVAB OAB. open_pre. unfold ZSTRM_SIZE' in PVAB.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. unfold ZSTRM_SIZE' in PVI.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      (* every write is off the image, and below ab *)
      assert (FO : Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) (wl0 nout ++ LH)).
      { apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
        - repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). constructor; [cbn [fst snd]; lia| constructor].
        - apply Forall_forall. intros iv Hiv. exact (proj1 (proj2 (proj2 (hregs_facts iv Hiv)))). }
      assert (DJ : forall A n, AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> 0 <= n -> disjoint_from (wl0 nout ++ LH) A n)
        by (intros A n H1 H2 H3; exact (disjoint_offimg _ A n FO H1 H2 H3)).
      assert (OFF : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside (wl0 nout ++ LH) a)
        by (intros a Ha; exact (outside_offimg _ a FO Ha)).
      destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      split.
      { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| apply DJ; lia]. }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]|].
      { pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBS))))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
        - unfold RAUXV_CELL, IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *.
          (*               (G10 speed): each interval's lia over the frame / block facts (5.5 s u at zr12); fallback kept *)
          repeat (apply Forall_cons; [cbn [fst snd];
            first [solve [clear - RS1 RS2 RS4 ES ENS S0 SI LOSP ATL AL AA SPAB AB PVAB OAB OP0 OUI PV0 PVI NO; lia] | lia]|]).
          apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
          destruct WBK as (blkW & LBW & EW & ENW). destruct (IWP W0) as (_ & _ & (WP0 & WI) & _).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBW))))
            as (RW1 & RW2 & RW3 & RW4 & RW5).
          unfold RAUXV_CELL, ZRepP.HOOK_HDR, HookP.HOOK_HDR in *.
          constructor; [cbn [fst snd]; first [solve [clear - RW1 RW2 RW4 EW ENW WP0 WI LOSP AL AA SPAB AB; lia] | lia]| constructor].
        - apply Forall_forall. intros iv Hiv. destruct (hregs_facts iv Hiv) as (_ & _ & HO & HB & _).
          unfold RAUXV_CELL. split; [exact HB| lia]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI| exact MU|]; intros a Ha; apply OFF; lia|].
      apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM].
    Qed.

    Lemma outside_app2 : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
    Proof. intros W1 W2 x H1 H2. induction W1 as [|[a b] W1 IH]; cbn in *; [exact H2| tauto]. Qed.
    Lemma outside_all : forall (WL : list (Z * Z)) x, (forall iv, In iv WL -> ~ (fst iv <= x < snd iv)) -> outside WL x.
    Proof.
      intros WL x H. induction WL as [|[a b] WL IH]; cbn [outside]; [exact I|].
      split; [exact (H (a, b) (or_introl eq_refl))| apply IH; intros iv Hiv; exact (H iv (or_intror Hiv))].
    Qed.

    (** ZiInflProofP.infl_regs_R *)
    Lemma infl_regs_Rh : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                x25 x26 x27 x28 x29 x30 x31 : word) (rcv : Z),
      let R0 := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 in
      let R' := mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                    x29 x30 x31 in
      getr R' 1 = ra -> getr R' 2 = sp -> getr R' 10 = Z_to_bv 64 rcv ->
      (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv -> getr R' r = getr R0 r) ->
      x1 = ra /\ x2 = sp /\ x3 = gp /\ x4 = tp /\ x8 = s0 /\ x9 = s1 /\ x10 = Z_to_bv 64 rcv
      /\ x18 = s2 /\ x19 = s3 /\ x20 = s4 /\ x21 = s5 /\ x22 = s6 /\ x23 = s7 /\ x24 = s8 /\ x25 = s9 /\ x26 = s10 /\ x27 = s11.
    Proof.
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             rcv R0 R' E1 E2 E10 EK.
      split; [exact E1|]. split; [exact E2|].
      split; [exact (EK 3%bv ltac:(cbn; tauto))|]. split; [exact (EK 4%bv ltac:(cbn; tauto))|].
      split; [exact (EK 8%bv ltac:(cbn; tauto))|]. split; [exact (EK 9%bv ltac:(cbn; tauto))|]. split; [exact E10|].
      split; [exact (EK 18%bv ltac:(cbn; tauto))|]. split; [exact (EK 19%bv ltac:(cbn; tauto))|].
      split; [exact (EK 20%bv ltac:(cbn; tauto))|]. split; [exact (EK 21%bv ltac:(cbn; tauto))|].
      split; [exact (EK 22%bv ltac:(cbn; tauto))|]. split; [exact (EK 23%bv ltac:(cbn; tauto))|].
      split; [exact (EK 24%bv ltac:(cbn; tauto))|]. split; [exact (EK 25%bv ltac:(cbn; tauto))|].
      split; [exact (EK 26%bv ltac:(cbn; tauto))| exact (EK 27%bv ltac:(cbn; tauto))].
    Qed.

    (** zi_hook_post's frame half at hp, over the exit record (ZiInflProofP.infl_post_R_frame) *)
    Lemma infl_post_R_frame_h : forall (m' : mem) (WL : list (Z * Z)) (rcv : Z)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop),
      munch WL m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> -2^31 <= rcv < 2^31 ->
      RHEAP st (LB ++ LBL) m' ->
      allocinj_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) ->
      rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) m m' ->
      P m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [] ->
      zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros m' WL rcv t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' P MU WM MI' ST' RV HP' ALLOCINJ' ERR' AUX' RP PP.
      open_pre.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact RV|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split; [cbn [app]; exact HP'|]. split; [reflexivity|].
      split; [exact ALLOCINJ'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split; [exact RP|].
      exact PP.
    Qed.

    (** the R post's P half at hp: the exit twin sJ at the head witness hp (dp_srep_exit_h), the header (its hrep at the
        exit record given) *)
    Lemma infl_post_R_Ph : forall (m' : mem) (sJ ist' : inflate_state) (zr : ZRet),
      StoreOk.mem_grows m m' -> wmono psegs m m' ->
      FL_IREP m' (IP pv S W) (iset_head sJ hp) -> is_head sJ = is_head sT ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 ->
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']) ->
      -4 <= zr_consumed zr <= zlength inb -> zlength (zr_output zr) <= out_cap -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      ZtHrepP.hrep m' HA (is_head ist) hdx ->
      (fun (m' : mem) (L' : N -> option block) (nb : list (N * (bptr * Z))) (fr : list N) =>
          fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
          /\ srep_inf m' L' HA pv (zr_strm zr) ist'
          /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
          /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                 CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
          /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
          /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hdx)
          /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [].
    Proof.
      intros m' sJ ist' zr MG WM IR EHJ IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL SQ' RQJ EBL OUTC CR OL FB HRP. cbv beta.
      destruct (ZiInflHdXP.dp_srep_exit_h _ _ _ m m' _ HA pv z (zr_strm zr) sT sJ S W hp inp (zlength inb) outp out_cap
                  _ _ _ _ SAt CUR MG WM IR EHJ IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL) as [SAt' CUR'].
      split; [reflexivity|]. split; [cbn [map app]; rewrite EBL; apply Permutation_refl|].
      split; [exists sJ; split; [exact (conj SQ' RQJ)| exists S, W, hp; exact SAt']|].
      split; [exact CUR'|]. split; [exact OUTC|]. split; [exact CR|]. split; [exact OL|].
      split; [intros _; exact HRP| exact FB].
    Qed.

    (** THE R POST at hp: J6U's exit (ICall6hp.inflate_fl_Rh with the frame narrowed to the exit record, F3), the header's
        hrep6 at the exit record, the model's facts, the placement premises (the output apart from the header: OHF) *)
    Lemma infl_post_Rh : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                 x25 x26 x27 x28 x29 x30 x31 : word) (m' : mem) (nout : Z) (sJ ist' : inflate_state) (zr : ZRet),
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m'
        (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdx) ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 1 = ra ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 2 = sp ->
      getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                x29 x30 x31) 10 = Z_to_bv 64 (zr_rc zr) ->
      (forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
         getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                   x29 x30 x31) r
         = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r) ->
      nout = zlength (zr_output zr) ->
      FL_IREP m' (IP pv S W) (iset_head sJ hp) -> is_head sJ = is_head sT ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + nout) (out_cap - nout)
                (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      ExSmallIface.holds DPImg.psegs m' outp (zr_output zr) ->
      MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> -2^31 <= zr_rc zr < 2^31 ->
      -4 <= zr_consumed zr <= zlength inb -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      InflHdSp.hrep6 m' hp hb hdx ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a) ->
      zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
           /\ srep_inf m' L' HA pv (zr_strm zr) ist'
           /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                            (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
           /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                  CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
           /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
           /\ (hp <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hdx)
           /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHP ()) [] "#7h%p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g00b<S10g00GIS11g00C:S12Q!s%1g00C_S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~:g01R`S1;Q10Q11Q15!ta%<O1pB1000S1=g000PS1>g02P4S1?Q1?g02QUg005cS1@g00<WS1Ag00=3S1Bf3O2Q1Af3p,7out_capO2O2g01SBS1Cp,1mf5g00>lS1Dg0!t3$E!t\$>O2S1Fg00XAS1GQ!s1$7TS1H!sD%g00b_S1IQ19g01TFS1Jg00F_S1KQ19p,2spO2S1Lg00B\S1M!w;5DDS1N!s4$NQ!wD'OO1S1PO1S1QO1!s$'S1RO2S1SO2Q1RO4S1TQ!t_$Q!tZ'Q!tU$p,2pvO2S1UQ!t=3N!t2/VO1S1W!s2%XO1S1YO1S1ZO4S1[!t#:4out!uE$\f4O4g01Tcg01Ukg01W8!tF$p,1Sp,1WO3S1]g00a?S1^!tV'!tG&_g01XES1`p,2sTO1O2S1aO2O1S1bO3O3O3g002Np,2hpp,2hbp,3hdxO3S1c!sD&:fS1d!y@$2RgS1eg02SmS1ffUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOg02ToS1g!z5$N!u'/hO1S1i!u@$3O1g02URS1jg02UnS1kQ!sA,O2dO3O2p,2raO3Q!tu$Q1eQ1ffV!tm_OOQ1g!t6$_Q1jQ!tB&_!t=,sp!t=2W!t?_!t=,!x&%!uv$lO1S1m!tM-m!tM&!y7%g02VQS1nf4O1O2O3!}v$iO1S1og000nS1pQ1of0!yt$o!t--!zS,q!t'-q!t'$!sS44O1S1r!sN-r!sN95O1S1s!sN-s!sN9N!sy&tO1S1u!sV-u!sV92Q!sQ%vO1S1w!sV-w!t-<!sV$xO1S1y!sV-y!t-<l!v'%z!sS-z!t'<!w[${O1S1|!sV-|!t'<N!x;&}O1S1~O1S20!s^,20!t6<}O1S21O1S22!sV-2!t6<2Q1OO1S23O1S24O1S25!s^-5!t6;2!xx%26!sS-6!sS9QO1S27!sN-7!u3<PO1S28O1S29!sV-9!sV$g00ZkS2:Q1oO1S2;!#42$!s$;!|q0ZfYfX!|w[OOf1O2!sp%p,2ra!}{$p,2gpp,2t!s'$0p,2t1p,2t!~A$0p,2s1Q1U!#78&5flush!~^$a!s'$3p,2a4p,2a5p,2a6p,2a7p,2s!sf$3p,2s4p,2s5p,2s6p,2s!sD$8p,2s9p,3s10!s+$!tB$3p,2t4p,2t5p,2t6!u$%S2<O3!#<x$i201rpB1120!v6$>f9g02WbS2=Q1>g02XjS2>f6!~n%g02Z?f;Q1]g01egS2?f9p,2hp!#33$d!#<=$9MS2@f:O1Q2@!#8p&3g02[LS2Ag02\[S2Bf=p,2pvg00;]S2Cp,3inpg02]hS2Df9O!vw$JQ!tU$!sC$bO2S2EQ!sC+2C!#:m%f<!sQ$!#>V+f<O2g02_?S2Ff9O1p,1S!{:-N!#<8,!s/+NQ1Y!#=?+!s$/S2G!sc-2!sl1!s5/X!sf9O1S2HO;g02`Rg00HiS2If>!u2&Q2>f:O1O4g02aYQ2If?!uO$2pv!tC-~!sp&2g01OHS2JQ!s%'g01OgS2K!t5%LO1S2MO1S2Ng02b\S2OQ2Ff;!sc$5g01mVS2Pf>O1g023cS2Qf?!#>-+Q1dg026XS2Rg02d4S2Sf@O1Q2S!x3+!xQ$;Q2R!sh$7eS2TfAO1Q2T!sI1>g01iUS2U!s1%jhS2VfB!w}%UQ1>Q2V!#>y+2W!y4$eQfBfCO2!sg$EQ1>!#C@$2Xg02fdS2YfDO1Q2YfC!t5&g01@CS2Zg02giS2[!tb$hGS2\!sP%\p,3ist!tc'2R!u@,!s0$!sC'S2]!uN-!uB,!s0$!sh/1;Q1!vZ%iTg02j\Q2FfF!wA%^!s>$knS2_!uV$BQ2^!#<2&@Q1AQ1Bg02lPQ2FfG!sY%`O2g00@WS2aQ2`Q1^Q1_!xc$8O1S2!{U$cO2O2!sg/mgQ2FfH!sg%dO2Q2aQ2dQ!sO5o?Q2FfI!sO%e!sO&e!sO0g030S!tE-!{l%V!sY%fO1S2gO2S2hO1S2iQ!ya%J!sD%j!sw&jQ2h!tH-2iQ1nfK!xV%a!s2&!sI0g02K0S2k!#=H$2lQ2DfL!~J%A!s2&Q2E!#IO$0iBS2m!xw%!uQ+f0O2S2nQ2af0!|0-8!tf%o!w9$2i211bpB0121S2!|r$M!#41$310fR!#Em34g00BBS2q!tS$!}4%g032<S2rO2S2s!~^7!s%'!tB$!~I-t!s/'u!uK%!sa>!s%0N!ss$8O1!s$?S2v!#J;%!w$&B!s5&g00EGS2wp,2LBQ1L!#3H$2rO4!uJ$sp,2ab!wK%!s]&!#J$&2xQ!uo,!s;$!#Mw-S2yQ!u@'2v!s\+O2S2zO2S2{Q2wQ1Dg00?IS2|!tM$p,3LBLO3S2}!tX$!s{34!x;+!t8/Q2a!s5,!yJ+!xg&!#88&0!sN$f0Q2yO2S2~O2S30Q1@g01:IS31g033TS32!uu$f1O2O1Q!s<$4eS33g01_hS34g00Mkg00O7S35g00P@S36g00QAS37p,1dO4S38!u=&2S39!#3R,f1O3O1O2S3:!#</&21apB112!vC%y!w1+>Q30!tL$0A3S3;p,2HAQ2@!sp'p,2hdf1O4!#Rs&!sk%g0366f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^Q1nfYO1!#@b&OT!vc$dQ1:f|!#LD'!s8'{p!#K?&!s8'zp,2g!s80yp,2t!s80up,2s0!s8/tp,2s1!s8/s!#@q$!t\&!#5a'!sB$kp,2s!s80jp,2s3!s8/ip,2s4!s8/hp,2s5!s8/gp,2s6!s8/fp,2s7!s8/ep,2s8!s8/dp,2s9!s8/c!#Ao$O!#DK%fb!#Ay$O3O2!s$A!si,}!vy4|!vy4{!vy4z!vy4v!vy4u!vy4t!vy,Z!vy3l!vy4k!vy4j!vy4i!vy4h!vy4g!vy4f!vy4e!vy4d!vy2c!vyIg037hS3<p,2rcg039BQ3;Q39!|U$!#WP%3ist!#3f3!#8,%3hdxO9S3=p,1!x^$t!#4K,p,1m!#I#9!#Hp%p!#H?Xlo!~]$Q1nf[O1g03:TQ35Q36Q!#3`$g00f^!s80O4S3>O5S3?!ts$Q1=Q2[Q1;Q2|!#^l'3@Q2ZQ1E!s@$EQ35!#AQ$3AO2S3BO1S3CQ2ZQ2[O1!w>&!s4&f0Q2:!s0$O3S3DQ1@g03;bS3!sq%DQ2[g02A2Q3B!s1$0;@S3FQ2[Q3AO2f1O4!#A}/S3GQ2\f`!#AG$@g03<MS3Hf3f2!w],Q2Ff_O1f`O6!sJ%=\S3If3!sC&!#I`%Q2Df_!#I['E!s5,!#9}'!#Iq$Q2>!s?%S3J!#I]1Q3JO2!t3&05IS3K!vD$<O1S3LQ3Lg00UmS3MQ2If4!s{'1Gg00XaS3Ng03?4S3Og03@9S3P!t;&`!#H6$3@YS3Q!s7'!tv$GQ3NQ!sV$AaS3R!tZ1!t{+!sf$O2O1!#:K$:Q3NO1O3O3O4i235junk'pB0123!#3C%!#Ap$l!v/-A!s2&!#A@%!sI&3J!#;u/1@Q31!|a$>!{X$Q1BO3!z1$BAf4!#9c4!#@x$!yg'SQ!#B8$!#AT$_O!}E6i242fr!ty$4i252n!#B0$5i262L!u9%6i272m!s2%7g03CQS3TQ1ff~f}!#:a\OOp,2FRg03DSS3U!#6U$1p,2fcg01HeS3VQ1:O1S3Wf_g03EYS3XQ2IO1O7ONf!#Q~$:p+01@!#79%g00DiS3YQ1:!s8$Q1:!sK%!#U[%0p+01A!sX$!u1[!#_T/3O1Q1jO3S3Z!#a~81p+01B!tDc!#b/0O3S3[!#a~82p+01C!tBf!t@,m!t@&\O2!#:&+`!#:&&oQ!#a_7q!s[$!s:1r!s:6s!s:6u!s:6w!s:6y!s:6z!s:6|!s:520!s:62!s:65!s:66!s:67!s:69!s:%!#];BS3]!x105p+01Fp+01Ep+01D!x@eOOS3^f1O2Q!#[T+!#[O&@!|R,E!yg&S3_!s>0D!#@Y2!t`%!#@\2~p!#@\2}p!#@\2|!yX,b!#@\2tp!#@\2sp!#@\2rp!#@\2qp!#@\2pp!#@\2op!#@\2np!#@\2mp!#@\2l!#@\1k!#@\FS3`O2Q!#@Z%Q!#?y~!#?y@cO1Q!#?N,3@Q!#>w03D!s+$EQ2[Q!#>%$h!#>%%Q!#=|6gO1fhO6!sE$!#=w7g!#=w0g!#=w:!s?$S3a!#=w3a!#=w%Q3KQ3L!s%$!#=e2!#='$Q!#=V'h!t3$!#=Q$h!#=Q1Q!#=L;h!#=L<!#=C:g!#=C,g!#=C3a!#=C3!#<a0g!#<a6!#<[$!#<U$!#<O$!#<I$S3bQ3TQ3^p,2FRQ!#;Z0Q3WfgQ!#;H,!#QN&82EK!~/$8i293E1!~<%9i2:2E2!s2$:i2;2E1!s2$;i2<2x1!t?$<!{C%!#iO-!#;b^fbOOQ!#;Q9!t++!#<mc!#;C9!t/+!#<]f!#;50_!#;5+!#7T0!tB+!#7Rjfg!#n%%!#7Q?Dp!#P~1!#79&!#7N3B!#7N3}p!#7N2|p!#7N2{!uq,a!#7N2sp!#7N2rp!#7N2qp!#7N2pp!#7N2op!#7N2np!#7N2mp!#7N2lp!#7N2k!#7N1j!#Q+H!}`$_Q3`!#7T~!#7TU!~_%!yp-!#>Iq!#3_G!#H%-Gp!z&&!#G|&sp!{e$!{q8!#EW$Jp+01Ip+01H!sh%!u=iOOS3c!|':!tV31!tQyfl!~z4g!|/'!tQ'3c!#4P?f3p+01Kp!vF{!#7$2!~k-L!#3$%S3d!s>0K!#3'2p!xf'0!s;2Fp!#311!t|$!v',j!#342|p!#342{p!#342zp!#342yp!#342xp!#342wp!#342vp!#342up!#342t!#341s!#34DS3e!#CZ~!#CZKk!#CZSp!#CZ>oO1fp!#CZ>o!#CZ0o!#CZ:!s?$S3f!#CZ3f!#CZTp!#CZ,p!#CZKp!#CZTo!#CZ,o!#CZ3f!#CZAo!#CZPg!#7y,!#OF$M!}E%!~g|!#86<o!#Do4!#DD$!#DV$!#Dh$!#D{&=2x!uM%=!#A1:!{U$!#6i{S3h!#8>H!tV+!tQrfk!#8>3f!#8>3h!#Eh@!ti'!#;\{!#8>;K!#D@6J!#8;6Fp!#8;5Ep!#8;5D!v$,i!#8;2{p!#8;2zp!#8;2yp!#8;2xp!#8;2wp!#8;2vp!#8;2up!#8;2tp!#8;2s!#8;1r!#DIF!~M$dQ3e!#8A~!#8AU!#3L/p!yk'!#3O~!#3OM!#D_-N!z4'!#D_&g!#D_$d!{~6!#eg$O!s]%!uE~fs!#QOB!t\$1p+01Pp!ta~!ta,!#R#B!t_$2p+01Qp!td~!td0!#5C3p!#RW@!tr$5p+01Tp+01Sp+01Rp!u%~!u%/OOS3i!#S2DS!#5F%S3j!s>0Op!#5I5Np!#5I5M!v-,r!#5I1p!#5}&!s;3Dp!#5O1!uF%!#5R1!uV%!#5U1!uf%!#5X1!uv$p!#5[2~p!#5[2}p!#5[2|!#5[1{!#5[BS3k!#Fn~!#FnKs!#FnSx!#Fn>wO1fx!#Fn>w!#Fn0w!#Fn:!s?$S3l!#Fn3l!#FnTx!#Fn,x!#FnKx!#FnTw!#Fn,w!#Fn3l!#FnAw!#FnPmQ3TQ3i!#90:w!#EY98!#ES,:!#c1&>2x3!s~$>!#4,8!z:%!#96~!#96$fr!#98F!t\+!#:q~!#:q-!#EOC!t_'!#:t~!#:t1!#98/o!#98D!tr+!#96~!#964fw!#eAFR!#GU6Np!#925Mp!#925L!v$,q!#925Dp!#925Cp!#925Bp!#925Ap!#925@p!#Gd2~p!#9/2}p!#9/2|p!#9/2{!#9/1z!#GdDQ1@Q3jQ3k!#95~!#95U!#4@$!z28!#@G~!#@G;!#5pG!#Gz-U!zD'!#Gz&t!#e[=!uW,!#Dn$Xp+01Wp+01V!sr%!um~!um4OOS3n!#TsN!u-$1p!u%~!u%Cf|!#4t3w!#UK3n!#6zI!#fm$Yp!wN~!wNF!#U{=W!}'$O3S3o!s>0Vp!#4}5U!v1,z!#4}5Mp!#4}5Lp!#4}5Kp!#4}5Jp!#4}5Ip!#G15Hp!#5$1p!v%$!#5'1p!#X$&9!s;2E!#510p!#70$!#54>S3p!#G;~!#G;K{!#G;R!xt$!#G>=!y7$O!|~$A!#GD=!sM&!#GG,!s8,!#GJ4!sB+S3q!#GM3q!#GMS!u:'!#GP%!s5'!#GSG!sb+!#GVO!ue-A!s5,!#G\1q!#G\@!sj'!#G_Mr!#:E7!#Sh$[p+01Zp!#3S~!#3SB!#:W;p+01@!#h#N?2x!uw%?!#DGD!|Q$!#8]~!#8]ES3s!#:bR!u-+!u%~!u%=f{!#:b3v!#:b3s!#J^J!uA'!#?0~!#?0E!#:b;Vp!#H^5Up!#:_5T!v-,y!#:_5Lp!#:_5Kp!#:_5Jp!#:_5Ip!#:_5Hp!#:_5Gp!#:_5Fp!#:_5Ep!#:_5D!#:_4C!#HmBQ1@Q3oQ3p!#:e~!#:eU!#5L9!z3+!#5O~!#5Os!#I'-Yp!zT&!$/`'0!|p$!|vE^p+01]p+01\!#j@$!uu~!uu7!#X9L!u$'_p!u,+!#I3$!w|~!w|7!#XZL!u$'`p!u,+!#M=$\p!u,~!u,5!#7F2p!#@7'3!#;ZLcp+01bp+01!$#?%!wN-p!uJ~!uJ'OOS3t!#Y;D^p!#71$S3u!s>0]!ut0C!#775Up!#775Tp!#775Sp!#775Rp!#775Qp!#775Pp!#775Op!#775Np!#775M!#774L!#77>S3v!#Jn~!#JnJp!~L$!#JqUI!#JqAH!#Jq$I!#JqAH!#Jq3H!#Jq=!sB$S3w!#Jq3w!#JqWI!#Jq0I!#JqNI!#JqWH!#Jq0H!#Jq3w!#JqDH!#JqPxQ3TQ3t!#:^=H!#kUN@2x8!t%$@!#4MF!#42-!zs$!#=[~!#=[8!#:iT!#6<-!u''!#<n~!#<n9!#:lP!#8F-!u''!#<q~!#<q9!#:o2@!#:oR!#:j$p+0!%OY$!u>$!#:m~!#:m0p!|n$!#m+E!w'$!#Jz2\!uq0B!#:l5Tp!#:l5Sp!#:l5Rp!#:l5Qp!#:l5Pp!#:l5Op!#:l5Np!#:l5Mp!#:l5L!#:l4K!#J}@Q1@Q3uQ3v!#:r~!#:rX!#5Y$!#AzGp!z1'!#A}~!#A}7!#7FJ!#J~-!|0$1!#J~-1!|n$!|zKhp+01gp+0!sI$s0!#G,$!v,/!#GM0p!v,rOOS3y!#YM[!u/&+01e!u4%1p!u/~!u/0p+01M!#5E6H!#YY3y!#7oRip!w`,!uM$3p+01dp!w`~!w`0!#Y\=e!ub0K!ub%S3z!#5p4!#592\p!#595[p!#595Zp!#595Yp!#595Xp!#595Wp!#595Vp!#595U!#594T!#59<S3{!#H}~!#H}NL!#H}VQ!#H}AP!#H}$Q!#H}AP!#H}3P!#H}=!sB$S3|!#H}3|!#H}WQ!#H}0Q!#H}NQ!#H}WP!#H}0P!#H}3|!#H}DP!#H}P}!#:J@kp+01jp+01i!ym$!#UK$!#5\%!#3-~!#3-%!#:G?P!#lpNA2x9!uk$A!#:OL!#8A2!|c%!#8D~!#8D5S3~!#:R[!wo/!u70!u2~!u2,p+01L!#:U6G!#:U3~!#:UR!#?22!uP+!#?5~!#?52!#:X;d!ue0J!#Hh5\p!#:U5[p!#:U5Zp!#:U5Yp!#:U5Xp!#:U5Wp!#:U5Vp!#:U5Up!#:U5T!#:U4S!#Hh>Q1@Q3zQ3{!#:[~!#:[X!#5BRp!yi'!#5E~!#5EZ!#Hf-g!z+0M!z+&3Y!|S$!s@-NO1O2S4!#m'J!sZ$mp+01l!v-,!#m5$!}4/!v:|!#Y@Top!u,,!u$,!x2$!#Fe-!u,|!#Y=S2!vl$!u,&!u$,2p!zH,!u,~01V!#7D6Q!#Y:Q23p+022p+021!u;-5p!yU,!|l2!uJrOOS41!#Y:Dep!#6q$S42!#7S0p!#6t5cp!#6t5bp!#6t5!v0$!#6t2`p!#6t5_p!#6t5^p!#6t5]!#6t4\!#6t:S43!#JI~!#JINT!#JIVY!#JIAX!#JI$Y!#JIAX!#JI3X!#JI=!sB$S44!#JI244!#JIWY!#JI0Y!#JINY!#JIWX!#JI0X!#JI244!#JIDX!#JIO45Q3TQ41!#:@=X!#lHNB3x10!t&$B!#8&F!#3P-!zt+Q40p!#:$~!#:$%p+01S!#:,T!#</7!#6i/OO1O2p!#<?~!#<?2!#H4P!#<?7!u80!#Sz$46p!#<R~!#<R2\O2Q46!#:AN!#:<%+020!u?:S!wQ'!#:L~!uK+!#lbFdp!#JA5cp!#:K5bp!#:K5!u}$5!#:666!#:667!#:668!#:64!#:K4\!#:K4[!#JA<Q1@Q42Q43!#:Q~!#:QX!#58$!#@vQ!y[0T!y['!#A-~!#A-,!#72J!#JL/p!ym&!#l4'2!|M$!|YK8p+027p+026!u|:Y!~r%7!}/3!#3W1+01l!#FieOOS48!#XpZ!u?'+025!uD:!#>i%9!u?Ap+01k!#K1e!#55'9!#7H-48!#JwR9!wq-!uN9Z!zj&!{=0!uU6!#m#$!{,`!#Xx=lp!#4~$S4:!s>0kp!#5%5jp!#5%5ip!#5%5hp!#5%5!{`$!#5%2fp!#5%5e!#5%4d!#5%8S4;!#HL~!#HLN\!#HLVa!#HLA`!#HL$a!#HLA`!#HL3`!#HL=!sB$S4!&@+2Q4<!#HLWa!#HL0a!#HLNa!#HLW`!#HL0`!#HL3<!#HLD`!#HLP=!#::@;p+02:!~X%!~N9\!w;%>!#5B$+024!~[<!#Tje!#::?`!#l#NC3x1!$7i$C!#:CL!#7}8!#7kG!}B%!#7ndS4?!#:4[6!wk-!x<9W!x<%@!uBB!#63&!#K'd!#:7'@!#:7/?!#:7R!#>}8!#>kG!u?+!#>na!#:';!&2m3p!v^'4!#9k65!#9k66!#9k67!#9k68!#9k4!#:$4d!#:$4!&3,;Q1@Q4:Q4;!#:-~!#:-X!#4mX!#4[Gp!y+'!#4^~!#4^,!#Gr-np!yG&!#Gr'3!{g$!{mE!uP$=p+02<p!~@9!&2:$4Ap!|C2!v07,2s2f!~eC!v,@!#X+S2?!u=-!u89!#=}%Bp!#Ef1!u=7!u8$!#7@B!u=@!#kCT@!u=-!u89a!u8%Cp!z\,!u=<!u8$!#4pB!u=@!#6a'CO!#X%M!tk$!w&$A!u<:d!u<%Dp!z1,!}%2!#JJ/2f!}$C!uK@OOS4E!#X+C!xa%4O3S4F!s>0!x/$!#6X1!#Sv$!#6X1!#Zh$!#6X2!~m$!#6X2!}]$!#6X2m!#6X4l!#6X6S4G!#IX~!#IXNd!#IXVi!#IXAh!#IX$i!#IXAh!#IX3h!#IX=!sB$S4H!#IX3H!#IXWi!#IX0i!#IXNi!#IXWh!#IX0h!#IX3H!#IXDh!#IXPIQ3TQ4E!#9~=h!#j~ND3x1!$4`$D!#3MF!~w/!#3M8^O!#V/%!#:#=!}b'!{Q&!#:&Xp+01c!#:/T!#<A8!#</L!u%+!#<2^!#9xP!#<28!#;xL!u%'!#;{_\O2Q4B!#9iN!#9d%+0!&o+$!yB6c!yB'!#9a=!#Iy&!u<,!#9dU!uK$!#jlE!xR%4!#9N65!#9N66!#9N67!#9N68!#9N4!#9c4l!#9c4!&;f9Q1@Q4FQ4G!#9i~!#9iX!#4P$!#?pR!#?^Lp!xv'!#?a\!#6;J!#I;,!#Ux$4!#I;-4!{h$!{tKHp+02Gp+02Fp!{t9i!#;T$Jp!|J2!~`2!#4h&!v#%!#Dz$!#4gB!v=6OOS4K!#Vy[!u?&+02E!uD:!#=r%Lp!u?A!#9@&!uD&!tt$!u?Q!xV$!#4P'L!#6Q-4K!#6iRIp!wq,!uN9j!#4b&!{-/!uU7!uK,!u2$!#7OB!uU6!#W&<2!z?$5O3S4M!s>09p!#G%5!}w$!#4D1!|[%!#4D1!#6h$!#4D125!#4D324!#4D4S4N!#G#~!#G#Nl!#G#U21!#G#@20O!w`$1!#G#@20!#G#2!s8&!#G#7!sB%S4O!#G#3O!#G#V!u:$!#G#+!s5$!#G#J!sb%!#G#R!ue'A!s5,!#G#1O!#G#C!sj$!#G#MP!#9U@Kp+02Jp!~&$!}x9l!w;%Qp+02Ep+0!u1%!~,9!}{,!}b$!#@1=!~,;!#9d>20!#iYNE3x2!$4y$E!#9mL!#7O8!#7=Qp!}B$!#7@ZS4R!#9^[!u0&!wk$!x<9!&RZ$4Sp!uBA!#62&!uG2!uBQ!yT%!#9a&S!#9a/R!#9aR!#>O8!#>=Q!u?+!#>@W!#9U;9p!#Fp58p!#9R57p!#9R56p!#9R55p!#9R54!#9R43!#Fp6Q1@Q4MQ4N!#9X~!#9XX!#4?X!#4,Qp!xV'!#40~!#Fn/!y{$5!#Fn-5!{9$!{?ENp+02Mp+02Lp!}j9!&@j$4Tp!{m2!v07!uy1f0p!#JEE!v,1!#UzTOp!u=,!u88!#=O&Up!#Db1!u=7!u82!}=$!#4N8!u=;!#V1TPp!u=,!u891!u8%Vp!z\,!u=<!u82!ym$!#6e=!u=6!#63'VO!#V@MSp+02Rp+02Q!u<:4!u<%!{1$!z1&!}%2!#IF/!u</!y3$!#6gB!uK1OOS4X!#VCD!&,}&S4Y!s>0!&-$3p!~C'!#6&2>p!#6&5=!#6&4<!#6&2S4Z!#HT~!#HTM24!#HTV9!#HTA8!#HT$9!#HTA8!#HT38!#HT=!sB$S4[!#HT3[!#HTW9!#HT09!#HTN9!#HTW8!#HT08!#HT3[!#HTD8!#HTP\Q3TQ4X!#9P=8!#hUNF3x2!&jZ$F!~wG!~I/!#9Y8nO!#TU%!#9Q=!}a'!{Q4!#9TNp+023!#9YT!#;k8!#;YV!u%+!#;\T!#9JP!#;\8!#;JV!u%+!#;MT\O2Q4U!#9;N!#96%+02Pp!#9;83!yB'!#93=!#Hu&!u<7!#96Kp!|v$!#hUE!&-'3p!#8x&7!#8x68!#8x4!#954<!#954;!#H94Q1@Q4YQ4Z!#9;~!#9;X!#3z$!#>lR!#>ZVp!xH'!#>]R!#5eJ!#H7-!|'$6!#H7-6!{:$!{FKXp+02!t1$Vp!{F99!#:~$]p!{t2!~22!#4:&!v#3!#Cv$!#6A=!v=1OOS4^!#UG[!u?&+02U!uD:!#=D%_p!u?A!#8j&!uD41p!u?Jp+02=!#3z'_!#5{-4^!#6;RYp!wq,!uN9:!#44&!{-/!uU7!uK73p!#;1E!uU+!#UP=!&+q&S4`!s>0!&+t62!&+t62!&+t42!&+t1S4a!#E{~!#E{N<!#E{V!&+gA2!&+g$2!&+gA2!&+g32!&+g=!sB%S4b!#E{3b!#E{W!&+g02!&+gN2!&+gW2!&+g02!&+g34b!#E{D!&+gP4c!#9#@[p+02Zp!}T$!}J9<!w;%dp+02Up+02Tp!}W<!}M75p!#ARE!}W+!#96?!&+wOG3x2!v6%G!#9?L!#6y8!#6g[p!}B$!#6jPS4e!#90[!u0&!wk$!x<97!x<%fp!uBA+02J!uG@!uBGp!yT$!#93&f!#93/e!#93R!#=y8!#=g[!u?+!#=jM!#9#;!&'962!&'962!&'962!&'942!&'93Q1@Q4`Q4a!#9&~!#9&X!#3iX!#3W[p!x$'!#3Zu!#Ej-!{f$7!#Ej-7!zc$!ziE^p+02!zW$\p!}<9?!}<%gp!{?2!v07!uy;!#g,$!#Nh=!v,+!#THT_p!u=,!u89!#<y%hp!#C^1!u=7!u8<1p!#Q#E+02!&'JT2`p!u=,!u89A!u8%ip!z\,!u=<!u8<2p!#MoE+02!&'Z'4iO!#TfMcp+02bp+02a!u<:D!u<%jp!z1,!}%2!#HB/!u<95p!#8\E+02IOOS4k!#TiD!&%S&S4l!s>0!&%V62!&%V42!&%V/S4m!#GP~!#GPN!&%FV2I!#GPA!&%F$2!&%FA2!&%F32!&%F=!sB%S4n!#GP3n!#GPWI!#GP0I!#GPNI!#GPW!&%F02!&%F34n!#GPD!&%FP4oQ3TQ4k!#8z=!&%FOH3x2!&mv$H!~IG!}s/!~I9>O!#R{%!#8{=!#[?&!{Q>!#uBE+02!&%TT!#;=9!#;'`!u%+!#;-J!#8tP!#;-8!#:t`!u%+!#:wJ\O2Q4h!#8eN!#8`%+02`p!yB9C!yB'!#8]=!#Gq&!u<A!#8`Ap!|v$!#fME!&#I62!&#I62!&#I42!&#I1Q1@Q4lQ4m!#8e~!#8eX!#3L$!#=hR!#=V`p!wr'!#=YH!#57J!#G3-Qp!x+&!#G3'8!zd$!zpK!|`$!~h$fp!zp9I!#:P$!{F4!}\2!#3d&!v#=!#Br$!#Jr=+02NOOS4q!#Sm[!u?&+02e!uD:!#<n%rp!u?A!#8<&!uD>1p!#d=D!#3L'r!#5M-4q!#5eRip!wq,!uN9J!#3^&!{-/!uU7!uKA3p!#ObD!#Sv=!%}M&S4s!s>0!%}P42!%}P,S4t!#Dw~!#DwN!%}@V2!%}@A2!%}@$2!%}@A2!%}@32!%}@=!sB%S4u!#Dw3u!#DwW!%}@02!%}@N2!%}@W2!%}@02!%}@34u!#DwD!%}@P4v!#8Q@kp+02jp!|~$!|t9L!w;%wp+02ep+02dp!}%<!|wA5p!#D^D!#8`?!%}POI3x!v0&I!#8iL!#6K8!#69ep!}B$!#6<FS4x!#8Z[!u0&!wk$!x<9G!x<%yp!uBA+02Z!uGJ!#cvA!#8]'y!#8]/x!#8]R!#=K8!#=9e!u?+!#=<C!#8Q;Up!#Dh5!%{I42!%{I/Q1@Q4sQ4t!#8T~!#8TX!#3;X!#3%ep!wR'!#3+k!#Df-Xp!wm&!#Df'9!z5$!z;E!v@$mp+02!%ei92O!|f%zp!zi2!v07!uyE!#d}$!#O[<!#RnTop!u=,!u89!#<K%{p!#BZ1!u=7!u8F1p!#cQ?!#R}S3!v1$!u=&!u89Q!u8%|p!z\,!u=<!u8F2p!#Qd?!#5/'|!#S4M33p+032p+031!u<:!+fB$4}p!z1,!}%2!#G>/!u<C5p!#8-;+02YOOS4~!#S7D!%yP'S5!|_-!%yS'S51!#FL~!#FLN!%yCV2!%yCA2!%yC$2!%yCA2!%yC32!%yC=!sB%S52!#FL252!#FLW!%yC02!%yCN2!%yCW2!%yC02!%yC352!#FLD!%yCP53Q3TQ4~!#8L=!%yCOJ3x!t0&J!#6CF!}E/!}s9NO!#QI%!#8M=!#Ye&!{QH!#a,?!#8UT!#:g8!#:Uj!u%+!#:X@!#D#P!#:X8!#:Fj!u%+!#:I@\O2Q4{!#87N!#82%+030p!yB9!%y1&!#8/>!#Fm&!u<K!#`D<!#dEF!%w942!%w9,Q1@Q50Q51!#87~!#87X!~v%!#<dR!#<Rjp!wD'!#<U>!#4aJ!#F/-_!wV+!#F0%3s1!&A}$!zDK8p+037p+036p!zD9!%vt$54!zr3!}02!#38&!v%G!#Ap$!#NS7OOS55!#R=Z!u?'+035!uD:!#<B%6!u?B!#7h&!uDH1p!#Pl:!~x'56!#4y-55!#FYR9!wq-!uN9!%vt&!{00!uU7!uKK3p!#N`:!#9K6p!#GZ$!~h%!~]~!~]N!%teV2!%teA2!%te$2!%teA2!%te32!%te=!sB%S57!#Cn37!#CnW!%te02!%teN2!%teW2!%te02!%te357!#CnD!%teO!#7s@;p+03:!|F%!|<9!%tb$5!|`$5p+034!|I=!|?K5p!#CR:!#8&?!%tbOK3x!uy&K!#81L!#5k8!#5Yo!}?&!#5]<S59!#7{[6!wl-!x=9!%tc$5:!uCB+02j!uHU!#ah7!#8#':!#8#/9!#8#R!#<m8!#<[o!u@,!#<_9!#7t8!%rl'!#?A,!&|E$!uLE!}79!|}p!uL%!#^E$!|~5!#LdQ3<!u+-!yy9]!yy%!sJ$6!u>B!u9Q1p!#3>5!#^<T=!u>-!u99^!u9%!sJ$7!u>B!u9Q2p!#Mr5!|1+<!#M+N@p+03?p+03!%pJ9!#:A$S5!uf$!yz&!|W2!#35/!u=N5p!#Ms5!#M,:!#@r~!#@rK`!#@rVe!#@rAd!#@r$e!#@rAd!#@r3d!#@r=!%s2$5>!#@r3>!#@rWe!#@r0e!#@rN!sb$S5?O2S5@!#@xQd!#@x0d!#@x3>!#@xDd!#@xl!|7&!~]$!|<9!#E2%A!|7B!~]$!|<Q4p!#YQ5!#@y?d!#@y1!#_Z9L3x27!ut$L!#38F!~b/!uz9[O!#M2%!#9m=!#mL&!}IT!#M<5!#9vT!#;w~!#;w/!u',!#;{6!#9hP!#;{8!#;iu!u',!#;m6\O2Q5;!#9ZN!|D9!|2v!u/,!|65!#9L7p+02;Q2{Q1@Q2xQ2z!#9]~!#9]La!#9]Vf!#9]Ae!#9]$f!#9]Ae!#9]3e!#9]15?O2Q5@!#9<Uf!#9<0f!#9<N!+\m$!#S0Re!#960e!#963?!#96De!#96l!#BL8!#B:u!{p,!#B>4!#9$=e!#d#1!{z$p,3PREg00J1!|&$!|#=4errv!ur0!|%$fc!{H,O=!,Ed$KJ!sr&2stQ2}p,1mO4S5B!sD%LZQ!,V],5C!s<%RDS5D!,J6$Q2Ig00SUS5Eg00TbS5F!tQ%1dO7S5G!x8$MQ2Ip,1mg00W3S5H!z#%g00Yf!tz&O1!y`,S5IO4S5J!t:%[KS5K!ue'm!u1%3S5L!sD%\\S5!t+'O2S5N!s=%]`S5O!s=&!ui$Q1LO4S5P!z+%g00^bS5Q!s}$!w?$loO2S5R!zt'C!s9$g00_hO2Q1!ur$S!sC&1L!tS%2S5!,WT$A!#38%!,b|,21O1S5UO1S5VO2S5WO2S5XQ!#mh%>g00a\S5YQ1L!sW$6O1S5ZO2Q1BO!$5A,,2tp!#=f$g00cE!'3y->Q5YQ!-'|&raO2Q1_!sf,g00dQ!x^$!#4U$!u/&Bg00eQ!,O925[O2Q2aQ5[!u9-7O1S5\!|p%!se+Q3>!s4%2aQ2CQ3>g00gkO2Q2h!s>&!}f&g00ic!t62O3g00jlQ38!sm$!s$3S5]O2S5^O2S5_O2S5`O2S5aO2S5!w1$cO2S5dO2S5eO2S5fO2S5g!#8s~!#8sLf!#8sVk!#8sAj!#8s$k!#8sAj!#8s3j!#KR=!sB$S5!wt$!#KR/h!#KRWk!#9<0k!#9<Nk!#9<Wj!#9<0j!#9<3h!#9<Dj!#9<lEp+03Dp+03Cp!#HP8f!#HP&!#BY-!#Dq1!#F{&!#9KV!#`y2!#9K?j!#9K15BQ5gQ1@Q5CQ5f!|[~!|[Nj!|[Wo!|[Bn!|[%o!|[Bn!|[4n!|[>!sB$S5i!|[4i!|[Xo!|[1o!|[Oo!|[Xn!|[1n!|[4i!|[En!|[mIp+03Hp+03!&+~92!&+~&3Cp+03Bp+03Ap!#CS1!#LJ&!|[V!#Pp3!|[@n!|[3!|R$1@Q5GQ5e!|[~!|[Nn!|[V33!|[A32!|[$33!|[A32!|[3!s8&!|[8!sB%S5j!|[4j!|[W!u:$!|[,!s5$!|[K!sb%!|[S!ue'A!s5,!|[2j!|[D!sj$!|[jMp+03Lp+03!%a+92!%a+&3Gp+03!xH$!#:m-!|o,!|[Z!#V?2!|[?32!|[3!|R$1@Q5JQ5d!|[~!|[M!xA$!|[T7!|[B6!|[%7!|[B6!|[46!|[>!sB$S5k!|[4k!|[X7!|[17!|[O7!|[X6!|[16!|[4k!|[E6!|[mQp+03Pp+03Op!|[8!~\%p!||$+03Jp!#:m1!|o,!|[Z!#W92!|[@6!|[3!|R$1@Q5LQ5c!|[~!|[N6!|[W;!|[B:!|[%;!|[B:!|[4:!|[>!sB$S5!+|[35l!|[X;!|[1;!|[O;!|[X:!|[1:!|[4l!|[E:!|[mUp+03Tp+03Sp!|[96!|['Op+03Np!#:m1!|o,!|[Z!#DS%!#ND'!|[@:!|[3!|R$1@Q5NQ5b!|[~!|[N:!|[W?!|[B>!|[%?!|[B>!|[4>!|[>!sB$S5m!|[4m!|[X?!|[1?!|[O?!|[X>!|[1>!|[4m!|[E>!|[mYp+03Xp+03!%jI93!%jI&3Sp+03Rp!#:m1!|o,!|[Z!#ND2!|[@>!|[3!|R$1@Q5PQ5!%WY~!%WYL!xA$!|[TC!|[BB!|[%C!|[BB!|[4B!|[>!sB$S5!%I335!%I3W!u:$!|[-C!|[OC!|[XB!|[1B!|[4!%I3D!sj$!|[j]p+03!x=$!%H%93!%H%&!{4%Vp!#:m1!|o,!|[Z!#ND2!|[@B!|[3!|R$1@Q5RQ5`!|[~!|[NB!|[WG!|[BF!|[%G!|[BF!|[4F!|[>!sB$S5o!|[4o!|[XG!|[1G!|[OG!|[XF!|[1F!|[4o!|[EF!|[map+03`p+03_p!|[9B!|['[p+03Zp!#:m1!|o,!|[Z!#ND2!|[@F!|[3!|R$1@Q5SQ5_!|[~!|[NF!|[WK!|[BJ!|[%K!|[BJ!|[4J!|[>!sB$S5p!|[4p!|[XK!|[1K!|[OK!|[XJ!|[1J!|[4p!|[EJ!|[mep+03dp+03cp!|[9F!|['_p+03^p!#:m1!|o,!|[Z!#ND2!|[@J!|[3!|R$1@Q5TQ5^!|[~!|[NJ!|[WO!|[BN!|[%O!|[BN!|[4N!|[>!sB$S5!,4535!,45W!u:$!|[-O!|[OO!|[XN!|[1N!|[4!,45D!t6&!|[hip+03hp+03!%Qt93!%Qt&3cp+03bp!#:m1!|o,!|[Z!#ND2!|[@N!|[3!|R$1@Q5XQ5]!|[~!|[NN!|[WS!|[BR!|[%S!|[BR!|[4R!|[>!sB$S5r!|[4r!|[XS!|[1S!|[OS!|[XR!|[1R!|[4r!|[ER!|[mmp+03lp+03!%1-9!~\%p!||$+03fp!#:m1!|o,!|[Z!#ND2!|[@R!|[3XQ5]g02=R!|T$O1Q!-tuM!s%DN!s%:!sA>!s%$!$Gv%!s$tS5sQ!$@C'O2Q3KQ!-yh$!-b,%>O1!s-+3Kg01K?S5tQ5t!sP,1!$Bl/3FbS5u!{U%g03GoS5vg03I4S5wf3O1!$Bt-O4!-dQ$J<S5x!sh&f3g03KAS5yg03LBS5zf2f1f0O3S5{O1S5|!-v@$!sW+Q2Cf0Q1sO2S5}g03MUQ5wg03NU!uL'!u]$~O4S60!{x'!$C,,abO2S6!$@b$!$BU$f!|u'AQ2Cf3g01:bS62Q1sg03O]S63!~O$:Q5{O!$$3$64O2Q2c!s]'!#5^$5}!sm/0Q5Z!sK-!-}Z&!/#x$O2O2S65!}2/i2M3rnd!}#$M!}A&0O2i2N2vs!s4$NO2S66i2O2av!s7$OQ61fJQ1>Q66!x-9Q!x%>Q!w|'Q5vQ5wf4!wr6!w<,f4Q!wP'!vt%!v`14!uq/4Q!v>,!u[1!uT3!uN%Q61f0!u+Z6!u+A6!u+@6!u+/6!u+L!tqR7!tqA7Q5yQ5zf3!{\&67O1!u%=7!u%/7Q!zd$Q!z_+67!z_%!u>G!w<%!u;K9!u;A9!u;&5!u;'8!u;?9!u;/9!u;48!u;G!u,I:!u,A:!u,&6f2!u,%9!u,?:!u,/:!u,49!u,E!w:%!u&B<!u&A<!u&&8f4!u&%:!u&?<!u&/<!u&4:!u&?!tt@=!ttA=!tt&9f5f1O3S6;!tt'!#7o/1!#7o$6<Q5~!u;&!u50=!u5/=!u54;!u51!#73,6!uo01!#730!/5q$1O2S6=Q2af1!#7=,!uu-!ws$!uw<?!uwA@!uw&<f8f4O3S6>!uw84!uw&?!uw:@!u=/@!uw4>!uw=?!#790!uw64O2Q2af4!ut9!uD0A!uD&=f9f5O3S6@!uD85!uD&A!uD:A!tb/A!uD4@!uD=!s`05!uD75!uD%5!uD6!#5A%!uD+C!uD&?f;f7O3!uA88!uA&B!uA:D!t_/D!uA35zf@f<f8O3!uI=B!sh/8!uI78O2S6CQ2af8!uL7!u%39!u%&D!u%:E!t?/E!u%6Af=f9!u%?!uk09!u%79!wL%9!t~4!wJ2Q2Cf;!t~$!t{:H!t9/H!t{6Df@f<!t{>2Cf<!t/$!so/<!u&7<!u&%<!u&5!td4I!ss/I!td6EfAf=!tdA=!td4=!td7=!td%=!td2!vf%!td1L!ss/L!td6HfDf@!tdA@!td4@!td7@!td%@!td2f1i2P3_H!#PK$Pi2Q2AA!s2$Qf1f0O2n20110!s#$12!s/&i2R1H!sK$Ri2S3_H!&@R$S!sX=!sS'T3_H!#<A$T!sSEU3_H!'${$U!sSC!#=<$!sL%i2V1x!sQ112V!s~-W3_H!s3%W!s~7!sS1X2_!ua%X!sRC!s+$O!sL=Q61g03P=p!#p1/Qp+032g03QmS6EQ!/Nb%>g03RTS6F!/QL,1S6GQ!s8&!/4X%1S6HO3S6Ig03S2S6JQ2[Q1>Q1d!#Z]$6!'+T$>O1Q2[Q2[g03SW!$gj%6Ff1!sI$f0!#Zk$dQ2[!#D4$g03T4!u?%O3i2Y1y!uR$Y!s+$VS6K!/Pp,6Gg01>6S6L!s{$GO2S6M!tr-Q6HQ!sB&HO2O<S6Np+03>O4S6OQ6IQ6EQ!/Ql'+03VO!/T84>!um&!sE%O1S6PQ6GO3S6QQ!uj?!tw%!s{&6P!tV'PO2!u70Q6MO<p+03EO4S6RQ6Qg03TUS6S!se&!/n:$6T!|Y%!t[,!s>$O2S6UQ!sR%!w^-V!sS'HO2S6W!sG'!x9+X!sF'!vP$Yg018@S6ZQ1_Q5VO2S6[!/L0$Q1_O2S6\!sU&5VO!/M$%Q5WO2!$|5$S6]!s/'^!sN&!s\%_g018hS6`g019DS6a!t,%f1O3pB0!~$$Z2Ha!xF$ZS6bQ6_Q6`!t9'!t-+pB1!sF$cQ!to%!/ow-6dQ!tk+!s>0e!u6'a!tu,f!s/'g!t8&!t`%!s^+!tg,!ta'h!ta0!sr,!ta'i!ta&2bO2S6j!tZ,2b!vG+2c!tP,k!s/'l!tP02b!tI5m!tI0!sk,!tI'n!tI'gO2S6o!tI-g!tI,h!tI,p!s/'q!tI1g!tI5r!tI1h!tI3sf1Q6Lg01>PS6tg01?6S6u!xf'O2S6vQ6\eS6wO1S6xQ6pf4Q!s3%yQ6kf7!s3&zQ6ff:!s3&{Q6]!#NX&Gg01?WS6|g01MJS6}g01N6S6~!/^#$N_S70Q1>Q2LO2S71Q!s?$Q!s:&JQ2K!xr$72!s9'KO2S73O3O3S74g01PFS75O2Q2:Q6|O1O3S76Q2Z!s3$g01@cS77!sx$7!t?%A_S78!~3$f2Q!sA2AS79Q1>f2O2S7:f2Q!sP&O4!s2/O4f1!s4,g01B=S7!/^#&1B[S7<g01C?S7=!s;'CjS7>g01DIS7?Q7?g01DiS7@g01EIS7AQ!sQ&Q7>Q!sG$Q!sB%mS7B!tj%G;S7C!vo$vO2S7Dg01G^S7Eg02G3S7F!sL%Q2S7G!sL$_O2S7HQ11Q5U!v4%I!tz$HES7JO7Q3VQ7?O1Q7<!tJ7Q!ta9Q!t\'FXS7K!vY$!tb%3O2S7LQ!tJ&ZO2O3S7MQ7EQ7DO4Q!t@1!t%>Q!s[&F!s2$HQ19O3S7N!si&O8O8g01Ik!sg,@O2S7Og01JMS7Pf0f2Q6LQ5tg01K_S7QO2S7RQ1d!s9%L?f0f2O2Q7QO3dg01Lk!u#$Bf!v@$SO4S7Ti2[4__ffpB212[i2\8__varmap!s8$\i2]5__wit!s5$]i2^4__!/+u%^i2_4__!-gS%_!{j'Af1Q5WO!#kw$Cf1!vA$S7U!tZ$!s:%2!s:$!~z1!}]'^!s+$_f0p,2abp,2pvfEp+03BO4i2`7__arith!t^$`i2a7__sat39!s7$ai2b!s7&7!s7$bi2c!s7&5!s7$ci2d!s7&3!s7$di2e!s7&2!s7$e!s='f!s=&4!s7$f!se'g!s=&6!s7$g!t5'h!s=&8!s7$h!t]'i5cstr1!s5$ii2j!s5$0!s5$ji2k4cstr!s4$ki2l5ESBJ!sC%li2m4ESB!s4%mf`Q!#>5%RQ6QQ6TQ6UQ6VQ6WQ6XQ6YQ6[Q6^Q6bQ6cQ6dQ6gQ6hQ6iQ6oQ6qQ6rQ6sQ6jQ6lQ6mQ6nQ6xQ6kQ6yQ6pQ6zQ6fQ6{Q6]p-!#4#$!#3f$!#3a&Q!#30$1O2Q!~Z&!|Y:g01IGS7V!|uT!|\'BO2S7W!{}$L!{o&S7Xg02L`S7Y!sf7f3O6!}#/XO8Q7OQ7T!vW$[!s+$\!s+$]!zt'n4__p!{&%n!ug&1@Q2!-@?$6=!zK4nf0Q1Ap+03!${q/p!#|B&dO!ya%`!xc%!y$%!yE%!s+$d!s+$e!s2-f!sD-g!sV-h!sh-i!s+$j!s+$k!s+$l!s+$m!xx[!xl/!y+/x!xr$y!x~$!xx4!s%,GQ6|Q6}!#:R0MO2S7ZQ74O3S7[Q!#:;0!yU,!#9p+!ya&3O2S7\!#9k/!sM+!#:O%4!s]64O2S7]f4!s]-!s2-O4O4!z_B!zCB!#8/$xO2S7^!zC$I!#7w3!s}W!#94$L!t-'!u<$_O3!t0$^!t0K!|c:!{{96O6S7`!udH!04q%2S7a!t_$_!#9w&!#:dJ!uT+aO3g01QUS7bQ!#:f/!}IC!#97$i2o4__!-[?%oi2p4__!-9#%p!}c1!s%+Af3!#9b/!yn%c!#qU%f6!sH$!yL%!/ud&C!s7'e!#9v6!#9|1!s+$o!s+$p!~i-Q1B!~[$O2!#:C%!~s'!#3&%4outp!#:T$=!#3#$!#8d$!#3#~!#3#,O8!/oZ$Y_S7fQ1DQ2Xg01ZcS7g!#O<%g001EQ1cO1S7hO3p,1m!#NW$!%:h$1\LS7i!#]P%!s?&g01]PS7j!s9,!#[y'!t3'Q!t-%WO1Q!s|/X!$-q$!sw0XO3Q!sr,X!sp$!$1M~!$1MKU!$1MVZO!$1M@Y!$1M$Z!$1MA!&;:$!$1M-!s8%!$1M8!&%a$7!$t`37!$t`XZO!$1M/Z!#TR$!$1MH!/m{$!$1MR!ue&A!s5,!$1M07!$t`EYO!$1Mj44p+043p+042p!$1M8UO!$1M%!s4$!$1}-+03jp!$;n+!$1MY!$ET2!$1M?Y!$1M1!};2Y!};2Z!};6[!};0[!~,+!sJ/\!sJ0\!}]~!}]PY!}]W^!}]B]!}]%^!}]B]!}]4]!}]>!%r&$7!$ub37!$ubX^!}]1^!}]O^!}]X]!}]1]!}]4!$ubE]!}]m8p+047p+046p!}]9Y!}]&4!s'$1p+040p+03op!}q2!}]Z!$FV2!}]@]!}]3!|k/^!|k0_O2p,3SAtg01^Vp,1m!/zn11zp,2sT!0<A&!0AP$9!#=H$a6Q2GQ2H!}6&!0So'zO6S7m!sJ%bA!st$!0Am+!sh%3S7n!sG%c!}u&1Sg01d\!sn'WO2Q!'f]$T!0Bl&4S7o!sZ%gB!sZ'!s{%3S7p!xs$!/t+'1WQ1BO3S7qO1S7rg01hQ!u{'!sC$!/oy%!#^?%Q2Wg01lC!yW$!0=^+O7!#a>%7sQ1@Q!'jL$T!~L$g01ngg020;S7t!vR%!vD,O5S7u!sK$21!%Xu%!vb1pvO5S7v!sI%2S!v[/W!t2%4S7wQ!&}>$!s},3S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S8!&E9~!&E9L3^!#62Vc!#62Ab!#62$c!#62Ab!#623b!#62=!sB$S82!#62282!#62Wc!#620c!#62Nc!#62Wb!#620b!#6228!&VJD!sj$!#62i=p+04<p+04!&'593!+c]&!#6X&+045!#AK2+04!zGY!$L25!#62?b!#622mQ8!z`$7nQ8!&%C~!&%CL!xA$!|[Tg!|[Bf!|[%g!|[Bf!|[4f!|[>!sB$S83!|[43!|[Xg!|[1g!|[Og!|[Xf!|[1f!|[43!|[Ef!|[mAp+04@p+04?p!|[9b!|[';p+04:p+049p!#@I1!|o$!|[Z!#K1-!vt$!|[?f!|[3!|R$1@Q7oQ7~!|[~!|[N!%fLV3!%fLA3!%fL$3!%fLA3!%fL33!%fL=!sB%S8!,cy38!,cyW3!%fL03!%fLN3!%fLW3!%fL03!%fL38!,cyD3!%fLl4Ep+04Dp+04!%fL93!%fL&4?p+04>p!#:m1!|o,!|[Z!#Tz2!|[@!%fL2!|R%1@Q7pQ7}!|[~!|[N!%fLV3!%fLA3!%fL$3!%fLA3!%fL33!%fL=!sB%S85!|[45!|[X!%fL03!%fLN3!%fLW3!%fL03!%fL385!|[E!%fLl4Ip+04Hp+04!%fL93!%fL&4Cp+04Bp!#:m1!|o,!|[Y!#Sx3!|[@!%fL2!|R%1@Q7sQ7|!|[~!|[N!%fLV4!%fLA4!%fL$4!%fLA42!|[3!s8&!|[8!sB%S86!|[46!|[W4!%fL04!%fLN4!%fLW!ue'A!s5,!|[26!|[D!sj$!|[jMp+04Lp+04!%fL93!%fL&4Gp+04!xH$!#:m-!|o,!|[Z!#ND2!|[?4!%fL2!|R%!#Xw/7!-8]~!-8]L4!%fSV4!%fSA4!%fS$4!%fSA4!%fS34!%fS=!sB%S8!&ib38!&ibW4!%fS04!%fSN4!%fSW4!%fS04!%fS38!&ibD4!%fSl4Qp+04Pp+04!%fS9!~c%p!}'$+04Jp!#:t1!|v,!|bZ!#NK2!|b@!%fS2!|Y01@Q7uQ7!&Fs~!&FsL4!%fZV4!%fZA4!%fZ$4!%fZA4!%fZ34!%fZ=!sB%S88!|b48!|bX!%fZ04!%fZN4!%fZW4!%fZ04!%fZ388!|bE!%fZl4Up+04Tp+04!%fZ94!%fZ&4Op+04Np!#:{1!|v,!|bZ!#Da%!#NR'!|b@!%fZ2!|R%1@Q7vQ7y!|[~!|[N!%fZV4!%fZA4!%fZ$4!%fZA4!%fZ34!%fZ=!sB%S89!|[49!|[X!%fZ04!%fZN4!%fZW4!%fZ04>!|[49!|[E!%fZl4Yp+04Xp+04!%fZ94!%fZ&4Sp+04Rp!#:t1!|o,!|[Z!#NR2!|[@!%fZ2!|R%1@Q7wQ7x!|[~!|[N>!|[W!%fZA4!%fZ$4!%fZA4!%fZ34!%fZ=!sB%S8:!|[4:!|[X!%fZ04!%fZN4!%fZW4!%fZ04!%fZ38:!|[E!%fZl4]p+04!x=$!%fZ94!%fZ&4!{4$Vp!#:m1!|o,!|[Z!#NR2!|[@!%fZ2!|R%1!&Tj+!1C-$sO!&Ta$S8;!wI&!14`%1SO2S8<!14],1Sg0251S8=O2S8>!14X/1SO2O2S8?O2S8!x8'8>Q5WO2S8A!$#t$6?Q7q!tN$!1>;33V!s8$O3S8BO2S8C!~U$r!ta&6eQ1A!$f^+Q22!xu+!uC$2WQ1!'f5&!u7,WO2!u4/WQ2!t[$D!u/1!$C?'AQ8D!t~$!y;'1000S8E!sy$q!$p^&29DS8F!tW'!vX%G!t{'!t[$!sD,2W!z:%!zY$1Q8GO1S8H!v;%g02:^S8I!sR'!s\+!tY$g02<8S8J!sD6!th'Q8HQ2aQ!sJ8!tX'!t+,!sL'!&ii,000!wz%KO2S8LO2S8MO2S8NO2S8O!#6l~!#6lL!%lkV4!%lkA4!%lk$4!%lkA4!%lk34!%lk=!sB%S8P!#6l3P!#6lW!%lk04!%lkN4!%lkW4!%lk04!%lk38P!#6lD!%lkl4ap+04`p+04!%lk94!%lk&4[p+04Zp!#@~1!#7$+!#6lY!#T\2!#6l?!%lk28;Q8OQ1@Q8@Q8!,@U~!,@UL4!%lkV4!%lkA4!%lk$4!%lkA4!%lk34!%lk=!sB%S8Q!|[4Q!|[X!%lk04!%lkN4!%lkW4!%lk04!%lk38Q!|[E!%lkl4ep+04dp+04!%lk94!%lk&4_p+04^p!#@~1!|o,!|[Z!#TU2!|[@!%lk2!#?7$8<Q8?!|[~!|[Q!%lkV4!%lkA4!%lk$4!%lkA4N!|[4N!|[>!sB$S8R!|[4R!|[X!%lk04!%lkN4!%lkW!ue'A!s5,!|[2R!|[EN!|[mip+04hp+04!%lk94!%lk&4cp+04bp!#:m1!|o,!|[Z!#TU2!|[@!%lk/!#C}$f0!|[,1@Q8AQ8M!|d~!|dN!%ltV4!%ltA4!%lt$4!%ltA4!%lt34!%lt=!sB%S8S!|d4S!|dX!%lt04!%ltN4!%ltW4!%lt04!%lt38S!|dE!%ltl4mp+04lp+04!%lt9!~e%p!},$+04fp!#:v1!|x,!|dZ!#T^2!|d@!%lt2!|R%1@Q8CQ8L!|[~!|[NR!|[WW!|[BV!|[%W!|[BV!|[4V!|[>!sB$S8T!|[4T!|[XW!|[1W!|[OW!|[XV!|[1V!|[4T!|[EV!|[l51p+050p+04op!|[9R!|['kp+04jp!#:v1!|o,!|[Z!#NM2!|[@V!|[3!#[D$qQ8B!#Y|&UQ8BQ7q!s5'V!|s~!|sQV!|sW[!|sBZ!|s%[!|sBZ!|s4Z!|s>!sB$S8W!|s4W!|sX[!|s1[!|sO[!|sXZ!|s1Z!|s4W!|sEZ!|sm5p+054p+053p!|s9V!|s'op+04!s9$!#;,-!}/,!|sZ!#Ne2!|s@Z!#D68UQ!|[%1@Q8EQ8K!|d~!|dNZ!|dW_!|dB^!|d%_!|dB^!|d4^!|d>!'eo$8X!|d4X!|dX_!|d1_!|dO_!|dX^!|d1^!|d4X!|dE^!|dm9p+058p+057p!|d9!+%d&53p+052!#;62!|x,!|dZ!#Nn2!|d@^!#:Y2!|R$1@g03U8Q7tQ39!%Yg+p,1SQ8=O5S8Yg03VFS8Z!sJ'T!sJ,WQ2WO5S8[!}B~!}BN!$p6V4!$p6A4!$p6$4!$p6A4!$p634!$p6=!sB%S8\!}B4\!}BX!$p604!$p6N4!$p6W4!$p604!$p64\!}BE!$p6l5=p+05<p+05!$p694!$p6&57p+056!#;]2!}V,!}BZ!#OL2!}B@!$p60UQ8YQ3KQ2|Q2|!v^$d!1x6&Q34!'Ui'!%fd-S8]Q2_Q2|f0O2S8^!#yH%!$}M%SQ2Cg013AS8_f0O1Q7tO2S8`O3!wa$>Q2CQ!s@%g014RS8af!,~v$8b!wK%S8ci2q3blk!wC$qQ!~@~!~@P!$qsV4!$qsA4!$qs$4!$qsA4!$qs34!$qs=!sB%S8d!~@4d!~@X!$qs04!$qsN4!$qsW4!$qs04!$qs4d!~@E!$qsl5Ap+05@p+05?p!~@9!$qs&5;p+05:p!#=91!~T,!~@Z!#Q12!~@@f!#FB72|Q8c!~@2!~$+!yF$e!~$5Q8_f1!}{+f!}{21O1Q8af!x}$S8g!wg$!}d~!}dP!$r|V4!$r|A4!$r|$4!$r|A4!$r|34!$r|=!sB%S8!'ZJ38!'ZJW4!$r|04!$r|N4!$r|W4!$r|04!$r|4!'ZJD4!$r|l5Ep+05Dp+05!$r|94!$r|&5?p+05>p!#=[1!}x,!}dZ!#Qz2!}d@j!}d8!}[73O2S8i!}[94!}[+j!}[24!}[%!-7{$8kO!$7y-!sg-5!sg+l!sg25!sg%5!sg%m!~B~!~BS!$tcV4!$tcA4!$tc$4!$tcA4!$tc34!$tc=!sB%S8nO2S8o!~E2!'+3W4!$tf04!$tfN!sb%S8p!~HT!$ti04!$ti4!'+6/S8q!~K9!$tll5Ip+05Hp+05!$tl94!$tl&5Cp+05Bp!#=f1!~_,!~KY!#Sa3!~K@n!~K<!}B/7!}B+r!}B28!}B%!,~,$8s!}B%1!2VH&8o!x<%~O2S8tg03WU!%TG$52O1Q7hf!{@$Hf1Q!&4'$6IQ6Np+04ZO4!&1T4!s[$!&1T<52O1O1S8u!&1T$8v!&1TG!s{$8u!&1T%8uO!&1T84aO4Q8v!&0W%+05!&]:$!&1I05!$sf&!%tAx!%fv3!%nM:!2c=$NO1S8wO1S8xO2S8y!sJ08wO2S8z!s^1NO2S8{!s:'Z!s/'1Q72O3O3S8|!}G$3!%oG$!tJ28yQ74!sB&S8}!sE&!s//!%ox'!s$%S8~Q!%p%7!&'1+9Q1>f5O2S90!%p%-]f3!%oU+S9!s'$!%w:BQ!%w5W!%nq1OO2S93!%nq%a!%w@&94!slBaQ7b!sr4!2ws%2S95O3S96!st+7!%olCg01R<S98!uGU96!u1$G!x]$uO2S99!%q/&!%z6E2vO2S9:!%z609;O7S9<!%qop7O6S9=Q9<!%szb!w2%hO2S9>g02DAS9?Q93!%sta!tA@WQ7EQ9>!v>+!u[<8O6S9A!tT/!t=WL!zK2BQ97O7S9C!%sy$O8O8S9D!%t$F!s+$o!s+$pi2r4__x!#;?$!2Kf$ni2s4__p!#;_$s!#4?9!#=6$Cf0f4O2!+;w$af1!s8%2O2O2S9EO!$TO&7c!$TC,f1!#=O%f7!$Tn'f2f4O2S9F!sN/!#=6%!#7q$f6f!,zv&AQ1Bf7O2!&_X+f5f6!tP%6Q2Cf5f7!#=q&!%uE5!%uQH!2wm$n!s+$sS9G!&%K&5D!#Jr/2x!#@o-5!,r%$9H!sO2f!#Bz&fBp!,AX%4]p!#Ie&@O<!wk$`i2t!&/}$5!&14$ti2u!s7&!&&Q$ui2v!s7&!&02$vi2w!s7%4!&21$wi2x!s7&!%w'$x!s='y!s_&!&01$y!se'z!s=&!&2+$z!t5'{!s=&!&2+${!t]%!s+$!%w-<2Q3:Q1@Q31Q!2g[&2O!2g[$Q33Q!2fx02!2Sf%YGS9I!#>k%4O1f3O2f0!si/4!si<5O3!#H=$1Ap,1S!xq/p!2zC0!2yX-!,0&$!s$+S9JO2S9K!zq%Lf1g016WS9MQ2[Q2[!#c%0pQ2[f!2uc0S9NQ1!#cD:f1O3Q8^O3S9O!#Aa&_f0O1!&XW+!#b\&!#E^%q!s-&!2vS-Q9M!tR2!sC/!t[1P!t[=!&JY-3S9QQ!#dp'!td+8!td%8!td4fBg00l7S9RQ!t149Q!#P5%BO2O3S9S!sz,BO1f7!sz%7!#Dw%B!#Dw$!$i4$9T!w=%UO2g015cS9V!#CJ$!uW0!u,-!uu4g03ZMS9W!2yU-1O3Q6L!sN1O2O3Q9PeQ9RQ9SQ9Ug02EKS9X!2zh1R!x8;0O3!u]&CO2O!&'<$1f>!t1-p+04`O6!#Fa2`!#Fa78!#Fa@!2w$$9Y!#Fa$9Z!#FaH8O1Q9Y!#Fa%9Y!#Fa:gO4Q9Z!#Fa+9!#Fa6!s;$S9[!#Fd~!#Fd3!#FmF!s%'8xO1S9\O1S9]O1S9^O1S9!/XO$9`!s_%g02IfS9a!s1%JO!sl$k!#Bn'bQ8zO3S9cQ7!#Fm+S9d!tM99_O2S9e!#G+,!s[/f!s[&!s/,d!s/4!sJ=!t93^O2S9g!s:1\O2S9h!s:&9cQ7[!#Hs,S9i!sq3!ty+!so+9hQ!#IP/S9j!u+O!sS+i!#IX2!s$;!#ImB!s<68!#J'%8O2S9kO4f5!&:p/7O2S9lf8!#J5-m!&N5&!#JS,!sS$6O2S9n!&;,GV!#EI[QO2S9o!#Bz/!#JDL9o!#H@%!#9{$pO3S9q!&9G5!#LXs!u2%~O2S9r!s4'VO2S9s!#Lc1!uBNrQ93O3S9t!u7L!#LHWqQ7EQ!#L=I!#L2$9o!vqM!tIF6!#JsJ!sr@oQ9?!#P:,!xt$5\!#<0$u!t0J!v^Xt!v^Ur!v^+S9v!#Ogp:O6S9wQ9v!vnc>Q9?Q9s!#OW`!#O&<;O6S9x!t#-!#N6-!s$'!#N;R!#N3$i2|4__x!#bT$|i2}4__x!+k'$}i2~4__!13U%~!#N]$!#NU?!#N^/f7!#NW/7Q9J!#Mi&!#N}&7!#5|$yf2!sO%2!s;%!''o%!#N^+9!sb$!#N\-9!so%!sD$:!sD&Cf3!#Ze$z!#Nu';Q!'#F$!{A$!sv,;!#G$$!su,;!tf&f>!sK,<f:!sK1<O!#Ox-:f<!#Ox-;O2!'#$+f9f:O2S9{Q2af:!u8$!t1%O2S9|!#O~C!#P>Z|!s+$}!s+$~!#PP-!#PM'J!#PM1!&&@$!#l#35GO1O!%{},!sa$Q8afTO1fIQ8_!s/$BfHfkfKfLp!,O}%4cp!#h0&FOC!z<$`!#Nz,u!#O\$!s+$w!s+$x!s2-y!sD-z!sV-!#OdGQ9Ue!&Pb$O4O1i302HSpB0130Q31Q9LO1S9}eQ9}!#No&2pv!#J:-!#oR$1ZO2S9~!wm$:0f3!#Gs2a!#Gs79!#Gs79[!#Gd$:1!#GdH9O1!sZ$!#Gd$[!#Gd:hO4Q:1!#Gd+:!#Gd6:!#gG|!~?&!&\b3!#A4$:!&hN-S:!#d\Z9B!#>7GM!#8g+:3!#5q':3!#5aH!#4Y/0f1O2S:4!#\5+!&gS$!xx$5!sK&1f!s5$6!#4X$7U!sD%7!}U5f0fJ!yy%B!&\\/!{m~!{m&!#W]&8O2eO1i312HX!{n$1Q31Q:0O1S:8eQ:8!#5=%!3Br'O2S:9!s;$!#5#$!3F$K24!#Wx0!s$1!t+-:!#8E&yQ2v!#6#$!#6i%yg00nF!#7u&g00oS!3Sl9WO1S:;!t102!t1+!sz1Q5H!sx'Q5HQ1r!sP<g010_S:<!sU+:!'0i$!sU/!sR-21S:=!sR,=!sR3!yL'>!s,%?!#Zb3|f0Q2}!#XK1!sg+!u4&!$=m':@!#UC$S:AO2S:BO2S:C!x++!#Zh+!%;&$p+04QQ:9Q9!&}2$L!#:b$af:!sG$!#5#2c!#5#7;!#Ut@!wF$S:D!#56%E!#56H;O1Q:D!#56%:D!#56:jO4Q:E!#56+!'D^$!#561!s;$!#Uq{Q1!#UnN9]O2Q7[!#t]&!&d~A\!#Q/+!#Q%%5Q!#PQ2!sE0!&e/&9n!#Q,/:FO4f8!#Qt4!sR%k!sR/!&eAI!#O4b{O2S:GQ!#tf3!#O%L:GQ9>O3!#MDh!#LA%sO2S:H!#Je/!s}a!ui-21O2S:I!&ot&MQ2tO1S:JO2S:K!u|&L!#NlgrQ7EQ:!&iUhL!sr$G!srh_Q!#u=~!#u=+!&i]'Q9w!#Ls-B!#Lof!#Lg$!#L_$!#LW/!#LNB!#rJ$!#t-25f!$1Y%Q1AQ5sf7O2S:L!sU&9Q!y5%Mf2O2Q9{Q1Af4!'V0$dQ1>f7f!-1A%6Cf>!si$f7f8O2S:N!#JG~!&v5-5M!#JA-p,2lo!'b@-!#JI4J!#JI4MfLQ1LfKp!/{6%!/UX$7fBp!$3V&IO@!wb$!#AN~!#AN,!#jP%Rf0O1Q!#<,$:?Q:B!#<6+;!x1%;!#<6%f0Q:?g016=S:O!sI&!'Gp'1SO2!#R_$!y::!#8v0!$-~'8{Q7[O3S:P!#8|[6Q!#b1$!#8|96Q90O4f6Q7]!#8C]9A!#3JD!#_^'sQ7_O3S:Q!#7^h!#7S$!#9J%PO2S:R!#7^r1WO2S:SQ!#7K'a!t0g:RQ7EQ:S!#5ca!#[F89O6!#6=W:QQ7EQ9:!#6=-!tj/!xTDg02DhS:TQ!#=B%!#;1$RO2S:U!#=A'S:V!#7'm!#\P%i324__p!}o$3!|}A@f6Q!'n>$Cf3!$'>+AQ5sf5!#Hx&f7Q:JO2f3O2Q:NQ1@f!%\A$AQ9!#KW$!#Z}$Q2af5Q1Jf6!u]$!$'Ke!#6j$!#Z#%pB1132f0Q:>Q::!th%!#6S6!%v+%f=!#7%:!$Ey,1Lf=f<p!0p3&dp+01hf1O>!w?$`!#5R0B!#KU%:A!#5R+!'T;'!#5R'2|Q:@!#Kv+1!#Kv11!#Kv5!$Wm$!sz+A!sz%A!sz,!sq%3!sq24!sq6!$N'+A!$M_%!sI4m!t:/E!t:%E!t:-A!$D>%!s_4sO2g03[V!vl$p,2!,=&'f9p+02Of5O7g03]9!$Nf$8_f9!#~q$!/[T'!'F3$8_f!%z:%!,8~,!s;%Q!,9`0A!sU$a!sU-A!$#s%:!t$%!%};$:W!'zY/!uS%:W!#b^,!tB+!s$'!ux,J!ux%J!x0-!tt'<!tt7=!tt<=!tt4=!tt%!s?$S:X!tt7X!tt2=!tt0!tJ2>!tJ<>!tJ4>!tJ%!%vx$:Y!tJ7Y!tJ2>!tJ,!v>,N!v>%N!y8-!t`-@!t`<A!t`4A!t`%!$6$$:Z!t`7Z!t`2A!t`-!t'/B!t'-9T!sp69T!sp2B!sp'!uP,R!uP%R!{b0!t-%D!u34E!u3%E!u3%[!u37[!tA2E!tA+!so/F!so%!%b5$:\!so7\!so2!sR$!u0/!'TS$fV!u00!t,%H!t,%!-zZ$!t&5!sK%I!sK%I!s?%!t:0I!t:&!#CA'Y!t:%Y!t:$g017OQ8_fJ!xf+!vQ%!s8$!s5+!s@-!y=%L!sU&S:]!#8e0g019hQ8_fK!sw'!&p^&Q5Z!%kL$:^O!s9'!sp&2CQ62Q5Zg01;?S:_!t0/O2Q:]!$1^$!t-&;\!sF/!'X'&!t[$`!yk,!tv%M!tv+a!sQ%:a!s|&!su+<C!sO/Q2a!tw&!#^V$!s4$!sr%N!sr+b!v+%:b!sN$!sr/j!sO/Q:^!u^&!uI%O!|j/!sZ+=P!sB0!sZ+!tC%P!s>'!s2%!s^'!sx&!sD+!sV+Q!s8,f5Q6LQ6tQ!'U@$!vk'`e!$<Y$!+-#&!v,&!#[2L8yQ!#I+K!#Yz$0!$Od/:cf2Q9m!#I/,:F!#ZN-!'@go!#Hg'!#Fm$tO2O3S:d!#H#,lO2S:e!#H#gWQ7b!#{@dw!#K8L!u9&5O2!#K@%f!#K@h!t+0}O2S:g!#JAreQ7EQ:g!srhf!sr$d!sr3!#HY-!#X`~!#X`3AQ9z!$FB%!'|m&1@f:Q!#}l&6f4!#9?&A!#}K$:JO2!sN%Af:f;O2S:h!sC&9!#wB$Cf8f:!#9+$af6Q1Jf7!#HdJ!#XV`!#Hd9!-42%fc!#Hd3!#{b%!s['!#{g$!#Hr0cf;fGfbp!/#$&NfKO?!#Hq$i332H0pB21!'WN%0i341q!s7$4i352H5!s2$5i362H4!s2$6i372H!sU$!'XM$!sa&Ri386!$Ll$!s<$8O3i392B5pB0139i3:2B4!s2$:!'q=11!'sd33;2B!#N?$;!sRE<2B2!sR$<!sRE=2B1!sR$=!sR?!uD%>2!'ud$3>i3?2!'uC$3?!s^+0!t2733i3@2Hb!s2$@!sRC!td$1!sL7!'ti+33f0O1n21!sD'2!u#$!s'$!sF/!u>+!sF-!#A&+!$Kh'!#A&$g02AN!'0B&2g02B0S:iQ7qg02BS!s?+S:jO2Q:jQ5tQ!sE$Q9I!'>>%1G!s+$H!}<'SQ1LO4!s=2!$$k$9~!s?6!{J&!{T'p+05>O2S:k!sR61SQ9KO4Q2:Q2XO1S:l!$A`&S:mQ5tQ2Z!s?$f1Q:l!sd5WQ8DO4Q:lO3S:nn!vf%0020000O3f=O2f1!uR$RQ3!$Rv%Q1S!#QS,LO2O2!$tP%!$S?'2pv!sI,!$'A$O1S:o!sL1!uS$!sN,:k!sN'p!sN1!t>/!$S[$O1S:qQ6`O2S:rO2S:s!#vD4fO4S:t!#vG5>!#vG@>!#vG$!$lx%:!$lxI>O1Q:!$lx&:!$lx;mO4S:wQ:!$l{,?!t>%x!#D\%!tV+!&Di%S:y!$+`~!$+`1!$+KD!$>^9!$+KH!#]I%LQ:UO3S:z!#>b3g02GVS:{!#@5N!#=$@z!#uNT!#r}&O7O6!#=DHS:|!vo'qQ!$--&1Jf0!#;_%!#Ng'1Jf1!s:$!$;b'!$c@$g02H]S:}!#;p:S:~f0fOQ1LfF!$-;~!$-;59RQ:oQ:sQ!|[%!z|%:xQ!zV~!zVW!yJ::3O6S;0!#Bh';0!x@J;1!tY&:5Q!w^'Q:7Q!wj>;2f0fO!#5T$G!wl~!wl;pQ:r!wl~!wl-!#EJ?>!$V4;!$y>'8z!$xe%!$x^9!$Yc&Q8{!$Xa/;3!sP&!s//!$V71!$UwH!$'n'!#OS%lf9!#OS0!$+$D9!$Ui%9O2!sW$3!sQ29!#PW+9!$+#S!#4U?CQ1>Q:;O2Q9?Q7W!#OLa!$yxP9>O3S;4O!#s^m!$%-i!$V0&!#P,&!$&yh:G!$,~O!$SEV;4Q!$SE/9;O7S;5!x>[xQ;5!ukb95!$+r~!$+r,95!#=/G95Q!${^-!#S`-!#8E89CO6S;6!$,`0!#T&ni3A4__!2<9$3!+De$n!#5lBdQ1>f8!#iF-2Cf1f5!#>L,!s8%!#TB&!$,x$:Mf:!$,n$!#e?&f5!#Kz$!$Q{+5!#?J%f?!sK,6!$Rm26!#?q&!tW$9f;!$RH-:O2Q:hO2Q9|!#;&4!s+S!#U8S3A!#U>'2x!#My$L!#T{2!#UJ-MO!$-]3PfO!#Jq&BfNp!0},%!0C_$:p!-pG%4ip+05Fp+05L!$R&~!$R&6RQ:qQ6`!#A~~!#A~|!$O:`!#93'p!$>H,O6S;!~#,;7!#BwJ8!|^'@Q!$OA/!$\w'!#C5'1@Q!$O>&2Cf1!sH5!#CK69!#CK$1SfH!#CJ~!#CJ51j!#>]'!#VI':mQ:l!#T7$ei3B2W!#W~$B!%b+$r!&]e,!&]w&6L!s1'f0!~K&!&^92f0O3S;:!s?%Q;:!sK2!%,J$f!#Rz&!ss&2!4v+0!%nE&f3!%n='!&_P0f5Q!&_H+;;!wY&;;!&&q'!#U;-Q1SfF!#5Z$F!#VR=!sI+!#VR&!#VO6!sK+!#Y7/G!xi%!sY3!tF/!#VZ&!sH2W!sH,8D!sH&6`!su&2O2i3C3IW2pB113Ci3D3IW1!s3$Di3E3WBK!s3$Ei3F3EWB!s3$Fi3G4EWBJ!s4$Gi3H3EBW!s3$Hf!$~p-!4zM1_Q2Rf0!2JR'!wy0B!sG+1!sG4!s=$2O!x1:!sF&3O2!x9:!sG&5O2!xA/<!xA'<!xA,!%j[Df7!%-=%!sI'!#\t%!%j2&D!$S'%S;=!%+W&!y?3H!wU%H!y?>!sI+!y??!sK+!y?0I!y?<!s{,!y?;!sH+!y?8f2!v8A9!v8';!+mZ&!sN9:O3Q!%b~2WQ!%bo'D!$1m&!vU2L!tk%L!vU>!sI+!vU?!sK+!vU0M!vU<!s{,!vU;!sH+!vU90!v#;<O3Q!%[J2WQ!%[;'DQ!%[$4WQ!%Zq'D!$3w$!vD2P!tZ%P!vD>!sI+!vD?!sK+!vD0Q!vD<!s{,!vD;!sH+!vD?!uZ&r!uZ,s!#\k&!sk$S!sk%S!sk&S;>fNQ!%9O7!%9:$!%8r2!$+N'!%8r:fC!%8i4fD!%8`/!wV'!x@6D!~{/!tC+U!tC%U!%8Q4:Q9R!t2&C!%9l0;?!t5>C!%67':O2O3S;!&sE'_f:O1fT!t?%TQ:W!vD%AO2Q9X!#5f1CO2S;B!s;+!ua'1G!%7f&!%;q&W!+bG$O3i3I1opB013IQ:OQ!%9M2!tf%q!s>%fCfCO3S;CQ:}O2Q9VQ!s1$!%9<$!%8?$O3!ur+!tC6Q;!&z$$3e!#8E,f@O6Q;?eQ9RQ;@Q;Af6!#Kn3!$^O1!%T:-!#ZQ<!%Tj'9a!s+$bQ72O3!sX0!#ZG,!#ZC8]!+D|1:cO!$]yx_Q!$]cX7_!#XN%D!#XNh;DQ!%++k!$ZV%!%'n3!%#;&!#RXXQ!y33@!+Bo$1!|0%1Q7eO!#~}+4f5O2Q7c!#Ps'5Q2Cf2!$}@&1@Q7dQ2af4Q9zO!#~o:!#PK=f0Q2W!#58$af;O1fUQ8_!s/$1f2f3!+C&&Q;A!$y-/J2HW!}+$JQ31Q;>O1S;EeQ;E!#u,2!~V+!#8K<!sI+!#u,';FQ!#8N5!sN+!#8N/U!#4n%1S;GQ!#8Q2!t%,!#u;&;H!sK2W!sK,!#8T&S;I!#u`$;JO2S;KO2S;LO2Q:|Q:~f0fUQ1LfL!#L9&!~V$FQ;LQ;1Q;2f0fU!uN%M!sH0GQ;K!$NY5!+c1+!}i':f1Q91!}]y!#^V$!}]-`!#]mh>!|13!#RRQ=Q9!#rz%!|dZ!%0==@!|X&0f3!$ba$!$0Z$!|[$3f!1[>$f7Q2af3Q9FO!#R'7!|UC!%+m/!zm&!#<Q'2yO2!#Ya/!/O|&5VfU!{C+!#Y7$8!yH-HQ;JQ;8Q;9!yj%1SfN!yi0IQ6`!u_,!%#Q>\O4S;M!yhC;6!#V:+6!wOO!w40:4Q9EO2S;N!#V577c!#>>$O!#V1=!v~%f0Q2W!uo$Wf1O!%WI$`!#U%,O4i3K2XWpB213Ki3L3EN!#4C$Li3M2E!s2%M!$/<@2Ri3N3LB!sS%N!sSEO4blk!sT%O!$/qAC!s+$D!s+$E!s+$F!s+$G!s+$Hi3P2bw!s2$Pf0O1Q8BQ!#Q:3@O!'5m,!sE/!s;&!#Q69!sD&!#Q4:!sc'!#Q2,P!#Q2&P!#Q2'g03^PQ!#ID1!$VC+!#7w;!sI+!#ID>!sK+!#7t/F!#7t&!#7q3!s{,!#ID:!sH+!#ID88f0!#Zh,!uq+2!%%T%!wwFn10113I!$4c$1210!2nr$!&&i$gf@fVfUO6!zM$H!s+$I!#\d0n!#\d%!st$Bf0O1i3Q1ei3R1nn102!yT$!$5j%13Q1113R!{\$!%a<$0Q!%_%':!%\J$ei3S2XK!t:$Si3T2XP!s2$Ti3U2XS!s2$Ui3V2NB!tB$Vi3W2N!%7W$W!z{20!$9H12g03^oQ7hf1Q2XQ1pQ2Xf0Q7hO3S;Q!x~&3F!~V%f!yY$Rf3!wI%3g00<:S;S!sD/!%[K$;Ug003[!$'+$Q3KQ2X!t,$@!t0'g006>S;Vp,2HA!$5n$g0084S;W!5I?2O4O2S;XO3S;Y!sh-Q!sc0Q!s^2!57:$O2S;ZO3S;[!s_$dQ2Xf3!$8n+!uN+0O3S;\Q2CQ;\Q!uF+!s<$]O2S;^O4S;_!#P%$1BQ!s;%!z4&pB!,OP+!u\+!tx%!tE/4Q!sg$!s\1Q:}f0!sY<6!sY1!ur,1Q;!+\G%!s6+Z!#P+'2Xf7!uY,;R!uL$RQ!w_$4!u9,T!s{&!tP$!sm%3!s}24!s}2:!vX64O3S;a!t2$a!vX,!s<$b!t?1b!u<35!t,2;!t,65O3S;c!t,$c!t,,!s<$d!t,1d!uD37!t,2>!t,68O3S;e!t,$e!t,,!s<$f!t,1f!u2+!ss$?!ss69O3S;g!ss$g!ss,!s<$h!ss1h!tx+!ss$A!ss6;O3S;i!ss$i!ss,;O3!sp&3Y!$@x/!s^+<O3S;j!s^$j!s^,!,A2$4S;kQ2XQ!~6+;R!#ex+!y#%!tp'!s_'?O3S;l!#Ab,i3X3Hx'pB113Xi3Y3Hiv!s3$Yi3Z2ivpB013Z!wI%Q;kQ7h!wJ&!#3L+!u+6=O3S;m!u+$m!tK,=!u+'nO3!#8E+!sE'Q;n!'H@&!u&1>O3!%7`$\fG!$@&150O4S;o!$@&5HO!$@&?!5aM$;p!$@&$;q!$@&HHO1Q;p!$@&%;pO!$@&857O4S;rQ;q!$@&+I!t>%s!uR&!tV+I!$@&%;t!#uR^f1Q6vO1Q6kf4!s0&pf7!s0&ff:!s0&!%fW9!&+0,!&'G,!%zL%!,&y$7RQ7S!#CR%!#~lR!#IZ%Q!%wL,Z!%wL>W!#H5&!sL-fY!#?f&Xp!/:#%!&X0$Pp+05V!%wI&!s+$!#z_~!#z_%M!#8g21AQ;\!#ik+;^!#8c-f?!#`&&Xf?!#79+!#<u,!}L$ufG!sf%G!|F$uQ;l!sl%f;Q!{I%!yj%;sQ!yDa!#{pA!#KZ5!#KJD9C!#Y]/!#KJV;NQ;O!#Js=!~n+QO3fY!v[,QO3fC!#K-&!x--!%0>~4O4!$yn%!#Jq$!%Jc$YfBf0fAf@O!%[Y$R!#C2>!,Ie'X!sLCi3[2H!|Z$3[!sxH0!$Vt1!,K,/213Q!u&%Q31Q;UO1!#FW$Y!s+$ZO3O5i3\2Hx!s6$\!sw$VQ1>Q8t!#G=+!&>=-O3f1!#]W,12VQ3Y!sW$n!wh$@Q2nQ1Af0!~S/O2Q!69?$p+054Q1DQ1FQ1!66F$!67P'!66X4\f1O4Q!65P&Q!659$Q2AQ2Bp!&XW%!&Gz35!%G3$!&Gz,!s8&!#L0'!,74$!%[B,!#xp$F!sQ&!&Ay$GQ2HO;!+nY-f3O!+nV/!/sr$!#Wa+!t+&!#53/!&MF$;vO2f!&B2&!vt/f6!vq<!&M0~!&M0I5!1[nV5!1[nA5!1[n$5!1[nA5!1[n35!1[n=!sB%S;!3vg3;!3vgW5!1[n05!1[nN!sb%S;xO2S;y!&M0P5!1[t05!1[t3;!3vmD5!1[tO!&M,@Sp+05Rp+05Qp!&M,7!{F%p+05Mp+05Lp+05Kp+05Jp!&Ml4!&M,V!&YB2!&M,>5!1O-/i3]2OTpB113]i3^2MU!s2$^i3_2IZ!s2$_i3`2FM!s2$`i3a2NO!s2$ai3b4noutpB013b!wB&1BQ8nO2Q8q!#4{/3!#4{LQ8p!#4|>4!{n8!2-435!2-4=!sB%S;z!{n4z!#58'0!#58<!sq0!{Y$!#5H15!#5HD!&'U$;{!#5H9Q;v!#5I9g03``p+057Q;{!2|7$If4p!'qD/Op!'M^&KO:Q1@Q!/J5,Q5EQ!$@/$7Q3?O7!|+$MQ2!zD$7Q5HQ5I!,lj%!/IV%!'%-%ab!#4^$5!sS+O2Q!/IE$!sH&!/IF%!|['!tG<8!tG58!tG:8!tG78!tG/8!tG3!#8b~!#8bL5!#8bV:!#8bA9!#8b$:!#8bA9!{r4!6:N1Q;xO2Q;y!#8AU:!#8A0:!#8AN!%9}&!#8;P9!#8;09!#8;3x!#8;D9!#8;lTp!#8@+!#8;85!#8;&Np!#8@@!#8;Y!&j\2!#8;?9!'2'1!}G8:!}G5;!}G:;!}G7;!}G/;!}G4!s~/<!s~:<!s~7<!s~/<!s~1!~E~!~EN9!~EW>!~EB=!~E%>!~EB=!~E4=!#;9=!%Bh$;!3qk3;!3qkW!u:$!~f->!~fO>!~fX=!~f1=!~f4!3qkD!sj$!~fjXp+05!|q$!1i'9!#4g$p!#DI+!#Z6&Op!~z2!~fZ!&jw2!~f@=!~f2!}G+>!}G:?!}G7?!}G/?!}G2!sf1@!sf7@!sf/@!sf/!~,~!~,N=!~,WB!~,BA!~,%B!~,BA!~,4A!~,29!2m=39!2m=W!u$$!}s-B!}sOB!}sXA!}s1A!}s39!2m=D!sj$!}sj!w~$[p!#d|$!}s8=!}s'Vp+05Up!#>81!~/,!}sZ!'%n-!vt$!}s?A!#=[2!|u,B!|u7C!|u/C!|u0!sM/D!sM/D!sM,!}B~!}BNA!}BWF!}BBE!}B%F!}BBE!}B4E!#<I=!%Rx$;}!#<I3}!}TXF!}T1F!}TOF!}TXE!}T1E!#<I3}!}TEE!}Tm`p+05_p+05!1[D9!#3U$p!}u$+05Yp!#<~1!}h,!}TZ!#Ho%+05Gp!vt$!}T?E!}T3!|n'F!|n/G!|n,g03b!#v7$!#VQ8!1[\$;~!#UX%S<0!um&D!z|%!~W$bp+05ap+05]p!#5$1!v15!#KF2!|_MI!|_B!1XN$5!1XNA5!1XN35!1XN=!sB%S<1!|_3<1!|_XI!|_1I!|_OI!|_X!1XN05!1XN3<1!|_E!1XNOfBp+01Zf!$7&%hg03d!xc$HQ;~!sC&p+04bfEp+04_O7!-K>$g03f>!sN2!sI%!'\d$O7g03h!xQ$!{u$!#6C$p!#:Z%!3e;$!z/$!#QF$fCp+!'Gn$!'g<9!'S]E+050g03ie!#9^$!xF$!vL,p,4junkp,3OUT!u/%<0!|F,!u9'Ap+059!%BQ2oO4S<2!$%M5G!$%M@!6d]$<3!$%M$<4!$%MHGO1Q<3!$%M%<3O!$%M96O4S<5Q<4!$%M+!$&e$<6Q!$'y%pO2S<7!$wm~!$wmS!$N-:XQ9BO7S<8!#{?'<8!&G@R2nQ:!#@:%6=Q:6!#d//!&Fk'!}g:!'|f$<9fW!$v\~!$v\4O=p+04gQ!yv%!x?%<6Q!w}y!$-,+!x$m!&#&84O6!x@$!$$V+B!$$VM!%-1-@f2!xE%:6!$$]9!,v8'Q<9!%&\-Q!x<$!$$Y~!$$Y3p+04fg03k@!#lB&H!$A|$!$BS0pp,2hd!$A}$!6l>%2HRp,3HAH!#5q$,2PXp,2PNp,2PCp!+#f$4HRELO@OLOMi3c3ST'pB013ci3d3MI!s3%d!$N;De4AUX!sT%e!sTEf4ERR!sT%f!sTEg9ALLOCINJ!sY%g!sY?21!20z$3!xp$3!xp$3!xp$3`!s+$a!#8%&!+&f$!#8j+dp+01Hf0O;pB2!sf'Ei3h3E!$Hh%hi3i2E!s2%i!u-Ej3LB!sS%j!sSEk4blk!sT%k!$Qt@!$-33!st3Wi3l3IWP!ss$l!sS'1!%]b9!sL$!$Mv%!tuC!$-41!u=6m3S47!ss$m!sSEn2SI!sR$ni3o2S!$TJ$o!s^C!uGG!-T63!sL-i3p3IVT!t;$pi3q3_H6!s3$q!wlEr3_H!%bf$r!sSEs3BLK!sS$s!sSC!s+$P!sLHS!sLHT!vdC!s+$U!sLHW!sLHX!w^?!%d7$t2M!$T_$ti3u2WM!s2$u!uFG3^!sL?!~R%212Qi3v2AL!}v$!-|3$Pi3w2A!$Sk$w!zPEx4SP!sT&x!sTEy4LOS!|u%y!sTEz3ATL!sS$z!voHS!sLH!xWDi3{3AU!$:]${!y+~!y+B!tm=|2H!vb%|!sR?!yX%}3OU!#39$}i3~3OP!sl$3~!s`C!t:$!$=I$!3M6$:!s+$;p+02df0!$pa$f4O:!u1-;!sO-!s[%8p+02`f0f4f5f6f7!sU'!{$G!tL;Y!suZ!tl:R!su>1!tlUK!suZ!tl:D!tlq=!tlq6!tlp1o!tlp1h!tlqh!tlqa!tlqZ!tlqV!tlqO!tlqH!tlqAf0!7HW&!suG2122i403OHFpB0140i413O!#;K$41i423ODJ!s3$2i434OCAP!s4$3i444OUT!tZ$44i453OPL!s3$5i464PV!sj&6i473PV!sN%7i483PV!u=$48i493PVI!s3$9i4:2!#Bh$4:i4;2F!se%;i4<2C!sd%<i4=3RCV!s3$=i4>2Q4!s2$>i4?2Q3!s2$?i4@2Q2!s2$@i4A2Q1!s2$Ai4B3MSG!s3$!#=z$Fi4C3ES!t7%Ci4D3EB!u9%Di4E3RQ!uo%Ei4F3SQ'!s3$Fi4G4EWL!sA%!#@^$Gi4H4ESB!s:%Hi4I2I!ts%Ii4J2R!tB%Ji4K2DT!s2$Ki4L2HO!s2$!#>S$_i4M3EH!si%Mi4N2I!uk%Ni4O2EN!s2$!sW$!xg8B!#LO+i4P2zr!sV$Pi4Q4ist!u1%Qi4R2s!t0%!t&$3!6zd$7i4S3x3!vE%Si4T3x3!wh%Ti4U3x!t9%4Ui4V3x!tL%4!uU$2!u1$2K!s+$!s~$2!x;$2!-uc$!um$2!ym$2E!s+$D!s+$Ci4W3x17!so$Wi4X3x1!xg%Xi4Y3x15!s3$Yi4Z3x1!xP%Zi4[3x1!xQ%[i4\3x1!xR%\i4]3x1!u4%!#UN$!x?$2!%\Y$@i4^2!'1F$4^i4_2!'1`$4_i4`2!'Y/$4!vW$2?!s+$>!s+$=!s+$<o").
Qed.
  End Narrow.

    (** J6U's header loop exit record at hp (ICall6h's hd') *)
    Definition hdoutR : GzHeader.gz_header :=
      snd (snd (InflateHead.inf_loop_h ivar_16 flush
                  (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))))
                     hp, hd))).

    (** J6U's run of the head-erased twin at hp, its frame narrowed to the exit record (ICall6hp.inflate_fl_Rh after F3) *)
    Definition infl_JRhN (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      let r := snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)) in
      exists (regs' : bvmap 5 word) (m' : mem) (nout : Z) (sh : inflate_state),
        InflateHmBridge.brel (sh, r) (fst (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)), r)
        /\ 0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m'
             (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdoutR)
        /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegs))
        /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
        /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
        /\ FlGen6p.rkeep (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' FlGen6p.FL_KEEP
        /\ (nout = zlength (zr_output r) /\ -4 <= zr_consumed r <= zlength inb
            /\ FL_IREP m' (FlGen6p.IP pv S W) (iset_head sh hp)
            /\ izs_cells FL_MSGA m' pv (inp + zr_consumed r) (zlength inb - zr_consumed r) (outp + nout) (out_cap - nout)
                 (zr_strm r) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook
            /\ ExSmallIface.holds DPImg.psegs m' outp (zr_output r)
            /\ (W = 0 <-> is_window_blk sh = None)
            /\ MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm r)))
        /\ InflHdSp.hrep6 m' hp hb hdoutR /\ ZiHdKept.hrel hd hdoutR
        (* F2: the machine's exit length is the header run's *)
        /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
             (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))))
                hp, hd))))).

    Lemma hshort_of_hrep6 : forall (M : mem) H hb' g, InflHdSp.hrep6 M H hb' g -> ZiHdKept.hshort g.
    Proof.
      intros M H hb' g R6.
      destruct R6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & BX & BN & BC).
      unfold ZiHdKept.hshort, ZiHdKept.bshort. unfold InflHdSp.obuf6 in BX, BN, BC.
      split; [| split]; [destruct (GzHeader.gzh_extra g) | destruct (GzHeader.gzh_name g) | destruct (GzHeader.gzh_comment g)];
        try exact I; unfold ZIface.zlength in *; lia.
    Qed.

    (** a twin at a changed length, where the first state's length is dead (F1: live_length, or NAME / COMMENT) *)
    Lemma SEQ_set_length_r : forall u1 u2 l, InflateIeq.SEQ u1 u2 ->
      (InflateIeq.live_length u2 = true \/ InflateIeq.hlen_live (is_mode u2) = true -> l = is_length u2) ->
      InflateIeq.SEQ u1 (iset_length u2 l).
    Proof.
      intros u1 u2 l (C & K & L & R) HL. split; [exact C|]. split; [exact K|]. split; [| exact R].
      intros X. assert (X2 : InflateIeq.live_length u2 = true \/ InflateIeq.hlen_live (is_mode u2) = true).
      { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in C.
        replace (is_mode u2) with (is_mode u1) by congruence. replace (is_flags u2) with (is_flags u1) by congruence. exact X. }
      change (is_length (iset_length u2 l)) with l. rewrite (HL X2). exact (L X).
    Qed.

    (** SEQ through the bridge onto a twin at a chosen length: the length clause is the caller's (F1 at hp <> 0, where
        the hooked run's NAME / COMMENT length is not the plain run's) *)
    Lemma SEQ_relen : forall x p c l, InflateHmBridge.brel x p -> InflateIeq.SEQ (fst p) c ->
      (InflateIeq.live_length (fst x) = true \/ InflateIeq.hlen_live (is_mode (fst x)) = true -> l = is_length (fst x)) ->
      InflateIeq.SEQ (fst x) (iset_length c l).
    Proof.
      intros [hs hz] [ps pz] c l (B1 & _ & _ & _) SQp HL. cbn [fst] in B1, SQp, HL |- *.
      assert (Eh : hs = iset_length ps (is_length hs)).
      { rewrite <- (ZiInflHmU.iset_length_eta0 hs) at 1.
        change (iset_length hs (is_length hs)) with (iset_length (iset_length hs 0) (is_length hs)).
        rewrite B1. reflexivity. }
      revert HL. rewrite Eh. intros HL.
      unfold InflateIeq.SEQ, InflateIeq.SEQX in SQp |- *. destruct SQp as (H1 & H2 & H3 & Hr).
      split; [exact H1|]. split; [exact H2|]. split; [| exact Hr].
      intros X. exact (HL X).
    Qed.

    (** THE R CASE at hp <> 0: J6U's narrowed run of the head-erased twin (F3's form), the model's facts, and F1 as named
        premises (the length clause at the entry, hlenq, and through one dispatch step, IDISP_HL) *)
    Lemma infl_R_core_h : forall (ans : option (Prog.blk * (Z -> Z))),
      InflateIeqHW.IDISP_HL ivar_16 flush -> InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      snd (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush) = None ->
      infl_JRhN ans ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepP.hfp HA (is_head ist) hd a) ->
      infl_goal_h.
    Proof.
      intros ans IDH CARi HLq HI0 ASK JR MR INB N4 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & _ & _ & _ & IVT).
      pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
      assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
      { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
        unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
        repeat split; try exact INB; lia. }
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      (* sT's run, and the head-erased twin's (the head erased from it) *)
      destruct (InflateIeq16.SEQ_INFL16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
      pose proof (InflatePHead.inflate_p_head ivar_16 ans sT (mkZCall inb out_cap z) flush 0) as EHP.
      pose proof (InflateCarInflate.car_p ivar_16 eq_refl ans sT (mkZCall inb out_cap z) flush CART ZC N4') as CARJ.
      pose proof (ZiInflHmU.inflate_p_ibw ivar_16 ans sT (mkZCall inb out_cap z) flush) as IBJ.
      pose proof (InflateIeq16.inflate_p_keephead ivar_16 ans sT (mkZCall inb out_cap z) flush) as KHJ.
      destruct (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) as [[sTs zT] aT] eqn:EPT.
      cbn [fst snd] in EASK, ZEQ, SQR, EDT, EHP, CARJ, IBJ, KHJ.
      unfold infl_JRhN in JR. cbv zeta in JR.
      rewrite EHP in ASK, JR. cbn [fst snd] in ASK, JR. subst aT. specialize (IBJ eq_refl).
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ0 EWBJ0 EWLJ0.
      (* the model's run asks nothing either, and its header record is J6U's (M1) *)
      assert (ASKi : snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = None) by (rewrite <- EASK; reflexivity).
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmU.hm_noask_brel req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans G ASKi) as (x & RUN & BR & _).
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct Ui as ((SR & _) & _). destruct SR as (Mr & _). change (is_mode (iset_head ist 0)) with (is_mode ist) in Mr.
        unfold Inflate.inflateStateCheck. unfold HEAD, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; lia. }
      assert (HD : snd x = hdoutR).
      { rewrite (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ x Hc RUN).
        rewrite InflateHmBridge.went_W1M.
        destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
          as (_ & EG & _).
        exact EG. }
      destruct JR as (regs' & m' & nout & sh & BRJ & NO & FM & MS & E10 & E2 & E1 & EK & (EN & CRJ & IR & IZ & HO & WIFF & DT)
                      & H6 & HRL & HLF).
      eapply (infl_R_shape_h x regs' m' RUN).
      { replace (ret_pc ra) with (Z_to_bv 64 (bv_unsigned ra)); [exact MS|].
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAE & _).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        rewrite ERP. apply Z_to_bv_bv_unsigned. }
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
             x31 ER. subst regs'.
      destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HD |- *. subst hd'.
      pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
      assert (EZ : zT = zr) by (rewrite (ZiInflHmU.zret_eq _ zT ZEQ EDT); exact (eq_sym BR4)).
      (* F1 at hp <> 0: a NAME / COMMENT exit's length is J6U's header loop's (hltie_hp, M1), so the machine's (F2) *)
      assert (HLT : InflateIeq.hlen_live (is_mode ist') = true -> is_length sh = is_length ist').
      { intros HM. rewrite HLF. symmetry.
        exact (hltie_hp flush ist sT (mkZCall inb out_cap z) hd hp _ _ _ _ IDH CARi ZC N4' SQ HLq HI0 HP0 Hc
                 RUN HM). }
      cbv zeta in MR. rewrite <- BR4 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
      rewrite EZ in BRJ, E10, EN, CRJ, IZ, HO, DT.
      (* the post's twin: the machine's exit state with the model's head *)
      destruct BRJ as (B1 & B2 & B3 & _). cbn [fst snd] in B1, B2, B3.
      assert (Eh : sh = iset_length (iset_head sTs 0) (is_length sh)).
      { rewrite <- (ZiInflHmU.iset_length_eta0 sh) at 1.
        change (iset_length sh (is_length sh)) with (iset_length (iset_length sh 0) (is_length sh)). rewrite B1. reflexivity. }
      assert (EHI : is_head sTs = is_head ist) by (rewrite KHJ; exact EHD).
      set (sJ := iset_head sh (is_head ist)).
      assert (EsJ : sJ = iset_length sTs (is_length sh)).
      { unfold sJ. rewrite Eh at 1. rewrite <- EHI. destruct sTs; reflexivity. }
      assert (SQJ' : InflateIeq.SEQ ist' sJ).
      { rewrite EsJ. apply (SEQ_relen (ist', zr) _ sTs (is_length sh) BR SQR). cbn [fst].
        destruct (InflateIeq.hlen_live (is_mode ist')) eqn:HH; [intros _; exact (HLT eq_refl)|].
        intros [XL|XH]; [| discriminate XH].
        (* off NAME / COMMENT: the live length, the plain run's, the twin's and the machine's *)
        pose proof BR as (B1' & B2' & _). cbn [fst] in B1', B2'.
        set (P := fst (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush))) in *.
        assert (XP : InflateIeq.live_length P = true).
        { change (InflateIeq.live_length (iset_length P 0) = true). rewrite <- B1'. exact XL. }
        pose proof SQR as (CS & _ & SL & _).
        assert (XT : InflateIeq.live_length sTs = true).
        { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in CS.
          replace (is_mode sTs) with (is_mode P) by congruence. replace (is_flags sTs) with (is_flags P) by congruence.
          exact XP. }
        transitivity (is_length sTs); [exact (B2 XT)|]. rewrite (B2' XP). exact (SL (or_introl XP)). }
      assert (CARsh : InflateCarDef.CAR sh) by exact (InflateCarInflate.car_brel sh (iset_head sTs 0) CARJ B1 B2 B3).
      assert (CARsJ : InflateCarDef.CAR sJ) by exact CARsh.
      assert (ESBJ : is_self_blk sJ = is_self_blk sT) by (rewrite EsJ; exact ESBJ0).
      assert (EWBJ : is_window_blk sJ = is_window_blk sT) by (rewrite EsJ; exact EWBJ0).
      assert (EWLJ : arr_len (is_window sJ) = arr_len (is_window sT)) by (rewrite EsJ; exact EWLJ0).
      assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
      pose proof SQJ' as SQJ0. rewrite EsJ in SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX in SQJ0.
      destruct SQJ0 as (ECJ & _). change (InflateIeq.icoreq sTs = InflateIeq.icoreq ist') in ECJ.
      unfold InflateIeq.icoreq in ECJ. injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
      assert (EBL : inf_blks ist' = inf_blks ist).
      { unfold inf_blks. rewrite <- ESBq, <- EWBq, ESBJ0, EWBJ0, ESB0, EWB0. reflexivity. }
      assert (E1' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 1 = ra) by (rewrite Z_to_bv_bv_unsigned in E1; exact E1).
      assert (E2' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 2 = sp) by (rewrite Z_to_bv_bv_unsigned in E2; exact E2).
      assert (CRZ : -4 <= zr_consumed zr <= zlength inb) by lia.
      (* zlib 1.4: J6U's kept registers are the same fourteen, listed in the 1.4 frame's order (FlGen6u.FL_KEEP) *)
      assert (EK' : forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
                getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31) r
                = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r).
      { (*               (G10 speed,     ; proof only): the fourteen listed registers are FL_KEEP's in another order: one
           case per register, each closed by walking FL_KEEP (left; reflexivity | right); was tauto over 14 x 14 register
           disjuncts (49.4 s u at zr12) *)
        intros r Hr. apply EK. unfold FL_KEEP. cbn [In] in Hr |- *.
        repeat (destruct Hr as [<-|Hr]; [repeat (first [left; reflexivity | right]) |]).
        destruct Hr. }
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's: the twin is the plain run's state on sT
         up to its length (EsJ), which keeps the pair (ZiKeepRq); the hooked row keeps the model's (ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - rewrite EsJ, ZiKeepRq.rqp_set_length.
          pose proof (ZiKeepRq.inflate_p_rqp ivar_16 ans sT (mkZCall inb out_cap z) flush) as K. rewrite EPT in K. exact K.
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      exact (infl_post_Rh hdoutR HRL (hshort_of_hrep6 m' hp hb hdoutR H6) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
               x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m' nout sJ ist' zr NO FM E1' E2' E10 EK' EN IR EHJ
               IZ HO DT (ZiInflCarP.isk_ranges_of_car sJ CARsJ) (ZiInflCarP.isk_inv_of_car sJ sT S W CARsJ IVT EWBJ EWLJ)
               ESBJ EWBJ EWLJ SQJ' RQJ EBL ESB0 EWB0 MSG Q1 Q2 Q3 Q4 RCV CRZ FB H6 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF).
    Qed.

    (* ---- the D case at hp <> 0: the hook's side ---- *)

    (** the hook's pre at the W run's exit, the W frame narrowed to the exit record (ZiInflWP.infl_W_hookpre) *)
    Lemma infl_W_hookpre_h : forall (hdx : GzHeader.gz_header), ZiHdKept.hrel hd hdx -> ZiHdKept.hshort hdx ->
      forall (m1 : mem) (nout : Z), 0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m1
        (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdx) ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> outp + out_cap <= ab ->
      munch (wl0 nout ++ U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdx)) m m1 /\ wmono psegs m m1 /\ StoreOk.mem_grows m m1
      /\ hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) tp fc lo ab.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHP ()) [] "#&4pp%1p%2p%3p%4p%5p'2p'3g0084g03lVp,2hdf0O2g03m^f1O1g00b<S10g00GIS11g00C:S12Q!s%1g00C_S13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g01R`Q10Q11Q15O1O1O1pB1000g000PS1;g005cS1<g00<WS1=g00=3S1>f0O2S1?Q1=f0p,7out_capO2O2g01SBp,1mf2g00>lS1@g0000S1AQ1:Q1;O2S1Bg00XAS1CQ!s1$7TS1D!sD%g00b_S1EQ19g01TFS1Fg00F_S1GQ19p,2spO2S1Hg00B\S1I!uu5DDS1J!s4$JQ!u~'KO1S1L!uW%!s$%S1MO2O2Q1MO4Q!tV$Q!tQ'Q!tL$p,2pvO2Q!t13J!s~/N!sw/O!sp<4outpO2f1O4g01Tcg01Ukg01W8!t4$p,1Sp,1WO3g00a?S1P!tD'!t5&Qg01XES1Rp,2sTO1O2S1SO2O1O3O3!s\$2NS1Tp,2hpp,2hbf5!s@+BBS1UQ!x$$;]S1V!t@$g032<S1WO2S1X!uY4!s%58!tV%Y!v`1Z!s/'[O2Q1=!snF!s%%!wd+!wX0!s$7S1\!wN&O2g00@WS1]Q1>!s:&g00EGS1^p,2LBQ1H!s=$Q1WO4!t\$Xp,2abO2Q1<Q!s]&!wO&S1_Q!v3$Q1V!s;&!{'/S1`Q!uJ+\!s\+O2S1aO2S1bQ1^Q!{=$?I!tJ$p,3LBLO3S1c!tU$!sx3!t^%`!t^&f2Q1b!tc$_Q1aQ1<g01Y_S1dQ1@Q1A!yN$!|4$eg03nhS1ff;!~^$1ES1gQ!xV0?O3O1O3!|~$<O3!ss%\LS1hg00HiS1i!sA1]PS1j!s9&2g040JS1kp,2rcp,1dp,2stQ1cf<p,4errv!{#%g041\S1lO2S1m!s9%Q1FQ1H!|'75!x-1nO2S1oO2S1pp,2tpp,2fcp,2lo!v+%<O2O2O2f0!v+%p,3PREg00J1!td1!w--p,1m!tn&p,2ra!~s$!t'8=!uk$0KJS1q!su&!uW%p,1mO4S1r!sG%LZg00Mkg00O7S1sg00P@S1tg00QAS1up,1dO4S1v!xV&2S1w!s_%RDS1xQ1tQ1uQ1ig00SUS1yg00TbS1z!tw%1dO7S1{!sW%UmS1|Q!w\%g00W3S1}Q1Cg00XaS1~g00Yf!uR&!xa$ZkS20Q1~O1O3S21O4S22!sp%[KS23!vB'm!uf%3S24!sD%\\S25!t6&O2S26!s=%]`S27!s=&!vF$Q1HO4S28!zM$=g00^bS29!s}$O1!sH$O2S2:!sE%!|<$2log00_hO2Q1HO2S2;!sC'H!{F&S2<!s9%!s6$Q1PQ1Q!y@$J!s%-!#53'2=O1S2>!s2%?O1S2@O2S2AO2S2B!u+%:fS2C!#8j$a\S2D!z8'6O1S2EO2S2FQ1>O3S2GQ1<Q2CQ1:!x~$!z}'0cEO2O3S2H!sF';Q2DQ!#9I&raO2S2IQ1QO2S2J!sr&K!tK%dQS2L!yo$O1!uM$!uc%>g00eQQ1s!xl%!y9&2MO2Q1]Q2M!um-7O1S2NO2S2OO2O2S2P!sk/f^!sk4!tU$R!#4e&VQ2Qg00gkO2!vj4N!vU%SO1S2TO2S2UO2S2V!u0%iB!#3Q$!so$?Q1]f0!sa$YO1O2O2i201bpB0120g00ic!tU2O3S2Wg00jlQ1vQ!tb%XO2S2YO2S2ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2!vs$!x}$cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2j!ts$!#5X$eQ1ff@O1Q!#5C2D!#5C,AO3!sY$h!{4&!s7+!#54$AO2Q!#5/6A!#5/'mQ!#4@DrQ!tg&wQ2i!tp3D!tp6H!tp-E!tp3E!tp0E!tp:E!tpP!tg+{Q2h!tp3H!tp6L!tp-I!tp3I!tp0I!tp:I!tpP!tg'22Q2g!tp3L!tp6P!tp-M!tp3M!tp0M!tp:M!tpO!tg+24Q2f!tp3P!tp6T!tp-Q!tp3Q!tp0Q!tp:Q!tpP!tg'26Q2e!tp3T!tp6X!tp-U!tp3U!tp0U!tp:U!tpP!tg'28Q2d!tp3X!tp6\!tp-Y!tp3Y!tp0Y!tp:Y!tpP!tg'2:Q2c!tp3\!tp6`!tp-]!tp3]!tp0]!tp:]!tpP!tg'2;Q2b!tp3`!tp6d!tp-a!tp3a!tp0a!tp:a!tpP!tg'2<Q2a!tp3d!tp6h!tp-e!tp3e!tp0e!tp:e!tpP!tg'2BQ2`!tp3h!tp6l!tp-i!tp3i!tp0i!tp:i!tpP!tg'2GQ2_!tp3l!tp6p!tp-m!tp3m!tp0m!tp:m!tpP!tg'2HQ2^!tp3p!tp6t!tp-q!tp3q!tp0q!tp:q!tpP!tg'2KQ2]!tp3t!tp6x!tp-u!tp3u!tp0u!tp:u!tpP!tg'!#Di+2\!tw3x!tw6|!tw-y!tw3y!tw0y!tw:y!twP!tn22PQ2[!tw3|!tw5p+01A!tz-}!tz3}!tz0}!tz:}!tzP!tj'2RQ2Z!ts2!t_%!tv8E!tv,p+01B!ty2!s:/j!s7,!u#8!sA$!u&P!ty'2VQ2Y!u&6E!u&9I!u&1F!u&6F!u&3F!u&=F!u&P!ty'2WQ2X!u&6I!u&9M!u&1J!u&6J!u&3J!u&=J!u&PWQ2Xg02=R!sr$O1!#\~N!s%DJ!s%:!sA>!s%$2SO1!s$wS2kQ!#TT'O2g0430p+01Qp+01N!wR$p+01K!ws$g017OS2lQ1HQ!#S4$m!#Q3$Q1HO!#]z$>!s?&n!s4'FO2S2o!#g1$!s+%S2pg018@S2qQ1QQ!#R-$r!#_>$!#S?%s!sd'NO2!s?&2OO2!sf't!s/'u!tM'!s\$vg018hS2wg019DS2x!t,%f1O3pB0000i212HapB0121S2yQ2vQ2w!t9'!t-+pB1!sF$zQ!to&@O2S2{Q!td,@!td,A!td,|!s/'}!t#&!tO&@!tO,!tI'~!tI1A!tI230!tI&!#e}-31!tP,!s>-!vV'S!tW+3!s/+3!tW0!s[+!t^434!t^0!sr,!t^'5!t^'IQ18O1S36O2S37!t_,36!tX,PQ1Q!s7$S38!tc,9!s/':!tc036!t\5;!t\0!sk,!t\'<!w_'TO2S3=!w_-T!w_,U!tI,>!s/'?!w_1T!tI5@!w_1U!tI3AQ2lQ!#Z~&3B!sN'IO2Q2v!s4'JO2S3C!s_+!tI$Dg019hS3E!sd,Fg01:IS3G!#\5%1Q!#[u$3HO1!#\H&IQ1Vg01:bS3IQ1Qg01;?S3J!sk,KO2!t?$O3!t8'Lg01;\S3M!sK,N!vA$<Q3CQ1]Q2J!s=$!v>,Og01<CS3P!sX,Q!ve$!t_$!#ik'Q!t7$Q1=!sh$>!sh/Rg01<jS3S!sh,TQ3H!u<&3K!uO$!sS'Ug01=PS3V!sS,W!sS,2JQ2I!sS,X!sd$!s=$1;Q3E!#4%'3YQ!vX+2E!vX&ZO1S3[!vn'HQ1VQ3IQ2EQ3J!s_,\O2Q2F!vQ/]Q3M!sF,^!yY'!s4$!#F>$o!vW$F!s:$!um,`Q3P!s^,a!sJ$!tY$2S3!#N5$!s7$2F!vU&F!vU2cQ3S!sf,dQ3Z!vP'\!vP0eQ3V!sN,f!sN,2FQ1H!sN,g!s_$!s=%;f5g01>6S3hg01>PS3ig01?6S3j!uS'O2Q3_eS3kO1S3l!t~$!#`j%!sD%S3mf=Q3hQ3iQ!s\%!yN%Q2seS3nO1S3o!s\$=Q1>f8!}2$f8!sK&S3pfBQ!sL%qQ3>fE!s3&rQ39fH!s3&sQ32fK!s3&tQ2|fN!s3&uQ2t!#bS&Cg01?WS3vg01MJS3wg01N6S3xQ1;g01N_S3y!s1%OHS3zQ3zg01OgS3{O1O1S3|O2S3}Q!sV$Q!sQ$Q3zQ!sD$2S3~!s9'{O2S40O3S41O3S42g01PFS43O2Q20Q3vO1O3g01@CS44!s5$g01@cS45Q1;Q!s+$g01A_S46Q1;O1f2g01AAS47Q1;f2O2S48O4f1Q!sF&O4g01B=S49!s5$g01B[S4:g01C?S4;!s;'CjS4<g01DIS4=Q4=g01DiS4>g01EIS4?Q!sQ&Q4<Q!sG$Q!sB%mS4@!ta%G;S4!#rj$KO2S4Bg01G^S4Cg02G3S4D!sL%Q2S4E!sL$QO2S4FQ11Q2?O!v%$G!tz$HES4HO7g01HeS4IQ4=O1Q4:!tO7Q!tf9Q!ta'FXS4!~0$!tg&3O2S4KQ!tO&OO2O3S4LQ4CQ4BO4Q4HO7Q!t@+!t%>Q!s[&D!s2$FQ19O3S4M!si&O8O8g01Ik!sg,>O2S4Ng01JMf0f2Q!|<$K?S4Og01K_S4PO2Q2CQ!s6$L?f0f2O2Q4PO3dg01Lk!t~$>f1O3O4S4Qi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6!{c'=f1Q2A!#B=%Vf1!v=$!tT$!s7%2!s7$!#;m0!#:P&5!s+$6f0p,2abp,2pvftp+01iO4i277__arith!t[$7i287__sat27!s7$8i29!s7&5!s7$9i2:!s7&3!s7$:i2;!s7&1!s7$;i2<!s7%19!s7$<i2=2H0!s2$=i2>2H!sq%>i2?2r!s>%?i2@2q!s2%@i2A2H8!s2$Ai2B2H!tZ%Bi2C2H6!s2$C!sh'D2H4!s2$Di2E1r!s1$Ei2F1q!s1$Fi2G2H!tx%Gi2H2H2!s2$Hi2I2H!u#%I!th'J1H!s1$Ji2K!u8&!tH%Ki2L!s7&!te%L!s+$<i2M!uq&!u0%M!s+$;i2N!s=&!t;%N!s+$:i2O!s=&!u$%O!s+$9i2P!s=&!uQ%P!s+$8i2Q!s=&!tA%Qp+01@Q2mQ2pQ2rQ2uQ2yQ2zQ2{Q2}Q2~Q30Q31Q33Q34Q35Q3=Q3?Q3@Q3AQ3BQ3DQ3FQ3LQ3NQ3OQ3QQ3RQ3TQ3UQ3WQ!#<R2YQ3]Q3^Q3`Q3aQ3cQ3dQ3eQ3fQ!#9W0Q3lQ3mQ3oQ3pQ3qQ3>Q3rQ32Q3sQ2|Q3tQ2tp-0!sV$!#6=$Q!#66%Q!#5i$1O2S4RQ!#5V%!#3P9g01IGS4S!#3lS!#3S&!~@$T!~t$K!~f&S4Ug02L`S4V!sf7f3O6!#3v-UO8Q4NQ4Q!wS$!xF%!ym%4!}o'R4__p!}}%R!uj&1<Q1?f1!#M-&!ud%W!}S4Rf0Q1=p+01l!$+g-!s7%+01kO!t9%!zL%!|d%:!z&%!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!sJ-D!s+$E!s+$F!s+$G!s+$!{k%I!sz-J!s+$K!s+$!{a&!s+$!{V&!s+$!{K&!s+$!{@&!s+$P!zqO7Q3:Q3;Q3<!z}~!z}E9Q3s!{'$t!{'$u!{',!s%,CQ3vQ3w!#?73|O1S4XO2S4YQ42O3Q!#>z0!{e,!#>p+!{q&3O2S4Zf2!#>Z+f!sM+!#?4%4!sQ&4O2S4[O4O4!|HB!|+B!#<g$NO2S4\!|+$G!|++]Q!#=t]Q!#=o%K!t1'!u#$^O3!t3$\!#=d3!t0:!~O:!}g96O6!udH!$+Y%2S4_!t\$^!#>W&!#?DJ!uQ+_O3g01QUS4`Q!#?F/!#32B!#=s$i2S4__x3!s4$Si2T4__x!sH%T!#3L0!s%+=f3!#>F/f3O2f4O2Q1<f6!sE$f4O2!#R_%V!s4%!#>T6!#>Z1!s+$S!s+$T!#4?,Q1>p+01oO2!#>y%!#4I&!s<$!$9N%!#?2$fp+01nO!#:I$!#>y%!~c-!#4[~!#4[o!s+$!#<_%O9!#c35M!#c38Q!#c30N!#c35!s:$!#c0'N!#bJ$!t06N!t09R!t01O!t06O!t00O!t-:O!t-9S!t-1P!t-6P!#eE2PO!#eE;P!#eEN!tp2P!tp9T!tp1Q!tp6R!ux0R!ux+!sJ/S!sJ0S!vB8S!tP9W!tP1T!tP6T!vB3T!vB=T!vBP!t4/U!u:0VO2g044Yp+01Zp+01!s0$X!u$$!sF$f5f1!s]$!uR$p+01Rp+01Op!wo$!{<$=!u+$!$>{+Q1yQ1z!si$g03:T!$75/Q2QO5S4aO7!s\$|Q1i!sP$Q1}Q21O4Q1<Q!$>L&!tS$!uB$!v7$!$>E$!vj$2Q!$>;$!sH&!$><%!ug%!w\&!t^7XQ!tG4X!tG:X!tG7X!tG/X!tG3!x{6X!x{9\!x{1Y!x{6Y!x{3Y!x{=!$,UO!v78Z!v75[!v7:[!v77[!v7/[!v78!s~'\!s~:\!s~7\!s~/\!s~1!w56\!w59`!w51]!w56]!w53]!w5=!$/rO!un+^!un:_!un7_!un/_!un5!sf-`!sf7`!sf/`!sf/!vT6`!vT9d!vT1a!vT6a!vT3a!vT=!$1VP!uV,b!uV7c!uV/c!uV3!sM+d!sM/d!sM,!u{6d!u{9h!u{1e!u{6e!u{3e!u{=!$2aP!u='f!u=/g!u=,g02EKg046E!#6a'O3S4bQ4aQ4b!~H9if0O7i2U1dpB012Uf=p,1dg047Qp,1dO1O6!s_9h!sE$7g00l7S4c!v^3h!v^9l!v^1i!v^6iO3S4d!va1iO2S4e!vd;!$4UFS4fO2S4gO2fGQ4cQ4dQ4gfC!s1$eQ4ffBg00DiS4hQ1;Q1oQ!#Sy%!$Sd1+01jO4S4!$Eq$!v67j!v6%S4!$H-$!~M'j!~M'S4k!}h2j!{8&S4l!zl0jO2S4m!s9$!x['j!uI$f0!#3<%!$Qt348!vH$nf0!~8&=!#`:%!{o&B!s+$!$P4%!#k_%Q1>!|\&!$PR5Q1mO2S4oQ1Q!sP/!$PE-!$O[$!$O<0Q1I!#M1%Q2UO2S4pQ2WO2S4qO2S4rO2S4sO2S4t!{C%!s$7i2V1z!zR$VQ!w[&l!w[&!wD%!w#%!vl%!vX%!vK8Q1o!vL24nQ1oO2S4u!s7&1!y;&2S4vQ!vE4Q1o!#p8$4w!#ru$4xQ!vL4f0!v@-!uM?!uH'c!yq7i!#49%!}_8!yn'yQ!yn/i!yn,z!t_$!yn,i!yn+{!s@$!yn'!y9$|!vI0i!vI,S4}!vL,!vA%!v4/!us7!w`$!ut'S4~!uw$S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2g04:?p!#]D'!x6%!tp$+01hfGfCp+0!vL%gp+01`O:!}z$yQ5:f0!s1$zQ59f!s<%{Q58f6!s1$|Q57f2!s1$}Q56g04;jQ4}!uz-!~T$HO4g04<E!v73Q1Hf1!#da~!#daz!#UF%!#da3!#[S$8!#sF-S5;!#[J`!#Wu'!#dY$IQ1ZO1S5<O2S5=!#ZP%_!#[]&5>!#Xs+!#eeVKQ4Cg02DhS5?!s7$_!tF'nO2S5@O3S5A!#[e'!sq?5A!th0O7!#YkH!vx&!#Y6$0Q5<O2f!{U$!|7$1=f1Q1Ff2!t^&CO2Q1=Q5Cf!~f&!#pd4!$bG$lop!#NU$S5!#WP$!#f%~!#f%|1!$dV%!#3]$!#\U$!|n$2O2eO7O3Q4cQ2:Q55fy!}L$uQ54!|o~!|o~!|o8!|ZE!{g/!|eR!$=nCKO1S5E!$<R95FO2!}D%!|/+!{XP5B!#y3'5FO2Q5C!{67Q!z}~!z}~!z}&4ue!zT$vQ53!zT~!zT~!zTZ!#6sD!#6$+!z~I!#7E%KQ!#7:$G!#6k0!#6iPf0!#uY'Ff1Q1n!$$J$!$$2;Q1Hp!#`o$!s{$!zJ~!zJ~4cQ2BQ52fm!zQ$xQ5!#?p'l!#Et&!#k&$!#FW$5HQ!$Fo'4wO2S5I!#ku-!{/[E!t:+!$:r+o!$:r0!#GP%5JO2!tH$!$8Z&Q3M!sc,_Q1<Q5IQ1]Q4w!$:a/Q3P!sM,!$:P,4w!uW%!#HP$!sU-S!sU,!$9z&5J!$:J,Q3V!sH54wQ1o!sH+5J!s:';!}b~!}b$fEQ3k!#MK$!#}Z$!$I/$f@!u{&fJQ3nO1Q3>fM!s0&2fP!s0%2|fS!s0&!#y74!s%5CQ3vg02I:S5K!#yN$g02IfS5L!s1%JO!s-%K0!#tq&5M!#yp,!s%=4XO1S5NO1S5OO1S5PO1S5QO1S5R!#9R$SO1S5T!s2%UO2O3!#zu/5TO2S5V!s:1SO2Q!tg$Q!tS+5QO2S5WO3S5X!%1g$Q!u?'!tu,5UO1O2!s<&!sg+5V!tB3RO2S5YQ3~!sp&3wQ41Q43!#NP$S5Z!#|q85NO2S5[!s:&4Y!sC'}!sp,43O2S5\!sf&!so+!s/?!sS-!#}`'!s$1!#}n8!s+%[f3!#~#/9O2f8!#I8+O4f:!sF06O2S5]!s;2:O2f:!s[/!#~]-!sN-5O2S5^!sQ/f2!sG07!so5!#9UC!$0d92GV!#:,UEQ1;!#3y%_g02DAS5`Q4T!#9R&6S5a!#BBIA!sp$>O2S5bQ5`!#BS$g02H:S5c!x|$_!#~4+2>O1!#Ay$!s8$5!tO$dO3!#:r,!$#uXU!#<mD`Q5_!$#M5!w4OQ!v4K!#=P$5b!#=P%e!v7+Q!v2512Q2=O1S5f!v:%S5gQ4K!v2O!#?vVTQ4CQ5e!$+4J!srF!#@j4U!$&d$!t%_!zf%kO2Q4C!vQ'JQ14O1S5hO2S5i!#Rt'j!t8`5dQ!{h/!$0Gf!{I%fO2S5kQ5=O3S5l!vH$b!t3g5i!sr$k!uv+m!suBg01R<!uCa15O2S5nQ!$2d'!#Mn$[O2!#V,G!sU&\!x<%5n!}D+S5o!~W[!$3N8<O6Q5o!$4L\!{UE!zJ,!#>D%p!uyH5p!$4^XK!z\0!$4N$!s$3!#J-F!$4V$!$4N$i2W4__x!s@%Wi2X4__x!sH%Xi2Y4__x7!s4$Yi2Z4__x8!s4$Zi2[4__x9!s4$[i2\5__x1!$_a$\!s+$R!#BGD3Zg02H]!#Dz$S5q!#E9$f7!#G='f:O2f8!#G0,1<Q4WQ1]f1!$XC&!s\'Q1Ff9!#[t%r!sg,;O2f3!sg/=Q1>Q5rO2!#I\'f5!$6U0Q1=Q2kf8!$P:$1;f<!#l%%=Q1Vf;!#]A$<O2Q1=f;f<O2S5s!%Im'f;f:O2!%I],f;!tu$1<fC!sK,<f;!sK1!#tV%!#F[+;O2Q5s!tQ+;!#He,!s+b!$8{<W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$Rf0Q1_f9fGf8!#_X&!$n2+!%Ki3p+02PfFf>f5fLfVfsp!$-r&^p+01bp+02Bp+02Ip+02OO!#Oo$!#PwGi2]3H1!$Nn$]i2^2r!$Ol$^i2_2q!s2%_i2`3H1!{j%`i2a3H1!{}%ai2b3H1!sM%b!sk'c2H!tD%c!s+$!$:n~!$:nWQ4cQ2HQ50f!#YV$~Q4tQ3!#r>$>O2Q4~!s>$!#sh+4sf]!s8$PQ4rfY!s1$RQ4qfU!sf$pQ2W!#Z>~!#Z>~!#kZ3R!#kEiFO3Q4`!$\e,1!$wW$3S5t!#=K3!syI!#bY'3!#Fy&`Q!ss+!#7[B!sb$]!#jE$1Q!#xc%!s8&1!#xz1!~D/f0Q2QfpO!sy%!#Z[~!#Z[{fM!#M-$!s$?Q4og02EgS5uQ1l!$Q1-f1!#U^%9!yC5!#N4$!yH,!#>B\!#g}1!$~@:!#h-,5h!#h%8!#h1+vO2S5w!#?3HwQ!$K|/7!yc;!#9R'Q5v!yV%5vQ38O2O2f!#6D$7i2d6!$^\$!s6$di2e!s6%!sF%e!s<%!so,1l!zG&l!so&eO2O6!$%2&pO2Q5uQ1o!$V7~!$V7~!$V70Q!#@Q5!#XG0!#X<-40!#X1'!#WY&!#Yx&5X!#Yk2!#Y$%O!~y%0!#Y]&!#\h&KN!s-%L7Q!#T_%!sK$!sl'!#YQ&5W!#Yw0P!#Z|'4YQ3}!#Xq-3O2!$Wr-!#Y+@!$WY%6!s6&5]f6!#Y&/6!#YU+!s?1!st2Z!sE/!su,^!$Xw-O!#XS[!#TEK!#Gm%!#T7$gQ5b!#SlM!#Pnbb!#PnP!$ZYa!#n,$\!#PwglQ!$eJ-!vFD!#Q>,!#6X[5G!#5WHG!#5W1!#M#`!#Lw$!#Lo$Q!~Q5!#Kk'1!#K&+6O2f5!#K&02kf3!#I3'6!#J^&f4!$[;&f4f5!#Is%Vf8!#Jq$!s7%f8f9!#J#,Q1Ff7!#LE%x!#7]%x!#6l%!#Impf0f9f8!#IG3!#re$f>fmp+01Lp!$Px&Tp!$QQ&\O!#>$$!$[t~!$[t~!$[t1Q1<Q5HQ1]Q1o!#:u/4fe!#4O$i2f9ALLOCINJ'!s[$fi2g3ST'!yM$gi2h3MI!s3%hf1f0O2n200100001012!s/$0!#S2$Ji2i4AUX!sT%i!sTEj4ERR!sT%j!sTC!s+$f!sL=i2k1a!u7$ki2l2MG!sW$li2m2WM!s2$m!t_En2MU!s2$n!sR?!t2%o2A!wb%oi2p3ID!}&%pi2q3CF!tL%q!t@Er3AN!$qU$r!sSEs3AN!s3%s!sS+1!sS;t3SCH!s3$t!sSEu3FR!vD%u!sSEv3RAE!s3$v!sSEw2TP!s2$w!sREx4SP1!#4p$x!sTEy2AB!s2$y!sREz4SP!sT&z!sTE{4LOS!u+%{!sTE|3ATL!s3$|!sSE}2S!#7=$}!sRE~2MI!s2$~!sRD303AUXpB0130!sSE13ERR!sS$1!sSE28!~~'!sX$2!sXE33LB!t,%3!sSE42H!w0$34!sR?2!sR$53OU!v0$35i363OP!sl$36!s`E73O!xm%37i384OUT!to%8i393OP!x,$39i3:4PV!sO&:i3;3PV!sN%;i3<3PV!t>%<i3=3PV!tX%=i3>2F!|J$3>i3?2NO!s2$?i3@4nout!s4$@i3A2m!~G$3Ai3B3HS!}R$3Bi3C4HRE!tP%Ci3D3hdx!s3$Do").
Qed.

    (** the header's footprint at a later record (hrel, short buffers) lies in the entry record's ranges *)
    Lemma hfp6_ranges : forall (g' : GzHeader.gz_header) zz, ZiHdKept.hrel hd g' -> ZiHdKept.hshort g' ->
      InflHdSp.hfp6 hp hb g' zz -> exists r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) /\ fst r <= zz < fst r + snd r.
    Proof.
      intros g' zz HREL HSH Hz.
      pose proof (ZiHdKept.hrel_short hd g' HREL HSH) as (KX & KN & KC & _).
      unfold InflHdSp.hfp6, InflHdSp.obuf_in in Hz. destruct Hz as [Hz|[Hz|[Hz|Hz]]].
      - exists (hp, Z.of_N GzHeader.SIZEOF_gz_header). split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. lia.
      - revert Hz KX. destruct (GzHeader.gzh_extra g') as [l'|]; intros Hz KX; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KX. destruct KX as (l & El & EL).
        assert (PX' : HA (ZtRepP.hkey (is_head ist) 1) = Some (InflHdSp.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdSp.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. unfold ZIface.zlength in Hz. rewrite EL in Hz. lia.
      - revert Hz KN. destruct (GzHeader.gzh_name g') as [l'|]; intros Hz KN; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KN. destruct KN as (l & El & EL).
        assert (PN' : HA (ZtRepP.hkey (is_head ist) 2) = Some (InflHdSp.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdSp.hb_n hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; rewrite EL in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
      - revert Hz KC. destruct (GzHeader.gzh_comment g') as [l'|]; intros Hz KC; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KC. destruct KC as (l & El & EL).
        assert (PC' : HA (ZtRepP.hkey (is_head ist) 3) = Some (InflHdSp.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepP.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdSp.hb_c hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; rewrite EL in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity.
    Qed.

    #[local] Abbreviation wR0 := (ZiInflWP.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

    (** J6U's call state with the header at the hook's return memory (ZiInflWP.infl_W_twf3 over TWFH): the hook keeps
        every client cell outside hook_X, the header's included *)
    Lemma infl_W_twf3_h : forall (regs' : bvmap 5 word) (sz : Z) (m1 m3 : mem),
      ICall6hp.TWFH wR0 regs' (FlGen6p.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
        AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m1 hp hb hd ->
      rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> stk psegs m3 lo (bv_unsigned sp - 272) ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      ICall6hp.TWFH wR0 regs' (FlGen6p.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
        AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m3 hp hb hd.
    Proof.
      intros regs' sz m1 m3 TW RP ST3 PVI PVR OPL OUTR INI INR.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _).
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in SI, S47, ES, ENS.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR.
      assert (NX : forall a, (a < AddrP.img_lo \/ AddrP.img_hi <= a) -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
      assert (REF : forall b, In b (LB ++ LBL) -> In b (LB ++ LBL)) by (intros b Hb; exact Hb).
      (* the header at the W run's exit record: kept buffers, short *)
      pose proof TW as TW'. destruct TW' as (spx & s0x & cxx & rxx & L0x & T). cbv zeta in T.
      destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf & HKf).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf) as HSf.
      apply (ZiInflTwfhP.twfh_local wR0 regs' _ inp outp (iset_head sT 0) _ flush _ _ sz m1 m3 hp hb hd); [| | | exact TW].
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        cbn [FlGen6p.ip_p FlGen6p.ip_strm zc_avail_out zc_input].
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        rewrite <- (Z_to_bv_bv_unsigned a). change (Z_to_bv 64 (bv_unsigned a)) with (wa (bv_unsigned a)).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) (bv_unsigned a)).
        { destruct Ha as [H|[H|[H|[H|H]]]].
          - left. unfold FL_ZWD in H. lia.
          - right; right. exists blkS. split; [apply in_or_app; right; exact INS| unfold FL_ISTATE_N in H; lia].
          - eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact PVR| lia]| exact LIB| lia].
          - eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact OUTR| exact H]| exact REF| lia].
          - eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact INR| cbn [zc_input] in H; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact LIB| lia]. }
        assert (NXa : ~ hook_X (bv_unsigned a)).
        { apply NX. destruct Ha as [H|[H|[H|[H|H]]]]; unfold FL_ZWD, FL_ISTATE_N in H; cbn [zc_input zc_avail_out] in H; unfold ZIface.zlength, Prelim.zlength in *; lia. }
        exact (proj1 (RP (bv_unsigned a) Ra CL NXa)).
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        unfold FL_FRA, FL_ZWD in Ha.
        destruct ST3 as (_ & _ & STW). destruct (STW (bv_unsigned a) ltac:(lia)) as (WV & _).
        rewrite U2Kit.wview_above in WV by lia. unfold wa in WV. rewrite Z_to_bv_bv_unsigned in WV. exact WV.
      - intros zz Hzz Hfp. destruct (hfp6_ranges _ zz HKf HSf Hfp) as (r & Hr & Hzr).
        destruct (HH2 r Hr) as (RC & _ & RO & _).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) zz).
        { eapply ZiInflWP.rcl_widen; [eapply rclient_range_addr; [exact RC| exact Hzr]| exact LIB| lia]. }
        assert (NXa : ~ hook_X zz) by (apply NX; lia).
        change (Z_to_bv 64 zz) with (wa zz). exact (proj1 (RP zz Hzz CL NXa)).
    Qed.

    (** the D post's P half at hp (ZiInflDP.infl_D_P): J6U's MEM exit state, the model's head put on it, as srep's twin
        at the head witness hp; no window *)
    Lemma infl_D_P_h : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = is_head sT -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> wmono psegs m3 m4 ->
      FL_IREP m4 (IP pv S W) (iset_head sJ hp) ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      MemRel.cell DPImg.psegs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds DPImg.psegs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap -> -4 <= zr_consumed zr <= zlength inb ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      0 <= out_cap ->
      Permutation (inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks d) LBL) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof.
      intros m1 m3 m4 ist' zr sJ CARJ EHJ IBJ SQJ RQJ W0 WM1 RP3 WM4 IR4 IZ4 DT4 HO4 OL CR MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI
             OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6p.ip_p FlGen6p.ip_strm FlGen6p.ip_w] in SCJ, WCJ, WLJ.
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrP.img_lo \/ AddrP.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWP.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - (*               (G10 speed): the off-image fact and y's range are all it needs (10.0 s u at zr12) *)
          unfold hook_X, PAEF_BLOCK. first [solve [clear - HO Hy; lia] | lia]. }
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWP.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| first [solve [clear - ES ENS; lia] | lia]]).
      assert (SO : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWP.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWP.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWP.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      { pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        unfold inf_blks. rewrite <- ESBq, <- EWBq, SBJ, WBJ, ESB0, EWB0. apply Permutation_refl. }
      split.
      { unfold srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, W, hp.
        unfold ZiRepP.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [rewrite EHJ; exact GA0|].
        split; [exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarP.isk_ranges_of_car _ CARJ)|].
        split; [unfold ZiRepP.isk_blocks_hz in *; rewrite SBJ, WBJ, LNJ; exact BLK|].
        split.
        { unfold ZiRepP.isk_wr, IS_SIZE, ISLayout.isl_SIZE.
          split; [exact (ZiInflWP.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros HW; exfalso; exact (HW W0)| exact (ZiInflWP.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepP.isk_apart. split; [exact APS|]. intros HW. exfalso. exact (HW W0). }
        exact (ZiInflCarP.isk_inv_of_car _ sT S W CARJ IVT WBJ LNJ). }
      split; [exact CUJ|].
      destruct (ZiInflWP.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** J6U's run of the head-erased twin to the zalloc call at hp, its frame narrowed to the exit record (F3) *)
    Definition infl_JWhN (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m1
             (((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6hp.hregs6 hp hb hdoutR)
        /\ (W = 0
            /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                               (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrP.f_updatewindow + 0x4c))) m1 (seg_rom psegs))
            /\ getr regs' 13 = Z_to_bv 64 AddrP.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
            /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 272)
            /\ getr regs' 3 = gp /\ getr regs' 4 = tp
            /\ ICall6hp.TWFH wR0 regs' (FlGen6p.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
                 AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m1 hp hb hd).

    (** the header's ranges stay writable through the W run, the hook and the denied run *)
    Lemma hdr_wr_chain : forall (m1 m3 m4 : mem), wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 ->
      wmono psegs m3 m4 -> forall r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) -> wr_at psegs m4 (fst r) (snd r).
    Proof.
      intros m1 m3 m4 WM1 RP3 WM4 r Hr. destruct (HH2 r Hr) as (RC & WR & RO & _).
      pose proof WR as (W0 & W1 & _).
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      destruct (Z_lt_le_dec (snd r) 0) as [Neg|Nn].
      { split; [exact W0|]. split; [exact W1|]. intros i Hi. lia. }
      apply ZiInflWP.stk_wr; [| exact Nn].
      eapply ZiInflWP.stk_chain; [exact WR| exact RO| exact WM1| exact RP3| exact WM4|].
      intros y Hy. split.
      - eapply ZiInflWP.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ RC Hy)| exact LIB| lia].
      - unfold hook_X, PAEF_BLOCK. lia.
    Qed.

    (** THE D CASE at hp <> 0 (ZiInflDP.infl_D_core over the header layer): the hooked run asks, the schedule denies *)
    Lemma infl_D_core_h : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      zalloc_hook_denied -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      infl_JWhN sz -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      infl_goal_h.
    Proof.
      intros ans sz ZAD IDH CARi HLq HI0 ZC N4 ASK AEB JW URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB)
        as (wh & wp & hd1 & items & Esz & IR32 & ELp & SRL & RUN).
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in ASK.
        rewrite Hc in ASK. cbn in ASK. discriminate ASK. }
      (* the model's header record is J6U's (M1) *)
      assert (HD1 : hd1 = hdoutR).
      { pose proof (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ _ Hc RUN) as E.
        cbn [snd] in E. rewrite E, InflateHmBridge.went_W1M.
        destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
          as (_ & EG & _).
        exact EG. }
      subst hd1.
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWP.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 272)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the W run's exit record: the header kept and short; the window's size *)
      assert (HRK1 : InflHdSp.hrep6 m1 hp hb hdoutR /\ ZiHdKept.hrel hd hdoutR).
      { pose proof TW as TW'. destruct TW' as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf1 & HKf1).
        exact (conj HRf1 HKf1). }
      destruct HRK1 as (HRf1 & HKf1).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf1) as HSf1.
      assert (IB : 0 <= items <= 2 ^ 23).
      { clear - TW. destruct TW as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflCtx6p.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre_h hdoutR HKf1 HSf1 m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & MG1 & HPRE).
      (* the hook denies: a0 = 0, the client cells kept, the tick *)
      eapply evt_cut.
      { exact (ZAD d st (LB ++ LBL) m1 (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) gp tp x5 x6 x7
                 x8 x9 x10 (Z_to_bv 64 AddrP.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                 x30 x31 FR fc lo ab items 1 errv HPRE ltac:(lia) ltac:(lia) ltac:(unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia) AEB). }
      intros ms3 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                  & E3' & FRM3 & HP3 & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 272)) = bv_unsigned sp - 272) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      set (RH := mkR (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6').
      pose proof (infl_W_twf3_h regs' items m1 m3 TW RP3' ST3' PVI PVR OPL OUTR INI INR) as TW3.
      assert (RK : FlGen6p.rkeep regs' RH FlGen6p.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6p.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinP.P_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6hp.inflate_fl_deniedh (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6p.IP pv S W) (iset_head sT 0)
                  (mkZCall inb out_cap z) flush (bv_unsigned sp) (bv_unsigned ra) inp outp AddrP.f_fa_zalloc_hook
                  AddrP.f_fa_zfree_hook items hp hb hd TW3 RK G2 G1 eq_refl eq_refl ltac:(lia) ltac:(lia))
        as (regs4 & m4 & s0x4 & cx & rx & L0 & DEN).
      cbv zeta in DEN.
      destruct DEN as (EL2 & RL0 & EST & EL0 & LN2 & WB2 & MS4 & FM4 & E10 & E2' & E1' & RK4 & NO4 & EN4 & CR4 & IR4 & IZ4 & HO4
                       & DT4 & HRf4 & HKf4 & HLf4).
      eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
      intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done. cbv beta.
      (* ---- the model: the hooked MEM result against J6U's ---- *)
      pose proof (InflateInvCall.zcall_NO _ ZC) as HNO. cbn [zc_avail_out] in HNO.
      pose proof TW3 as TW3'. destruct TW3' as (sp0 & s00 & cx00 & rx00 & L00 & T3). cbv zeta in T3.
      destruct T3 as (_ & _ & EQL & _ & _ & EL00 & _ & _ & _ & _ & _ & _ & SRx & RIv & _).
      rewrite EL2 in EQL. injection EQL as Ex Ec Er. subst s00 cx00 rx00.
      assert (EL0' : L00 = L0).
      { rewrite EL0 in EL00. apply (f_equal (fun w => is_length (w_s w))) in EL00. exact (eq_sym EL00). }
      subst L00. clear TW TW3.
      assert (L0R : 0 <= L0 < 2 ^ 32).
      { unfold InflateInv.SRNGq in SRx. decompose [and] SRx. change (is_length (iset_length s0x4 L0)) with L0 in *. lia. }
      unfold InflateInv.RINV in RIv.
      cbn [InflCallC.rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIv.
      destruct RIv as (_ & _ & _ & _ & RL0' & _ & Rin & Rlo & _).
      match type of E10 with context [Infl6Cp.cL ?v _ _ _] => set (vD := v) in * end.
      assert (HI : ir_in rx = InflCtx6p.cv_NI vD - 4).
      { unfold vD, ICallN6hp.cvDh, ICall6hp.cvWh. cbn [InflCtx6p.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
      assert (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32) by (cbn [zc_avail_out] in Rlo; lia).
      set (sx := iset_length s0x4 L0) in *.
      destruct (ZiInflDP.lv_pre_leave vD sx cx rx HI HO) as (LS & LZ).
      assert (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                    = (InflateArms.SLeave, InflatePHead.whd (mkW s0x4 cx rx) (is_head sT))).
      { rewrite InflateHmBridge.went_W1M.
        replace (InflateInvApi.W1M sT (icall_of_zcall (mkZCall inb out_cap z)))
          with (InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))) (is_head sT))
          by (rewrite <- InflateIeqHW.W1M_head, InflateIeqH.ih_head_head, InflateIeqH.ih_head_eta; reflexivity).
        rewrite (InflatePHead.inf_loop_head ivar_16 flush), EL2. reflexivity. }
      destruct (InflateIeq16D.SEQ_INFL16D ist sT (mkZCall inb out_cap z) flush wp _ CARi ZC N4' SQ ELp ELt) as ((ZEQ & SQR) & EDT).
      rewrite lv_pre_whd in ZEQ, SQR, EDT.
      (* ed.2: was cbn [fst snd]; one hypothesis per rewrite (a `rewrite ?e in H1, H2, H3` stops repeating once one of
         them has no instance left, which left a `snd (_, _)` in ZEQ) *)
      rewrite ?pair_fst_eq, ?pair_snd_eq in ZEQ. rewrite ?pair_fst_eq, ?pair_snd_eq in SQR.
      rewrite ?pair_fst_eq, ?pair_snd_eq in EDT.
      assert (BR : InflateHmBridge.brel
                     (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR)
                     (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wp)) Z_MEM_ERROR)).
      (*               ed.2: `rewrite E` in the goal only (was a `->` subst) and the pair equations (was cbn [fst snd]) *)
      { destruct SRL as [E | (l & E & _ & Ll)]; rewrite E; [apply InflateHmBridge.brel_refl|].
        rewrite InflateHmBridge.lv_pre_len, ?pair_fst_eq, ?pair_snd_eq. rewrite InflateCarInflate.mode_length.
        apply InflateHmBridge.brel_len. right. split; [apply ZiInflDP.live_length_mem0| exact Ll]. }
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct SRL as [E | (l & E & _ & _)]; rewrite E; [reflexivity|]. rewrite InflateHmBridge.lv_pre_len. apply pair_snd_eq. }
      assert (NHL : InflateIeq.hlen_live MEM = true -> False) by (intros X; vm_compute in X; discriminate X).
      pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => False_ind _ (NHL X)) SQR) as SQJ0. cbn [fst] in SQJ0.
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      (* the post's twin: J6U's MEM exit with the model's head *)
      set (sJ := iset_head (iset_mode (Infl6Cp.sL (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) MEM) (is_head ist)).
      assert (EsJ : sJ = iset_length (iset_mode (iset_head (fst (InflateHmBridge.lv_pre (mkW s0x4 cx rx))) (is_head sT)) MEM) L0).
      { unfold sJ. rewrite <- LS. change (mkW sx cx rx) with (InflateHmBridge.wl (mkW s0x4 cx rx) L0).
        rewrite InflateHmBridge.lv_pre_len. cbn [fst]. rewrite EHD.
        destruct (fst (InflateHmBridge.lv_pre (mkW s0x4 cx rx))); reflexivity. }
      assert (SQJ : InflateIeq.SEQ (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) sJ).
      { rewrite EsJ. apply SEQ_set_length_r; [exact SQJ0|]. intros [X|X]; [rewrite ZiInflDP.live_length_mem0 in X; discriminate X|].
        exfalso. change (InflateIeq.hlen_live MEM = true) in X. vm_compute in X. discriminate X. }
      assert (EZ : zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR
                   = zret_of_icall (Infl6Cp.cL vD (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. change (mkW sx cx rx) with (InflateHmBridge.wl (mkW s0x4 cx rx) L0).
        rewrite InflateHmBridge.lv_pre_len, pair_snd_eq. symmetry.   (* ed.2: was cbn [snd] *)
        (*               ed.2: EDT reaches zret_eq's premise by the zr_strm_zret equation, not by kernel conversion *)
        apply ZiInflHmU.zret_eq; [exact ZEQ | rewrite !zr_strm_zret; exact EDT]. }
      set (ist' := iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) in *.
      set (zr := zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR) in *.
      rewrite <- EZ in E10, EN4, CR4, IZ4, HO4, DT4.
      (* the model result's facts at the would-be grant *)
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as RGp.
      rewrite ELp in RGp. cbn [snd] in RGp.
      assert (NN : InflateHmBridge.lv_so flush wp (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) <> None).
      { unfold InflateHmBridge.lv_so. destruct (InflateHmBridge.lv_need flush wp); [| discriminate].
        destruct (is_window_blk (fst (InflateHmBridge.lv_pre wp))); discriminate. }
      assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                (mkZCall inb out_cap z) flush))
                    = zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)).
      { rewrite (InflateHmBridge.inflate_p_went ivar_16 _ ist (mkZCall inb out_cap z) flush Hc), ELp. cbv beta iota.
        rewrite <- (InflateHmBridge.leave_same flush wp _ RGp NN).
        destruct (InflateHmBridge.lv_so flush wp _) as [s'|]; [reflexivity| exfalso; exact (NN eq_refl)]. }
      (*               ed.2: by the zr_*_rc equations (a `reflexivity` here cost the kernel 0.8 s each) *)
      assert (ZS1 : zr_strm (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_strm zr)
        by (unfold zr; rewrite ESN; apply zr_strm_rc).
      assert (ZO1 : zr_output (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_output zr)
        by (unfold zr; rewrite ESN; apply zr_output_rc).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
      (* J6U's exit state: the carrier (car_inflate on the twin's own denied run), the head, the blocks *)
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
      pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
      destruct (InflateIeq16.SEQ_INFL16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _ & _).
      assert (ASKt : snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some items)
        by (rewrite EASK; exact ASK).
      pose proof (proj1 (InflateCarrier.CAR_UIc sT) CART) as (UT & WCT & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush sT (mkZCall inb out_cap z) UT ZC N4' WCT) as RGt.
      destruct (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 sT (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans items RGt ASKt AEB)
        as (wh' & wp' & hd1' & items' & _ & _ & ELt' & SRt & RUNt).
      rewrite ELt in ELt'. injection ELt' as Ewp. subst wp'.
      pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD req_fa G0) sT (mkZCall inb out_cap z) flush hd _ _ _ eq_refl
                    ZC N4' RUNt CART) as CW.
      cbn [fst] in CW.
      assert (CARJ : InflateCarDef.CAR sJ).
      { rewrite EsJ. clear RUNt. destruct SRt as [-> | (l & -> & _ & _)].
        - rewrite lv_pre_whd in CW. cbn [fst] in CW.
          apply InflateCarInflate.car_set_length; [exact CW| apply ZiInflDP.live_length_mem0| exact L0R].
        - rewrite InflateHmBridge.lv_pre_len, lv_pre_whd in CW. cbn [fst] in CW. rewrite InflateCarInflate.mode_length in CW.
          pose proof (InflateCarInflate.car_set_length _ L0 CW (ZiInflDP.live_length_mem _ _) L0R) as C2.
          rewrite length_length in C2. exact C2. }
      assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
      assert (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT).
      { pose proof (ZiInflDP.ibw_sL_mem sx (Infl6Bp.cR cx rx) rx) as I1.
        pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went (iset_head sT 0) (mkZCall inb out_cap z))) as K.
        rewrite ZiInflHmU.ibw_went in K. rewrite InflateHmBridge.went_W1M, EL2 in K. cbn [snd w_s] in K.
        unfold sJ. rewrite ibw_head, I1. unfold sx. rewrite ibw_len, K. apply ibw_head. }
      (* ---- the exit registers: ra, sp, a0 = rc, the callee-saved of the entry ---- *)
      assert (KP : forall r, In r FL_KEEP ->
                PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                   y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
        by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
      assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
      assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
      assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
      assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inlk)).
      subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
      replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
      2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
          pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
          rewrite Z_to_bv_bv_unsigned. exact ERP. }
      (* ---- J6U's writes after the hook: the state block only ---- *)
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
      pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in SI, S47, ES, ENS.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
        as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      set (W4 := [(S, S + 7176)]).
      assert (MU4' : munch W4 m3 m4).
      { revert MU4. unfold U2Kit.fm_ivs, FlGen6p.wz, FlGen6p.iblocks, FlGen6p.FL_ISTATE_N.
        cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm]. rewrite W0. cbn [Z.eqb map fst snd app].
        rewrite !unsigned_lit by lia. intros MU; exact MU. }
      assert (SHI : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) by (first [clear - RS1 RS2 RS3 RS4 RS5 ES ENS S0 SI S47; lia | lia]).
      assert (DJ4 : forall A0 n, AddrP.img_lo <= A0 -> A0 + n <= AddrP.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. clear - SHI H1 H2 H3. repeat split; lia. }
      assert (OFF4 : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside W4 a).
      { intros a Ha. unfold W4. cbn [outside]. clear - SHI Ha. repeat split; lia. }
      unfold zi_hook_post.
      exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv.
      exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zr; cbn [zr_rc zret_of_icall]; try unfold Z_MEM_ERROR; lia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd, ZiInflDP.sd_blocks_selfD; reflexivity|].
      split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
      split; [intros b []|].
      split; [constructor|].
      split; [cbn; first [exact I | constructor | reflexivity]|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app].
        eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
        unfold W4. constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]]|].
        { first [clear - ES ENS S0 SI S47 RS1 RS2 RS3 RS4 RS5; lia | lia]. }
        constructor. }
      split; [reflexivity|].
      split.
      { destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
        unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3.
        unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
        split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        exists rest3. split; [exact RL3|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
      split.
      { assert (LOW : AddrP.img_hi <= lo /\ lo <= bv_unsigned sp - 272) by (first [clear - ATL AL LOSP; lia | lia]).
        exact (stk_after_hook m m1 m3 m4 (LB ++ LBL) lo (bv_unsigned sp) ST (proj1 LOW) (proj2 LOW) WM1 RP3' ST3' WM4). }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
      split.
      { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL.
        repeat (apply Forall_cons; [cbn [fst snd]; first [clear - SHI ES ENS S0 SI S47 RS1 RS2 RS3 RS4 RS5 AA AH; lia | lia]|]).
        apply Forall_nil. }
      split.
      { eapply rpres_trans.
        { exact (infl_rpres_Rh hdoutR HKf1 HSf1 m1 nout MU1 WM1 NO ESB0 EWB0). }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
        eapply rpres_of_munch'; [exact MU4'| exact WM4|].
        intros a Ha HC HXa. unfold W4. cbn [outside].
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hx. apply HXa. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| first [clear - Hx ES ENS S0 SI S47; lia | lia]]. }
        repeat split; lia. }
      (* ---- THE P PREDICATE: infl_D_P_h at J6U's exit state ---- *)
      rewrite <- EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's (as ZiInflDU's D core: the twin's loop
         exit ELt and the leave's first part; the hooked row keeps the model's, ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - rewrite EsJ, ZiKeepRq.rqp_set_length, ZiKeepRq.rqp_set_mode, ZiKeepRq.rqp_set_head, ZiKeepRq.lv_pre_rqp.
          exact (ZiKeepRq.went_loop_rqp _ _ _ _ _ _ ELt).
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      (* infl_D_P_h states the lengths with Prelim's zlength; the facts carry ZIface's: reach its form by a rewrite *)
      assert (ZL : forall l : list Z, ZIface.zlength l = zlength l) by reflexivity.
      rewrite !ZL in IZ4, NO4, CR4.
      (*               (G10 speed,      ENGINE-QED; proof only): from here on no step needs the bodies of the `set`
         definitions, so make them opaque: the kernel then type-checks the 30-argument application below without
         unfolding them (the tail cost 4.3 s of this lemma's 8.8 s Qed in a stub bisection) *)
      try clearbody ist'. try clearbody zr.
      (*               ed.2: IZ4 / DT4 restated with pv, S and Prelim's zlength by izs_norm / dt_norm (as arguments they
         cost the kernel 2.3 s of conversion inside izs_cells) *)
      pose proof (izs_norm pv S _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl IZ4) as IZ4n.
      pose proof (dt_norm pv _ _ _ eq_refl DT4) as DT4n.
      destruct (infl_D_P_h m1 m3 m4 ist' zr sJ CARJ EHJ IBJ SQJ RQJ W0 WM1 RP3' WM4 IR4 IZ4n DT4n HO4
                  NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR (proj1 OCAP)) as (PM & SR4 & CU4 & OC4).
      split; [reflexivity|]. split; [exact PM|]. split; [exact SR4|]. split; [exact CU4|]. split; [exact OC4|].
      (*                `unfold .. in *` over this ~250-hypothesis context left one kernel cast per changed hypothesis
         (3.3 s of the Qed in a stub bisection); the goal needs NO4 only *)
      split; [exact CR4|]. split; [first [exact (proj2 NO4) | solve [clear - NO4; unfold ZIface.zlength, Prelim.zlength in *; lia]
                                        | unfold ZIface.zlength, Prelim.zlength in *; lia]|].
      split; [intros _; exact (ZiInflHdXP.dp_hrep_of6w m m4 HA (is_head ist) hp hd hdoutR hb HR HAH
                                 (hdr_wr_chain m1 m3 m4 WM1 RP3' WM4) PX PN PC HRf4 HKf4)| exact FB].
    Qed.
    (* ---- THE G CASE at hp <> 0 (       ,           ; ZiInflWP.infl_G_core over the header layer,       's D core as
       the header template) ---- *)

    (* a fact lia must not case-split (g-residue's hd, LEARNINGS-DROP       ): exact still sees through it *)
    Definition hidep (P : Prop) : Prop := P.

    (** the entry header's footprint lies in its ranges (hfp6_ranges at the entry record itself) *)
    Lemma hfp6_entry : forall zz, InflHdSp.hfp6 hp hb hd zz ->
      exists r, In r (ZtRepP.head_ranges HA (is_head ist, hd)) /\ fst r <= zz < fst r + snd r.
    Proof.
      intros zz Hz. unfold InflHdSp.hfp6, InflHdSp.obuf_in in Hz. destruct Hz as [Hz|[Hz|[Hz|Hz]]].
      - exists (hp, Z.of_N GzHeader.SIZEOF_gz_header). split; [unfold ZtRepP.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. lia.
      - revert Hz. destruct (GzHeader.gzh_extra hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PX' : HA (ZtRepP.hkey (is_head ist) 1) = Some (InflHdSp.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepP.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdSp.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepP.head_ranges, ZtRepP.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. unfold ZIface.zlength in Hz. lia.
      - revert Hz. destruct (GzHeader.gzh_name hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PN' : HA (ZtRepP.hkey (is_head ist) 2) = Some (InflHdSp.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepP.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdSp.hb_n hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepP.obuf_range. rewrite El, PN'. left. reflexivity.
      - revert Hz. destruct (GzHeader.gzh_comment hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PC' : HA (ZtRepP.hkey (is_head ist) 3) = Some (InflHdSp.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepP.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdSp.hb_c hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; lia].
        unfold ZtRepP.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepP.obuf_range. rewrite El, PC'. left. reflexivity.
    Qed.

    (** the G post's P half at hp (ZiInflWP.infl_G_P): J6U's exit state, the model's head put on it, the grant's block
        as the window, the head witness hp *)
    Lemma infl_G_P_h : forall (m1 m3 m4 : mem) (pst3 : PState) (q : bptr) (A items : Z) (ist' : inflate_state)
        (zr : ZRet) (n' : Z) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = is_head sT -> is_self_blk sJ = is_self_blk sT ->
      is_window_blk sJ = Some (Z.to_N (d_alloc_n d)) -> arr_len (is_window sJ) = items ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 -> 0 <= items <= 2 ^ 23 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> wmono psegs m3 m4 ->
      RHEAP pst3 ((q, A, req_fa items 1) :: LB ++ LBL) m3 -> wr_at psegs m3 (A + HOOK_HDR) items ->
      FL_IREP m4 (IP pv S (A + HOOK_HDR)) (iset_head sJ hp) ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      MemRel.cell DPImg.psegs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds DPImg.psegs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 ->
      (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      0 <= out_cap ->
      Permutation (map fst [(Z.to_N (d_alloc_n d), (q, req_fa items 1))] ++ inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
                           ([(q, A, req_fa items 1)] ++ LBL)) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof.
      intros m1 m3 m4 pst3 q A items ist' zr n' sJ CARJ EHJ SBJ WBJ LN SQJ RQJ W0 IB WM1 RP3 WM4 HP3 WRW3 IR4 IZ4 DT4 HO4
             OL MSG Q1 Q2 Q3 Q4 PVI PVR OUI OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6p.ip_p FlGen6p.ip_strm FlGen6p.ip_w] in SCJ, WCJ, WLJ.
      assert (HWA : A + HOOK_HDR <> 0) by (unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia).
      assert (BNEW : Z.to_N (d_alloc_n d) <> is_self_blk sT).
      { intros E. pose proof IDS as (IDF & _). pose proof (ZiInflWP.bmap_key _ _ _ _ LBS) as K. rewrite <- E in K.
        apply in_map_iff in K. destruct K as (x0 & Ex0 & Hx0). rewrite Forall_forall in IDF.
        pose proof (IDF x0 Hx0) as L0. cbv beta in L0. rewrite Ex0, Z2N.id in L0 by lia. lia. }
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrP.img_lo \/ AddrP.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWP.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - (*               (G10 speed): the off-image fact and y's range are all it needs (10.0 s u at zr12) *)
          unfold hook_X, PAEF_BLOCK. first [solve [clear - HO Hy; lia] | lia]. }
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWP.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| first [solve [clear - ES ENS; lia] | lia]]).
      assert (SO : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWP.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWP.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWP.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (WRW : wr_at psegs m4 (A + HOOK_HDR) items) by exact (wr_at_transport psegs m3 m4 _ _ WRW3 WM4).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (32 + items * 1) <= R \/ R + k <= A).
      { intros R k HRk Hk.
        exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk
                 ltac:(first [solve [clear - ATL LOSP AL; lia] | solve [clear - RA1 RA2 RA4 Hk ATL LOSP AL; lia] | lia])). }
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      { assert (WBT : is_window_blk sT = None) by (apply (proj1 V4); exact W0).
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        assert (E1 : is_window_blk ist = None) by (clear - EWB0 WBT; congruence).
        assert (E2 : is_window_blk ist' = Some (Z.to_N (d_alloc_n d))) by (clear - EWBq WBJ; congruence).
        assert (E3 : is_self_blk ist' = is_self_blk ist) by (clear - ESBq SBJ ESB0; congruence).
        unfold inf_blks. rewrite E1, E2, E3. cbn [map fst app oblk]. apply perm_swap. }
      split.
      { unfold srep_inf, ZiRepP.srep_inf_hz, ZiRepP.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, (A + HOOK_HDR), hp.
        replace (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
          with ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d) by reflexivity.
        change ([(q, A, req_fa items 1)] ++ LBL) with ((q, A, req_fa items 1) :: LBL).
        unfold ZiRepP.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [rewrite EHJ; exact GA0|].
        split; [exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarP.isk_ranges_of_car _ CARJ)|].
        split.
        { unfold ZiRepP.isk_blocks_hz. rewrite SBJ, WBJ, LN. split.
          - exists blkS. cbn [bmap]. rewrite (proj2 (N.eqb_neq _ _) BNEW). split; [exact LBS|].
            unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR, IS_SIZE, ISLayout.isl_SIZE. first [solve [clear - ES ENS; lia] | lia].
          - cbn [ZRepP.ogrant_at_hz]. exists (q, A, req_fa items 1). cbn [bmap]. rewrite N.eqb_refl.
            split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa, ZRepP.HOOK_HDR, HookP.HOOK_HDR. lia. }
        split.
        { unfold ZiRepP.isk_wr, IS_SIZE, ISLayout.isl_SIZE. rewrite LN.
          split; [exact (ZiInflWP.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros _; exact WRW| exact (ZiInflWP.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepP.isk_apart. rewrite LN. split; [exact APS|]. intros _.
          pose proof (FRA pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)) as F1.
          pose proof (FRA S 7176 RS ltac:(lia)) as F2.
          unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR. split; lia. }
        apply ZiInflWP.isk_inv_new; [exact CARJ| exact V1| exact V2| exact V3| rewrite WBJ; discriminate| exact HWA| |].
        - rewrite LN. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. first [solve [clear - RA1 RA2 RA3 RA4 RA5 HWA AH AL; lia] | lia].
        - rewrite LN. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. first [solve [clear - RA1 RA2 RA3 RA4 RA5 HWA AH AL; lia] | lia]. }
      split; [exact CUJ|].
      destruct (ZiInflWP.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** the entry header's buffers are short (hrep's obuf_cells0 bounds them by 2^16) *)
    Lemma hshort_hd : ZiHdKept.hshort hd.
    Proof.
      pose proof HR as (_ & _ & OX & ON & OCm).
      unfold ZiHdKept.hshort, ZiHdKept.bshort. unfold ZtHrepP.obuf_cells0 in OX, ON, OCm.
      split; [| split].
      - destruct (GzHeader.gzh_extra hd); [destruct OX as (p & _ & _ & _ & _ & L & _); lia| exact I].
      - destruct (GzHeader.gzh_name hd); [destruct ON as (p & _ & _ & _ & _ & L & _); lia| exact I].
      - destruct (GzHeader.gzh_comment hd); [destruct OCm as (p & _ & _ & _ & _ & L & _); lia| exact I].
    Qed.

    (** F3 for the resume after the grant: ICall6Bhp.inflate_fl_inbh with J6U's header frame narrowed to the call's
        exit record (as infl_JWhN narrows the W run's); a named premise of the case until F3 lands *)
    Definition inbh_narrow_stmt : Prop :=
      forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState) (R0 RW regs : bvmap 5 word) (mem0 : mem)
             (q : FlGen6p.iptrs) (s : inflate_state) (zc : ZCall) (f sp0 ra0 inp0 outp0 zcl fa ff w sz : Z) (b : Prog.blk)
             (hp0 : Z) (hb0 : InflHdSp.hbufs) (hd0 : GzHeader.gz_header),
        ICall6hp.TWFH R0 RW q inp0 outp0 s zc f fa ff sz mem0 hp0 hb0 hd0 ->
        (forall x, InflHdSp.hfp6 hp0 hb0 hd0 x -> ~ (w <= x < w + sz)) ->
        FlGen6p.rkeep RW regs FlGen6p.FL_KEEP -> getr R0 2 = Z_to_bv 64 sp0 -> getr R0 1 = Z_to_bv 64 ra0 ->
        getr regs 10 = Z_to_bv 64 w -> getr regs 2 = Z_to_bv 64 (sp0 - FL_ZWD) ->
        zcl + FlGen6p.FL_FRA <= sp0 -> sp0 <= 2 ^ 47 -> InflRod6p.rod6p_clear mem0 ->
        ExSmallIface.blk_okz DPImg.psegs mem0 FlGen6p.FL_IMG_TOP zcl w sz ->
        ExSmallIface.all_apart ((w, sz) :: (sp0 - FlGen6p.FL_FRA, FlGen6p.FL_FRA) :: (FlGen6p.ip_strm q, 112)
                                :: (outp0, zc_avail_out zc) :: (inp0 - 4, zlength (zc_input zc) + 4)
                                :: FlGen6p.iblocks q (2 ^ is_wbits s)) ->
        InflCallC.postc_stmt ->
        let hdx := snd (snd (InflateHead.inf_loop_h ivar_16 f
                               (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M s (icall_of_zcall zc))) hp0, hd0))) in
        exists (regs' : bvmap 5 word) (mem' : mem) (nout : Z) (g : Z -> Z) (sh : inflate_state),
          let s' := fst (fst (HarnessFacts.inflate_p ivar_16 (Some (b, g)) s zc f)) in
          let r := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (b, g)) s zc f)) in
          InflateHmBridge.brel (sh, r) (s', r)
          /\ (forall o, 0 <= o < sz -> g o = ICall6Bp.mbyte mem0 (w + o))
          /\ OC.msteps DPImg.psegs (@OP.mkst fx regs (Z_to_bv 64 FL_A_ZB) mem0 (OP.seg_rom DPImg.psegs))
                                      (@OP.mkst fx regs' (Z_to_bv 64 ra0) mem' (OP.seg_rom DPImg.psegs))
          /\ 0 <= nout <= zc_avail_out zc
          /\ Frame.frame_mod mem0 mem'
               (((Z_to_bv 64 (sp0 - FL_IFR), FL_IFR) :: (Z_to_bv 64 (FlGen6p.ip_strm q), 112) :: (Z_to_bv 64 outp0, nout)
                   :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP (FlGen6p.ip_strm q) (FlGen6p.ip_p q) w) sz))
                ++ ICall6hp.hregs6 hp0 hb0 hdx)
          /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp0 /\ getr regs' 1 = Z_to_bv 64 ra0
          /\ FlGen6p.rkeep R0 regs' FlGen6p.FL_KEEP
          /\ (nout = zlength (zr_output r) /\ - 4 <= zr_consumed r <= zlength (zc_input zc)
              /\ FL_IREP mem' (FlGen6p.IP (FlGen6p.ip_strm q) (FlGen6p.ip_p q) w) (iset_head sh hp0)
              /\ izs_cells FL_MSGA mem' (FlGen6p.ip_strm q) (inp0 + zr_consumed r) (zlength (zc_input zc) - zr_consumed r)
                   (outp0 + nout) (zc_avail_out zc - nout) (zr_strm r) (FlGen6p.ip_p q) fa ff
              /\ ExSmallIface.holds DPImg.psegs mem' outp0 (zr_output r)
              /\ MemRel.cell DPImg.psegs mem' (FlGen6p.ip_strm q + 88) 4 (zs_data_type (zr_strm r)))
          /\ InflHdSp.hrep6 mem' hp0 hb0 hdx /\ ZiHdKept.hrel hd0 hdx
          (* F2: the machine's exit length is the header run's *)
          /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 f
               (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M s (icall_of_zcall zc))) hp0, hd0))))).

    (** the ROM side at the hook's return (ZiInflWP.infl_W_rod3 over the header's writes, which are off the image) *)
    Lemma infl_W_rod3_h : forall (m1 m3 : mem) (nout : Z),
      munch (wl0 nout ++ U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdoutR)) m m1 ->
      ZiHdKept.hrel hd hdoutR -> ZiHdKept.hshort hdoutR ->
      rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> mem_inv psegs m3 -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> 0 <= nout ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) -> nout <= out_cap ->
      InflRod6p.rod6p_clear m3.
    Proof.
      intros m1 m3 nout MU HREL' HSH' RP MI3 URO PVI PV0 N0 (OP0 & OUI) NO.
      pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_P in LOSP.
      pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      unfold ZSTRM_SIZE' in PVI.
      apply ZiInflLiftP.dp_rod6; [exact MI3|].
      intros a Ha. unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha.
      assert (Ra : 0 <= a < 2 ^ 64) by lia.
      assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) a).
      { right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
      assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
      unfold SymEx2Expr.zw. change (Z_to_bv 64 a) with (wa a).
      rewrite (proj1 (RP a Ra CL NXa)). rewrite MU.
      - exact (URO a Ha).
      - rewrite wa_unsigned by lia. apply outside_app2.
        + unfold wl0. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
          destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia.
        + apply outside_all. intros iv Hiv Hin.
          destruct (hregs_facts hdoutR HREL' HSH' iv Hiv) as (_ & _ & HO & _). lia.
    Qed.

    (** THE G CASE at hp <> 0: the hooked run asks, the schedule grants (ZiInflWP.infl_G_core over the header layer:
              's narrowed W run, F3 for the resume as inbh_narrow_stmt, the model's header record by M1) *)
    Lemma infl_G_core_h : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      inbh_narrow_stmt -> InflCallC.postc_stmt -> zalloc_hook_granted -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      infl_JWhN sz ->
      (*       's L1 apartness (infl_L1_R's APX) and the pristine RELRO at entry *)
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6p.FL_FRA, FlGen6p.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT)) ->
      DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      infl_goal_h.
    Proof.
      intros ans sz INBN POSTC ZAG IDH CARi HLq HI0 ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmWU.hm_ask_grant req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB) as (x & items & Esz & IR32 & RUN & BR & _).
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in ASK.
        rewrite Hc in ASK. cbn in ASK. discriminate ASK. }
      (* the model's header record is J6U's (M1) *)
      assert (HD : snd x = hdoutR).
      { rewrite (InflateIeqHW.inflate_hm_hd ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd _ _ x Hc RUN).
        rewrite InflateHmBridge.went_W1M.
        destruct (InflateIeqHW.hloop_model_j6u flush ist sT (mkZCall inb out_cap z) hd hp IDH CARi ZC N4' SQ HLq HI0 HP0)
          as (_ & EG & _).
        exact EG. }
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWP.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply evt_done.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 272)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the W run's exit record: the header kept and short; the window's size *)
      pose proof TW as TW'. destruct TW' as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
      destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & HX & _ & Esx & W8x & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf1 & HKf1).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf1) as HSf1.
      assert (IB : 0 <= items <= 2 ^ 23).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflCtx6p.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre_h hdoutR HKf1 HSf1 m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & MG1 & HPRE).
      (* the hook grants: one raw malloc *)
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := items) (size := 1);
          [exact HPRE| lia| lia| unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia| exact AEB]. }
      cbv beta. intros r pst3 ms3 HRg. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HRg|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A
                  & E4 & FRM3 & HP3 & SO3 & HDR3 & (body & BODY) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4.
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret. cbv beta.
      pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 272)) = bv_unsigned sp - 272) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      (* J6U's resume from the hook's return (F3: inflate_fl_inbh narrowed), the grant's block as the window *)
      set (RH := mkR (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 272)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 (A + HOOK_HDR)) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                     t3' t4' t5' t6').
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl)) as RB.
      pose proof RB as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
      try rewrite Z.mul_1_r in RA1. try rewrite Z.mul_1_r in RA2. try rewrite Z.mul_1_r in RA3.
      try rewrite Z.mul_1_r in RA4. try rewrite Z.mul_1_r in RA5.
      assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (32 + items * 1) <= R \/ R + k <= A).
      { intros R k HRk Hk.
        exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk
                 ltac:(first [solve [clear - ATL LOSP AL; lia] | solve [clear - RA1 RA2 RA4 Hk ATL LOSP AL; lia] | lia])). }
      edestruct (INBN (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6p.IP pv S W) (iset_head sT 0) (mkZCall inb out_cap z) flush
                   (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook (A + HOOK_HDR)
                   items (Z.to_N (d_alloc_n d)) hp hb hd) as (regs4 & m4 & nout4 & g4 & sh & INB).
      14: {
        cbv zeta in INB.
        destruct INB as (BRJ & Eg & MS4 & NO4 & FM4 & E10 & E2' & E1' & RK4 & (EN4 & CR4 & IR4 & IZ4 & HO4 & DT4) & HRf4 & HKf4 & HLF4).
        fold hdoutR in FM4, HRf4, HKf4.
        assert (EPC : ret_pc (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
          by (rewrite ret_pc_even by (unfold H_updwinP.P_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
        rewrite EPC. fold RH.
        eapply evt_cut; [| intros ms' H'; exact H'].
        eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
        intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
        apply evt_done. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta.
        (* ---- the model: the hooked result against J6U's resume of the head-erased twin ---- *)
        assert (AQ : InflateIeqHarness.AQ (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) (Some (Z.to_N (d_alloc_n d), g4)))
          by (cbn; reflexivity).
        destruct (InflateIeq16.SEQ_INFL16G _ _ ist sT (mkZCall inb out_cap z) flush AQ CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
        pose proof (InflatePHead.inflate_p_head ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush 0) as EHP.
        pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK0 & _ & _ & IVT).
        pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush
                      CART ZC N4') as CARJ.
        pose proof (InflateIeq16.inflate_p_keephead ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
          as KHJ.
        assert (ASKJ : snd (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
                       = Some items)
          by (rewrite EASK; rewrite (ZiInflWP.inflate_p_ask ivar_16 _ ans); exact ASK).
        pose proof (ZiInflWP.inflate_p_ask_ibw ivar_16 (Z.to_N (d_alloc_n d)) g4 sT (mkZCall inb out_cap z) flush items ASKJ)
          as IBJ.
        set (pM := HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                     flush) in *.
        destruct (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
          as [[sTs zT] aT] eqn:EPT.
        cbn [fst snd] in EASK, ZEQ, SQR, EDT, EHP, CARJ, KHJ, ASKJ, IBJ.
        rewrite EHP in BRJ, E10, EN4, CR4, IZ4, HO4, DT4. cbn [fst snd] in BRJ, E10, EN4, CR4, IZ4, HO4, DT4.
        destruct IBJ as (SBJ0 & WBJ0 & LNJ). rewrite ?EPT in SBJ0, WBJ0, LNJ. cbn [fst snd] in SBJ0, WBJ0, LNJ.
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        destruct x as [[ist' zr] hd']. cbn [fst snd] in BR, HD |- *. subst hd'.
        pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
        assert (EZ : zT = zr) by (rewrite (ZiInflHmU.zret_eq _ zT ZEQ EDT); exact (eq_sym BR4)).
        (* F1 at hp <> 0: a NAME / COMMENT exit's length is J6U's header loop's (hltie_hp), so the resume's (F2) *)
        assert (HLT : InflateIeq.hlen_live (is_mode ist') = true -> is_length sh = is_length ist').
        { intros HM. rewrite HLF4. symmetry.
          exact (hltie_hp flush ist sT (mkZCall inb out_cap z) hd hp _ _ _ _ IDH CARi ZC N4' SQ HLq HI0 HP0 Hc RUN HM). }
        rewrite EZ in E10, EN4, CR4, IZ4, HO4, DT4.
        cbv zeta in MR. fold pM in MR. rewrite <- BR4 in MR.
        destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
        (* the post's twin: the machine's exit state with the model's head *)
        destruct BRJ as (B1 & B2 & B3 & _). cbn [fst snd] in B1, B2, B3.
        assert (Eh : sh = iset_length (iset_head sTs 0) (is_length sh)).
        { rewrite <- (ZiInflHmU.iset_length_eta0 sh) at 1.
          change (iset_length sh (is_length sh)) with (iset_length (iset_length sh 0) (is_length sh)). rewrite B1. reflexivity. }
        assert (EHI : is_head sTs = is_head ist) by (rewrite KHJ; exact EHD).
        set (sJ := iset_head sh (is_head ist)).
        assert (EsJ : sJ = iset_length sTs (is_length sh)).
        { unfold sJ. rewrite Eh at 1. rewrite <- EHI. destruct sTs; reflexivity. }
        assert (SQJ' : InflateIeq.SEQ ist' sJ).
        { rewrite EsJ. apply (SEQ_relen (ist', zr) _ sTs (is_length sh) BR SQR). cbn [fst].
          destruct (InflateIeq.hlen_live (is_mode ist')) eqn:HH; [intros _; exact (HLT eq_refl)|].
          intros [XL|XH]; [| discriminate XH].
          (* off NAME / COMMENT: the live length, the plain run's, the twin's and the machine's *)
          pose proof BR as (B1' & B2' & _). cbn [fst] in B1', B2'.
          set (P := fst (fst pM)) in *.
          assert (XP : InflateIeq.live_length P = true).
          { change (InflateIeq.live_length (iset_length P 0) = true). rewrite <- B1'. exact XL. }
          pose proof SQR as (CS & _ & SL & _).
          assert (XT : InflateIeq.live_length sTs = true).
          { unfold InflateIeq.live_length in *. unfold InflateIeq.icoreq in CS.
            replace (is_mode sTs) with (is_mode P) by congruence. replace (is_flags sTs) with (is_flags P) by congruence.
            exact XP. }
          transitivity (is_length sTs); [exact (B2 XT)|]. rewrite (B2' XP). exact (SL (or_introl XP)). }
        assert (CARsh : InflateCarDef.CAR sh) by exact (InflateCarInflate.car_brel sh (iset_head sTs 0) CARJ B1 B2 B3).
        assert (CARsJ : InflateCarDef.CAR sJ) by exact CARsh.
        assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
        assert (SBJ : is_self_blk sJ = is_self_blk sT) by (rewrite EsJ; exact SBJ0).
        assert (WBJ : is_window_blk sJ = Some (Z.to_N (d_alloc_n d))) by (rewrite EsJ; exact WBJ0).
        pose proof IR4 as ((_ & _ & _ & _ & _ & _ & WLJ) & _ & _). cbn [FlGen6p.ip_w] in WLJ.
        assert (LN : arr_len (is_window sJ) = items).
        { assert (HWA : A + HOOK_HDR <> 0) by (unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia).
          pose proof (WLJ HWA) as E. change (is_window (iset_head sh hp)) with (is_window sJ) in E.
          change (is_wbits (iset_head sh hp)) with (is_wbits sJ) in E.
          pose proof CARsJ as (_ & _ & W15 & _).
          assert (LB0 : 0 <= arr_len (is_window sJ) < 2 ^ 32).
          { rewrite E. destruct (Z_lt_le_dec (is_wbits sJ) 0) as [Hn|Hn]; [rewrite (Z.pow_neg_r 2 _ Hn); lia|].
            split; [apply Z.pow_nonneg; lia|]. apply Z.le_lt_trans with (2 ^ 15); [apply Z.pow_le_mono_r; lia| lia]. }
          rewrite LNJ. rewrite EsJ in LB0 |- *. cbn [is_window iset_length] in LB0 |- *.
          unfold mul32. rewrite Z.mul_1_r. symmetry. apply wrap32_id. exact LB0. }
        clear WLJ B2 B3.
        (* ---- the exit registers: ra, sp, a0 = rc, the callee-saved of the entry ---- *)
        assert (KP : forall r, In r FL_KEEP ->
                  PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                     y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
          by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
        assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
        assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
        assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
        assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inlk)).
        assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inlk)).
        subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
        replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
        2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
            pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
            rewrite Z_to_bv_bv_unsigned. exact ERP. }
        (* ---- J6U's writes after the hook: frame, z_stream, output, state block, the grant's window, the header ---- *)
        change (hidep (hp <> 0)) in HP0. change (hidep (is_head ist <> 0)) in HI0.
        change (hidep (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4)) in INI.
        destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
        pose proof (@ATOP_hi rc) as AH.
        pose proof BLK0 as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        pose proof IVT as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in SI, S47, ES, ENS.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        destruct OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB. cbn [zc_avail_out zc_input] in NO4.
        assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        set (LHo := U2Kit.fm_ivs (ICall6hp.hregs6 hp hb hdoutR)).
        set (W4 := [(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout4); (S, S + 7176);
                    (A + HOOK_HDR, A + HOOK_HDR + items)] ++ LHo).
        assert (MU4' : munch W4 m3 m4).
        { revert MU4. unfold U2Kit.fm_ivs at 1. rewrite map_app. fold LHo.
          unfold FlGen6p.wz, FlGen6p.iblocks, FlGen6p.FL_ISTATE_N, FL_IFR.
          cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm].
          replace (A + HOOK_HDR =? 0) with false by (symmetry; apply Z.eqb_neq; unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia).
          cbn [map fst snd app]. unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in *.
          (*               (G10 speed): each side condition's lia over the range facts (3.5 s u at zr12); fallback kept;
             ed.2: one rewrite per sentence (the single `rewrite !` sentence read 2.05 s u at load 219) *)
          try (rewrite unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia])).
          try (rewrite unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia])).
          try (rewrite unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia])).
          rewrite ?unsigned_lit by (first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 LOSP ATL AL AH AA AB SPAB
                                                         PV0 PVI PVR PVAB OP0 OUI OAB; unfold hidep in *; lia] | lia]).
          replace (bv_unsigned sp - 416 + 416) with (bv_unsigned sp) by lia. intros MU; exact MU. }
        assert (FO4 : Forall (fun iv : Z * Z => snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv) W4).
        { unfold W4. apply Forall_app. split.
          - unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR.
            repeat (apply Forall_cons; [cbn [fst snd]; first [solve [clear - RS1 RS2 RS4 S0 SI S47 ES ENS RA1 RA2 RA4 RA5 LOSP ATL
                                                                    AL AH AA PVI OUI OP0 NO4; unfold hidep in *; lia] | lia]|]).
            apply Forall_nil.
          - apply Forall_forall. intros iv Hiv. exact (proj1 (proj2 (proj2 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)))). }
        assert (DJ4 : forall A0 n, AddrP.img_lo <= A0 -> A0 + n <= AddrP.img_hi -> 0 <= n -> disjoint_from W4 A0 n)
          by (intros A0 n H1 H2 H3; exact (disjoint_offimg _ A0 n FO4 H1 H2 H3)).
        assert (OFF4 : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside W4 a)
          by (intros a Ha; exact (outside_offimg _ a FO4 Ha)).
        (* the off-image disjunctions are now in DJ4 / OFF4: hide them from lia *)
        change (hidep (pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv)) in PVI.
        change (hidep (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp)) in OUI.
        change (hidep (A + (32 + items) <= AddrP.img_lo \/ AddrP.img_hi <= A)) in RA5.
        change (hidep (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S)) in SI.
        change (hidep (blk_addr blkS + blk_size blkS <= AddrP.img_lo \/ AddrP.img_hi <= blk_addr blkS)) in RS5.
        unfold zi_hook_post.
        exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv3.
        exists [(Z.to_N (d_alloc_n d), (q, req_fa items 1))], [(q, A, req_fa items 1)], (@nil N), LBL.
        split; [reflexivity|]. split; [exact FRM3|]. split; [exact RCV|].
        split; [cbn [fold_right app]; rewrite d_alloc_n_sd; reflexivity|].
        split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
        split; [intros b [E|[]]; cbn [fst] in E; subst b; unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia;
                rewrite Z2N.id by lia; lia|].
        split; [constructor; [intros []| constructor]|].
        split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
        split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
        split.
        { cbn [app]. eapply RHEAP_perm; [| apply Permutation_middle].
          eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
          assert (INC : forall b, In b LB -> In b ((q, A, req_fa items 1) :: LB ++ LBL))
            by (intros b Hb; right; apply in_or_app; left; exact Hb).
          assert (INC2 : forall b, In b (LB ++ LBL) -> In b ((q, A, req_fa items 1) :: LB ++ LBL))
            by (intros b Hb; right; exact Hb).
          unfold W4. apply Forall_app. split.
          - unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR.
            constructor; [left; cbn [fst]; lia|].
            constructor; [exact (@ZiInflWP.rcw_of_range rc LB _ (bv_unsigned sp) pv 112 112 PVR INC ltac:(lia) ltac:(lia))|].
            constructor; [exact (@ZiInflWP.rcw_of_range rc (LB ++ LBL) _ (bv_unsigned sp) outp out_cap nout4 OUTR INC2 ltac:(lia)
                                   ltac:(lia))|].
            constructor; [right; right; exists blkS; split; [right; apply in_or_app; right; exact INS| cbn [fst snd]; lia]|].
            constructor; [right; right; exists (q, A, req_fa items 1); split; [left; reflexivity|];
                          cbn [fst snd blk_addr blk_size]; unfold req_fa; lia|].
            constructor.
          - apply Forall_forall. intros iv Hiv. destruct (proj1 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)) as [H|[H|(b & Hb & H1)]];
              [left; exact H| right; left; exact H| right; right; exists b; split; [right; exact Hb| exact H1]]. }
        split; [exact SO3|].
        split.
        { destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
          unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3.
          unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
          split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          exists rest3. split; [exact RL3|].
          eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
        split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
        split.
        { assert (ST1 : stk psegs m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
          assert (ST3h : stk psegs m3 (bv_unsigned sp - 272) (bv_unsigned sp)).
          { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
            destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
            assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) a) by (left; lia).
            assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
            destruct (RP3' a ltac:(lia) CLa NXa) as (E3 & W3).
            split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
          apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
          exact (stk_merge psegs m3 lo (bv_unsigned sp - 272) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
        split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split.
        { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4. apply Forall_app. split.
          - unfold hidep in PVI, OUI, RA5, SI. unfold RAUXV_CELL, ZRepP.HOOK_HDR, HookP.HOOK_HDR.
            repeat (apply Forall_cons; [cbn [fst snd];
              first [solve [clear - PVI OUI RA1 RA2 RA4 RA5 SI S0 RS1 RS2 RS4 ES ENS LOSP ATL AL AH AA SPAB AB PVAB OAB OP0 NO4
                                   OCAP; lia] | lia]|]).
            apply Forall_nil.
          - apply Forall_forall. intros iv Hiv. destruct (hregs_facts hdoutR HKf1 HSf1 iv Hiv) as (_ & _ & HO & HB & _).
            unfold RAUXV_CELL. split; [exact HB| lia]. }
        split.
        { (* every client cell outside the statement's write set: the entry .. the call (      's infl_rpres_Rh), the
             hook (its rpres, hook_X inside zi2X), the resume (J6U's writes: X, the header's at the exit record, or the
             fresh grant) *)
          eapply rpres_trans.
          { exact (infl_rpres_Rh hdoutR HKf1 HSf1 m1 nout MU1 WM1 NO ESB0 EWB0). }
          eapply rpres_trans.
          { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
          eapply rpres_of_munch'; [exact MU4'| exact WM4|].
          intros a Ha HC HXo. unfold W4. apply outside_app2.
          - unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. cbn [outside].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FA. unfold req_fa in FA.
            assert (XP : ~ (pv <= a < pv + 112)).
            { intros Hx. apply HXo. left. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. clear - Hx. lia. }
            assert (XO : ~ (outp <= a < outp + nout4)) by (intros Hx; apply HXo; right; right; left; clear - Hx NO4; lia).
            assert (XS : ~ (S <= a < S + 7176)).
            { intros Hx. apply HXo. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
              split; [rewrite <- ESB0; exact LBS| clear - Hx ES ENS; lia]. }
            assert (XF : bv_unsigned sp <= a \/ a < bv_unsigned sp - 416).
            { destruct HC as [H|[H|(b & Hb & H1)]]; [left; lia| right; lia|].
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1' & B2' & B3' & B4' & B5'). right; lia. }
            split; [intros Hx; clear - XF Hx; lia|]. split; [exact XP|]. split; [exact XO|]. split; [exact XS|].
            split; [intros Hx; clear - FA Hx; lia | exact I].
          - apply outside_all. intros iv Hiv Hin. apply HXo. right; right; right; left.
            split; [exact HP0| exact (proj1 (proj2 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)) a Hin)]. }
        (* ---- THE P PREDICATE: infl_G_P_h at J6U's exit state, the header at the exit record ---- *)
        assert (WRW3 : wr_at psegs m3 (A + HOOK_HDR) items).
        { pose proof BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
          rewrite Z.mul_1_r in WRB. exact WRB. }
        rewrite EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
        (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's (the twin: the plain run's state on sT
           up to its length, EsJ; the model: the hooked row, ZtKeepQ.ihm_rq) *)
        assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
        { transitivity (ZiSeqR.rqp sT).
          - rewrite EsJ, ZiKeepRq.rqp_set_length.
            pose proof (ZiKeepRq.inflate_p_rqp ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush) as K.
            rewrite EPT in K. exact K.
          - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
        pose proof (fun n' => infl_G_P_h m1 m3 m4 pst3 q A items ist' zr n' sJ CARsJ EHJ SBJ WBJ LN SQJ' RQJ W0 IB WM1 RP3' WM4 HP3
                                WRW3 IR4 IZ4 DT4 HO4 ltac:(unfold ZIface.zlength, Prelim.zlength in *; lia) MSG Q1 Q2 Q3 Q4
                                PVI PVR OUI OUTR (proj1 OCAP)) as GP.
        split; [reflexivity|]. split; [exact (proj1 (GP 0))|]. split; [exact (proj1 (proj2 (GP _)))|].
        split; [exact (proj1 (proj2 (proj2 (GP 0))))|]. split; [exact (proj2 (proj2 (proj2 (GP 0))))|].
        split; [exact CR4|]. split; [unfold ZIface.zlength, Prelim.zlength in *; lia|].
        split; [intros _; exact (ZiInflHdXP.dp_hrep_of6w m m4 HA (is_head ist) hp hd hdoutR hb HR HAH
                                   (hdr_wr_chain m1 m3 m4 WM1 RP3' WM4) PX PN PC HRf4 HKf4)| exact FB]. }
      - rewrite unsigned_lit in RP3, ST3 by lia.
        exact (infl_W_twf3_h regs' items m1 m3 TW RP3 ST3 PVI PVR OPL OUTR INI INR).
      - (* the grant lies outside the entry header's footprint (a fresh block, apart from every client range) *)
        intros zz Hz Hin. destruct (hfp6_entry zz Hz) as (r & Hr & Hzr). destruct (HH2 r Hr) as (RC & _ & _ & _).
        pose proof (FRA (fst r) (snd r) (ZiInflWP.rcr_widen _ _ _ _ _ RC LIB) ltac:(lia)). unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR in Hin. lia.
      - intros rr Hr. rewrite ER. unfold FL_KEEP in Hr. cbn [In] in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr.
      - change (PropExec.getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned.
      - change (PropExec.getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned.
      - reflexivity.
      - reflexivity.
      - unfold FL_FRA. lia.
      - lia.
      - rewrite unsigned_lit in RP3 by lia.
        exact (infl_W_rod3_h m1 m3 nout MU1 HKf1 HSf1 RP3 MI3 URO PVI PV0 ltac:(lia) OPL ltac:(lia)).
      - (* the window block: the grant's body, in a heap block off the image *)
        destruct BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
        rewrite Z.mul_1_r in WRB.
        apply (ZiInflLiftP.dp_blk_okz ZRepP.HOOK_HDR
                 (fun b' => if (b' =? Z.to_N (d_alloc_n d))%N then Some (q, A, req_fa items 1) else None)
                 (Z.to_N (d_alloc_n d)) m3 (A + HOOK_HDR) items).
        + intros b' blk Hb. destruct (b' =? Z.to_N (d_alloc_n d))%N; [injection Hb as <-; exact RB| discriminate Hb].
        + unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; reflexivity.
        + unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR; lia.
        + exists (q, A, req_fa items 1). rewrite N.eqb_refl. split; [reflexivity|].
          cbn [blk_addr blk_size fst snd]. unfold req_fa, ZRepP.HOOK_HDR, HookP.HOOK_HDR. lia.
        + lia.
        + exact WRB.
        + unfold ZRepP.HOOK_HDR, HookP.HOOK_HDR. lia.
      - (* the grant apart from the frame, the z_stream, the output, the input and the state block *)
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR, HookP.HOOK_HDR in ES, ENS.
        cbn [all_apart]. split; [| exact APX].
        unfold FlGen6p.iblocks, FlGen6p.FL_ISTATE_N. cbn [FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm zc_avail_out zc_input].
        rewrite W0. cbn [Z.eqb app apart_from_all]. unfold ExSmallIface.apart, ZRepP.HOOK_HDR, HookP.HOOK_HDR, FlGen6p.FL_FRA.
        split; [left; lia|].
        split; [destruct (FRA pv 112 (ZiInflWP.rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)); [left| right]; unfold ZSTRM_SIZE' in *; lia|].
        split; [destruct (FRA outp out_cap OUTR ltac:(lia)); [left| right]; lia|].
        split; [destruct (FRA (inp - 4) (zlength inb + 4) (ZiInflWP.rcr_widen _ _ _ _ _ INR LIB) ltac:(unfold zlength in *; lia));
                [left| right]; unfold ZIface.zlength, Prelim.zlength in *; lia|].
        split; [| exact I].
        assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176).
        { right; right. exists blkS. split; [apply in_or_app; right; exact INS| lia]. }
        destruct (FRA S 7176 RS ltac:(lia)); [left| right]; lia.
      - exact POSTC.
    Qed.
  End RPostH.
  End Case.
End ZiInflRH.
