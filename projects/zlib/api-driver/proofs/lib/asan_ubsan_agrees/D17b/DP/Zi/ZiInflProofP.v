(*         (P3, the DP lift):       's DU/Zi/ZiInflProofU.v ported to the plain build by renames (               ), then the P patches. *)
(*        (Part D, the inflate DU lift,           ;           item 3 /       ): ZI_INFLATE, the proof of
   ZiStmt2DP.inflate_stmtP on pc-inflate's concrete srep_inf (ZiRepU), header-less first (hp = 0; E13's remainder,
             , widens it), by case on J6U's ask, as ZiSetdictUProof does for inflateSetDictionary:
   - R: no window request: ZiInflHmU.hm_noask (zliftD's log stays []), the machine run ICall6p.inflate_fl_R, the post by
     ZiInflLiftP.dp_srep_exit;
   - W (a window request): the hook call between ICall6p.inflate_fl_W and ICall6Bp.inflate_fl_inb / ICallN6p.inflate_fl_denied.
   The model facts J6U's call layer takes (FFOKc .. ASKWB), the SEQ congruence on ivar_16 (SEQ_INFL16,                     )
   and the msg table (FP1) are section hypotheses until their owners land them.
   This file: the section and the goal; the cases follow. *)
(*                      (      G10, r2;                , the DP twin of    (3)): From ...D17b.DslSpec Require ArmStmtP -> From ...D17b.DP.Tr2 Require ArmStmtP, the copy whose prelro_cells0 the        statement modules use (qualified DP.Tr2.ArmStmtP.x names unchanged); nothing else *)
(*                      names only (     /    ,                ): qualified uses ArmStmtP.x (and LibRepP.x where listed in                     ) written DP.Tr2.ArmStmtP.x / DP.Tr2.LibRepP.x, because the short names also match the DU Tr2 modules once a D17b.DU text is loaded (                ); Require lines and statements otherwise unchanged *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflLiftP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.   (* implM_getD' / _prefix' / _ret_then / _modify_ret' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import BridgeKit RegsFull.   (* evt_of_msteps_mkR, rfull_mkR *)
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require ZiInflCarP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC InflCallC InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICall6p InflRod6p InflCtx6p Callee6cp CalleeAdlerAny6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require CalleeKits6p.   (*        's kits: memcpy, adler32, ROM6p *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require ICallS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePadOk.   (*        PAD_OBLIV: the zero pad *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflProofP () := KReplay.lz_vm "#&-XI<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b2DP2Zi<ZiInfl!sd$P2OP7FPState00C:!t+_3J6P9InflCtx6p9loop_stmt!s|fCallee6cp<crc32_run6pj!t#bD6P<!t#%Kits6p5ROM6pC9!s{Z3J6U8InflInvCAdispatch_okc!u|%!s~_!vu%allC;entry!syp9pad!swp8rc!svp:postc!yba8ZlibSpec6zmodel=InflateCarDef3CARC;!|ib3Tr28ArmStmtP=prelro_cells0C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01I!sD+4Init5Logic2or0!sz?e!sB<3addC<!u_f2Sp8ZiStmtDP;ZSTRM_SIZE'!uD@2!sD=8positive!sKI3!sKG1!#3#`2DP=RMalloc_iface=rclient_rangeC45stdpp9bitvector;definitions;bv_unsigned!v2>N02!|3]Lib3Mem8bytes_at!ued5DPImg5psegs!te\4Spec5Stdio8to_!tk$!{+,5Lists7ListDef6Forall00I!yM?0!{k83and00!tua6Prelim7zlength!|E=pow!sC=subK!tp19Datatypes4list!{:/!sF81C!uX8no!xBb7DslSpec7LibRepP7fp_strm!s|ublks!s|q4bma!#<|\!st'6DState8d_block!{=]6!~h%8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj!{r^!wA/InvD8inf!x@%!zu;3app!vic<!s,%B!w^$5!we$!#=uk6ZIface:Z_NO_FLUSH!t%s7Z_TREES!#=78eq!#Gt]!t@3<!#@:%!{0$7is_mode!t+y4SYNC!#I#d7FlInf6p4LXS4!#;#_4Step8rw!#B#$I!sq_5Cells4cell00K!spk1!#>F@7Z_to_bv!vrm7FL_MSGA!{7s6zs_msg!{6:x!#=:?N00C4!#;e%!#=x$4List2InI!#3H:6option00K!sHC1!#3oo8blk_addr!s|usize!#H'j9!#H'$2DP;zi_hook_pre!#FOq5RHEAP!#>Kqlbl_rel!#:'c5VmRep9aef!~Z%!#F\i:PAEF_BLOCK!sxj8!sx$EXT!svd:!wd&Rep6RERRNO!#4Uk2!tkd;!tk&Tree8rauxv_ok!#L'c7mem_inv!so`5Frame3st!t^a8RunConst4ATOP!#S,s:ZI_STACK_P!#Jj;6moduloI!#9J?2bv!#`:b!z'14RATP!vY`2FP4frm0!#H~j9d_sched32!sxn!#5P$n!#7It9ZI2_TICKS!t|k5d_cfg!#IGdArm!s|$ids_ok!#<{;4prod!#F0m4Prog3blk!#J_<sndI!#FAw=i!s3%_s!#iK$I!#A^q4ZRet!#ITnHarnessFacts9!u3'p!#J\zvar_16K!v3r5ZCall01!#CSC2C>!}4b!#o$26!s3%4Case5RPost7infl_JR!#5$\J6U7InflWb0:askwb!#hK$!u1~!u11W!t9~!t9'8!t9$APX!#;zh7ATOP_lo!#jec2Zi6ZiRepP;srep_inf!#cbgZRepP8z!sz$hz!svkgzh!#Jl$!}ezs_head!vsg4IS6P;is6_scalars!#E2\J6S8ISLayout7is_ptrs!#k4]!uy@9iset!u{q:is6_array!#aE\2E16MemRel5cells!#5O;3na!#f~>!sE$1!#Tzr7arr_len!wY|_window!u-xget!#3Km:isk!#qg$s!s|n=isk!#gx%!#3SmHOOK_HDR!twn6isk_wr!sxn9isk_apar!wlo7isk_inv!#ps<eqb!#F=<bool!#\83!#ea+!#?}<!s`%1!#NN<eqb_eq!sfB2!#^;'9micromega9SatDivModCZ_mod_nonneg!s,&!t?<>pow_pos!sN&!#_t74True!#~?=:pow!sf+!tg4:ZM!s1';!s_%!x%$!#vd3!#tR20K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op205K!v?A1!v~<8B!t\&C!yo@CZ!sT$Checker_sound!sXA=!sX0C!yc<4fin!#>Hg:!#G7$CarP7CAR_SEQ!#:lr;zs_total_in!t&s<!t&+out!t'wdata_type!t's8zs_adler!#;|i5zmsg!#_8<3opp!t8d>!#jU/PGRHEAP!#>>$!#?B$_proof!#oj69in_or_app!#:=8or!#:=3!s@,2!$9Kg!#ka'bmap_In!v,d!#m\0<r!v#-!yDl:!#EH%Ieq3SEQ!#[rx7codeptr!#t4=!#^Y$1!#OF|last!t+}wra!#\9y;is_havedic!u6z8is_flags!v=}dmax!u3}total!t,}wbits!t,~size!t,~hav!t,~wnex!zVz=!#R^'_blk!z[}hold!t+}!yS}:is_lenc!$3l{;is_dist!t0}7is_!yW}7is_san!u2~back!wB}self!{ap!#>',:live_che!u7{8is!t,r!u4-;!u4$!$J+%!t-v9hlen_li!#68z9!}q%!u4z!v<%offset!u6}!t-r!u6-8!u6$wa!#66y6is!t'p!|d4extra!|d}!t,q!u4-<!|d'!#:R~s!t/t!u8-=!u8$dist!u9}!#;\&!u:{!{d%dyn!yX}n!#=h~s_n!#oy{!u3$di!#O0~!#GU|7!{b%!#M}}wor!#=d~ode!u3{LENLENS!t+zorder_!#79zCODE!u3p!#C,4!w@p!#[9-WDW!$cZ77f_equal!#t&nIS_SIZE!$dr8iff!uW\!#c/0;grant_at!#y$l<o!sz-!#uU9x!#b>93and!$Rz]!$a&24o!$=E4!t7%6eq_i!#ln7;ZifyClasses7rew_iff!#fG;4of_N!skB5mkrel!yO9iff_sym!t-34Znat3N2Z7inj!tO7!sG+9i!#w<&K!#o1?!#vT/2!#qHC5Psatz06!sOK2!tLN1!s{K4!#sb=3Po!$=0/!$pp53!#xj?!sDA2!#u,D2!#u,H3!spE3!spI!${}85False!#zkG7!zB89!sg$!{s%!t-7proj!$Soa!$`x%Gen6p6FL_FRA!t}F6!vXE4!tfm8FL_RO_LO!sym:FL_IMG_TOPC!$otZ<ExSmall!$Eg$!$-`$!~j75Nat!~l/!$Kj;6!$xdA6of_na!$/mg;!#zl$LiftP;!u1$_of_pt!y~=!$-r?_dec!{i26Specif7sum!$0<$!#71'!sf&:!s,%_dec;Z_le_gt_dec!%,=<gt!}CI6!v?g!$FK/5hideP!w>s@dp_!%'h&frame!}/F!wL=8eqb_sp!wN4!yu,7reflect00!{Yi9all!$7?$!#>n7!$3<$1!}jm4ip_pK!sul5i!$Dua!to8w!sum7i!%#%a!$c1,mkRC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u;o!%+0%!$O[_PropExec4getrK!$c3C!$uzA4BvWf!#EQ;sy!t{a6MStateC!$w/%_!%6W,!teAD!sP-_in!%7\F:bv_modulus!#=$D7!xDm5ra_ok!#5gr<dp!$Fb&ok!t{m9!sz,!u#r7dp_rod6!tze9InflRod6p;rod6p_clea!$4`d!$k:,5RLIBC!sxo4RCTX!swo:RSSP_GUARD!s}o8RGOT_SSP!znwsok!#=S$!#6]:?!s<2>Riscv!sE+8store_ok!#B=<to_nat!$uPc5wr_!#Dkudp_!u9+!t&r:!v~&ou!u,t=dp_fl_irep!$`{c!%/S2IRE!z%t8dp_holds!#Kti!sr%!tsr6dp_izs!#7`mizs!%&k%!#7`rzil_rw4!$_ve4cell!#<lD!#8s\!#c}2!$]R&z!#|gq!$GV'c_inp!$I\vc_avai!$Jaw7zc!%JH`!s~3>!#h'&nvCall8zcall!#?~^!w5;MSG_NULL!v0tMSG_ERR!s~s;Z_NEED_DICT!y9tZ_STREAM_END!v/tZ_ERRNO!s~s>!u',RROR!v2vDATA!t'y;Z_MEM!t&|BUF!t&&!#W;:4andb!$SS<leb!#9E`!#oa':zlit_addrP!#Oa78!#n4$_r!#Y6;:comparis!%D4?!sL/1!sLH3!sLH2!va<9andb_prop!#Dr<leb_l!#~Ml;!#5s,3UIc!t#wW3WC!#5kl!%j^04WLOW!t&{LXSw!#9}sCarrier7CAR_!w7o!t-2=!${D'_et!$6Zw6icoreq!~4a3J6P8ICallS6pA!%42&fl_R_syncK!%yl~!$Z9tPadOk>pad!%hK$_zero!t3t!u3$=zret_of_ical!$V$y>!t&$_of_z!t3`!xW5>!%9c'!xT$!#MzsLXS4!$k^_!#Ou38FL_ISAFE!syf!u|$6p<!{T/!s}b!&#82?memcpy!&$=$!#_jg@!t,%AdlerAny6pDadler32_an!t6f!#70AC!#6$^!w@@W".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
(*               speed:      step 1, and lia_nd: lia over the context without its disjunctions / negations first; when
   that fails, plain lia (so it proves whatever lia proved) *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H | H : ~ _ |- _ => clear H end); lia | lia ].
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.

(** a hypothesis lia must not split on (ZiSetdictUProof's hide / hidec) *)
Definition hideP (P : Prop) : Prop := P.
Local Ltac hidec H := let T := type of H in change (hideP T) in H.

(** a sub-range of a writable range is writable *)
Lemma wr_sub : forall (m : mem) a n a' n', wr_at psegs m a n -> a <= a' -> a' + n' <= a + n -> 0 <= n' -> wr_at psegs m a' n'.
Proof.
  intros m a n a' n' (W0 & W1 & W) H1 H2 H3. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W. lia.
Qed.

(** rw_cells_transport with the footprint side condition per address (an empty run needs no interval order) *)
Lemma rw_cells_transport_out : forall W (m m' : mem) A cs,
  rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside W x) -> rw_cells psegs m' A cs.
Proof.
  intros W m m' A cs [[Hwf (Ha & Hl & H)] Hw] Hm Hmono Hd.
  pose proof (cells_bytes_length cs Hwf) as EL.
  split; [split; [exact Hwf|]|].
  - split; [lia|]. split; [lia|]. intros i Hi. unfold mrd. rewrite Hm; [apply H; exact Hi|].
    rewrite wa_unsigned by lia. apply Hd. lia.
  - exact (wr_at_transport psegs m m' A _ Hw Hmono).
Qed.

(** a CB cell split in two and joined back (            's ZdDictU.rw_CB_split / rw_CB_join, copied to keep the deflate
    cone out) *)
Lemma rw_CB_split : forall (m : mem) a n1 n2 l, rw_cells psegs m a [CB (n1 + n2) l] ->
  rw_cells psegs m a [CB n1 (firstn n1 l)] /\ rw_cells psegs m (a + Z.of_nat n1) [CB n2 (skipn n1 l)].
Proof.
  intros m a n1 n2 l ((WF & B) & W). cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF, B, W.
  rewrite app_nil_r in B. rewrite Nat.add_0_r in W. destruct WF as (WL & _).
  rewrite <- (firstn_skipn n1 l) in B. apply (proj1 (bytes_at_app psegs m a _ _)) in B. destruct B as (B1 & B2).
  rewrite firstn_length_le in B2 by lia.
  split; (split; [split|]).
  - cbn [cells_wf cell_wf]. rewrite firstn_length_le by lia. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B1.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W as (W0 & W1 & _). eapply wr_sub; [exact W | lia ..].
  - cbn [cells_wf cell_wf]. rewrite skipn_length. split; [lia | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B2.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W as (W0 & W1 & _). eapply wr_sub; [exact W | lia ..].
Qed.

Lemma rw_CB_join : forall (m : mem) a n1 n2 l1 l2,
  rw_cells psegs m a [CB n1 l1] -> rw_cells psegs m (a + Z.of_nat n1) [CB n2 l2] -> rw_cells psegs m a [CB n1 l1; CB n2 l2].
Proof.
  intros m a n1 n2 l1 l2 ((WF1 & B1) & W1) ((WF2 & B2) & W2).
  cbn [cells_wf cell_wf cells_bytes cbytes cells_size csize] in WF1, B1, W1, WF2, B2, W2.
  rewrite app_nil_r in B1, B2. rewrite Nat.add_0_r in W1, W2. destruct WF1 as (L1 & _). destruct WF2 as (L2 & _).
  split; [split|].
  - cbn [cells_wf cell_wf]. split; [exact L1|]. split; [exact L2 | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. apply (proj2 (bytes_at_app psegs m a _ _)). rewrite L1. split; assumption.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. pose proof W1 as (A0 & A1 & WA1). pose proof W2 as (B0 & B1' & WB2).
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_ge_dec i (Z.of_nat n1)) as [Hl|Hg]; [apply WA1; lia|].
    replace (a + i) with (a + Z.of_nat n1 + (i - Z.of_nat n1)) by lia. apply WB2. lia.
Qed.

Section ZiInfl.
  Context {rc : runConstT}.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).

    (** the statement's implM goal at hp = 0 (inflate_stmtP's conclusion, header-less) *)
    Definition infl_goal : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 P_INFLATE) fc None m (seg_rom psegs)).

    (** the R path's composition: the model run under hooksD keeps the ghost (ZiInflHmU.hm_noask), so zliftD replays
        nothing; the machine runs from P_INFLATE back to ra (J6U's msteps, any register shape); the post [Q] holds of
        every exit register file. [Q] is the post's implM continuation with the model result fixed. *)
    Lemma infl_R_shape : forall (x : (inflate_state * ZRet) * GzHeader.gz_header) (R' : bvmap 5 word) (m' : mem),
      InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
        (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (x, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
      OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                   (@OP.mkst (OP.mkFP FR fc) R' (ret_pc ra) m' (seg_rom psegs)) ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         let '(ir, hd') := x in let '(ist', zr) := ir in
         zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
           (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
              /\ srep_inf m' L' HA pv (zr_strm zr) ist'
              /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                               (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
              /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                     CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
              /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
              /\ (0 <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hd')
              /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
           (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
               FR (ret_pc ra) fc None m' (seg_rom psegs))) ->
      infl_goal.
  Proof.
    intros x R' m' RUN MS' POST. unfold infl_goal, zliftD. apply implM_getD'. cbv beta.
    rewrite RUN. cbv beta iota. cbn [zg_log rev replayD zg_tick].
    apply implM_prefix'.
    eapply (evt_of_msteps_mkR psegs _ _ FR _ _ fc m m' (seg_rom psegs) R'); [apply rfull_mkR| exact MS'|].
    intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
    apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
    destruct x as [[ist' zr] hd']. exact (POST _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ER).
  Qed.

  (** *** the R path's post: the exit register file and memory as J6U leaves them *)
  Section RPost.
    Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).   (* sT: the twin's state (srep_inf's SEQ witness) *)
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

    (** the exit register file: zi_hook_post's shape from J6U's a0 / sp / callee-saved / ra facts *)
    Lemma infl_regs_R : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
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

    (** the facts of the entry the post reuses: the state block, the z_stream, the output *)
    Lemma F_S : 0 < S /\ S mod 8 = 0 /\ (S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S) /\ S + 7176 <= 2^47.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE in *. lia.
    Qed.

    (** the R post (DEV skeleton,                    the frame / invariant half first; the P half with dp_srep_exit next) *)
    Lemma infl_post_R_frame : forall (hdx : GzHeader.gz_header) (m' : mem) (WL : list (Z * Z)) (rcv : Z)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop),
      munch WL m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> -2^31 <= rcv < 2^31 ->
      RHEAP st (LB ++ LBL) m' ->
      (forall a, In a (map fst WL) -> True) ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) ->
      rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) m m' ->
      P m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [] ->
      zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros hdx m' WL rcv t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' P MU WM MI' ST' RV HP' _ AEF' ERR' AUX' RP PP.
      open_pre.
      unfold zi_hook_post.
      do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact RV|].
      split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
      split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; lia|].
      split; [intros b []|]. split; [constructor|]. split; [exact I|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split; [cbn [app]; exact HP'|]. split; [reflexivity|].
      split; [exact AEF'|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact ERR'|]. split; [exact AUX'|].
      split; [exact RP|].
      exact PP.
    Qed.

    (** a client range of the caller is a write the heap allows *)
    Lemma rcr_write_ok : forall LB' A n k, rclient_range LB' (bv_unsigned sp) A n -> 0 <= k <= n -> ATOP <= bv_unsigned sp ->
      rclient_write_ok LB' (A, A + k).
    Proof.
      intros LB' A n k [H|[H|(b & Hb & H1 & H2)]] Hk AT; unfold rclient_write_ok; cbn [fst snd].
      - left. lia.
      - right; left. destruct H as (H1 & H2 & H3 & _ & H5 & H6). repeat split; lia.
      - right; right. exists b. split; [exact Hb| lia].
    Qed.

    (** the heap at the exit: every J6U write is in the stack frame, a client range, or the stream's state / window blocks *)
    Lemma infl_heap_R : forall (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegs m m' ->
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
      apply Forall_app. split.
      - constructor; [left; cbn [fst]; lia|].
        constructor; [apply (rcr_write_ok (LB ++ LBL) pv ZSTRM_SIZE' 112); [| unfold ZSTRM_SIZE'; lia| lia]|].
        { destruct PVR as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
          right; right. exists b. split; [apply in_or_app; left; exact Hb| lia]. }
        constructor; [apply (rcr_write_ok (LB ++ LBL) outp out_cap nout OUTR NO); lia|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd];
                      unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *; lia]|].
        constructor.
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (bmap_In _ _ _ _ LBW) as INW.
        constructor; [| constructor].
        right; right. exists blkW. split; [apply in_or_app; right; exact INW| cbn [fst snd]; unfold ZRepP.HOOK_HDR in *; lia].
    Qed.

    (** the client frame: every J6U write is the stack below sp or inside the statement's write set zi2X (the z_stream,
        the stream's blocks, the output); the blocks are the model's (SEQ keeps them) *)
    Lemma infl_rpres_R : forall (hdx : GzHeader.gz_header) (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegs m m' -> 0 <= nout <= out_cap ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) m m'.
    Proof.
      intros hdx m' nout MU WM NO ESB EWB. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply (PSpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_app. split.
      - constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; left; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; right; left; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left|]; [| constructor].
        exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *; lia].
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        constructor; [| constructor].
        left; cbn [fst snd]; intros a Ha; right; left. exists bw, blkW.
        split; [unfold inf_blks; rewrite <- EWB; cbn; tauto|]. split; [exact LBW| unfold ZRepP.HOOK_HDR in *; lia].
    Qed.

    (** the image side at the exit: every J6U write is off the image (the z_stream and the output by the statement's
        placement premises, the blocks by isk_inv, the frame above ATOP), so the     / errno cells, the aux vector, the
        pristine segments and the stack all carry over *)
    Lemma infl_image_R : forall (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegs m m' -> 0 <= nout <= out_cap ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      pv + ZSTRM_SIZE' <= ab -> outp + out_cap <= ab ->   (* the second: FIT finding, not in inflate_stmtP r13 *)
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegs m' RERRNO [C4 errv]
      /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).
    Proof.
      intros m' nout MU WM NO PVI PV0 (OP0 & OUI) PVAB OAB. open_pre. unfold ZSTRM_SIZE' in PVAB.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. unfold ZSTRM_SIZE' in PVI.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      assert (DJ : forall A n, AddrP.img_lo <= A -> A + n <= AddrP.img_hi -> 0 <= n ->
                disjoint_from ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                               ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) A n).
      { intros A n H1 H2 H3. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app disjoint_from]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia. }
      assert (OFF : forall a, AddrP.img_lo <= a < AddrP.img_hi ->
                outside ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                         ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) a).
      { intros a Ha. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia. }
      destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
      unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
      split.
      { unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
        split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
        exists rest. split; [exact RL|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| apply DJ; lia]. }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| apply DJ; cbn [cells_size csize Nat.add]; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]|].
      { assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBS))))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        unfold RAUXV_CELL, IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *.
        apply Forall_app. split.
        - repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
          destruct WBK as (blkW & LBW & EW & ENW). destruct (IWP W0) as (_ & _ & (WP0 & WI) & _).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBW))))
            as (RW1 & RW2 & RW3 & RW4 & RW5).
          constructor; [cbn [fst snd]; lia| constructor]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI| exact MU|]; intros a Ha; apply OFF; lia|].
      apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM].
    Qed.

    (** the output buffer at the exit: J6U's written bytes (holds) in front, the entry's untouched tail behind *)
    Lemma infl_out_cells : forall (m' : mem) (WL : list (Z * Z)) (out : list Z),
      munch WL m m' -> wmono psegs m m' -> (forall x, outp + zlength out <= x < outp + out_cap -> outside WL x) ->
      ExSmallIface.holds DPImg.psegs m' outp out -> 0 <= zlength out <= out_cap ->
      exists junk', rw_cells psegs m' outp [CB (length out) (to_bytes out); CB (Z.to_nat (out_cap - zlength out)) junk'].
    Proof.
      intros m' WL out MU WM DJ HO OL. unfold zlength in OL, DJ |- *.
      assert (EN : Z.to_nat out_cap = (length out + Z.to_nat (out_cap - Z.of_nat (length out)))%nat) by lia.
      pose proof OUT as OUT'. rewrite EN in OUT'.
      destruct (rw_CB_split m outp _ _ junk OUT') as [R1 R2].
      exists (skipn (length out) junk).
      apply rw_CB_join.
      - pose proof R1 as [_ W1]. cbn [cells_size csize Nat.add] in W1. rewrite Nat.add_0_r in W1.
        split; [split|].
        + cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
        + cbn [cells_bytes cbytes]. rewrite app_nil_r. pose proof W1 as (W0 & W2 & _).
          apply CellBridge.ov_bytes_at; [exact W0| unfold to_bytes; rewrite length_map; lia|].
          unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.ov_rdn. exact HO.
        + cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact (wr_at_transport psegs m m' outp _ W1 WM).
      - eapply rw_cells_transport_out; [exact R2| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r.
        rewrite Z2Nat.id by lia. intros x Hx. apply DJ. lia.
    Qed.

    (** the R post's P half: srep_inf of the model's exit state through J6U's exit state sJ (SEQ ist' sJ), the cursors,
        the output; the output cells and the model's ranges are premises here (their helpers follow) *)
    Lemma infl_post_R_P : forall (hdx : GzHeader.gz_header) (m' : mem) (sJ ist' : inflate_state) (zr : ZRet),
      StoreOk.mem_grows m m' -> wmono psegs m m' ->
      FL_IREP m' (IP pv S W) sJ -> is_head sJ = 0 ->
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
      (fun (m' : mem) (L' : N -> option block) (nb : list (N * (bptr * Z))) (fr : list N) =>
          fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
          /\ srep_inf m' L' HA pv (zr_strm zr) ist'
          /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
          /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                 CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
          /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
          /\ (0 <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hdx)
          /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [].
    Proof.
      intros hdx m' sJ ist' zr MG WM IR H0 IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL SQ' RQJ EBL OUTC CR OL FB. cbv beta.
      destruct (ZiInflLiftP.dp_srep_exit _ _ _ m m' _ HA pv z (zr_strm zr) sT sJ S W inp (zlength inb) outp out_cap
                  _ _ _ _ SAt CUR MG WM IR H0 IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL) as [SAt' CUR'].
      split; [reflexivity|]. split; [cbn [map app]; rewrite EBL; apply Permutation_refl|].
      split; [exists sJ; split; [exact (conj SQ' RQJ)| exists S, W, 0; exact SAt']|].
      split; [exact CUR'|]. split; [exact OUTC|]. split; [exact CR|]. split; [exact OL|].
      split; [intros N; exfalso; exact (N eq_refl)| exact FB].
    Qed.

    (** J6U's frame_mod as the post's write list (FL_IFR = 416, FL_ISTATE_N = 7176, the window's 2^wbits = its length) *)
    Lemma infl_fm_R : forall (m' : mem) (nout : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        ((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ->
      0 < pv -> pv + 112 <= 2^64 -> 0 < outp -> 0 <= nout -> outp + nout < 2^64 ->
      munch ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' /\ wmono psegs m m'
      /\ StoreOk.mem_grows m m'.
    Proof.
      intros m' nout FM P0 P1 O0 N0 O1. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM) as [MU WM]. destruct FM as [_ MG].
      split; [| split; [exact WM| exact MG]].
      revert MU. unfold U2Kit.fm_ivs, FlGen6p.wz, FlGen6p.iblocks. cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w].
      destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [map fst snd app].
      - rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 416 + 416) with (bv_unsigned sp) by lia. intros MU; exact MU.
      - destruct (IWP W0) as (_ & ALW & (WP0 & WI) & W47). rewrite ALW in W47, WI |- *.
        pose proof (Z.pow_nonneg 2 (is_wbits sT) ltac:(lia)) as P2.
        rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 416 + 416) with (bv_unsigned sp) by lia. intros MU; exact MU.
    Qed.

    (** the R post: J6U's exit (frame, registers, the state / z_stream / output / data_type cells) and the model's facts
        give zi_hook_post at the exit register file *)
    Lemma infl_post_R : forall (hdx : GzHeader.gz_header) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                x25 x26 x27 x28 x29 x30 x31 : word) (m' : mem) (nout : Z) (sJ ist' : inflate_state) (zr : ZRet),
      (* J6U's exit (ICall6p.inflate_fl_R) *)
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        ((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT))) ->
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
      FL_IREP m' (IP pv S W) sJ -> is_head sJ = 0 ->
      izs_cells FL_MSGA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + nout) (out_cap - nout)
                (zr_strm zr) S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook ->
      ExSmallIface.holds DPImg.psegs m' outp (zr_output zr) ->
      MemRel.cell DPImg.psegs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      (* the exit state's shape (J6U / the representation) *)
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      (* the model *)
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      ZRepP.zmsgP (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> -2^31 <= zr_rc zr < 2^31 ->
      -4 <= zr_consumed zr <= zlength inb -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (* inflate_stmtP's placement premises (the last: FIT finding 4) *)
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      zi_hook_post (zi2X ZtHrepP.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
           /\ srep_inf m' L' HA pv (zr_strm zr) ist'
           /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                            (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
           /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                  CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
           /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
           /\ (0 <> 0 -> ZtHrepP.hrep m' HA (is_head ist) hdx)
           /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros hdx x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             m' nout sJ ist' zr NO FM E1 E2 E10 EK EN IR H0 IZ HO DT RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL ESB EWB MSG Q1 Q2 Q3 Q4 RCV CR FB
             PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB.
      destruct (infl_regs_R x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                  x28 x29 x30 x31 (zr_rc zr) E1 E2 E10 EK)
        as (-> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & -> & ->).
      pose proof OPL as (OP0 & OUI).
      pose proof PRE as (HP & _ & _ & _ & AUX & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      destruct (infl_fm_R m' nout FM PV0 ltac:(unfold ZSTRM_SIZE' in PVAB; lia) OP0 ltac:(lia) ltac:(lia)) as (MU & WM & MG).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IVT).
      destruct IVT as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      (* the output's untouched tail: off every write *)
      assert (OT : forall x, outp + zlength (zr_output zr) <= x < outp + out_cap ->
                outside ([(bv_unsigned sp - 416, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                         ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) x).
      { intros x Hx. destruct (ODJ x ltac:(lia)) as [NS NB].
        assert (XS : ~ (S <= x < S + 7176)).
        { intros HS. apply NB. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, ZRepP.HOOK_HDR in *; lia]. }
        assert (XP : ~ (pv <= x < pv + 112)).
        { intros HX. apply NS. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
        assert (XK : bv_unsigned sp <= x \/ x < bv_unsigned sp - 416).
        { destruct OUTR as [H|[H|(b & Hb & H1 & H2)]]; [left; lia_nd| right; lia_nd|].   (*            lia_nd (was 5.5 s) *)
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1 & B2 & B3 & B4 & B5). right; lia_nd. }
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia_nd|].
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        assert (XW : ~ (W <= x < W + arr_len (is_window sT))).
        { intros HW. apply NB. exists bw, blkW.
          split; [unfold inf_blks; rewrite <- EWB; cbn; first [right; left; reflexivity | tauto]|].   (*            as l.796 *)
          split; [exact LBW| unfold ZRepP.HOOK_HDR in *; lia_nd]. }
        repeat split; lia_nd. }
      subst nout.
      destruct (infl_image_R m' (zlength (zr_output zr)) MU WM NO PVI PV0 OPL PVAB OAB) as (AEF' & ERR' & AUX' & MI' & ST').
      eapply (infl_post_R_frame hdx m' _ (zr_rc zr)); [exact MU| exact WM| exact MI'| exact ST'| exact RCV| | intros; exact I
             | exact AEF'| exact ERR'| exact AUX'| |].
      - exact (infl_heap_R m' (zlength (zr_output zr)) MU WM PVR NO OUTR).
      - exact (infl_rpres_R hdx m' (zlength (zr_output zr)) MU WM NO ESB EWB).
      - eapply (infl_post_R_P hdx m' sJ ist' zr MG WM IR H0 IZ DT MSG Q1 Q2 Q3 Q4 RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL); [| exact CR| lia| exact FB].
        eapply infl_out_cells; [exact MU| exact WM| exact OT| exact HO| exact NO].
    Qed.

    (** J6U's run of the twin: ICall6p.inflate_fl_R's conclusion at s := sT, regs := the entry registers,
        q := IP pv S W, zc := mkZCall inb out_cap z (fit 3's ra conjunct included) *)
    Definition infl_JR (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      exists (regs' : bvmap 5 word) (m' : mem) (nout : Z),
         0 <= nout <= out_cap
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
              ((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT)))
         /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                            (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegs))
         /\ getr regs' 10 = Z_to_bv 64 (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
         /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
         /\ FlGen6p.rkeep (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' FlGen6p.FL_KEEP
         /\ nout = zlength (zr_output (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ -4 <= zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))) <= zlength inb
         /\ FL_IREP m' (FlGen6p.IP pv S W) (fst (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush)))
         /\ izs_cells FL_MSGA m' pv
              (inp + zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              (zlength inb - zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              (outp + nout) (out_cap - nout)
              (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              S AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook
         /\ ExSmallIface.holds DPImg.psegs m' outp
              (zr_output (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ (W = 0 <-> is_window_blk (fst (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))) = None)
         /\ MemRel.cell DPImg.psegs m' (pv + 88) 4
              (zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))).

    (** J6U's run of the twin up to the zalloc call (the W case,        's text): ICall6p.inflate_fl_W's conclusion at
        s := sT, regs := the entry registers, q := IP pv S W, zc := mkZCall inb out_cap z, fa / ff := dsl.c's hooks *)
    Definition infl_JW (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
             ((Z_to_bv 64 (bv_unsigned sp - 416), 416) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                :: FlGen6p.wz (FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT)))
        /\ W = 0
        /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 P_INFLATE) m (seg_rom psegs))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrP.f_updatewindow + 0x4c))) m1 (seg_rom psegs))
        /\ getr regs' 13 = Z_to_bv 64 AddrP.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
        /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 272)
        /\ getr regs' 3 = gp /\ getr regs' 4 = tp
        /\ ICall6p.TWF (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' (FlGen6p.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
             AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook sz m1.

    (** L1's frame / stream / output / input / blocks apartness (the W case's composition takes it) *)
    Definition infl_APX : Prop :=
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6p.FL_FRA, FlGen6p.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6p.iblocks (FlGen6p.IP pv S W) (2 ^ is_wbits sT)).

    (** THE R CASE, given J6U's run of the twin (ICall6p.inflate_fl_R's conclusion at s := sT, with fit finding 3's
        `x1 = ra` as one more conjunct) and the model facts still named: SEQ_INFL16 (the congruence on ivar_16, owner
              ), the result's msg in the one table (FP1), its z_stream ranges, consumed >= 0 and byte output *)
    Lemma infl_R_core : forall (ans : option (Prog.blk * (Z -> Z))),
      (forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
         InflateIeq.SEQ s1 s2 ->
         snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
         /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
         /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
            = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl))))) ->
      InflateCarDef.CAR ist ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_JR ans ->
      (* the model's result *)
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      (* inflate_stmtP's premises the post reads (the last: INFL_OUT_AB) *)
      Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      infl_goal.
    Proof.
      intros ans SEQ16 CARi ASK JR MR INB N4 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB.
      unfold infl_JR in JR.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & _ & _ & _ & IVT).
      assert (H0T : is_head sT = 0).
      { unfold ZRepP.gzh_addr in GA. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarP.CAR_SEQ ist sT CARi SQ RGT) as CART.
      assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
      { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
        unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
        repeat split; try exact INB; lia. }
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      destruct (SEQ16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
      assert (ASKi : snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = None)
        by (rewrite <- EASK; exact ASK).
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      destruct (ZiInflHmU.hm_noask_brel req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans G ASKi) as (x & RUN & BR & HT).
      destruct JR as (regs' & m' & nout & NO & FM & MS & E10 & E2 & E1 & EK & EN & CRJ & IR & IZ & HO & WIFF & DT).
      (* J6U's exit state: the carrier, the blocks, the head *)
      pose proof (InflateCarInflate.car_p ivar_16 eq_refl ans sT (mkZCall inb out_cap z) flush CART ZC N4') as CARJ.
      pose proof (ZiInflHmU.inflate_p_ibw ivar_16 ans sT (mkZCall inb out_cap z) flush ASK) as IBJ.
      pose proof (ZiInflHmU.head0_p ivar_16 ans sT (mkZCall inb out_cap z) flush H0T) as H0J.
      set (pJ := HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) in *.
      set (pM := HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) in *.
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as ESBJ EWBJ EWLJ.
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      eapply (infl_R_shape x regs' m' RUN).
      { replace (ret_pc ra) with (Z_to_bv 64 (bv_unsigned ra)); [exact MS|].
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RAE & _).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        rewrite ERP. apply Z_to_bv_bv_unsigned. }
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
             x31 ER. subst regs'.
      destruct x as [[ist' zr] hd']. cbn [fst snd] in BR |- *.
      pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
      assert (EZ : snd (fst pJ) = zr).
      { rewrite (ZiInflHmU.zret_eq (snd (fst pM)) (snd (fst pJ)) ZEQ EDT). symmetry. exact BR4. }
      assert (H0M : is_head (fst (fst pM)) = 0).   (* F1: htie at head 0 *)
      { apply ZiInflHmU.head0_p. rewrite <- H0T. destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
      pose proof (ZiInflHmU.brel_SEQ (ist', zr) (fst pM) (fst (fst pJ)) BR (HT H0M) SQR) as SQJ. cbn [fst] in SQJ.
      rewrite EZ in E10, EN, CRJ, IZ, HO, DT.
      cbv zeta in MR. rewrite <- BR4 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
      pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
      destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
      assert (E1' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 1 = ra) by (rewrite Z_to_bv_bv_unsigned in E1; exact E1).
      assert (E2' : getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                              x26 x27 x28 x29 x30 x31) 2 = sp) by (rewrite Z_to_bv_bv_unsigned in E2; exact E2).
      assert (EBL : inf_blks ist' = inf_blks ist).
      { unfold inf_blks. rewrite <- ESBq, <- EWBq, ESBJ, EWBJ, ESB0, EWB0. reflexivity. }
      assert (CRZ : -4 <= zr_consumed zr <= zlength inb) by lia.
      (* zlib 1.4: J6U's kept registers are the same fourteen, listed in the 1.4 frame's order (FlGen6u.FL_KEEP) *)
      assert (EK' : forall r : reg, In r [3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv ->
                getr (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
                          x26 x27 x28 x29 x30 x31) r
                = getr (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) r).
      { intros r Hr. apply EK. unfold FL_KEEP. cbn [In] in Hr |- *. clear - Hr. tauto. }   (*            tauto over Hr only (was 20.5 s) *)
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's: both plain runs keep it (ZiKeepRq),
         the hooked row's result has the plain row's (brel), and the entries share it (RQ) *)
      pose proof (ZiKeepRq.noask_rqp ivar_16 ans (ist', zr) ist sT (mkZCall inb out_cap z) flush BR RQ) as RQJ.
      cbn [fst] in RQJ.
      exact (infl_post_R hd' x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
               x26 x27 x28 x29 x30 x31 m' nout (fst (fst pJ)) ist' zr NO FM E1' E2' E10 EK' EN IR H0J IZ HO DT
               (ZiInflCarP.isk_ranges_of_car _ CARJ) (ZiInflCarP.isk_inv_of_car _ sT S W CARJ IVT EWBJ EWLJ)
               ESBJ EWBJ EWLJ SQJ RQJ EBL ESB0 EWB0 MSG Q1 Q2 Q3 Q4 RCV CRZ FB PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB).
    Qed.

    (** L1: J6U's run of the twin from inflate_stmtP's premises, both cases (ICall6p.inflate_fl_R / inflate_fl_W at
        s := sT, zcl := ATOP; a SYNC entry: ICallS6p.inflate_fl_R_sync, and no ask), and the apartness J6U takes. Named
        until their rows land: LXS4 of ist unless the mode is SYNC (LXS rides ztinv r5 with the lift), the msg cell in
        J6U's form (FP1), the empty output buffer (fit 6), the input below 2^63 (fit 7) *)
    Lemma infl_L1 :
      (forall fx' : OP.FPState, @InflCtx6p.loop_stmt fx') ->
      (forall fx' : OP.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      (* named *)
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      (forall ans : option (Prog.blk * (Z -> Z)),
         snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None -> infl_JR ans)
      /\ (InflWb0.askwb_stmt -> forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
            snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some sz -> infl_JW sz)
      /\ infl_APX.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflProofP ()) [] "#6>_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5g0000S10g001Nf0O1i203fx'pB1120Q!s?$2df0g004=O2!s=%g005Rg006jg008=g009Ng00:^g00<0S11p,3istO1g00=Kp,1m!s1$>gS12g00?CS13p,2pvO2S14g00?aS15g00@;S16g00@WS17!sH$g00A4S18O2S19g00BQS1:g00BoS1;Q!s%Og00CTS1<O1O1S1=O1S1>O1S1?O1S1@O1S1A!sA%B!s,%CO1!s$%S1D!s/'EO2Q16Q1:!t?JD9S1F!s4$FQ!s/,!tQ&GO1S1HO1S1I!t9'!s$9S1J!vL+KO2g00D^S1Lp,2LBg00F;S1Mg00FeS1NQ1AO1S1Op,2spO2S1P!sa$Q18O4!u1$9p,2ab!sl$GCS1Qg00HMS1Rp,1mp,3inpg00IZS1S!s4$bO1O4g00JgS1Tg00KHS1UQ1Ug00KfS1V!sz$3f0O2S1WQ12f0!v<$BO1O2O2i211bpB0121S1X!sw&3S1YQ12Q17g00LAQ1U!s?&2S1Z!sd$!wc$[O2S1\g00MNS1]!w:'!vZ&^!s6$F!s%-!s?&_O1S1`O1S1aO1S1!s{$cO2Q1QQ!uZ%g00MkS1d!ub%Q!t5%eQ1Sg00NHS1fQ1UQ13Q!s/=g00NhS1gQ1UO1O3!s$%S1hO1O4Q15!v0$7!t,'ZO2S1iQ!yP+JQ1eO2S1jO2Q!x1&Q1PQ1eQ1\O4!t/$!vr%e!vr%k!vr&iO2O2Q1Vg00OHS1lg00OaS1m!xL$f1O2O1S1nQ!s?$Q7S1og00RMS1pg00S`g00U1S1qg00V?S1rg00WES1sp,1dO4S1tp,3LBLO2S1ug00XMS1v!}z'f1O3S1wO1S1x!~_$000i221a!~j$2!t~'3p,7out_ca!z5$yQ12!s8,Q1cO2S1z!u9$!xj$3p,4out!sR${!vT-!s;$!sq1|!v\-!s\-}O2S1~O2S20Q1Lg00Y_g00Z<S21!vu$!uI&3S22Q1P!t$54!u0%g00[Op,5flush!t5$!s3'g00\j!w=%!w\&!sk&f0O2!w]&|O2O2S23!sF$n!s+$xQ1l!x3,1O2S24Q12f1!x3&!|$%!vf%!va'6Q1|!}N&Q15g00^BS25!|u%^\S26!#6O,`:S27O3S28g00aUS29!sC'!~3$bdS2:!{R&Q!#6C%!#4_0GO1S2;O1S2<O1S2=O!tr$>Q1fg00coS2?g00e9S2@g00fCS2AQ1Og00fiS2Bg00h;S2Cp,1zO1!uB$1Q1gQ2?!{r$4Q!u,$!xh/3O3S2D!v0$!v6%2!tb$!x8+!s7$!s2$Q19!v?%S2E!sV/Q1e!sT8!vm&S2F!{^%iRS2Gg00ilS2HQ2HQ2GQ21Q21!|F%jJS2IQ2Hf1Q!{D,O3S2JQ1VQ25g00jaS2KQ21O1Q1pQ!{}'f1O3g00kCS2LQ21!}O$2MO3S2N!to%g00keS2Of0O1!tx87Q!sC%g00m;S2Pf0!w;%Q!yU%R!#6&$33blkpB0123O2!#64%2S!uY%TO2S2UO2S2V!yQ%!v6$iQ1]Q!#5c+aO1S2WO1S2XO2S2YO2p,3PREg00nQp,2rcp,1dp,2st!|1-!#8H$4errvp,2rap,2spp,2tpp,2fcp,2lo!z[%=!vg%oo!sr&2stQ22p,1mO4S2Z!sD$11DQ!#3V,2[!s<%2ZQ1rQ1sQ1Rg013kg015=!tH%1dO7S2\!wK$!zx'g016MS2]Q1fQ2?g017`S2^!tt&!z01S2_!t1%8j!uY'm!t}%3S2`!sA%:@!s~&O2S2a!s:%;I!s:&!uW$Q1PO4S2b!~s'1<PS2c!sw$O1!sH$O2S2d!~7'7!s9$g01=[O2Q1PO2S2e!sC'P!~%&S2f!#3>&2ab!wq1F!#>Q,!#:Y$2gO1S2hO1S2iO1S2jO1S2kO2S2lO2S2m!zc%!~r$1?7S2nQ1P!st$?O1S2!tm$!||'q!{7'1?WQ1OO1S2r!x?$Q!~&&1@:O2O3S2s!s|+Q2nQ1MQ1O!xr$O2S2tQ1^O2S2u!s|&v!vV%AKS2w!y0$O1!uU$!#8N%g01BPQ1q!xV%!#9P%2x!{o$Q2x!uu-@O1S2yO2S2z!{f%{!sk/Cb!sk4|O2S2}!~k'7Q2|g01E4O2!#9N$2~!sA$TQ1UQ1Xg01F!tV3O3S30g01G^Q1tQ!sv$31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3C!vs$Kg01HnS3Dg01INS3E!tm$U!}t%!~3$3FQ25Q2KQ1UO1g01J`S3GQ!sW$K=S3Hg01LcS3IO2S3J!sN-N:S3Kg01OZS3Lf0p,2sTg01Q8!#A~$!#6{+p,1zO3S3M!#:~'5O3g01RPS3N!#@M%S3Og01S2S3Pf1O1!#=v&43anspB1124S3Q!xh%T]S3RQ3F!yD$!u/+Q3GQ!tm,Q3KQ3Lf1!tc$Q!tH1Q2LQ1Uf0O2S3SO3S3Tg01UmS3U!tH/52sz!tG$5!tM%!s>%S3Vg01WXS3WO2S3XO2S3Yf0Q2ZQ!w6&[Q3BQ!s:%!s1$1VQ2\Q3A!s:&!s1$1VQ2_Q3@!s:&!s1$1VQ2`Q3?!s:&!s1$1VQ2aQ3>!s:&!s1$1VQ2bQ3=!s:&!s1$1VQ2dQ3<!s:&!s1$1VQ2eQ3;!s:&!s1$1VQ2fQ3:!s:&!s1$1VQ2mQ39!s:&!s1$1VQ2qQ38!s:&!s1$1VQ2sQ37!s:&!s1$1VQ2vQ36!s:&!s1$1VQ!}N,35!sA&!s8/1VQ2{Q34!sA&!s1$1VQ2}Q33!s:&!s1$1VQ2~Q32!s:&!s1$1VQ30Q31!s:%!s1$g01YD!#5x%!#M+L!s%FF!s%:!sA>FQ2WO1!s$uS3ZQ!#8U'O2p+01GQ20Q1VQ1{Q1~!v,%!s1$p,3SAtg01Z!#BZ%up,2HA!#@{%1z!{x$p,1Sp,1WQ13O9!|d%[i!vX-!#P;4!s2+!s%+_O1S3[!tl%\O1S3]!u2;^!wZ7!st2FQ3\!sf9O1S3_!#;g%!u9$Sp,1zO6S3!#<D%]9!uX$g01^IS3a!uW$O1!#8|$3b!sJ%_g!#={%Sg01a<!sq'WO2g01bLS3c!#30$13O2S3dO4S3e!s`%cl!s`'!t#%3S3!#<=$l!#E:&!ve%3S3gO1S3hg01e!#=~&!sC%:Q1<O1g01fIS3ig01fhS3j!s8$gGS3k!#<;$h_S3l!u3&O2S3mg01j?S3nQ1UQ!s@-O7!#49&o!tp%kWS3p!ul+Vg01lmg01nFS3q!xm%!x_,O5S3r!sK%oV!vs&!sD,!#U5$5S3s!sI$20h!w:/W!t2%4S3tg022=!t#13S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}!}t&`Q3}!~0$bQ3|!s:&!s1$1VQ3eQ3{!s:&!s1$1VQ3fQ3z!s:&!s1$1VQ3oQ3y!s:&!s1$1VQ!v+,3x!sA&!s8/1VQ3rQ3w!sA&!s1$1VQ3sQ3v!s:&!s1$1VQ3tQ3u!s:&tQ3ug023PS3~Q!y}02S40g023mS41g024MS42Q4!#Ho$43Q25Q41Q40f0O3S44!s3$4Q41p-0f1!#A+%13!yZ%45Q!#?E%3!t2,O2S4!#6W$!#;4'!{X$!sH-1!#:s$!t\&7O3S48!sp,!s<%9!s4'!#A8'AO1S4:O2S4;O2S4<O2O2O2S4=n010!s#$20000!tr&!|i24>i262GApB1126i271E!s1$7!uK%!ui$g024gS4?O3Q4!u^%U!u>&41Q3~f!vB$Q!sF$!t2$f2f1O3!{F&4@!s;&1f0O3!s[,2f1!s[&S4A!#KL%4A!sR&3f2!sg'g025G!t1%f1n20!uJ'1!uK$000i281mpB0128i291n!s1$9!tu&4@!uD$8!s+$9f0!uu0f2O3Q4>f0pB2127i2:1H!s1$:!sj$6!s+$7!u}/5gS4BO3Q4=g026GS4CQ1PQ2oO2S4D!#EK$Q1P!#V^%3!s?$!s1'p!#TU,!v6$Eg0278S4FQ1^Q2XO2S4G!xJ'^O2S4H!sa'X!#Fu$13Q2Y!sl3I!tD'!sY$Jg027`S4Kg028<S4L!t&%!wU%!vK%;2Ha!uO$;S4MQ4JQ4K!t6'!t'/!sF$NQ!tl&yO2S4OQ!ta,!s7$P!td'z!td3Q!t#&!tO&y!tO,!tI'R!tI1z!tI3S!tI'kO2S4T!tI-k!v+,l!tF3U!tF1k!tF5V!tF1l!tF3W!tF&!|_%X!tF,4:O2Q4<!t>1Y!t>04:!t>5Z!t>04;!t>3[!t>&1bO2S4\!t>,1b!u^+1c!u^3]!tF01b!tF5^!tF0!sh0!sF$_Q4CQ!#NT&4`!v-'tO2S4aQ4J!s7'u!tI3bp-0!s%+Q1gg028`S4cO1g029LS4dQ!s3'lS4e!#K,%2:JS4f!s3+hS4gg02;LS4h!s;'<7S4ig02<VS4jQ4jg02=6S4kg02=VS4lQ!sQ&Q4iQ!sG$Q!sB$>:S4m!sB7f2O6Q!s]9Q!sX:3O6S4nQ!t:=^S4o!sB:?BS4pQ1Ug02?mS4q!#7n+rg02@PS4sQ4rO4g02A7S4tO7!tT;4O6S4uO7O7O7Q3NQ4jO1!sR;5O6S4vO8g02AW!sH,!|C$wg02B9S4xf0f2Q42Q41Q4?O2S4y!#5&$g02Bkf0f2!#7/%dg02CW!u/%f1O3S4zO4S4{i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__p1!zI$?i2@4__p!#\q$@i2A4__p3!s4$Ai2B4__p4!s4$B!yo1Vf!s'$1Q1VQ49f2!#:t$f4!{,-?!s+$!#80$!#:_$Bf0Q4>Q4<Q48Q46f=O5i2C7__arith!tm$Ci2D7__sat17!s7$Di2E!s7&8!s7$Ei2F!s7&9!s7$Fi2G!s7%2!#8y$Gi2H!s7&1!s7$Hi2I!s7&2!s7$Ii2J!s7&3!s7$Ji2K!s7&4!s7$Ki2L!s7&5!s7$Li2M!s7&6!s7$Mi2N!s7&!tx%Ni2O!s7&!tx%O!#:F-n0112101020101f0fOO!tZ%!sc%1Q4>g02D!#f|%!#C}$+02@p,2SQf>O5Q1!#So$O1fSQ3`Q1!#_%,!#f{-3\O1O2!#_3$Q2@!#[M$p,1S!#f=2S4|!sk94:!sf4Q3^!se5}!tR<!#KH/=O1S4~O1S50!#K3%!t+5_!t+451!t+F;Q2gO1S52O1S53O1S54!t/913!t/55!t/9!#>T$!se0g02EMS56!#j#%!sp47!ty<!t^$!su6FiS58!su;9!upE2hO1S5:!vn'S5;!t2'^!t2+HFS5<!t2;=!t2?2=!vd8g02IcS5>!sz;!#YB$G!#EY/!#]`'2K<Q!#ma+S5@Q3SO3!tQ-2>!t=2f0!t13O2S5Ai2P2m!#AZ$PS5BO2S5!#[[$GQ2r!s%$!s/F!us93!ui-f4!tJ1!vN=>O1S5D!sa,^f3!saJ2<!w+0f2!s^G2y!t9/1!sY2!|?BHO1S5E!}=4f0!w/3!s$%i2Q2rs!w2$QO2i2R2ao!s4$RO2i2S2n!s4%SO2i2T2ai!s4$TO2i2U2n!s4%UO2S5FQ!#gc,Q!|W,S5GQ12!s7+Q4;O2S5HO2S5I!sY1!|;+S5J!sY$8!sY0KO2S5L!sY1!zf+S5M!sY$>!sY0NO2S5O!sY+g02LIQ1cO1S5PQ!|G,S5Q!sc$!s7&!#hT$5RO2S5S!s`$!wm%!#ju%!w9%5DO2S5T!#O%$5U!t_$!wT']Q1^!sG&VO2!tZ&WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5!t^$dO2S5eO2S5f!#SP$4|Q5fQ1VQ4}Q5e!s:&!s1$1VQ51Q5d!s:%!s1%1VQ55Q5c!s:&!s1$1VQ57Q5b!s:&!s1$1VQ59Q5a!s:&!s1$1VQ5=Q5`!s:&!s1$1VQ5?Q5_!s:&!s1$1VQ5CQ5^!s:&!s1$1VQ5FQ5]!s:&!s1$1VQ5IQ5\!s:&!s1$1VQ5LQ5[!s:&!s1$1VQ5OQ5Z!s:&!s1$1VQ5SQ5Y!s:&!s1$!wj%5X!s:%!s1%1VQ5UQ5W!sN&!s1$21Q2IQ21f0Q22O3S5gg02LfS5h!#uX3f1p+02jf0O7Q!#UV'2Of!|c&!#pt,!s;%!#9J%3O!#~z$!#I1$P!sU,!y6$!sR+!s?&S5i!#bm-S5j!$%q%5!$,9/!tE'!s$,!ta02!ta72!ta<2!ta4!sR$!s?&S5k!ta/!t^'k!t^22!t^/!sp,3!sp%3!sa$!sm-f0!t},4!t}75!t}<5!t}4!sR$!s?&S5l!t}7l!t}25!t}1!tJ16!tJ<6!tJ4!sR$!s?&S5m!tJ7m!tJ26!tJ,!sn,7!sn%7!vG6!ti/8!ti<9!ti49!sy%!s?$S5n!ti7n!ti29!ti,S5o!t-0:!sm%p!t10:!t1%!sB&q!t17q!t12:!t1'S5r!so,;!so%;!so%s!{k1tf0!tV,<!u^4=!sb%!$-f$5u!tS7u!tS2=!tS,v!sr0>!sr%>!sr%w!tV1x!su'w!su2!sU$O2S5y!sp,?!sp%?!sa%z!sp1{!uH&!sP$@!sP%@O!xi2!$5L'Q2OfA!sK%A!sf%|!tO2A!tO'}f1i2V3_H!#OC$Vi2W2B!#O3$W!#`@$n2011!#`>&!s/&!sF$:i2X3_H!#P2$X!sSEY3_H!s3%Y!sSEZ2_H!s2$Z!sR=i2[1rpB212[i2\2H!$>W$\!s+$1Q21Q5gQ5j!#P{,1!#7f,p,2LBO3S5~f2f1g02NNS60Q!$8:/!s>%lS6!s\'1!s\'62!s8,!$8d%63f0O3O5!$0x%!tU/~!tU4H!tX$NQ!#9-;mQ!t[8OFS64Q62Q63g02O`!$3Y+2!vF$5!tP$7!tP-3!tV'!tA&g02Q5S65!tF$Q!#9E03!ts-3!ty%p,2SQg02RQ!#Q&,O2S6!#i}&3D!s%]1UQ1UO2S67!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&AQ2KQ3E!{b$6B!s;&C!s-&Dg02SiS6EO2S6FQ!s-%G!sC&H!s-&I!s-&JQ3!sF$Kg02UIS6LQ!s9$Q6LQ!sJ$!s/$H!s/'G!s/'FQ6!sJ%D!s/'C!sA'B!s/'!ts+!s4$@!s='?!s/'>!s/'=!s/'<!s/';!s/':!s/'9!s/'8!s/'7!s/&!#N#$26!#Un%g02UiS6M!#nn&4g02WGS6N!s7/XeS6O!s7/ZGS6P!s7/[fS6Q!s7/]DS6R!s7+!#ow,4g02^cS6S!s7/`BS6T!s7/aaS6U!s7/c@S6V!s7/d_S6W!s7/fCS6X!s7/gaS6Y!s7/i?S6Z!s7/j`S6[!s7/lBS6\!s7/m`S6]!s7/o>S6^!s7-30\S6_!s7+S6`!w4$!y'~!y'~!$D5'Q6M!$@O'4Q6N!s3/O!s3/P!s3/Q!s3/R!s3-3a!s@/S!s3/T!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\!s3/]!s3/^!s3/_!s3,S6aO3S6b!#5/%41g032>!sF'!#ur,g033]S6!$$7$O1Q6c!sk+!#6@%Q1VQ15!sl+5<!sl4!s>$6\!wI-!sC&O2!t3+8:S6d!t3+d!t37!sp'9Z!sp5!sn+;:S6e!sn+e!sn?<!sn?>7S6f!sn+f!sn??T!sn>A3S6g!sn+g!sn?BR!sn>D3S6h!sn+h!sn?E!t^?G6S6i!sn+i!sn?HX!sn6!#J+&g03J5S6j!sq+j!sq,!sK/KTS6k!sK+k!sK9M2S6!$,A&Q6l!sK-!sH'NQS6m!sH+m!sH,S6n!#F'$!u601UQ!$-_%3OoS6o!#4q&2!s=%Q6o!sh+2!tY-!s[+QMS6p!s[4p!s[ARkS6q!s[4q!s[:m!sG&3l!sG9!$Qm-3TJO3Q!$SO%!$[o%!u{-2!|V'Q!$1,$!uf+!s6%g03Uhf!vJ$rO3!sJ-!se%Q6rO3!xn'i2]1jpB112]!vo3!t_0WF!t_&WQ15!$TO%:Q1FQ4~!#_0&2f1!tsHf2!tc6f2!tb,!th'^1i!th$^!zi5Xe!zi7!vN1\!tY=!w|'f1!tY,!w~+f1!tY0!tN0!t12U!t1<!$5`'!t1-!xh,!t15Q1Vg03ZD!wk+28Q6n!sH%!#Q;&!s$=S6s!#Zg$6bQ6sg03[\S6tQ6KQ3E!s+$D!#=[%3Ef0f0i2_1pn200112_!$-%$12_121i2`1epB012`S6uQ6`Q6af1O6Q25!sp$!#>Y&!#9Q-3S6vQ!t;%1U!t;01Uf0!s4$I!vV$Uf1f0i2a1z!tI6a!t]7!tX'w!tX&2!tX%1UQ!#@D'!#;8-3S6x!tXK!s4$H!tf,!taJ!s:11!tu1y!tu&3!tu,!#BL&!#=<-3S6z!tuY!s4$G!u'h!u?@{!u?&4!u?,!#Dv&!|e/3S6|!u?&6!y}16E!u?/6E!u?/!s4+G!s40!#Dn$E!y:%b1c!u>6b!uR^!uf@}!uf&5!uf%6EQ!#Go'!#BW-3S6~!ufu!s4$D!ut,!uoJb!uo^!v'?70!v'&6!v',!#K,&!#Ei-3S71!{+g!v',!s4+D!s40C!{VT!v97!vM|2!vM&7!|:,!#Ne&!#IE-3S73!vM~!vM6!s4$BQ!#33f!vo~!vo54!vo&8!vo,!#Rg&!#MC-3S75!vo&!#Pc'!vt-!s:&!vy/!s9'!v~-!s91G!s95!w0$!s91D!s95C!s_5B!s95!#R\+!s>+f0i2c1o!wM6c!waJ!wu~!wuI6!wu&9!wu%!wR+!#Wt&!#RL-3S77!{k~!{kD!wM2!s9+@!|4Tc!vY^!we~!we58!we&:!|\,!#\g&!#W;-3S79!w`~!w`e!s4$?Q!#4|f!x&~!x&q:!x&&;!x&,!#a|&!#KA-3S7;!x&~!x&s!s4$>!x8h!xL~!xL~!xL&<!xL&<!xL,!#g[&!#b#-3S7=!xL~!xL~!s4'=!xZb!xn~!xn~!xnD>!xn&=!xn,!#m\&!#g|-3S7?!xn~!xn~!xn4!s4$<!x|~!x|5!y8~!y8~!y8&@!y8&>!y8+!$`k+!#nC,3S7A!y8~!y8~!y8B!s4$;!yF~!yFI!yZ~!yZ~!yZ&B!yZ&?!#3l+!#zg&!#u+-3S7C!yZ~!yZ~!yZP!s4$:!yh~!yh]!y|~!y|~!y|&D!y|&@!y|,!$%v&!#|7-3S7E!y|~!y|~!y|^!s4$9!z2v!zF~!zF~!zF~S7F!zF&A!zF,!$1O&!$'d-3S7G!zF~!zF~!zFl!s4$8!zT~!zT~!zT&!zh~!zh~!zh&H!zh&B!zh,!$9J&!$3[-3S7I!zh~!zh~!zhz!s4$7Q!zv~!zv-!{2~!{2~!{2~!{29J!{2&C!{2,!$Ag&!$;t-3S7K!{2~!{2~!{2~!{2,Q!$Ij&!s4$!{@5a!{@~!{@$!{T~!{T~!{T~!{T9L!{T&D!{T,!$JN&!$DW-3S7M!{T~!{T~!{T~!{T<1!zH3!{T~!{T~!{T~!{T~!{T?N!{T&E!{T+!$S3'!$<0-3S7OQ7OQ7MQ7KQ7IQ7GQ7EQ7CQ7AQ7?Q7=Q7;Q79Q77Q75Q73Q71Q6~Q6|Q6zQ6xQ6vp+01fQ3u!$?#,np,1S!$rI$7P!$rj$7QQ1!$sv$2Q13!%&s$S7R!%o:,1Sg03\9S7!s@$T!%o5/1SO2O2S7UO2S7!$u@&7TQ2lO2S7W!$<3$]LS7XQ3g!#zm83N!s8$O3S7YO2S7ZQ1VQ3h!td'6Q13!#fG+O2S7[Q16!#fY,1:Q2i!s@%\O2S7]!$Ci/!$u3$!sf0^O3S7_!ul2WO2S7`!ul/WQ3mO2S7a!ug1W!ug%bO2S7c!ud$a!ud&dO2S7eO2S7fO2S7g!$>j$S7!uA%5!#nR3!wE%i!ue&!sD33mO3O!$pI&lQ7iO1S7j!v1&!#yi,!$W~'!tq$!#t~,!s?,!$Hi'7jQ12!sJ9Q!#zj3!$Xn'!$D3/!ut%kO2S7!uk$!vA$nO2S7o!$A#$7QQ7oQ1VQ7VQ7n!s:&!w1$7RQ7U!s:%!sr%f0!s:,1VQ7WQ7m!sW&!s1$1VQ7ZQ7l!s:&!s1$1VQ7hQ7k!s:&!s1$!y{%eQ3qQ1u!$AJ+!{R$7SO5S7pg03_8S7q!sJ'W!sJ,!xV$5S7rQ3Yp+02HQ7p!%q1-!zt&!%pd2!t6,O3S7sQ2M!$JZ,!tI$!%pE'Q3qO2S7tO3!|+'Q!$DT%7u!~u$3S7vQ!tO%!yJ&wf0Q21Q7u!tO27sQ!%q{$!{0$x!tA91!tA+y!tA+5!%|p$!t#%!sv63O2S7z!sv94!sv+{!sv+!s@,2P!$uy$S7|O!$t\-!sg-5!sg+}!t_,l!t]-!sT07!sT+~!t=28!t=%8!t=$80O2Q7rp+01I!wS,f:f6O3Q!$h@,!$rc,3!~P+Q!$r3$O!$v[3;!$tp;!sU+5t!$pw&s!$oN1!sI$!s$'!$}s%!t<'=!t<7>!t</S81!t?0>!t?+xQ5y!yF$8!$x]5?!u$<?!sg+!&$1&5z!u$2?!u$,!t~%!t$/A!t$<B!wH%!s;+!wd$B!w/%!sB&4!$s2584!tM2!&06%O2S85O2!t10CO!$vG2C!t-%!s?$S86!t-76!t-2C!t-'!wS&!t''E!t'4F!t'%F!t'%7!$uf/88!t-'7!t-2!sU$O2S89!su2G!su%G!sf%:!tz7:!sr2!sR$!tx/!so$I!so%I!so%;!$w#;J!sN%J!s?%!t#0J!t#&1!&+5'1S!&+2,7!}1%!%@p1!s/$!%eq2S8<O2S8=!uj%>g03`LS8?Q!&$=3Q!&#{%!&#G$6Q!#5^$f3!tC%3!#5W'!$tl%!%~n+8@!$R$,Q8?!sx-IQ2H!sC/!&%;/8!%p'$!#7P<!sP,BQ2MO3S8C!tj1!v@$2f2!tj&S8D!tm,fMg03`fS8EQ!t748B!#6@%MO2O3S8F!s},MO1f!$Z#'!wm%M!wm%M!{^,GO2Q61!sx$!uU0!u'/!us4g03aAS8H!$=b-1O3Q42!sN1O2O3Q8AeS8IQ8EQ8FQ8Gg03bOS8!$M=$!$V>'3E!v\:f0O3S8K!u[&NO2O!$x2%fI!t7-flO6g03bkS8LQ6v!#3M$g03cRS8M!#;q,1S8NQ!s8&!u-'S8OO3S8Pg03d0Q2!$D6$5Q2HO1Q8M!sq%O!$yI$Hg03dU!#4S%8Mf!wG$Mf0!vC%5Q2Hf1f0O3g03e!$zA$2O3i2d1y!u&$di2e1x!s1$e!ur-8NQ4!|,$8NO2!z>0O!s?'OO2O<S8QflO4Q!ty$eSS8R!u>2S!#3h%8OO2S8TQ!sG&!uq+U!sF'NO2S8VQ4DQ4EQ4C!#Hd+8W!sI%!#H$$!sU&!s@%X!s4&7P!%Xo18YQ4GQ4IQ4MQ4NQ4TQ4UQ4VQ!%\H'!sf%ZQ4HQ8X!#:0%5V!sl3[!%[$/5D!%[$38\!%[$/!sh0!sF$]Q4OQ4QQ4RQ4SQ4XQ4YQ4ZQ4[Q4\Q4]Q4^Q4_!ue$!%?8'8^!uf'2pvO2Q!u\+5T!tn3_!uD&!#IB-8`Q4HQ7[!uK&7^O2S8a!s^1b!uN0!sd+!uU5c!uU07^!uU3dQ4`Q4bp-0Q!#So&!s%7fQ4cg03f6S8eg03fbS8f!{s%gKS8gQ1UQ3i!s%=j!yA%hO1S8iO1S8jO1S8kO1S8lO1S8mO1S8nO1S8oO2S8pQ!t+$Q!t#%8mO2S8q!s4&3jO2S8rO3S8s!{z$h4S8tO2!tr%Q8e!sb03iQ8oO1S8uO2S8vQ!u+'h`S8w!s1%iI!s-&jS8x!&1o$2S8y!tK'lO2S8zO3Q!tB%{O3Q!t=%gQ4cO1O3O3Q!%`;'3jHS8|!s^$!s+3g03jfS8}Q1Uf8O2S8~f9Q!%`g%O4S90f4!s5,f2!sa&!s8&f9!sq'!sf$9O2S91f6!sf/2O4O4f1!s^23!s625!sh&7O2S93O4S94O4O4Q!%b3%Q4g!%`w8!%a69!%`T7Q!%`O%3kDS95Q1UQ5:O2S96g03kgS97Q!s<%1!&5}%2S98O4Q!%`Z$!sx>Q98Q4sg03lNS99!s7$6Q!%aX$8<O2S9:O3S9;!sq&!%a'-g!u4TQ4rQ4sQ96!st&S9<!su`9;Q97Q!u+&!ut%!u%$=!s4'F!v&+>O3S9?!tF+@!tFa6g03m1S9A!tK'=!vQ&2yO2S9BO3S9C!t;+D!vRa!t#$3ZO2S9EQ!xV+3[O2S9F!t3+G!uHa!vb/`O2S9H!tG&1:Q1DO1S9IO2S9JO3S9K!tT,1?O2S9L!tT+M!tTaF!t$$H!su+N!suDl!zCX!u6,_O2!t<+O!%i?:;O6S9P!{bi!tE%=O2S9Q!tH+R!t$,!uGV9=!uG$!~M'S9S!~PFQ!{t-TO7O8S9UO8!s$1Q4wQ4{pB212<!s+$=!s+$>i2f4__x!#c/$fi2g4__x!#G#$gi2h4__x!#D$$hi2i4__x!%BV$ii2j4__x5!s4$ji2k4__x!%gH$ki2l4__x!%=x$li2m4__x8!s4$mi2n4__x9!s4$!%|2$?!#<JBVQ16f8!#G{-f8Q8!&#f%!#>C$!#8@$!#NI%f:!#5F%WQ17f2f4O!$xe'f;Q17f!%yO$!#Ve$3Z!sb%!#?i$7f;Q9IO2f!sf$YQ16f;!s2%Z!#Q^'f;O2S9[f@!tK+!s7$\!tw&9f:O2S9]Q12f:Q17f9f;!#Ld&!#@0+!s+P12f!s+$g!s+$h!s+$!$}&$!$~r$k!s+$l!s+$m!s+$n!s+$?f0Q1z!#OP$P!&Ih$!#PX'!&Ag-2pvQ2PfcO1fGQ2O!s/$FfwfZf[p+03bp+04Lp+04Pp+059p+05DOC!yW$Ci2o!%mB$4!%mB$oi2p!s7&!%o<$pi2q!s7%5!%o<$qi2r!s7&!%o<$ri2s!s7&!%m`$si2t!s7&!%o<$ti2u!s7&!%o<$ui2v!s7&!%o<$vi2w!s7&!%o<$wi2x!s7&!%nW$xi2y!s7&!tx%yi2z!s7&!tx%zi2{!s7%6!tx%{i2|!s7&!tx%|i2}!s7&!tx%}i2~!s7&!tx%~i30!s7&!tx$30i31!s7&!tx$31i325cstr!t2$32i334cstr!s4$3i344ESB!t=$34Q8GeO4!s$%i352HxpB013!}+%eQ1UQ8>Q1w!y?-eQ3hfTf0O1Q7gQ1VQ7]Q7!&99$!#U_+W!#U_+7aO2O2S9^!sm2S9!#jJ$!#i`$!#Xe,9`!s|$_Q7`O2S9aO2S9bO2S9cf0!t;,7_Q7eQ!s:%!s1$1VQ7cQ7d!s:&c!s7$`Q7b!s:%!tI%f0!s:,!#mA+!#mS&42!s1'f0O2S9dQ!#mp6f0O3S9e!s?%Q9eQ!#f}&f!#fu,9f!sb-f2!$j;09gQ!#nw2f3!#no+O2S9hQ9ci363WIFpB1136i374EWB!v[$37i383WBK!s3$8i393EBW!s3$9f!#Sz,!#ox12LQ3E!#Qr$S9i!u,+!s>&1O2!u5-j!si/!sG%2O!u=3k!u=4!sQ&3O2!uE1l!#ipEf5O3!#ie3WQ!#iV'a!#Y9&9m!#Y7&S9nQ9cf2!s~A7!s~'9mO2S9o!sQ>8O3Q7xO3S9p!tT2!#ii&a!#ii%S9q!z$%!sp::O3Q7zO3S9r!sp2!#ic&aQ!#iP$S9s!sH2}O3S9t!t='lO2S9u!t;+!sK'~O3S9v!sK&8!zn$wp+02Af@f9!vj$!#h{,!%]k,!#h{0!%\r$9xQ!#f|1:!#ez25pQ5r!t}%y!tZ%!sj+!#G\%z!sj3=!#ff;!#i'$5v!sv%{Q1VQ81Q82!u[-!sj&@!sj<AO!#eB+5|!#cG/5}!#=N$VQ83Q85!t}&!s_'DO!#e{2!zw$!#f<%S9|!#d;59!%\%2E!#_P&!t4$8Q89!t4,!sz$H!sz%H!sk$!#e}5;!sw2I!sw%Q8EQ9_Q9bQ1UQ9^Q!#d4$8@fS!#c<4fT!#c3/!{=>T!{h'!#b\/LQ8E!sp&S!#c}09}!ss>SO3!#`D%L!#3Q$!&[n$6Q2OfL!#by4L!v#%L!vO'S:0O2Q8J!#391SO2S:!#71+!uW+f!#b-&!#^z&H!#_}$S:!#ah&cQ64Q!#cn2!tt$!#{c$2HfSfSO3S:3g03mXS:4!#dJ$:3Q:4!#cb$fSO2O3!#d@&fS!tF7Q:1!#Vk$e!#5],fPO6Q9}e!w~$~Q:0fHQ!#c1$8PQ8Qp+01eO4S:5!s6$SQ8TQ8UQ!#`2'8WQ!#_M=8ZQ8[Q8\Q!#^AI8^Q8_Q8`Q8bQ8cQ!#\H,!&3R&U!s%F!#Zc93iQ8uO1S:6O1S:7O2S:8Q!#Z',!s]7:6O2S:9Q8s!#ZR=Q!#ZM9Q8~f<!#Z/,!#Z;6!#YQ0<!#YQ%:O2S::O4f<Q!#Z3A!s+0!sb$<O2!tD0!sz';O2S:;O4f5Q93O!#ZQz!#OY%5EO2S:<!#Nh/!#NeG9!w<$<!#PH&I!}W$:=!#Z/n:<!#Oq&:>!suD!s=8g03n5S:?!tPU:<Q9AQ4r!uF'6S:@!#RlC!#ULb!&[q$>O1S:!%mG$!uu'B!#UY:>O6S:C!&@f<?O6S:DO7O8!v_C!#^2a:!#UC$!#Tk':E!sua!wE$!#]C+:F!u6D!#\XC!#[LD!#Zw[!#ZB<@O6S:G!{u-!#Wu4!#Wy>!#Wq$!#Wi$!#Wa$!#WY$!#WQ$!#WI$!#WA$!#W9$!#W1$i3:5__x10pB013:i3;!s5$1!s5$;i3<!s5$2!s5$<!sY$?!s+$@!s+$A!#7lQ!#V$%!#Wy-!#V6$:HO!#W{+!s7$IQ!#W`'3O3Q:!&m2&:J!sm$!#W;&>O2f?O2f@!$7^'9\!#@~$f=f>O2Q17f4f6O!#XY+>Q17f5!#XY0;O2S:K!s^'!#XY$>O2S:LQ16!so%S:M!tD,=O2S:NfG!u%+!s7$OQ1VQ9ZQ12f<Q17f;f=O!#XP`!#X\e3:!s+$;!s+$<!s>$!&Hg/f0Q1zQ7fQ7\!$>f,3m!&bj$!#Y9Ib!#Y9&bO1fFfop+01cp+020fYfZp+04Zp+05Dp+05Hp+061p+06<OJ!zy$!#YI$o!s+$!&Kz$q!s+$!%y7$s!s+$!&L'$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+$!|%%|!s+$}!s+$~pB213!#Vv$!#V`$2!s+$3!s+$4Q:0!#Vl'p!#Vf-8EQ9`Q9a!#Ar2cO4!#Ao~!#Aom!#A51!#u>%Q8z!#td$:P!#A83!#A68}Q1Uf4O2S:Q!#@t1!s+%:;f;!#@,,;Q::!s,$!s_%6O2S:R!#A%/!#A_6;Q9!sc%!#BG'!sz-O4f3Q!#tCI!#m=KFQ2!$:G$:<O3S:SQ97Q9>!#@i&!#jIe!#@r&S:T!#?|XQ!#?wV9=!#?w3U!#?w~!vj$;Q!#?o$S:V!uk+W!#;1:=O6S:XO7S:YQ:C!#?ZF!#nWLFQ5!&:K$:Z!tW+[!t,`!#ux'98O3S:\Q97Q:S!y=g!#ue%!z1h!tt&FQ9JO3S:]!#t70:^!t'a>!su$F!twK!#A2;:D!sdE!#sS-!#D$?\!v\0S:_O8S:`!#Ai~!#qt&3:!s+$;!#AH`6Q17f8f9O2S:af!#A7+!z|$b!#@>%!$Fn%:c!#A:,!'9R$VQ:N!#A7&!#A3%:!&n/$7f4f5O2S:eQ17f<!#?n$!#@z%7O2S:fQ!#rD$9f<!#\e+3f<O2fE!tU+<O2S:g!sw&:!#A[$hf<!t;'S:i!#@[~!#@[B!#@UF2Pf`O1Q2Of`!$RA%!#@\%!#@R3!#@k&!#A0%fGfmp+01ap+01nfWp+04Xp+05Bp+05Fp+05op+06:O!&tA$!#@Q~!#@QF8E!#nZ$f^fWO4O4Q9be!#@\$2Vi3=3RW!#@i$=f!&<a010!&=51!s+$X!sLHY!sLHZ!sL?212:i3>3ENW!tm$>i3?2E!s2%?!s_+0!t,9i3@3LB!sS%@!sSEA4blk!sT%A!sT712e!sT&36!s+$7!s+$8!s+$9i3B2bw!s2$B!#sm$Y!#nj+!#ml%!#nh+:!#nh/!sE&!#nf0:!#nf5!sO'!$`t+:lO2S:mg03nYS:nQ9cfGg03o8S:oQ3gQ:l!~W'lQ3!$_'%f0!#s:,!sr+2O4S:pO1!#e?$!uY7n10112c01021!&hz$f0fVp+01HfkO!#w}$!#y$$ci3C3W4!sd%Ci3D3WOI!s3$Di3E2Wp!s2$E!y6C!sF'1!wz<F2WL!sr$F!srCi3G2Wb!sR$G!z0B2i3H2W!xX%HQ3h!#w-'!#7=%2IQ67!&6H'!ss$4Q1f!s;/Q1dQ1Pg03oSS:qO2S:rQ:qO4S:s!sP2!&_j'3]O1S:tO4S:u!sJ4!'Vn3S:v!tA4!'[=$S:wQ1gQ67O1S:x!'\A&O3S:y!#h%%!tv4Q1:Q1CO1S:zO2S:{Q:zO4S:|!uZ,2f1O4S:}!#hm'67Q:uQ!s72v!s73w!s7%:!&af%!$Sj'f3!#:k$!#mb'f3O2!&Qv&67Q!tI/3f!zX$~O!%mw$!&:d$7!$qW/0!$z,8!xg$`S;0!sv04f3O4S;1f0!$mJ':zf3!t,@1!t,?2!t,05f4O4S;3!&#>&1UQ:{!#xs$!s3'6O3Q8J!s3%Q1U!tS,7!v[%!vA%1f8!vA11O2S;4!#V'+0122!sb,!s{-z!tY$!$Wu&:{!$$d$!#qn+:{O2O2i3I1k!{J$I!#Qv-fuO4S;!#lg~!#lgK!&yG0U!s%:!#Qy1z!$I90kO2S;6!s:1jO2S;7Q8r!|#%Q8tO2S;8!sq&;8!#l]C!#QG&!#RH68~f8!#RH,!s2-S;9f3Q:Q!#RF;!s+%93!sg;f8!#ST&R!s~1:!sB-!tj'8!#Sb%5O2S;;O4S;<!#RzG!#Ptm!#hW'?O1S;=O2S;>!#Q/2;?!#Q/C!#P08:O6S;@!#Jg;P!suR<O6S;A!#PTF;!#Jm';B!''k$!#QSE!s=9!usE:Y!s@;;A!#TXQ;BQ:CO7Q:D!u+K!#RtD!$Gyb!$GM$!#XS';C!t?D!$Fm~!$Fm$GO2S;D!ta+EQ!#k9/!#V|]!$ES';!#n?'g040dS;G!vYV9Q1Ug041HS;H!s7$!$Mv&:zO2S;IO3S;JQ;IO3Q97!$Ko&EO2S;K!#TR&!u'A!sX%JO2S;LQ97Q;J!}l'7!#SE~!#S31B012Bi3J4__p5pB013Ji3K4__p!#Ew$Ki3L4__p!#EA$L!#92P!#SF$6!#mW1;MQ1Vf9Q1Vf:Q1Vf;!#RL%7O2S;N!#kw-S;O!sj&7!sj3P!#nC/9O2S;Qf=O2Q1Vf<!sB'!s}$8O2S;R!#TU&!t',Q;N!#T?%6!#=P%7f8!#n8$4!s7$!#Uo$!t3,8O2fDO2Q;!%,E+Q1df8!y$&S!s-$!#>F-;S!#n:Y!#TKT!'7Q5pB113J!s+$!$=h$L!#TQ%dQ7bQ7\Q7_Q9`Q9_!#T]+!#n1&!#n-A1PfOfsp+01Ap+03kp+04Up+04Y!#TO'MOG!za$!#TE~!#TEEf7f0O!$OD$:!s200O!$G?$!s0-i3M2H!#C7$M!'&m$!#HW-~!#HW2~!#HW2~!#HW1!sb+;1!sb2!s72w!s7%!sb%!#Ev+5!zE%!#Ev+5!#I90uQ;!#G{/;0Q:u!#GN+6f5O4S;T!#HU-t!$=W$!sX+2!sX07f6O4S;U!#H$+!x]$!$@w$!s5,8!#G/&!x{&!#H-'tf9!#H-0:!u6'!#G|:t!ss,Q:t!tU$!%4@'2pv!#G~,K!#S<%!#Gq0w!#rf~!#rfC!t~$!#FH$!#FD+}Q1U!#Jh$V!#D9B!#:5[!#:&,tO2S;WO3S;XQ97Q!#9rI!#9g$!#>V,YO7S;Z!#<s';Z!#9jB!wr/f0!tV&[!zl/0O2S;\!{7/1!sM&]!y'5112ff0!xc$p+05NO!$Q\$!#3D~!#3DF9!#38,9!#3D@!#3>7v!}Y%!~I03!~I0!sO,T!sO3T!sO&!v_,7!#:H$!w&,7!~p1vQ;U!~p3v!~>,8f7O4S;^!~p,!#8#+!~C$!~w0!s_-9f8O4S;_!~w/!+0&$9!~y,!s7%:!~{,!+&+%U!t94;!#3+0<!#3+@!s_-!t'-!+-0+!#3:-!+1g,!vC$}!#3<7yO4S;`!#T/~!#T/D!vx%!#3E4!#Q^$}Q1Uf2O2S;af1!#Q?-b!$>[Zu!#3tW!#r>$!#3['S;cQ!#31$d!#I$,;d!#EwM!$db-Vf!{B-0!#63$e!#Gj%fQ;\!#;U01!v/%g!#3C8!#Ae,?f0Q1{!#@B-!#`k$+05E!#ds$!#3^~!#3^G;!#3R,;!#3^Uw!~G%!~|'!s<,^!s<$!vS,9!#]z29!#380wQ;_!#382w!~W,:f9O4!#?#,1\!~P$!#3-/!sU-;f:O4!#_~,1e!~J$!s3+<!#>''1e!~w+Q1\f=!~p1>!#>vA1\!sq/\Q!~b-!+B%%!ui&j!~^8{O4S;h!#>w~!#>wF!~[5!~<E!}z:;c!#>,F!#Q}11[O2S;iO3S;j!~>+k!~6/!#@,[;j!#@6&8Q;iO3!#S%$!#@&+;kO7!#3:HS;l!vK'5Q;f!{'%Q1df0!u6&m!#3'/Q1df1!s@&nQ17f2!s3&o!{l0Q;n!#NW/!#3F'S;pf0Q1Zp,3inpp+05KO!$j=$!#38~!#38F=!#3+,=!#38K:4!~l0;!#H`+!~l%;!~l%!'tv%1!|u&!sr$!#wA,21100!#r%$!sFo11!sF5!tz,2f1O2g041k!t|$g043>S;q!'c-$S;rei3N3Hi!$+:$N!~D%!#3'%!yG%:yQ;r!xQ,3I!xQ$2!~h0m!#J^~!#J^D;lQ!z/4=!z/~!z/N!#6O-Q1\O2S;s!#6S,+02eQ3tQ1VQ!#Np/!#IX%t!%=g+7T!%;3%O2S;u!%^$&!sZ$!sM$W!sM&a!sM-v!sG&7T!sG11SO2S;w!}r,S;!+$H%;uQ;x!xI0s!$Ci~!$CiL!#^e<!#D$8!#oe2}Q1Uf3O2S;y!#o;?:Q!$]_/!s2:S;z!s5/!#nlD!#8RV!#Q@$!#ed,{!#R1G8Q9:O3S;|!#QQ/O7S;}!#ll{!#nj96O6S;~!s[R7O6S<0!s[R8O6S<1Q!#oO+S<2!ud~!ud89O6S<3!s[;<1!#omT;@O7Q9P!#qsK!so:EQ;A!#?v-}!#j,_!#im5pB013J!s+$Kp!#iUJ!#4i$[!$XQ$!#W~%8<O2S<4f0O!$WL+4!#i$1<5Q1Vf6Q1Vf7Q1Vf8!#hm%5O2S<6O!#il-<7!sj&5!sj38!#jS'9!#iZ/6O2S<9f;!%1w$O!'3e/16!t5+:!#j@$!#<R&4Q:tO2f5!u@+5!u@&;!%3A$!#hpW!#hXT]!#hX'!#hN$!+L?,S!#a>$GfMfqp+05@O?!xY$!#;d~!#;dEg044SS<<!#;:&p,1SQ8<O4S<=eQ<=!#:$/t!#:$,g045_g046DQ1!+j#+<>O!+Gz$3g046dQ<>O1S<?O2!#cZ~!#cZL!#cPD!#xKF!#bK'<!$jz+<@!#bFG!%U|%f1O2S<A!#aj0Q<?fD!#ae~!#ae:i3O5cstr!y5%Op!#Ay56Q13!+m'$<BeQ<Bg047DS<!%Uh%:t!#B:$!w64!#=6%!w;,!$%jEW!#fv'!vl9!%&5%!~N$!$<3$CS<DQ!$3N~!$3NC!z&Y!yU-!#~SF!#jN&;iO3S<E!#?=&!z5BS<F!z8'!vV$17!#Pf&<G!#PG0S<Hf0Q1ZfF!#i&~!#i&L!u,$!%;5$!#pP'2f0Q;tO2O2S<IQ1VQ!+nb&;s!s;%Jg048`S<KQ1lQ!+sm&!s@$LO1S<M!s=$oQ1u!%'V,f2O3O1S<Np+050f!#Mo0xO4S<O!#YY~!#YYI!#H7:;af1Q;yO4S<P!$|_v;j!#G'0<Q!#G'A!$|W,!#Y5+>!#Y5%!#G3+<!%M}C<QQ9TO7S<SO8S<T!{N$!+9X%yQ4zO4S<U!y_$!#AqA!v`-VQ16Q;m!%0Q/;mQ;o!#?Q$S<!$&h&;n!%mo+17f1!$Dd$!#f$;hS<W!|K%H!#R_$fF!#ew~!#ewLO2Q!z|~!z|M!#aWS!y&:!%STH;X!zl+XO7S<Y!#=>+Y!#HCH!yG/!#l@$!#3n%[O2S<ZO2S<[!sD&!%t1,;]!y:9f0fH!#D-%!#Xc~!#XcM<LeO4i3P2HypB013PQ1lQ<JO1S<\e!s8$!$t$%O7Q!#DL+!$O_'<]Q<C!s4%!#D`%!#63/v!#\|~!#\|D<FQ!#:j&G!#:j~!#:jN!#APd9:!#APH8<!#AP-^!{,'!,0`%!#;o&!%P&%p,1S!{D,!%~`%<`Q:oQ<MQ!#;Y$1f2Q!#y\~!#y\CQ!#;I;!#;9,!#8o%!#SSGQ!#7T2G!#7T~!#7TNf>f2f0O2!$~=%!}M%`O1S<a!}M5!}70O4S<bQ3hf<f0O1Q9cQ1V!%Fh%!sP-WQ7^O4S<cf0!%G,&V!%#@%!s:%!s1$!%Uu&!s:%!s1%!#tR$3mQ1U!sw0f0!$f[%a!~q/WQ3m!%$:2FO4S<d!~w~!~wOV!~w~!~wNfmf=!%[/2!}|$3mO2S<e!%Z0'!%|21!#3Wf!#v<%^O2S<f!#;w'g!#3e;4H!#3]+h!xK3KO4S<i!#hw~!#hwMQ!#GW>!#hb&!#hQ<;af2!#hE,!s2FS<jO!%F,Z<@Q4u!$O^D!#dD-!#d}rv!#c@;!#gb;<0Q!$W;5<@!#c^Q!#cR6!x76VQ1Wf2O2Q:d!#b/%!+of%<k!#b2,l!#bv84O2S<m!#b'06Q13f3!#aO9!$0T1!#a=4!#5k$!$JQ$7!#5E$!&,v+GfXfdO!$n\$!#9F~!#9FF4Q8!%8A3LO4S<n!}`~!}`W!s%8!$eF0:9!$e2&w!s+$yQ8p!&-2&<o!$e3&<p!s^&<p!$e3Y90!&-4-f9Q:QO4S<q!$dyB!&-i-<r!sj2!#u2%Rf3!#tc-S<s!&-u+!st/1!se2!s2/;;O4S<t!$e9]<g!#3QB:B!#]1N!%5}+<uO8O8S<v!#p8Y:BQ!%}qc!%9%$!tb-w!#6Y~!#6YA!$dj<:X!s@<CQ!$fnL!$dhD;F!vma!&-e,1HO2S<x!vx+y!tlD!%7Q`<x!%7Q/S<z!ucN:TO8S<{!$ax2O!%6Cw!#:gJ!s%74HQ;QQ9V!#9|-Q1VQ;Qf:!#w''2!$K$+f9!#vK2|!s?&:!s?3}Q1Vf?Q1Vf@Q1VfAQ9\!#;N/:IQ;NQ9XQ9YQ9ZQ9\Q9\!#;Y7!s+S!$`FTn!#<[H!#G%,7^!%O?>2pvQ3mf3fHfMfYfep+01Wp+02Yp+04Ap+04kp+04op+05c!%5R~!%5RL!sJ$!%3r%pB!%+n50!%+n2!|4$!#Tz+W!#Tz+!%~U%<~!#Tz/@!#iU0p+01I!%Oi~!%OiZ!#ia<!s1&z!#<80!#pzCR!#8Sd!$-O,<S!$'Fk!uv8<VQ<5Q!$%[$!#FJ&Vf9Q<9O!$%J5df3Q1[!$kt&2f4Q17f3!$dT$O2S=!}YS!%?t2!$$c-!#Y+/fVfbO:!ui$!#Y0~!#Y0H<!#Y05~O1S=1!#Y027^f1!$Df%Y!sA$F!%<310!%>=A!sL:i3Q2F!%=,$Q!sR?212!$NL$HQ3hQ<!%7Y%g049;!,ax02S=2g049[S=3Q2DQ1lQ2DO1S=4O2S=5Q!s<%=4!#ey,!%7#6=6f0Q2Dp+04jf0O1Q2VQ1VQ2EQ2UQ!sC%!s1$!~w2A!%[b~!%[bf!%[Y:p!%0?%!#J0$=7!sP&=7!#J0+S=8!%uw?;9!%-e'93!$>w/=9O4S=:!&Q538Q:RO4S=;!#JF,;<!#4TP!%-z:!#w]U9=!$~H0=<Q<XO7O6!#D;`!%/|0S==!#G`Y!%1\]@O2S=!%1T3=!#HYD!%19U!%0vH=!%0v'=@!$@M'=A!w0`!%[N-53!%uk+=B!#HBCT!#Ifk2;O2S=!%t='=!&RZ`!#~I$<xQ9J!$XV$!#IO+=!%v6`=CQ97Q!#K_+=F!vCN!$\9:!$H{K>O3S=G!$H{1!#K;~!%ZFUVQ12!#zf%<ZO2!#JA'Q<kQ<|Q!%,R$!%+^$f=Q:I!#?M-S=HQ9VQ<mQ!%+S$8O2S=!%Z;&:Q9IO2S=Jf;O2Q16!%YS%=K!%+K-f9!$Rm$=L!$Yn$6Q:h!$eW$!#K#~!#K#1!#@d>!%r|D!#<D%!$Bb$KfZp+01Lp+02Np+046p+04`p+04dp+05XOD!xJ$!#yl~!#ylF=6!+Iz$Zi3R2X!%{O$R!#JqBi3S2O!%Pa$Sf0O1Q=4Q!$=@+!#?F3Q<DQ!$gj~!$gjC!{^'!$<-S!%m`-!#3{9!#kx<nO7S=M!#Vk/!~AH?S=N!u$&!#Tb$0!#Tb1=OQ1VQ<A!%dr,2O2S=P!{g:?S=Qf!&U;$!$xm'Fp+05H!#zr~!#zrLQ1UQ!$<Z$!-+w+!$6=+!&H/$=RQ<KQ<M!up$N!-+w/!$6D+!-%,&=SO2S=T!$$$%f0O!$<_0~O4S=U!zN~!zNKU!zT7!#R#4y!#DQ-S=V!#R&EY!#:|C!#B<[2gO2S=W!#B<3X!|9Z!#@rB97Q=!$I$&S=YQ4v!#f|,<Y!#<$W!&b+0<[Q<!yf+!#rk$=Zf!'3<'f3!#S<0Q:tO!&-g<!#9l6?!}43!$7Q&fI!$pF$!&\k$!$7X~!$7XKp!#Ry'=RO!#Rv2!#8A+i3T1s!%\7$3T00!%ds$`11129!st$TQ=6Q=2Q!#Q92!#8i2!$8=&=[!#Q7'k!#Q74[!#Q7'1VQ2FQ2T!s:&!s1$!$+`~!$+`C!#tVH!#QA@!&Hn'jO1O2S=\!#QQ,]!#QQ&]!#t[C!s+5::f:!#rx,!s2-S=^f4Q92!&{l5:Q8~!%Zu/94!#QZ~!#QZ?!$|v%!$IR$S=_!&,>/!#R=G!$J;&9Q!$J9,!#RBb8!#RB1`!#RBY=!#r|z!#Pt+!thC!#P<D!#R=F!#7G+a!t?D!#P1C!#OQD!#N|D!tV-!%73\=_!z$I!yz$=_!z''Q!%'O,!#OV~!#OV0!&'0,!&'&Y!$j?$d!%+7%!$X]+17f2f3O2S=bO2!#P$-:cQ:J!#Ov$1Vf>!#sP$:g!#hO/9\Q;R!#O}%:O2S=c!#OW%<!%UU$=O2S=dQ16!&'?$S=eQ:g!#O}%:HQ1df;!$\;$=f!#O~$17Q=f!sg%1[O2O2!#P5~!#P57!&&{,!#PAW2pv!%$U+!#PO2fGfOf_p+01Qp+02Sp+04;p+04ep+04ip+05]OF!y>$!#PJ~!#PJG[!#PJ$Yi3U2X!#h~$U!#jFQ!#Pp9p!#Pj3!#>w7!#IM/|O4S=g!$D'~!$D'B=NQ!#N$9I!#N$~!#N$M!v>~!v>F!$GC,M!$g$~!$g$P23Q<JQ:oQ<NQ=S!#{R%!#PL$2!%5q$O3!#o_2@O4S=h!#PQ~!#PQO!%/IJ:QO4!$fJ%!#{Ud!#PQV;D!#PF1!#PCY;EQ;~!#On-!#|\`!#|J71VQ<:f6O2Q!#{eT!~c2!$f5/!#O[$LO!',7$!$CF~!$CFGp!#OW$!$_{3!#7%+!#OM@[!#OME!$V?+=i!#ON'l!#ON4i!#ON5i!#ON&g04:;S=j!t++1SO2Q=3!#[|+!%:T%=kg04:bS=l!s>2m!sV%=kQ=m!#hH&|!sC'nQ16Q8=!sY&O2S=oO2S=pf0Q=kQ61Q=nQ=o!~g3J!#{H~!#{Hu!'O;1nO2S=q!#{S0r!#Q$&r!#Q$I;9!&r71!#{$4!#4708Q93O4S=s!&WGd!&j<$!#v\+t!#J7C!#NjC!#w=h!ta,u!suC9!#6iC!$A=f!$@h,!&O\&S=vO!#t'~!#t'L6!-10$S=wQ:cQ=HQ<6!$>u216Q:Hf;!#ro~!#roO!#IP9!%6G$!#IK2FfRfcp+01Up+02Wp+04?!#IF&4mp+05a!#ro~!#roLO3i3V1!&Du$V!#HN$mQ=j!#5o-Q=3Q=oQ=l!#6+0x!s@,xQ!#65$oQ64!#658MO4S=y!#Eb~!#EbB!z7&!$y+T!#~0E=Q9:!#UU%!$0++!}5,=z!$xpP6Q17f0!$q+$!%A@%<4f!$xU9!#;9,fF!$xY~!$xYLO3i3W1R!yj$W!yj%xQ:nQ=pf6!'54%2S!'0w/!'5=,!'o|$8CQ!-r&$!v8$3fmQ!'p??mO2S={O3S=|!#W}%2Ofm!-sI>m!&XN$m!#eW$}!#sz$~O2Q!'oE$=|Q=~Q!'o@@!'o0'n!'o0,i!uN-!{_%6Q!{_~!{_E!#[TH!$^V18Q!&oc'S>0!$^uD;6!$^u%!s[+1!s[&!s/,0!#?D-S>2!#?KA<r!'eqH~f5Q91!&tN$!'e_C9Q!&px$!#?lb;g04;>S>3!'1b,!#?&^98Q>3!'c~+!srD!#N_l!&n^'1`!{q$>4!#x72>5!t],!$;3V!#iD<!#B4D>4!#6M&>6!$]UK!$:KC!'0pD!#C$D!'gHD!'fUD!'08~!'08+!'asD=<Q!'`q$!#DT%>!&@r~!$]t8!#4SF=lQ17f7!#;^+=lf2f8O2Q!$]'$<!#hh,!$]'1!$/[$3O2S>8!#hp+17f=!st$Q17f6f8O2S>9!'/007!'kx$>:!'/3'<!#hd&f>!#iG$?!$:C$>!s/%!t7$>O2S>;!#:$$!#i]$Q12f=Q17f<f>!$#3=000S><!#Fi~!#Fi'n!#FoC!#iE>2Pp+01D!#<P'Q2O!s7&fFfIfffup+01Xp+02Zfzf{p+04Bp+04lp+050p+05d!&m3~!&m3M=~!'-^'!&f~'W!$%%$X1li3Y1g!#X_13X1113Y!sf$Tp!#G`'!sL?Q=iei3Z2X3!sV$Z!{]$Y!#jZ~!#jZ,!%;V6}O4S>=!#j[~!#j[\J!#j[~!#j[M!%:H$23Q<`Q<K!#gU53!#gU&fE!$[p1!%5r3p!#_DIiQ3hf@!%6-5!xD7!%69%>>!%694!s:%!%690!s:$!%696!t&8!%6D,!#a#GWQ3mO4S>?!#a#&5;!#a#3!sC%!#a#0!s:%!#a2$!#`z,W!#`z4WO2S>@Q!#`u-!s9$A!sQ%>@Q>A!#`u-!sC$BQ!%u7%!#Qo&>CO2S>Df0Q>@Q61Q>BQ>C!#Qf2YO4S>E!#I,~!#I,c=8!#Gd7:Q!#_w2!#_r2!#G_,!$2=+>FO4f3Q!#`1H!#_\g!#^eC!#FM9==O6S>G!#GJY!s_/!$Zso=u!$|NU!#_v-!#_x~!#_xD!#_o$<mQ<8Q!&[J$!$'j-!&[@0Q:gQ=cQ=dQ=eQ!'-e~!'-e3!#@==S!#`-<W!#`-8Ufbfrp+01dp+04Np+058p+05<p+060OE!wC$!#YA~!#YAGp!#`$+>AQ=j!#4z-Q=3Q>CQ=l!#570H!s@+>HQ!#5@$CQ64!#5@8\!#o7~!#o7W!%Mg<!|_;_!}%D!#OzC!$ThE!s_E!$@?9!%@ZX:T!#3W3:_!#31Y!~kD6Q;!$Rw$:bQ:d!$LM$!$xu0!%@<3:ef6!#kc?!$LH7!}w<!#Je$!'8n%FfXfefu!$xW~!$xWM!}:%!#cP$>HQ:nQ>D!+#159dQ!'~a-9fQ9gg04;eS>IQ9hO1!$;O$136!s+$7!s+$8!s+$!'}Y%9iQ9jQ9kQ>IQ9lO1!'|0%9nQ:4!'{8$!'zh$9pQ9qQ:4f0Q9rQ!'yB$9tQ9u!s:&vQ9wfJ!#eA'f@!'sO5A!'sOJA!'sO&!#eg/9!'sO+@!'sO0>J!ss>@!'sO'9O2O3S>K!#f-+9!#f-85nO2O2S>L!'sI6@O2S>M!'sI1AQ!'s/A@O!'s/,@f@O3S>NQ!'s&&!s1$!'s&%@!'s&/@Q!'s&6>M!'s&5=O6Q>JeQ8EQ>KQ>Lf5!#6w120!'X6~!'X6k>2!$PIC93!$PC/!'qjD:!'W1$:Q>FO!'q`D!s\,::!s\$!#fAg:=Q!#f<q!'p3'!#9aC!'pRC:@!#:'Z!'p%C!$P-Y:>!#F\J!#e3D!'nPD!'m{,!#bj~!#bj&!$Ls^=lQ:a!#bl+9O2Q:IQ:J!#a{%<!$kQ1>OQ!%A51:O!#H%2!#b<%f?O2Q!#bn,?Q>:O3Q!#aU~!#aU2!$KzA!'i>A!'i4%O!#a[-fOO1fZf]flfyp+01Jp+02;fFfG!$Ky&5Op+05Sp+06GOI!xI$!#[N~!#[NF>L!#aX,!yG$!z'$!'MZ3!#`N7!'MS3!sL9A!sL7!'MK@!s+$!'ME':jQ:kQ>IQ:mO1fUQ:p!tz&!'KR=0!'KR-tp+01f!$:B%!up$!'KU%!#dB-!#d8e>?!#^Y$!#d2~!#d27WQ3m!#|z~!#|zM!#3^,!$HV7<j!&mq-!$yld=!#9GC=!%VoZ!$bqD4u!#M0W!$bqL!#MZ:@Q<0!#<},!$|?$!#9;Q!%SKH=OQ=PQ<lQ<7Q1VQ=Zf9O2Q<6!#7?Q!%Py81z!&HR9fFfIfVffp+05YO;!u8$!#6&~!#6&Eftf@!%sC1!%s8=!%qj4RO4S>P!}Y~!}YO!#W=?!#Es0!#GD6=V!$om-!%q^/!$p,O!{E=!$zy/!}V;!$|VC;!$l@C!%Q?O!u<Q=YQ<3!$TG-@!#Cr]!&VE<!xD<VQ1Wf3!%q}$!#d+%!/9l$6!&Ti&>Qf<O2Q>Q!#BJ]!&S~;!~=1!%qp%!$U^,!%qz-KfNf[fkp+05^O>!v#$!$Uc~!$UcG!%r'5SO4S>R!}y~!}y]!s%8!+E[63iQ:!/2?$!%q}'!$9t+!%qoM!#S#%1!$|D:f:Q;;O!'Wy@8~!sd<3Q=9!s9$!#3w%^!#R|M!%ow^!&a1/!#3~}!%p6~!%p6C!#Rn?!s@;D!%p6o!$Tuq!#7@S!'Tk/!%nv8O!#T@~!#T@0!#7vG!s%7!/g=&f:O2S>SQ:I!#7Y-Q1VQ>Sf;O2Q<5Q!+@h'4f<O3Q>!'QZ&=!#Tw0Q1VfBQ1VfCQ1VfDQ>!+p\/Q:OQ:KQ:LQ!+?}$:NfIO2!s<$O!#9<I!s+M!#U2m!#:8?!%oMK!#N1+!%oW,LfOfPf\flp+01^p+04Hp+052p+056p+05_p+05jOL!yQ$!#:v~!#:vE!sJ$!%o[S23Q<~!$2G8B!$2G'?!$2G1=1!$2GX!%gW$i3[3WP!#Ux$[!s+$!%g^Ci3\2W!#TZ$\!#W@G!%g^M>>!zT%g04=<S>T!y%$!/<8%!0Bx$!%Nr'+01mp+04J!$yY~!$yYE!#3'%!$ZuzJ!$Zu1!#72+!sfH!'b`&!$[]+>U!#6nHS>V!uR'!$[U%9I!$[U+!'No$zO2!$[\8S>Wf0!+1C'+04\!'-w~!'-wN!wn2!#AA%!ws,!$OyA97!&kTF6!&kT3>X!$+G&5=O<Q<<Q:rQ:q!{4'O4S>YQ!{V&Q22!{T,!#\t2+01!vo$KQ!$As~!$AsD>VQ!xR3]!xR~!xRO!v7~!v7E!#?3&!%ZXS!%Yo,<@O8S>Z!%YpG>[!t@'VQ!&%a%!&vC0!#=;$S>\!$Fh1!$Ff$!wx~!wxM!#=^&3X!|%0!{a2O4S>]Q!#8b6!&Sh%!|%'LQ!%Xz~!%XzC!|%7^!|%~!|%O!v7~!v7F1!&x`~!#7C$!&xRK!t[$!'#a%Q!&xE2!%8@$O!%8@~!%8@Lp+057f@!|%-!%W&'>^Q!%7z~!%7zF!#XnTq!s/&!+262iO2!s71hO2!&L8$>_O3S>`!$lK,a!$lB&a!%+`I=^!#XF/!%V@5!#Y_$3f4!%VK%!$L-;!sR':R!sy/O4!$lZ3:!s62!$m=+O!&KlZ!{hG!&]M'>b!#TgAg04>]!s?7O5S>c!},O!%~l'O8!+0][!$lUD!+0C=!#G3D>4!$n%&aO2S>d!%}E1!t$X>dQ9A!us,Q!$m:L!u#F:ZQ96O3S>e!tw1!t$B!&LIa!'H0$>e!t<J!$mXD!+2tf!$TY,!%Xj9!$r+B!uM%!+/k=!#\s~!#\s%!#\XGJQ4KQ9[!#ZA-!#\/%8!$2$2f!$n2&Q!%3p$!%ln%!&Le%f;O3Q9V!$G[217f7f8!'C^%!&%5$<;Q:HO2Q!&%6$=J!%Dp$KQ:IQ15fDQ16Q9WQ1df9Q:z!$mR@!s+D!#\Zgf!,:Q&!+LZ$2S>g!%AJ%>hQ9_Q7^!$2w%Q2Pfv!+[g$vO1!%5S:Q1Pf2fYf\p+01Kfmp+045p+04_p+04cp+05W!$T;~!$T;LQ15Q>hQ16Q8=!+I~%e!#GW,!%F1&>ieQ>iQ3hfE!$fF5!sT+!$f;&j!$f;5j!$f;5j!&uN:!sw+!$f0,!#r21OO4S>k!$/`~!$/`U!#@6?=qQ>`!#?W'l!#?W&l!%o;O:Rf7!#?],!%+~>7!#?i+!sY-O!%,'F7!#rb%O!$Eh`!&7V%H!#8II!$dL:`O6S>m!#>CZm!#>CB!'W3<!$df?;F!$Dnl!#=S@E!vdP!#`UFL!#a=+=!s}hH!sr$L!#=zJR!#<lB!&DAB!yp%!+EY~!+EY$!&bOX6Q;gf4!$'H%lQ!+Dg,Vf<!$\f29V!#;n+5!#;n-B!#<t$!+Bu~!+Bu+!$7N96Q>g!$th%!$hg-!&a>9p!%J2$fKfSfhp+01Zp+04Dp+04n!#pi'f!,cX&!s+$!${Q~!${QA!#:V-3mO4e!&WYY!#nsH!&X#@!#ns1!0+P%Q3hfF!$|#7!'[N'!#<a&n!#<a5n!#<a5n!${v;!sy,!#<c+fLf=O1Q1VQ!'p3'8=!x~&;wO2S>oO2S>p!sH&>o!tk33mO4f0!sB%f!,oc$Zi3]1X!uc$]!v1C!wX/X!wXM!$HQS!wXEn!wX,G!wX81SQ8<!wW-q!wW6q!wW6q!wW<!sx+!wV-M!wV$!w73!tJ,!w60!#w'$]!ubI!w1~!w1Rq!w1%g04?AS>r!#3[$3O2g04?cS>sQ3gQ3~!s=+S>tO2Q>tQ41Q!sC$g04@FS>!+pC&!+pp'!+pU'!+p9':wQ!+pg2!#Fp'vQ41Q4d!+pF$>wf1Q:x!sT5!x\%Q:xO3S>x!0v_0O!+py'!/Wz$gQ8EQ1VQ>Y!s+$]!s+$^!s+$iQ4KO2S>yO2S>zO2S>{!&<%%VQ=6Q1VQ<!sU$<=!sO&|O2S>}O2S>~!sM'[!s+$!sp&?0O2S?!1;I&<b!s<&!sz$4K!s4&3O2S?4O2S?5!,_Y$>YQ>{f:!s1$]Q>z!$j1$>^Q>yf8!s1$iQ4Kf7g04AVS?6!#\j'8EQ>~Q?5Q8EQ=6Q>}f>Q8EQ<]Q>|fA!s1$=Q4KfCQ!s['Q8EQ?1Q?!s/$=[Q?0f=!s1$!t0$<!sN&!sL$2Q?3!si$bQ4Kf@!sA$Q8E!u>%Q?6!s7$S?7!t\+!xiP>vQ!+ul-!&=F&H!~C$3hf6!$p2$jf6f1O1Q>nf=f2O1Q>>fBf3O1Q<cf8f4O1Q>q!xO?1VQ>j!w?&8O2S?9O2S?:O2S?;!xZ;1VQ>n!sZ&<O2S?=O2S?>O2S??!xe31VQ>>!sR&@O2S?AO2S?BQ!xp+1VQ<c!sG&CO2S?!1Le$VQ>q!s<&EQ!y%%FO2S?GO2S?H!y-+?;f?!y-&?:!xL%>^Q?9!w|%>iQ?8f<!s1$jQ4Kf4!xW+!x5+?Q?H!y6&?>fC!y6&?=fF!y6&?<f!sG$!ui$f3Q!yv1?BQ?GQ!yC&AfB!s1$iQ?@!yv%!ur$f2!yv1DQ?!t'%bQ?CfE!s1$cQ4Kf1!yv/E!yv&!u~$f0!yv%!ye,O4i3^2H!#>u$^i3_2H!#?/$_i3`2H!#?A$`i3a2H!#?S$apB212:!zET>!zE;n10212112[!,&I&!$0F+2!tN$2[Q!#5FWg04B2g04CA!%f7,1WO3S?IO1Q8<O4Q41Q>wQ3~g04DSQ?IO1S?JQ13O2!#5h4Q?J!#5g+!#5d<e!t|Jg04EbQ?I!-Di$?K!sh,S?LeQ?Lg04G4p!1O~-g!1P''t0p,2t1p,2t2p,2s0p,2s1!0n\&!1c8$?M!s6'!1YY&S?Np,2a2p,2a3p,2a4p,2a5p,2a6p,2a7p,2s!sv$3p,2s4p,2s5p,2s6p,2s!sD$8p,2s9p,3s10!s+$!tR$3p,2t4p,2t5p,2t6OOg04H;Q1N!0mi$?OQ2rO2Q42Q2r!0iu&4Hg!w8&PO2S?Q!$jX$2rg04J9S?Rf0g04KDS?SQ?OQ1:Q52O1S?TQ?6g04KgS?UQ?OQ?TO2dO3O2Q?Q!-Q>%rQ?N!st'Q?Rf1Q!sj+2hO1S?VQ?6Q!se&V!se+NO3g04LJS?W!tu+!1Pp$?X!wI$g04LfS?Y!s3$O1!1Yj$!t1%2!t1'^!t%,1^!t%+XO3Q!s|/2tO2S?Z!xL$Q!sw$ra!sw13!u&,1<O1!s|-!s7%!t%+ZO!~?$1VQ4aQ12Q2tQ4;O2O2Q2vg04N>!1Ph+!sK/g04O1Q1O!,tB%!'MO~!'MOC!|n$!#{1S!$Y^=!#T}?=Q4sg04OZS?[Q1UQ<fQ1OO3S?\!#ri&?]O7S?!$Hy+?^!#{fG!02'+4;O2S?_!w8%<A!&]@$!s;%`!#|&32t!'uF~!'uFNi3b2RR!s2$bp+04?O4g04P=Q2tO1!y9~!y9K!#b]6>`!#bR$?!#zz,S?b!#bJ=!#yW+!s6%;;!%G@/?c!#bM55!,-I+!&5sF!&MKa!#^S%!+'l'?d!su`!,Qt%!%%rh=!#v]O!#t9,>U!#]Wb!xr3!&sU'!$A\+5!$Am$3!%`2$3f6O2Q<9!sC+:zO2!%:dA!}P+!#\L:f0!#[k'!&Hy%P!#[s,+01Vp+04@p+04j!#[c'!'4R~!'4RM!#rg%!,N^+:qO!1ds%?eeQ?eQ!'TE~!'TECQ!#8VW!|+-;Y!#7OG!yK$0O2Q;4!#722!x7-4A!#7<~!#7<LQ16Q;!0lp/S?feQ?fg04QM!$FB$!1RU/!1V5/Wp+02<!-gs%1!0S<'Q2nQ3q!-66+e!$Hzf9B!~u'!$Hz:4P!$Hr&!zI$3Q3qO!,m2$!%A1$7vO2Q7r!%@N%7v!%~G$!%?C,7sQ={O!-~j7m!-}S%O3S?gQ!-}S$=}O2S?hO2fiQ8EQ?gQ?hfefd!#Lj$fcO4p+03Gp+03BO>g04Rj!1/e$!|0+?KO3g04T>!vw$!#{$&P!s;$UVp,1mO1Q!#wR~!#wRF!#5p2!#;p7!$8V1=\!%}X/?i!sP&?i!#wZC<sf2Q<t!#vj,<q!'[i-O!$6oZ!$6BCQ!$6#,:WO!$5U\!%%=D!,AL=!#t3D=>Q;>!#t3$!'4k'!suX!,D3$!'\9'!&f7o!'6Kb8Q97Q!#Gj+NQ2j!#B\$j!#?PgF!#@DO!&g;f;{!sH,!w[@X!up$!u]'O!$53~!$53%!-]7C!$4y$>S!#@W-Q;P!#wA&Q16Q:a!&zG$!$4c&9f:O3Q;R!#wX/!,<7'!+Q@$f5!/>a$?k!,iW$!,<M+9!#BI$:O2S?lQ9]!s=&8!$Z$$9!sN%=L!1Vw3!s+P!$4oY2?!#n_$!$4I'!%@B;abp,2pvf2!#wz2f!#CG02p+05c!#x+~!#x+M!#CL$?P!w1$!wf&meQ?!&Qk'P!2:J$?n!s7$!%%T$!1s&IF!1A>$!s$<S?o!t'&!1-/&;sQ1J!#fd%!+Z/$sg04Vn!y@'g04X@!tN7FQ!1p[$!s$-2!t&$!ss1Q2]!sq'Q2]Q1[!sL8g04YQS?q!sQ+?qQ!1D6$!sQ&!sN,ZhS?r!sN,r!sN/!s$'S?sO2S?t!-W;/5!-L5,0O1!sY$!tr'!/AN&?!/AN$1S?vO2S?wO2S?xQ12Q1[!&[#$O2S?yp+05HQ?nQ!%5S~!%5SCQ!#>lL;7Q!$Oy,!%&;A!#SB06!$7D+6!$O$/!#Sk26!%&;8!$7-+:QO4!sj1!#T7d!$}JD!#SbE!&z~'!t<Dz!t<`=WQ97Q;!#<NJ!$Kc-!#:n?i!'%n/S?zO8O8S?{!#:nfQ!y{5<6Q!#9Z$4!#9D'6!,Nk/6f7!s/&Q1df4!&wo%Q<!1r-$[!#TqG!#97I!#T},!#Il,!$uP%!+xY'1]p+04Gp+051p+055!&-8$iO!v,%!${F~!${FG!+}`&Q?xQ15Q?tQ?wQ?yf0Q?tQ1VQ?pQ?s!s7&!s1$!$D_1XO4!#f~~!#f~x!#QG?qQ1UQ?oO2!|@9?z!#V$I?oQ;mO!&=@$[f1!#f<2!+B\'!$cC~!$cCLB!%%9&!,x^+!%%96013a!yE%w!#;#%?v!y4%21Q?uQ1VQ62!#;2+1!#;20!/T?%!sV%IQ21f3!1=E%!sY,4!sY1!/Sg+!sE%5!sx2l!sv'!sE%7!sE180O2!1=X79p+05I!1=X49Q!1?0'9!ti'!s5+!1?,$f!1=X%!tb$2!-hu%!1Hy'!#Xr'!-j7&!-h-'5o!u@'9xQ9y!u+%9zQ9{Q!-`P~!-`Pf!&lY3>_!#UT'|!#UT&|!$N0I;:!,p|/2Q=:!&lC-yf8Q!,pSH!'7xD!s=:!-[dWV!&yV;!$LTU!$dg<<u!$Lnl;!-Y9~!-Y96?{!#R+}!&3nRPQ!$_`$!$JC-!$_N1;RQ<mQ:fQ!#Q>&f9Q1df7!#>u&9!~@%[f9!#Q@~!#Q@3!&MBTQ2OfT!$^i'!'{#%~p+020p+032p!-Ti0fL!-Tf$!&m/~!&m/K!#9q$i3c2B!#9W$c!%<2A!%:^$_!s+$`!$A^@3!-+m$\!sLH1!sL7!%jx,af!,@@-0!,@`2!sF'0!sF6Q?yg04\!2XL%!%2R%+04b!#B,2Q!#B,~!#B,D!%%I450!&lY~!&lYM5Q!165%4]ZS?}!1su'AQ1OQ:rO2g04^ZS?~Q:qO1O4!1>7&g04_:S@0!2DT+SQ7SO4S@1Q!/t4$!sB/!$Ib$!}r%S@2!sB/!%7h'@3O2S@4!t^%Q!tY,?MQ?~Q:t!tL+S@5p+03LQ@1Q@4Q1VQ@2Q@3Q@5f0!s1%g04`A!t,/f0Q>XO5i3d3WR!%E%$d!z[$!$J/cQ@5g04a]!t<%!%o[34junkp,3OUTQ!%Z3~!%Z3CQ>[Q!%4s7_!zG~!zGO6!xg4!$;3%!&3X&?~!%4{,!xz'g04c8Q3^Q3_Q3q!s]$!2P<?!2Pi$p+03HO=g04dV!yz%I!sL$!sv$ehS@6!x=%!'I#$3inbp+05RO4g04gAS@7!z|+!sH,O4Q!s]%Q1eQ1h!#tC$4Q!sR+!s=%!si$hM!u$%p!2Ox2!sv%Q1Z!%@G63mp,3CURp+05F!u3$idQ2B!sk-!sc<,!/C6%!tD$O;g04k8!tb$5;!1wa'p+02o!tm$lP!u%'5;Q8j!1x<+5Q8EQ1!1s:$2Q<?Q2zO2S@!2Ht$VQ!2tX2!sD%9O2S@:Q!1tf$!1tX$!1tJ%SO2S@;O2S@<O2S@=O2S@>O2p+05UQ8EQ@8Q@>Q!&TtM!|+/!|P;!#Rg~!#RgG<EQ4s!#q\/1aO1O3S@?!#\43!$;=C!sn1@O1!'^2'S@!,8MH2!%Kc$!#fC$cO!'q;%!x%%!,8\4p+05j!$&d~!$&dM8EQ@:Q@=!zS$yQ@9Q!&[7~!&[7C!#6_;e!%IN~!%INN!|W~!|WD!%IN[!#}::n!|+G!|a+S@BO7S@!%0Z+!|+E!s+$!#x3'Vf1!'^Z%cO2O2S@DQ@!%JF5f0Q1y!xm~!xm]!$V=$5IQ@<!s/$GQ5H!|?~!|?O5H!24Q'p+036!|>~!|>z!$2b|!|>n?]!#eE-]!{fIS@E!{i/?_O2Q?`!{_5S@Ff0!yl$!x8~!x8Z!{a&LQ@;!s/$JQ5K!{a~!{aPK!2<Y'p+032!{a~!{a~!{aqQ@EQ!yd%J!v;~!v;\!yd&OQ5S!s/$MQ5N!yd~!ydPN!2Bd'p+02n!yd~!yd~!yd{M!v;~!v;\!yd&QQ5R!vFs!v:-!vR/!#9g~!#9g-!#B|=g04mXQ1UQ@?!#x]$!$$x+@GQ4n!#:F,@G!#C-QQ16Q5Pf0!%pz+5P!#xt2!#C2'5R!#R]/j!|?~!|?~!|?C!xw~!xw/!#H+-B!#?DJH!t=&@D!+CD%c!wq7S@If0!|4$!wt~!wtZO!s$0!z@$!#Xp%g04n;S@J!,h\,Q2zO2Q@>O2O!3@3%!3;q'4oSQ3MO1S@K!#}N%2Q!sb$Q@KO2S@L!sb%1!-YO+g050l!sZ&M!$%H$@M!sL$!sN1Q56g052I!sQ&NO1S@O!sV&O!$mr&!sV08Q!sL%P!sL&P!sL8>!sL&Q!sL&Q!sL/6Q5PQ5<!sI&R!sI&R!#MV%!s$/eg053a!tk&SeQ@S!2]|%5!$~N$6Q!08/%!2]w+!~6$!s4'Q1:Q1IO1S@TO2S@UO2S@Vp+02i!sk$!'V2,!zq$5@!3;C%1O2S@WO!2^c@1!3Ml3@Vf0!sv83O2!ssB4!ss4>r!u=+g055BS@XO2Q>s!$$~&!uY'@XO3S@YQ3~!s:02S@ZO2Q@Z!%2m%@Y!th/41!s1'f1Q47!s6-!sn/g056[S@[g0583S@\O!v6$]!uK%!1}^%!35Z+!$Cr,!s5+;=O1S@^!$E58O2S@_!tI:Q!tD$9OS@!'Q2$@a!tD4!36~4!s%'!tD%b!tD=c!tD@:lS@d!sO%e!tD1!uS1!tA/!uZ?f!t<@<DS@g!sO%h!t<-!vl/!3<A7@O1S@i!tD=j!tD@=cS@k!sO%l!tD1!vu/!tS1!t<?m!t<@?@S@n!sO%o!uZ7;!uf4;Q@bO1S@pO1S@q!tB9r!tB@@\S@s!sO%t!yR@!t<%!t2:u!t2=Q8xQ1GO1O1S@vO2S@w!vg7!s%4@p!t86!t:$x!t:-g05B8g05BVS@yQ?T!#57,S@zQ@y!tX-TO2S@{O2S@|!tP%g05C3!2lb,O2S@}Q!3Jk%!%-L0S@~!s72A0!s701SA1!s732!s733!s734!s735!s736!s737!s71!#68%9O2SA8O3Q@Vi3e2ZMpB113ef1!#5#27QA8O3g05DESA9Q1UQ@XQ!#C}'!#8u%f0O2Q16f0!vS%A:O!'%&$aSA;Q8E!#9G-@XO2SA<Q16Q@X!sU&=Q25g05DcSA>g05EISA?g05EoSA@O3Q8JQA>QA?!s+$>p-0f0Q4K!-CS$n0112b0003!uZ%!tE$`Q?6QA@f0O6!sL$nQ:4f0O2SAApB!&@5'eQA<dQ25Q!tC$FUSABQ!t>/B!t>/:4!tA%!t>G!t41SACQA=dO4!yO+!%G,'Zi3f2E!-k%$f!$Rl$lQ@YO1!#:C-Q@[Q!#8q$!#:C6!sB&3SADQ@]O2Q@]!#:7%AD!#:7;@_Q!y>3!y,&=O2SAE!y,$!y#+!so1@_Q!sG$!xz&!tN%Q!xU5!u''SAF!xZ$!sO&!x_%GQACQAFd!s,$G!v:;g3Ek!$,f$g!v;'AD!v;6`!v;>`!v;%HQ@aO2Q@a!v;'H!v;=cQ!|d3!v;&AO2SAI!v;2!so0@cQ!sG$!v;,`!v;;!#<m$AJ!v;'`!v;+K!v4$J!v;%K!v;;h3Ek!&t[$h!v;+H!v;6d!v;>d!v;%LQ@eO2Q@e!v;'L!v;=fQ!#422!v;&EO2SAM!v;2!so0@fQ!sG$!v;,d!v;;!#>d$AN!v;'d!v;+O!v4$N!v;%O!v;;i3Ek!%OX$i!v;+L!v;6g!v;>g!v;%PQ@hO2Q@h!v;'P!v;=jQ!#7X2!v;&IO2SAQ!v;2!so0@jQ!sG$!v;,g!v;;!#@c$AR!v;'g!v;+S!v4$R!v;%S!v;;j3Ek!'<M$j!v;+P!v;6k!v;>k!v;%TQ@lO2Q@l!v;'T!v;=mQ!#:~2!v;&MO2SAU!v;2!so0@mQ!sG$!v;,k!v;;!#BZ$AV!v;'k!v;+W!v4$V!v;%W!v;;k3Ek!&Pv$k!v;+T!v;6n!v;>n!v;%XQ@oO2Q@o!v;'X!v;=rQ!#>L2!v;&QO2SAY!v;2!so0@rQ!sG$!v;,n!v;;!#DY$AZ!v;'n!v;+[!v4$Z!v;%[!v;;l3Ek!//:$l!v;+X!v;6s!v;>s!v;%\Q@tO2Q@!%YL&A\!v;=uQ!#Ar2!v;&UO2SA]!v;2!so0@uQ!sG$!v;,s!v;;!#FR$A^!v;'s!v;+_!v4$^!v;%_!v;;m3Ek!'+f$m!v;+\!v;3v!v69vO3SA`Q@wO2Q@w!v1'`!v1=xQ!#E62!v1&YO2SAa!v12!so0@xQ!sG$!v1&v!v+6vO2SAb!v#$v!uz&c!us$b!uz%c!uz;n3Ek!&Z+$n!uz+`O1Q@|Q41Q!3W;'@|f0O3SAdQ41QAd!u]=!#H'9!ub&]O2SAe!ub-i3o2EL!s2$o!3Ue'@|!2Y7'!uy+}!sh&\O2SAfO3g05G;Q@zQ@{f!'Hh+41Q@z!$@M$Ag!s7'{!s7&h!#Yk$AgQAh!#WG$!s1%1!$N4$!sg+y!$?n$!$Bb%6!&]k$!$B4%Ai!-+h$0!%2p$!sU%!3Vf,A!%km&Aj!%<9$!$Nn'g05G^!s`%!3Vc8!wX$!0Ya$9SA!$gg&A!$N+$!3V\%SAlf0!#Lr-f!/~~%!#M,/QAkQ!sO$!zm,Tf3O3Q@!u`%!$6ip!%@j$!$bX$@T!,;7+A!%}5D!$cQET!#ir1!$W`B!szF!0op'!t#1Am!&>X%!$7uCA:!w9%!#jZ$!#Ml/2!#Ml$2!v$%2!$ST4!w\-f1f3!#et&i3p2L!#d`$!#et$:i3q2L!#dx$q!#Kc+3!/]m$q!%jZ@3!3:q$!$HQ$o!|d-B!|d1!}a&QAfO3SAn!'PG%!sA0!s6'!s-$!#Mo,!';c-!z~-`SAoQ?6QAe!#O1,@Vf0!$:m%!u;%eQAn!~a+!%]l$o!3Jz2!-lz$3!#i$$1!~j0~Q!#6-/e!#4m+!%^UG!sq-A0Q!#:+/e!#8\+!sqT1Q!#>4/!sq%l!sqX2Q!#B</!sq%k!sqX3Q!#FD/!sq%j!sqX4Q!#JL/!sq%i!sqX5Q!#NT/!sq%h!sqX6Q!#R\/!sq%g!sqX!#Y/$!sq2f!sqW!#ie'5O2!sx/!3~v$!}Q+e!$RvGP!$\A6!$Zy$Q@VQ<K!3S\+Q1Vg05H>SApQ3dO1SAq!s9%IWSAr!sK,Q!1Mg2!+:6$!sR%K!4'$$O1g05LL!s2&O2O2SAsO2SAtO2SAu!#;-&u!tL,!#;/'M!2pE&p+03NO4!sL$VQAqQAt!-oT$!s1%!%z}%!3jN+UQ25Q3HQ!3vd%f0O2!$PA%!v$$ag05OH!sT+3p+03T!$R2$3HQ3!2t{%3Q8J!s6%Q3HQAp!#3R$012^f2!s}'6QA!2n'&p,2SQQ!3,G'6Kg05PnSAv!t6'A!'`F-AwQ!2fh&!s1%15Q28Q!4?{+!1Js$5WQ28f3!sJ$tQ6KQ3EQ!2fM'0O6Q!2f0/!2e4&1O6Q!2do/!2cV&2O6Q!2c9/!2aV&3O6Q!2a9/!2_/&4O6Q!2^j-!2\C'5O6Q!2[~-!2Y5'6O6Q!2Xp-!2U]'7O6Q!2U@3!2Q+'8O6Q!2Pb-!2L^'9O6Q!2LA-!2Gs':O6Q!2GV-!2Bf';O6Q!2BI-!2=7'<O6Q!2<r-!27>'=O6Q!26y-!20{'>O6Q!20^-!2&>'?O6Q!2%y-!1{7'@O6Q!1zr-!1sf'AO6Q!1sI-!1ks'BO6Q!1kV-!1c^'CO6Q!1cA-!1[I'DO6Q!1[+c!#I}%!3&;,1!,Ei+27!|9'f[!1\V+fDO6i3r4_H1!'R:$ri3s4_H1!#Ip$si3t4_H1!#Lz$ti3u4_H1!#PE$ui3v4_H1!#Sh$vi3w4_H1!#W3$wi3x4_H!0H$%xi3y4_H!0HE%yi3z4_H!0Hb%zi3{3_H!'T;${i3|3_H!tX%|i3}3_H!tW%}i3~3_H!tV%~i403_H!tU$40i413_H!tT$41i423_H!tS$4!#i,$V!s+$X!s+$Y!s+$Zi433EMD!sK$3f!/,<5!s0~!s0~!s0'i443EC2pB214!4KL%!1b7-7O3SAxQ8E!#5?+Q1VQ@SQ1VQAx!$$2+!#~u+!$#l$Ay!#~w$Ay!#FB%SAz!$$]'!4PF7Q1:!4M{$A{!sV%|O2SA}O2SA~O2SB0!&+W$@SQA~f@!ta$xQA}f0!s1$zQA|f?!$ma2j!%0h~!%0hz!%ph[!#MV'!v`$!$};%7SB1!#L\'B1!#K_BSB!1OW'W!#r7$!wU%Q!%pZ%6f1!s8&!#KU-SB3f0!x7'p+063!$\f~!$\fL!$2H-!{#,B0!&,S$3QQ3XQ3FQ3Og05RIg05Sfp,2FR!4><$2SB4fW!$hB-!4Bx,Q1PQ2t!$g{&!'eI%!$z&'3^Q3_fVfUfTfSfRp+04jfQ!z]3mO4SB!%-v~!%-v\!%-N$aQ?bO3SB6Q!&UTB?c!%q~/B7!%r@':Q!s@18!'TM1!%r3H!s=:!%\8D!/,`<<!&S~>!%[1n!-6@b>!%X?/!t^Dt!t^O!#3YD!%Y`3SB9!%-Wa!%-EH<7Q<mQ>8Q!%XM$4!%sV+f6!%X#N!%,SB!%,A/SB:!%,D5!%WR+!%$C$1Gp+028p+03:p!0Zl/D!'V'~!'V'LfPfOfNp+05nfMp+02`fLp+04HfKfJfIfXfop+05ZQ!#4,:!#4#-!#49%!#;gy!s%-!%~xG4Q!%~c%!#3IR!%~VbQ!}=P!%;P@!0Nm$Q!~1Ku!}gI:\!$sm22W!$sm,!}u';!%~Bof4!}C$Q16Q=b!&py$6Q12Q:e!4=[3!}OMSB<!%P&'!}0&!+DF3!}9'!}4$64!}4%!-S>~!-S>K!$wP$!#>T&@MO2!v%$SB=eQ!#>-q!$P>PQ@HQ@I!$o_469!$ST~!$STM!$M,$1cO2SB>ep+05hfHQ<K!1}\%:o!1}y%:o!1~f%:o!1~x$p+03b!&Bd&fGQ1hfFg05UDSB?fEfD!v<0!%|\C!#m'V!-dB,3^O2SB@!~<'!s^@B@!}j$!&:]&!'GQ>!%MB&3^!$N`$3^!$O'%!%}m&i456__sat!s6$45i46!s6%!w1$46SBA!u~~!u~6_O2SBB!u~IB!u~U_!u~&_!u~2!ut%!uj'C!3g\%dQ!4f&$ei474HASKpB01!0Nx$24Q8EQ3VQ3WQ!4f&'3TQ:nQ!4e<$Q8JQ3D!4f/,O2SBD!4f4%2!#J:2O5QB!$;B/!4fj/!4P+$LQ!/nX%BE!#Yb%_f0Q6L!4g;-6LQ3HQ3!#KB$g05Vig05XMQ3MO1Q@gO2O4!#pp&O4SBFg05Z2!t`8!+@`31oO4!$v1~!$v1c!'IJ$!/0pA?!%'L76;!$\\~!$\\M!3>I%!xt8QBFO3Q@W!#h6$!sI+!#vI&oQ?6QBE!$DH42147!$GK$!zy&!']c$!%Iy%fVO4O4i485SAFES!sU$8i493SYT!s3$9i4:3SYi!sg$:f0O1!#hC-!#[-829!#i:'}O2SBGO2f7!#Z&%BG!&Yt$!sJ/g05[L!sz%!#jG%f3!$jZ$!#ZE$>!zJ3i!#ZE~!#ZEDB2Q!#Wf22!#Wf~!#WfTg05\e!#3l33!#Wk4^8QB4p+066QB4O1g05_O!s0'`n!s0$SBHp+065!s3$!#Ap'3!ul$p!1#v&0fV!#XF]!#XD%fQp+04ifP!x^3lO4SBI!#XF~!#XFZ!#X89!#KB&!%v3&B8!#X,'!sA'5!',o'!#Wx`!'CaD!#WxY!'BOi!-E//0!$0v+BJ!#bD+!#UvoSBKQ!#TCHFp+027p+039p+05Cp+05Gp+06C!#TC~!#TCMOfNfMp+05mfLp+02_fKp+04GfJfIfHfWfnp+05YQ!|&;!#TC~!#TCR:Qf2QB7!{UL!y6/!#Q7[SBLQ!#P$I7!xq'!#51$C!#P$~!#P$MB=eQ!#5Qq!#Oii8!#Oi~!#OiM!#O^%gfG!#O^Ja!#O^'FQ1hfEQB?!2:y%4d!zG%1hQ1h!0/A%2Q@LQA{!$u;%M!$gC,A!$fx&!&ic$!sc,O2O3SBMfDfCQBAQBCf2Q<KQ!$/1+AsQ:og05bV!$/V$BNQ!%Vw$_!te$1f0Oo!#KD&p!#K<Bg05d2!#=]%8QB4O1Q!#=I$7!#=I'6p+065!#=S+f3fX!#=F]W!#nh&p+04kfR!#=F2nO4SB!/O,~!/O,C!#8RKHp+029p+03;p+05Ep+05Ip+06E!#8R~!#8RMQfPfOp+05ofNp+02afMp+04IfLfKfJfYfpp+05[Q!w6;!#8R~!#8R+!#6fL9!w,'!zN%E!#6f~!#6fRO!#6f~!#6fZ:!#6f~!#6fTifI!#6fJc!#6f'HQ1hfGQB?QBMfFfE!#5l%4!#5l5Q!#5b'a!sa$2!#5d&U!#5d2!#R#%i4;5ASKWB!sA$;fU!#R0$<4SAFEpB214<i4=3LX!#Qz$=f0!05:?Zi4>3EC1!sS$>!$@R&!05I'!$@x'i4?3SQ!#^g$?i4@2U!#S7$@!vk$!tp%Z!sk$!10/?!$/z$A2MR!sd$Ai4B2Z!#]#$Bi4C3ZD!s}%Ci4D3ZS!s@%Di4E4HPAD!s4$Ei4F3HL!s3%Fi4G2I!ss%Gi4H4SOK!yJ$4Hi4I4SOK!xn$4Ii4J4SOKf!s4$Ji4K4INP!#a>$Ki4L6STRM47!s6$Li4M2I!tI%Mi4N3BOK!s3$Ni4O4HTOP!s4$Oi4P3H!u3&Pi4Q3RAk!s3$Qi4R2G!vJ%Ri4S2G!$2_$Si4T3G1!s?%Ti4U3G1!tQ%Ui4V2R!s2%Vi4W3APX!s3$Wi4X3ASW!s3$Xi4Y3AZ!s3%Yi4Z3AF!s3%Zi4[3AF!#Ww$[i4\3AFI!s3$\i4]3AFO!s3$]i4^3AFZ!s3$^i4_3AO!sg%_i4`3AO!sg%`i4a3A!+i#$4ai4b3AZ!sg%bi4c3AI!sZ%ci4d3AI!sZ%di4e3AZ!sZ%ei4f2NB!s2$fi4g3AZ!sL%gi4h3AP!#Z>$hi4i3AP!z9%i!$Ge1!yL6j4INI'!sn$ji4k3IMG!s3$ki4l3WIN!s3$li4m3FB!t=%!&'\$Yi4n3RS!$:4$n!t6?0!t6$o3RS!$:T$o!sSC!{]%!syEp3RS!u^%p!u^CpB0138i4q3ENS!sY$qi4r2E!s2%r!|k?!t:%s3LB!sS%s!sSEt4blk!sT%t!sT7!&$&+!&<c,!st9Zi4u2WP!sr$u!#3O<!vW,36!vWEv3S!#5U$4v!sSEw2SI!sR$wi4x2S!s>$4x!s^C!tyCi4y2S8!sr$y!zcEz4ES!&,;$4z!u[$s!s+$t!s+$u!s+$v!s+$!1=x$!235$!/fc$!$B<$!s\%{!s+$|!s+$}!s+$~!sz$!t$%!ya%!$B2;f!$AK~!$AKe!s0U!uN%i4{3EC!uy%{!w}=i4|3SQ!#6K$|i4}2HL!s2$}i4~4HLB!s@%~i503HLBpB2150i513Z!$H7$51i523Z!$H6$52!|RD533Z!$HU$53!sSE43Z!$Ht$54!{7D553Z!$I;$55!sSE63Z!$IZ$5!|fE573Z!$Iy$57!sSE83Z!$J@$58!|;D592Z9!sR$9!sRE:2Z!|g$5:!tSE;2Z!we%;!sRE<2Z!x+%<!sRE=2Z!x'%!1KwCi5>2Z!x&%>!sRE?2Z!x%%?!u~E@2Z!x$%@!sREA2Z!x#%A!tR?2!sR$B4CART!{H$Bi5C3H0!s3%Ci5D3IVT!sn$Di5E2AP!s2$E!{#EF2WR!sR$F!sREG2BK!sR$G!sREH3RG!t_%H!sSC!s+$X!sLH!1PHe!sL+!|eFI2ZS!u:$I!x7?!wc%J3OUI!sS$Ji5K3O!+RY$5K!xEEL4ATLO!x8$Li5M3ID!tC%Mi5N3CFG!s3$N!w9EO3AN!yb%O!sSEP3AN!tp%P!u~EQ3SCH!sS$Q!sSER3FRM!sS$R!sSES3RAE!sS$S!sSET2T!{>%T!sREU4SP!#8B%U!sTEV2AB!sR$V!sREW4SP!sT&W!sTEX4LOS!u+%!1XkCi5Y3ATL!sS$!{PDi5Z2S!|p%!#F0D5[2M!z[%[!sRE\3AUX!sS$\!sSE]3ER!#3G$]!sSE^3AEF!sS$^!sSE_3LB!t$%_!sSE`2H!w'%`!sR?!|~%a2B!v&%ai5b2E!sj$5bi5c4MSGC!s4$cpB014=i5d3O!xZ&di5e3ODJ!s3$ei5f3FL!tm%fi5g4OUT!s4%gi5h3OP!x4%hi5i4OC!#75%ii5j4IN!sj&ji5k3IN!s\%ki5l3IN!tf%li5m3PAD!s3$mi5n2N!#:F$ni5o4INB!t`%oi5p3IN!s3%pi5q4PV!t{&qi5r3PV!t&%ri5s3PV!t&%si5t3PV!uk%ti5u3URO!s3$ui5v4CARi!s4$vi5w5POST!v/%wi5x3RC!s3%xi5y4PAD!s4%yi5z6ENTRY!s6%zi5{8DISPAT!#3;%{i5|4CRC!}E%|i5}5LOOP!s5%}o").
Qed.

    (** the R case's L1 (the statement infl_R composes) *)
    Lemma infl_L1_R :
      (forall fx' : OP.FPState, @InflCtx6p.loop_stmt fx') ->
      (forall fx' : OP.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      forall (ans : option (Prog.blk * (Z -> Z))),
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_JR ans.
    Proof.
      intros LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ans CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK.
      exact (proj1 (infl_L1 LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR
                      PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI) ans HASK).
    Qed.

    (** the W case's L1 (       's infl_G_core takes both conjuncts): J6U's run of the twin to the zalloc call, and
        the apartness. inflate_stmtP's premises as infl_L1_R's, the twin's ask in place of its no-ask *)
    Lemma infl_L1_W :
      (forall fx' : OP.FPState, @InflCtx6p.loop_stmt fx') ->
      (forall fx' : OP.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      LXS4 ist ->
      rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some sz ->
      infl_JW sz /\ infl_APX.
    Proof.
      intros LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ans sz CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK.
      destruct (infl_L1 LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR
                  PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB (or_intror LXi) MSGC E0 BI) as (_ & LW & APX).
      exact (conj (LW ASKWB ans sz HASK) APX).
    Qed.

    (** THE R CASE from inflate_stmtP's premises (a SYNC entry included): L1 feeds infl_R_core. Still named: J6U's model
        statements (FFOKc .. POSTC, as ICall6 takes them), SEQ_INFL16, LXS4 of ist unless SYNC, FP1 (the msg cell and the
        result's msg in the table),
        fit 6, fit 7, and the model result's ranges / consumed / byte output *)
    Lemma infl_R :
      (forall fx' : OP.FPState, @InflCtx6p.loop_stmt fx') ->
      (forall fx' : OP.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      (forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
         InflateIeq.SEQ s1 s2 ->
         snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
         /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
         /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
            = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl))))) ->
      forall (ans : option (Prog.blk * (Z -> Z))),
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_goal.
    Proof.
      intros LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC SEQ16 ans CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI MR HASK.
      exact (infl_R_core ans SEQ16 CARi HASK
               (infl_L1_R LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ans CARi URO PV0 PVI PVR
                  PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK)
               MR INBB N4 PVI PV0 PVR PVAB OPL OUTR OCAP
               (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB).
    Qed.
  End RPost.
  End Case.
End ZiInfl.
