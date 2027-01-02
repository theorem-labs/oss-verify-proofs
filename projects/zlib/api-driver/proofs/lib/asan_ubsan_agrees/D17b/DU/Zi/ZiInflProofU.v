(*        (Part D, the inflate DU lift,           ;           item 3 /       ): ZI_INFLATE, the proof of
   ZiStmt2DU.inflate_stmtU on pc-inflate's concrete srep_inf (ZiRepU), header-less first (hp = 0; E13's remainder,
             , widens it), by case on J6U's ask, as ZiSetdictUProof does for inflateSetDictionary:
   - R: no window request: ZiInflHmU.hm_noask (zliftD's log stays []), the machine run ICall6.inflate_fl_R, the post by
     ZiInflLiftU.du_srep_exit;
   - W (a window request): the hook call between ICall6.inflate_fl_W and ICall6B.inflate_fl_inb / ICallN6.inflate_fl_denied.
   The model facts J6U's call layer takes (FFOKc .. ASKWB), the SEQ congruence on ivar_16 (SEQ_INFL16,                     )
   and the msg table (FP1) are section hypotheses until their owners land them.
   This file: the section and the goal; the cases follow. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.   (* implM_getD' / _prefix' / _ret_then / _modify_ret' *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import BridgeKit RegsFull.   (* evt_of_msteps_mkR, rfull_mkR *)
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICall6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflWb0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICallS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePadOk.   (*        PAD_OBLIV: the zero pad *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflProofU () := KReplay.lz_vm "#&0@C:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b3J6U:InflA_LenF9ffok_stmt!s}p;fast!t#';!t#c9!t#%Cl3?!s0&odelens7<cl_pinv!t7t@!t71109cb_c!t5sS>!vQ+lensS>ll1_step!t8~!t8%9ll2!t3&9!t3Z3J6U8InflInvCAdispatch_ok!s~f!u-$CallC;entry!syp9pad!swp8rc!svp:postc!}La8ZlibSpec6zmodel=InflateCarDef3CAR!yta2DU3Tr28ArmStmtP=prelro_cells0C56Stdlib6ZArith6BinInt1Z2ltK47Corelib7Numbers7BinNums1Z01I!sD+4Init5Logic2or0!sz?e!sB<3addC<!u_f2Sp8ZiStmtDU;ZSTRM_SIZE'!uD@2!sD=8positive!sKI3!sKG1!#7j`2DU=RMalloc_iface=rclient_rangeC45stdpp9bitvector;definitions;bv_unsigned!v2>N02!|3]Lib3Mem8bytes_at!ued5DUImg5psegs!te\4Spec5Stdio8to_!tk$!{+,5Lists7ListDef6Forall00I!yM?0!{k83and00!tua6Prelim7zlength!|E=pow!sC=subK!tp19Datatypes4list!{:/!sF81C!uX8not!#4Dg7LibRepP7fp_strm!s{tblks!s{p4bmap!xJ\7Dsl!xM$DState8d_block!{:]6!~e%8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj!{o^!vK'7LibInvD8inf!x?%!zr;3app!vic<!s,%B!w^$5!we$!#=rk6ZIface:Z_NO_FLUSH!t%s7Z_TREES!#=48eq00!t@l<!#@7%!{0$7is_mode!t+y4SYNC!#Lfd7FlInf6u4LXS4!#:|_4Step8rw!#A|$I!sq_5Cells4cell00K!spk1!#>C@7Z_to_bv!vrm7FL_MSGA!{7s6zs_msg!{6:x!#=7?N00C4!#;b%!#=u$4List2InI!#3H:6option00K!sHC1!#3oo8blk_addr!s|usize!#H$j9!#H$$2DU;zi_hook_pre!#FLq5RHEAP!#>Iplbl_rel!#:&c5VmRep9aef!~Y%!#FXi:PAEF_BLOCK!sxj8!sx$EXT!svd:!wc&Rep6RERRNO!#4Tk2!tkd;!tk&Tree8rauxv_ok!#L#c7mem_inv!so`5Frame3st!t^a8RunConst4ATOP!#S%s:ZI_STACK_U!#Jf;6moduloI!#9I?2bv!#?C]!z'64RATP!vY`2FP4frm0!#H}j9d_sched32!sxn!#5O$n!#7Ht9ZI2_TICKS!t|k5d_cfg!#IFdArm!s|$ids_ok!#<z;4prod!#F/m4Prog3blk!#J^<sndI!#F@w=i!s3%_state00I!#A]q4ZRet!#ISnHarnessFacts9!u3'p!#J[zvar_16K!v3r5ZCall01!#CRC2C>!}4b2Zi<ZiInfl!sd$U6!s3%4Case5RPost7infl_JR!#5$\J6U7InflWb0:askwb!#hG$!u1~!u11W!t9~!t9'8!t9$APX!#;zh7ATOP_lo!#D{c2Zi6ZiRepU;srep_inf_at!#7[j5ZRepU8z!t%$hz!s}rgzh!#Jy$!}szs_head!#PYd3IS6;is6_scalars!#E=\J6S8ISLayout7is_ptrs!#k;]!uv@9iset!uxn:is6_array!#aL\2E16MemRel5!#Kle3D6U6Segs6u8s6u_segs!#6Q;3na!#g|>!sE$1!#U{r7arr_len!xP|_window!u-xget!#4Mm:isk!#re$s!s|n=isk!#hy%!#4NnHookU8HOOK_HDR!t~n6isk_wr!sxn9isk_apar!wso7isk_inv!#qx<eqb!#GF<bool!#]@3!#fi+!#A-<!s`%1!#OW<eqb_eq!sfB2!#_C'9micromega9SatDivModCZ_mod_nonneg!s,&!t?<>pow_pos!sN&!#`|74True!$#D=:pow!sf+!tg4:ZM!s1';!s_%!x%$!#wi3!#uW20K!sr56VarMap1t01I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF3!sJF4K!ulL!te77EnvRing5PExpr!sI8!st13Op205K!v?A1!v~<8B!t\&C!yo@CZ!sT$Checker_sound!sXA=!sX0C!yc<4find!#4#f:!#H@$CarU7CAR_SEQ!#:sr;zs_total_in!t&s<!t&+out!t'wdata_type!t's8zs_adler!#ISp5zmsg!#`H<3opp!#_zc>!#kd/PGRHEAP!#>L$!#?P$_proof!#py69in_or_app!#:D8or!#:D3!s@,2!#lqpbmap_In!v,d!#nk0<r!v#-!yKl:!#EV%Ieq3SEQ!#]&x7codeptr!#uC=!#_i$1!#PH|last!t+}wra!#]Iy;is_havedic!u6z8is_flags!v=}dmax!u3}total!t,}wbits!t,~size!t,~hav!t,~wnex!zVz=!#Rl'_blk!z[}hold!t+}!yS}:is_lenc!$4{{;is_dist!t0}7is_!yW}7is_san!u2~back!wB}self!{ap!#>',:live_che!u7{8is!t,r!u4-;!u4$!$K8%!t-v9hlen_li!#68z9!}q%!u4z!v<%offset!u6}!t-r!u6-8!u6$wa!#66y6is!t'p!|d4extra!|d}!t,q!u4-<!|d'!#:R~s!t/t!u8-=!u8$dist!u9}!#;\&!u:{!{d%dyn!yX}n!#=h~s_n!#p/{!u3$di!#O0~!#GU|7!{b%!#M}}wor!#=d~ode!u3{LENLENS!t+zorder_!#79zCODE!u3p!#C,4!w@p!#[9-WDW!$df77f_equal!#t1nIS_SIZE!$e~8iff!#c6p;grant_at!$-es<o!t%-!#uj9x!#bL93and!$T?]!$bG24o!$>c4!t7%6eq_indK!#m'?!#tN/2!#oBC5Psatz06!sOK2!tLN1!s{K4!#q\=3Po!$<3/!$oo53!#vd?!sDA2!#s#D2!#s#H3!spE3!spI!$z|85False00!y189!sC$_ind!sE85proj!$RNa!$_V%Gen6u6FL_FRA!#sy5;ZifyClasses7rew_iff!#mw;4of_N!skB5mkrel!#5#8iff_sym!t-34Znat3N2Z7inj!tO7!sG+9i!#~s&!#ymE7!sJF6!xsE4!wMm8FL_RO_LO!sym:FL_IMG_TOPC!$q9Z<ExSmall!$G,$!$-u$!wH75Nat!wJ/!$M0;6!$y~A6of_na!$0&g;!#{%$LiftU;!u1$_of_pt!|e=!$//?_dec!~+26Specif7sum!$0Q$!{g+!sf&:!s,%_dec;Z_le_gt_dec!%-W<gt!#3^H6!v?g!$Gi/5hideP!w>s@du_!%,&&frame!}/F!wL=8eqb_sp!wN4!yu,7reflect00!{Yi9all!$7T$!#>n7!$3Q$1!}jm4ip_pK!sul5i!$F0a!to8w!sum7i!%$Fa!$dO,mkRC4ELinuxProcessSemantics5Riscv7Prelude5bvmap!u;o!%,K%!$Py_PropExec4getrK!$dQC!$w?A4BvWf!#EQ;sy!t{a6MStateC!$xL%_!%7q,!teAD!sP-_in!%8vF:bv_modulus!#=$D7!xDm5ra_ok!#5gr<du!$F~&ok!t{m9!sz,!u#r7du_rod6!tze8InflRod6:rod6_clear!s|a!$lV05RLIBC!sxo4RCTX!swo:RSSP_GUARD!s}o8RGOT_SSP!zlwsok!#=Q$!#6[:?!s<2>Riscv!sE+8store_ok!#B;<to_nat!$vlc5wr_!#Diudu_!u9+!t&r:!v~&ou!u,t=du_fl_irep!%Fwc!%0n2IRE!z%t8du_holds!#Kri!sr%!tsr6du_izs!#7^mizs!%+/%!#7^rzil_rw4!$a2e4cell!#<jD!#8q\!#d12!$]l&z!#|sq!$Gi'c_inp!$Iovc_avai!$Jtw7zc!#E<$!s~k>!#h7&nvCall8zcall!#?|^!w5;MSG_NULL!v0tMSG_ERR!s~s;Z_NEED_DICT!y9tZ_STREAM_END!v/tZ_ERRNO!s~s>!u',RROR!v2vDATA!t'y;Z_MEM!t&|BUF!t&&!#W9:4andb!$S_<leb!#ofp9zlit!$wN$!#Oe68!#n8$_r!#Y:;:comparis!%EU?!sL/1!sLH3!sLH2!vg<9andb_prop!#Dx<leb_l!#~_l;!#5y,3UIc!t#wW3WC!#5ql!%k|04WLOW!t&{LXSw!#:'sCarrier7CAR_!w7o!t-2=!$|['_et!$6lw6icoreq!t%\!#DY+ICallS6A!%5S&fl_R_syncK!#3>b!#g&22OP7FPState!$ZJuPadOk>pad!%ih$_zero!t3t!u3$=zret_of_ical!$V9y>!t&$_of_z!t3`!xV4>!%;''!xS$!#M~sLXS4!$ku_!#Oy38FL_ISAFE!sye6!u{$6<!{R/!#4nzC!#3f^!u$?W".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(*           speed (     step 1): lia without the div/mod cleanup pass *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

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

    (** the statement's implM goal at hp = 0 (inflate_stmtU's conclusion, header-less) *)
    Definition infl_goal : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (0 <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).

    (** the R path's composition: the model run under hooksD keeps the ghost (ZiInflHmU.hm_noask), so zliftD replays
        nothing; the machine runs from U_INFLATE back to ra (J6U's msteps, any register shape); the post [Q] holds of
        every exit register file. [Q] is the post's implM continuation with the model result fixed. *)
    Lemma infl_R_shape : forall (x : (inflate_state * ZRet) * GzHeader.gz_header) (R' : bvmap 5 word) (m' : mem),
      InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
        (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (x, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
      OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                   (@OP.mkst (OP.mkFP FR fc) R' (ret_pc ra) m' (seg_rom psegs)) ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         let '(ir, hd') := x in let '(ist', zr) := ir in
         zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd') d st LB LBL m
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
           (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
              /\ srep_inf m' L' HA pv (zr_strm zr) ist'
              /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                               (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
              /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                     CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
              /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
              /\ (0 <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hd')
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
    Lemma F_S : 0 < S /\ S mod 8 = 0 /\ (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) /\ S + 7176 <= 2^47.
    Proof.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE in *. lia.
    Qed.

    (** the R post (DEV skeleton,                    the frame / invariant half first; the P half with du_srep_exit next) *)
    Lemma infl_post_R_frame : forall (hdx : GzHeader.gz_header) (m' : mem) (WL : list (Z * Z)) (rcv : Z)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop),
      munch WL m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> -2^31 <= rcv < 2^31 ->
      RHEAP st (LB ++ LBL) m' ->
      (forall a, In a (map fst WL) -> True) ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) ->
      rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) m m' ->
      P m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [] ->
      zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) d st LB LBL m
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
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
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
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_app. split.
      - constructor; [left; cbn [fst]; lia|].
        constructor; [apply (rcr_write_ok (LB ++ LBL) pv ZSTRM_SIZE' 112); [| unfold ZSTRM_SIZE'; lia| lia]|].
        { destruct PVR as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
          right; right. exists b. split; [apply in_or_app; left; exact Hb| lia]. }
        constructor; [apply (rcr_write_ok (LB ++ LBL) outp out_cap nout OUTR NO); lia|].
        constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd];
                      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *; lia]|].
        constructor.
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (bmap_In _ _ _ _ LBW) as INW.
        constructor; [| constructor].
        right; right. exists blkW. split; [apply in_or_app; right; exact INW| cbn [fst snd]; unfold HookU.HOOK_HDR in *; lia].
    Qed.

    (** the client frame: every J6U write is the stack below sp or inside the statement's write set zi2X (the z_stream,
        the stream's blocks, the output); the blocks are the model's (SEQ keeps them) *)
    Lemma infl_rpres_R : forall (hdx : GzHeader.gz_header) (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegs m m' -> 0 <= nout <= out_cap ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) m m'.
    Proof.
      intros hdx m' nout MU WM NO ESB EWB. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_app. split.
      - constructor; [right; cbn [fst snd]; split; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; left; unfold fp_strm; change (Z.of_N SIZEOF_z_stream) with 112; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; right; left; lia|].
        constructor; [left; cbn [fst snd]; intros a Ha; right; left|]; [| constructor].
        exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
        split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *; lia].
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        constructor; [| constructor].
        left; cbn [fst snd]; intros a Ha; right; left. exists bw, blkW.
        split; [unfold inf_blks; rewrite <- EWB; cbn; tauto|]. split; [exact LBW| unfold HookU.HOOK_HDR in *; lia].
    Qed.

    (** the image side at the exit: every J6U write is off the image (the z_stream and the output by the statement's
        placement premises, the blocks by isk_inv, the frame above ATOP), so the     / errno cells, the aux vector, the
        pristine segments and the stack all carry over *)
    Lemma infl_image_R : forall (m' : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' ->
      wmono psegs m m' -> 0 <= nout <= out_cap ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      pv + ZSTRM_SIZE' <= ab -> outp + out_cap <= ab ->   (* the second: FIT finding, not in inflate_stmtU r13 *)
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegs m' RERRNO [C4 errv]
      /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).
    Proof.
      intros m' nout MU WM NO PVI PV0 (OP0 & OUI) PVAB OAB. open_pre. unfold ZSTRM_SIZE' in PVAB.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. unfold ZSTRM_SIZE' in PVI.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      assert (DJ : forall A n, AddrU.img_lo <= A -> A + n <= AddrU.img_hi -> 0 <= n ->
                disjoint_from ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                               ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) A n).
      { intros A n H1 H2 H3. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app disjoint_from]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia. }
      assert (OFF : forall a, AddrU.img_lo <= a < AddrU.img_hi ->
                outside ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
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
        unfold RAUXV_CELL, IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *.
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
      ExSmallIface.holds Segs6u.s6u_segs m' outp out -> 0 <= zlength out <= out_cap ->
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
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook ->
      MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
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
          /\ (0 <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hdx)
          /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [].
    Proof.
      intros hdx m' sJ ist' zr MG WM IR H0 IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL SQ' RQJ EBL OUTC CR OL FB. cbv beta.
      destruct (ZiInflLiftU.du_srep_exit _ _ _ m m' _ HA pv z (zr_strm zr) sT sJ S W inp (zlength inb) outp out_cap
                  _ _ _ _ SAt CUR MG WM IR H0 IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL) as [SAt' CUR'].
      split; [reflexivity|]. split; [cbn [map app]; rewrite EBL; apply Permutation_refl|].
      split; [exists sJ; split; [exact (conj SQ' RQJ)| exists S, W, 0; exact SAt']|].
      split; [exact CUR'|]. split; [exact OUTC|]. split; [exact CR|]. split; [exact OL|].
      split; [intros N; exfalso; exact (N eq_refl)| exact FB].
    Qed.

    (** J6U's frame_mod as the post's write list (FL_IFR = 464, FL_ISTATE_N = 7176, the window's 2^wbits = its length) *)
    Lemma infl_fm_R : forall (m' : mem) (nout : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ->
      0 < pv -> pv + 112 <= 2^64 -> 0 < outp -> 0 <= nout -> outp + nout < 2^64 ->
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m' /\ wmono psegs m m'
      /\ StoreOk.mem_grows m m'.
    Proof.
      intros m' nout FM P0 P1 O0 N0 O1. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (S8 & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47.
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM) as [MU WM]. destruct FM as [_ MG].
      split; [| split; [exact WM| exact MG]].
      revert MU. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks. cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w].
      destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [map fst snd app].
      - rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU.
      - destruct (IWP W0) as (_ & ALW & (WP0 & WI) & W47). rewrite ALW in W47, WI |- *.
        pose proof (Z.pow_nonneg 2 (is_wbits sT) ltac:(lia)) as P2.
        rewrite !unsigned_lit by lia. replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU.
    Qed.

    (** the R post: J6U's exit (frame, registers, the state / z_stream / output / data_type cells) and the model's facts
        give zi_hook_post at the exit register file *)
    Lemma infl_post_R : forall (hdx : GzHeader.gz_header) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                x25 x26 x27 x28 x29 x30 x31 : word) (m' : mem) (nout : Z) (sJ ist' : inflate_state) (zr : ZRet),
      (* J6U's exit (ICall6.inflate_fl_R) *)
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ->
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
                (zr_strm zr) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook ->
      ExSmallIface.holds Segs6u.s6u_segs m' outp (zr_output zr) ->
      MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      (* the exit state's shape (J6U / the representation) *)
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      (* the model *)
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> -2^31 <= zr_rc zr < 2^31 ->
      -4 <= zr_consumed zr <= zlength inb -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (* inflate_stmtU's placement premises (the last: FIT finding 4) *)
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
           /\ srep_inf m' L' HA pv (zr_strm zr) ist'
           /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                            (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
           /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                  CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
           /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
           /\ (0 <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hdx)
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
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      destruct (infl_fm_R m' nout FM PV0 ltac:(unfold ZSTRM_SIZE' in PVAB; lia) OP0 ltac:(lia) ltac:(lia)) as (MU & WM & MG).
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IVT).
      destruct IVT as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      (* the output's untouched tail: off every write *)
      assert (OT : forall x, outp + zlength (zr_output zr) <= x < outp + out_cap ->
                outside ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
                         ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) x).
      { intros x Hx. destruct (ODJ x ltac:(lia)) as [NS NB].
        assert (XS : ~ (S <= x < S + 7176)).
        { intros HS. apply NB. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB; exact LBS| unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *; lia]. }
        assert (XP : ~ (pv <= x < pv + 112)).
        { intros HX. apply NS. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
        (*           speed (     step 3): each lia below over its own facts, full lia as fallback (5.9 / 9.5 / 1.5 s
           with the whole context) *)
        assert (XK : bv_unsigned sp <= x \/ x < bv_unsigned sp - 464).
        { destruct OUTR as [H|[H|(b & Hb & H1 & H2)]];
            [left; first [solve [clear - H Hx NO EN; lia]| lia]
            | right; first [solve [clear - H Hx ATL LOSP AL; try unfold ATOP_MIN in AL; lia]| lia]|].
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1 & B2 & B3 & B4 & B5).
          right; first [solve [clear - Hx H2 B3 B4 ATL LOSP AL; try unfold ATOP_MIN in AL; lia]| lia]. }
        destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside];
          [repeat split; first [solve [clear - Hx XS XP XK NO EN; lia]| lia]|].
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW).
        assert (XW : ~ (W <= x < W + arr_len (is_window sT))).
        { intros HW. apply NB. exists bw, blkW.
          split; [unfold inf_blks; rewrite <- EWB; cbn; first [solve [clear - EBW; tauto]| tauto]|].
          split; [exact LBW| unfold HookU.HOOK_HDR in *; first [solve [clear - HW EW ENW; lia]| lia]]. }
        repeat split; first [solve [clear - Hx XS XP XK XW NO EN; lia]| lia]. }
      subst nout.
      destruct (infl_image_R m' (zlength (zr_output zr)) MU WM NO PVI PV0 OPL PVAB OAB) as (AEF' & ERR' & AUX' & MI' & ST').
      eapply (infl_post_R_frame hdx m' _ (zr_rc zr)); [exact MU| exact WM| exact MI'| exact ST'| exact RCV| | intros; exact I
             | exact AEF'| exact ERR'| exact AUX'| |].
      - exact (infl_heap_R m' (zlength (zr_output zr)) MU WM PVR NO OUTR).
      - exact (infl_rpres_R hdx m' (zlength (zr_output zr)) MU WM NO ESB EWB).
      - eapply (infl_post_R_P hdx m' sJ ist' zr MG WM IR H0 IZ DT MSG Q1 Q2 Q3 Q4 RG IV ESBJ EWBJ EWLJ SQ' RQJ EBL); [| exact CR| lia| exact FB].
        eapply infl_out_cells; [exact MU| exact WM| exact OT| exact HO| exact NO].
    Qed.

    (** J6U's run of the twin: ICall6.inflate_fl_R's conclusion at s := sT, regs := the entry registers,
        q := IP pv S W, zc := mkZCall inb out_cap z (fit 3's ra conjunct included) *)
    Definition infl_JR (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      exists (regs' : bvmap 5 word) (m' : mem) (nout : Z),
         0 <= nout <= out_cap
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
              ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
         /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                            (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegs))
         /\ getr regs' 10 = Z_to_bv 64 (zr_rc (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
         /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
         /\ FlGen6u.rkeep (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' FlGen6u.FL_KEEP
         /\ nout = zlength (zr_output (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ -4 <= zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))) <= zlength inb
         /\ FL_IREP m' (FlGen6u.IP pv S W) (fst (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush)))
         /\ izs_cells FL_MSGA m' pv
              (inp + zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              (zlength inb - zr_consumed (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              (outp + nout) (out_cap - nout)
              (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
              S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook
         /\ ExSmallIface.holds Segs6u.s6u_segs m' outp
              (zr_output (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))
         /\ (W = 0 <-> is_window_blk (fst (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))) = None)
         /\ MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4
              (zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush))))).

    (** J6U's run of the twin up to the zalloc call (the W case,        's text): ICall6.inflate_fl_W's conclusion at
        s := sT, regs := the entry registers, q := IP pv S W, zc := mkZCall inb out_cap z, fa / ff := dsl.c's hooks *)
    Definition infl_JW (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
             ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
        /\ W = 0
        /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs))
        /\ getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
        /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
        /\ getr regs' 3 = gp /\ getr regs' 4 = tp
        /\ ICall6.TWF (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
             AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m1.

    (** L1's frame / stream / output / input / blocks apartness (the W case's composition takes it) *)
    Definition infl_APX : Prop :=
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)).

    (** THE R CASE, given J6U's run of the twin (ICall6.inflate_fl_R's conclusion at s := sT, with fit finding 3's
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
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      (* inflate_stmtU's premises the post reads (the last: INFL_OUT_AB) *)
      Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      infl_goal.
    Proof.
      intros ans SEQ16 CARi ASK JR MR INB N4 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB.
      unfold infl_JR in JR.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & _ & _ & _ & IVT).
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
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
      (*           speed (     step 3): tauto over Hr alone (19.9 s over the whole context) *)
      { intros r Hr. apply EK. unfold FL_KEEP. cbn [In] in Hr |- *. clear - Hr. tauto. }
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's: both plain runs keep it (ZiKeepRq),
         the hooked row's result has the plain row's (brel), and the entries share it (RQ) *)
      pose proof (ZiKeepRq.noask_rqp ivar_16 ans (ist', zr) ist sT (mkZCall inb out_cap z) flush BR RQ) as RQJ.
      cbn [fst] in RQJ.
      exact (infl_post_R hd' x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
               x26 x27 x28 x29 x30 x31 m' nout (fst (fst pJ)) ist' zr NO FM E1' E2' E10 EK' EN IR H0J IZ HO DT
               (ZiInflCarU.isk_ranges_of_car _ CARJ) (ZiInflCarU.isk_inv_of_car _ sT S W CARJ IVT EWBJ EWLJ)
               ESBJ EWBJ EWLJ SQJ RQJ EBL ESB0 EWB0 MSG Q1 Q2 Q3 Q4 RCV CRZ FB PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB).
    Qed.

    (** L1: J6U's run of the twin from inflate_stmtU's premises, both cases (ICall6.inflate_fl_R / inflate_fl_W at
        s := sT, zcl := ATOP; a SYNC entry: ICallS6.inflate_fl_R_sync, and no ask), and the apartness J6U takes. Named
        until their rows land: LXS4 of ist unless the mode is SYNC (LXS rides ztinv r5 with the lift), the msg cell in
        J6U's form (FP1), the empty output buffer (fit 6), the input below 2^63 (fit 7) *)
    Lemma infl_L1 :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      InflateCarDef.CAR ist -> ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      (* named *)
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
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
      ltac2:(KReplay.run1z (kr_t_ZiInflProofU ()) [] "#5hqp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp'2p'3p'4p'5p'6g0000g001Gg002`g004Ig0060g007Zg009?g00:Wg00;jg00=;g00>Kg00?]S10p,3istO1g00A8p,1m!s1$BTS11g00C0S12p,2pvO2S13g00CNS14g00ChS15g00DDS16!sH$g00DaS17O2S18g00F>S19g00F\S1:Q!s%Og00GAS1;O1O1S1<O1S1=O1S1>O1S1?O1S1@!sA%A!s,%BO1!s$%S1C!s/'DO2Q15Q19Q!tKVfS1EQ1EQ!tQ'FO1S1G!s2%HO1S1I!s2%J!tG'!s$1S1K!vR+LO2g00HKS1Mp,2LBg00IhS1Ng00JRS1OQ1@O1S1Pp,2spO2S1Q!sa$Q17O4!u7$8p,2ab!sl$K0S1Rg00L:S1Sp,1mp,3inpg00MGS1T!s4$bO1O4g00NTS1Ug00O5S1VQ1Vg00OSS1W!sz$2f0O2S1XQ11f0!vB$AO1O2O2i201bpB0120S1Y!sw&3S1ZQ11Q16g00OnQ1V!s?&2S1[!sd$!wi$\O2S1]g00Q;S1^!w@'!v`&_!s6$!vs%!vl$`O1S1aO1S1!sn$cO2Q1RQ!uM%g00QXS1d!uU%Q!t$%eQ1Tg00R5S1fQ1VQ12Q!s/=g00RUS1gQ1VO1O3!s$%S1hO1O4Q1!vw%6!t,'[O2S1iQ!yI+KQ1eO2S1jO2Q!w|&Q1QQ1eQ1]O4!t/$!ve%e!ve%k!ve&iO2O2Q1Wg00S5S1lg00SNS1m!x?$f1O2O1S1nQ!s?$TcS1og00V8S1pg00WJg00X[S1qg00YiS1rg00ZoS1sp,1dO4S1tp,3LBLO2S1ug00\7S1v!}s'f1O3S1wO1S1xO2pB1000i211apB1121!t~'2p,7out_ca!z$$yQ11!s8,Q1cO2S1z!u9$!x]$2p,4out!sR${!vT-!s;$!sq1|!v\-!s\-}O2S1~O2S20Q1Mg00]Ig00]fS21!vu$!uI&3S22Q1Q!t$54!u0%g00_9p,5flush!t5$!s3'g00`T!w=%!w\&!sk&f0O2!w]&|O2O2S23!sF$n!s+$xQ1l!x3,1O2S24Q11f1!x3&!{s%!vf%!va'5Q1|!}A&Q14g00alS25!|h%bFS26!#6H,cdS27O3S28g00e?S29!sC'!}~$fNS2:!{R&Q!#6<%!#4X3!#4+'2;O1S2<O1S2=O1S2>O!u#$?Q1fg00gYS2@g00hcS2Ag00imS2BQ1Pg00jSS2Cg00keS2Dp,1zO1!uO$1Q1gQ2@!|#$4Q!u:$!xu/2O3S2E!v=$!vC%1!to$!xE+!s7$!s2$Q18!vL%S2F!sV/Q1e!sT8!vz&S2G!{k%m<S2Hg00mVS2IQ2IQ2HQ21Q!zo$g00n4S2JQ2If1Q!{Q,O3S2KQ1WQ25g00nKS2LQ21O1Q1pQ!|2'f1O3g00nmS2MQ21!}\$2NO3S2O!to%g00oOS2Pf0O1!tx86Q!sC%g010eS2Qf0!w;%R!yb%S!#6&$23blkpB012!yD$0120S2T!uY%UO2S2VO2S2W!y^%!v6$iQ1^Q!#5c+aO1S2XO1S2YO2S2ZO2p,3PREg012;p,2rcp,1dp,2st!|>-!#8H$4errvp,2rap,2spp,2tpp,2fcp,2lo!zh%=!vg$13Y!sr&2stQ22p,1mO4S2[!sD%4nQ!#3c,2\!s<%6CQ1rQ1sQ1Sg017Tg018f!tH%1dO7S2]!wK$!{,'g01:6S2^Q1fQ2@g01;IS2_!tt&!z01S2`!t1%<S!uY'm!t}%3S2a!sA%=i!s~&O2S2b!s:%?2!s:&!uW$Q1QO4S2c!#3$&1@9S2d!sw$O1!sH$O2S2e!~D'6!s9$g01ADO2Q1QO2S2f!sC'Q!~6&S2g!#3K&2ab!wq1!s%+!#:r'2hO1S2iO1S2jO1S2kO1S2lO2S2!u+$n!zc%Q1Vg01B`S2oQ1Q!st$>O1S2pO2S2q!||&r!{7'1C@Q1PO1S2s!x?$Q!~&&1CcO!sP$t!s|+Q2oQ1NQ1P!xr$O2S2uQ1_O2S2v!s|&w!vV%E4S2x!y0$O!#8X$!#8[%g01F9Q1q!xV%!#9]%2y!{o$Q2y!uu-?O1S2zO2S2{!{f%|!sk/GK!sk4}O2S2~!~k'6Q2}g01H]O2!#9[$30!sA$UQ1VQ1Yg01J!tV3O3S31g01KGQ1tQ!sv$32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3D!vs$Lg01LWS3Eg01M7S3F!tm$V!}t%!~3$3GQ25Q2LQ1V!~y$NIS3HQ!sW$NfS3Ig01PLS3JO2S3K!sN-QcS3Lg01SCS3Mf0p,2sTg01Ta!#A~$!#6{+p,1zO3S3N!#;3'5O3g01V9S3O!#@Z%S3Pg01V[S3Qf1O1!#>'&33anspB1123S3R!xh%XFS3SQ3G!yD$!u/+Q3HQ!tm,Q3LQ3Mf1!tc$Q!tH1Q2MQ1Vf0O2S3TO3S3Ug01YVS3V!tH/42sz!tG$4!tM%!s>%S3Wg01[AS3XO2S3YO2S3Zf0Q2[Q!w6&\Q3CQ!s:%!s1$1WQ2]Q3B!s:&!s1$1WQ2`Q3A!s:&!s1$1WQ2aQ3@!s:&!s1$1WQ2bQ3?!s:&!s1$1WQ2cQ3>!s:&!s1$1WQ2eQ3=!s:&!s1$1WQ2fQ3<!s:&!s1$1WQ2gQ3;!s:&!s1$1WQ2nQ3:!s:&!s1$1WQ2rQ39!s:&!s1$1WQ2tQ38!s:&!s1$1WQ2wQ37!s:&!s1$1WQ!}N,36!sA&!s8/1WQ2|Q35!sA&!s1$1WQ2~Q34!s:&!s1$1WQ30Q33!s:%!s1%1WQ31Q32!s:&1Q32g01\m!#5x%!#M2X!s%:E!s%:!sA>EQ2X!#MS8!s$aS3[Q!#8U'O2p+01GQ2!#3v${Q1~!v,%!s1$p,3SAtg01^;!#Bg$up,2HA!#@{%1z!{x$p,1Sp,1WQ12O9!|d%_R!vX-!un>!sD'2;O1S3\O1S3]!tq%^!u2;_!t$=!s;'!sc=`!#;b%!u4$Sp,1zO6S3!#<?%`i!uS$g01b@S3b!uR$O1!#8w$3c!sJ%c^!#=v%Sg01e0!sq'WO2g01f@S3d!#3'$12O2S3eO4S3f!s`%g!tJ&1S!t#%3S3!#<8$l!#E5&!v`%3S3hO1S3ig01i1g01j:S3j!sb&W!us$;O1g01kLS3kg01kkS3l!s8$lJS3m!#<;$mbS3n!u8&O2S3og01oBS3pQ1VQ!s@-O7!#49&q!tu$20ZS3r!uq+Wg0220g023IS3s!xm%!x_,O5S3t!sK%4!vx'!sD,!#U5$5S3u!sI%62!w?/W!t2%4S3vg027G!t#13S3wO2S3xO2S3yO2S3zO2S3{O2S3|O2S3}O2S3~O2S40!}t&aQ4!{%$3cQ3!{%&!s1%1WQ3fQ3}!s:&!s1$1WQ3gQ3|!s:&!s1$1WQ3qQ3{!s:&!s1$1WQ!v+,3z!sA&!s8/1WQ3tQ3y!sA&!s1$1WQ3uQ3x!s:&!s1$1WQ3vQ3w!s:&vQ3wg028ZS41Q!z&02S42g0297S43g029WS44Q43f0O2S45Q25Q43Q42f0O3S46!s3$6Q43p-0f1!#A+%12!y_%47Q!#?E%2!t2,O2S4!#6k$!#;4'!{]$!sH-1!#:s$!t\&9O3S4:!sp,!s<%;!s4'!#A8'@O1S4<O2S4=O2S4>O2O!sP$?n010!s#$20000!tr&!|n24@i252GApB1125i261E!s1$6!uK%!ui$g02:1S4AO3Q47!#?_$!u>&43Q41f1f0O2Q!sF$!t2$f2f1O!#<Y&4B!s;&1f0!sG%!s[%2f1!s[&S4C!#KL%4C!sR&3f2!sg'g02:Q!t1%f1n20!uJ'1!uK$000i271mpB0127i281n!s1$8!tu&4B!uD$7!s+$8f0!uu0f2O3Q4@f0pB2126i291H!s1$9!sj$5!s+$6!u}/;1S4DO3Q4?g02;QS4EQ1QQ2pO2S4F!#EK$Q1Q!#Vk%2!s?$!s1'q!#Tb,!v6$Gg02<BS4HQ1_Q2YO2S4I!xJ'_O2S4J!sa'Y!#Fu$12Q2Z!sl3K!tD'!sY$Lg02<jS4Mg02=FS4N!t&%!wU%!vK%:2Ha!uO$:S4OQ4LQ4M!t6'!t'/!sF$PQ!tl&zO2S4QQ!ta,!s7$R!td'{!td3S!t#&!tO&z!tO,!tI'T!tI1{!tI3U!tI'lO2S4V!tI-l!v+,m!tF3W!tF1l!tF5X!tF1m!tF3Y!tF&!|_%Z!tF,4<O2Q4>!t>1[!t>04<!t>5\!t>04=!t>3]!t>&1bO2S4^!t>,1b!u^+1c!u^3_!tF01b!tF5`!tF0!sh0!sF$aQ4EQ!#NT&4b!v-'uO2S4cQ4L!s7'v!tI3dp-0!s%+Q1gg02=jS4eO1g02>VS4fQ!s3&?6S4!#ck$g02?TS4h!s3'@2S4ig02@VS4j!s;'AAS4kg02A`S4lQ4lg02B@S4mg02B`S4nQ!sQ&Q4kQ!sG$Q!sB$CDS4o!sB7f2O6Q!s]9Q!sX:3O6S4pQ!t:=hS4q!sB:DLS4rQ1Vg02E7S4s!#7n+tg02EZS4uQ4tO4g02FAS4vO7!tT;4O6S4wO7O7O7Q3OQ4lO1!sR;5O6S4xO8g02Fa!sH,mO2S4yg02GCS4zf0f2Q44Q43Q4AO2S4{!#5&$g02H5f0f2!#7/%dg02Ha!u/%f1O3S4|O4S4}i2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__p1!zI$>i2?4__p!#\q$?i2@4__p3!s4$@i2A4__p4!s4$A!yo1Wf!s'$1Q1WQ4;f2!#:t$f4!{,->!s+$?!s+$@!s+$Af0Q4@Q4>Q4:Q48f=O5i2B7__arith!tm$Bi2C7__sat17!s7$Ci2D!s7&8!s7$Di2E!s7&9!s7$Ei2F!s7%2!#8y$Fi2G!s7&1!s7$Gi2H!s7&2!s7$Hi2I!s7&3!s7$Ii2J!s7&4!s7$Ji2K!s7&5!s7$Ki2L!s7&6!s7$Li2M!s7&!tx%Mi2N!s7&!tx%N!#:F-n0112001020101f0fOO!tZ%!st%0Q4@g02I@!#c3$!#C}$+02@p,2SQf>O5Q1!#UT$O1fSQ3aQ1!#_%,!#g0/HO1O2!#_3$Q2A!#[M$p,1S!#f=2S4~!sk94<!sf4Q3_!se450!tR=!#OF-<O1S51O1S52!#K8%!t+5`!t+53!t+F:Q2hO1S54O1S55O1S56!t/912!t/57!t/9!#>T$!se0g02JWS58!#j#%!sp49!ty<!t^$!su6L3S5:!su;;!upE2iO1S5<!vn'S5=!t2'_!t2+MPS5>!t2;?!t2?2>!vd8g02NmS5@!sz;!#YV$H!#EY/!#]`'2PFQ!#ma+S5BQ3TO3!tQ-2?!t=2f0!t13O2S5Ci2O2m!#AZ$OS5DO2S5E!tG&2s!s%$!s/F!us92!ui-f4!tJ1!vN==O1S5F!sa,_f3!saJ2=!w+0f2!s^G2z!t9/1!sY2!yMA3\O1S5!$#t$5!#3-0f0!w23!s$%i2P2rs!w5$PO2i2Q2ao!s4$QO2i2R2n!s4%RO2i2S2ai!s4$SO2i2T2n!s4%TO2S5IQ!#gf,Q!|Z,S5JQ11!s7+Q4=O2S5KO2S5L!sY1!|>+S5M!sY$:!sY0NO2S5O!sY1!zi+S5P!sY$@!sY0QO2S5R!sY+g02QZQ1cO1S5SQ!|J,S5T!sc$!s7&!#hW$5UO2S5!#y0$!#4Y$!#jx%!w<%5FO2S5!#W`%5X!t_$!wW'^Q1_!sG&YO!#EL$S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2S5`O2S5aO2S5bO2S5!tO$dO2S5eO2S5fO2S5gO2S5hO2S5i!#SS$4~Q5iQ1WQ50Q5h!s:%!s1%1WQ53Q5g!s:&!s1$1WQ57Q5f!s:&!s1$1WQ59Q5e!s:&!s1$1WQ5;Q5d!s:&!s1$1WQ5?Q5c!s:&!s1$1WQ5AQ5b!s:&!s1$1WQ5EQ5a!s:&!s1$1WQ5IQ5`!s:&!s1$1WQ5LQ5_!s:&!s1$1WQ5OQ5^!s:&!s1$1WQ5RQ5]!s:&!s1$1WQ5VQ5\!s:&!s1$!wj%5[!s:%!s1%1WQ5XQ5Z!sN&!s1$21Q2JQ21f0Q2!w~$jg02R7S5k!#u[3f1p+02jf0O!#VK,2Pf!#66%!#pw,!s;%!#9M%2O!$#2$!#I4$Q!sU,!y6$!sR+!s?&S5l!#bp-S5m!$&%%5l!$,I-!tE'!s$,!ta02!ta72!ta<2!ta4!sR$!s?&S5n!ta/!t^'n!t^22!t^/!sp,3!sp%3!sa$!sm-f0!t},4!t}75!t}<5!t}4!sR$!s?&S5o!t}7o!t}25!t}1!tJ16!tJ<6!tJ4!sR$!s?&S5p!tJ7p!tJ26!tJ,!sn,7!sn%7!vG6!ti/8!ti<9!ti49!sy%!s?$S5q!ti7q!ti29!ti,S5r!t-0:!sm%s!t10:!t1%!sB&t!t17t!t12:!t1'S5u!so,;!so%;!so%v!{k1wf0!tV,<!u^4=!sb%=!sS%x!tS7x!tS2=!tS,y!sr0>!sr%!$/]$5z!tV1!$4F&5z!su2!sU$O2S5|!sp,?!sp%?!sa%}!sp1~!uH&!sP$@!sP%@O!xi2!$5\'Q2PfA!sK%A!sf$60!tO2!$<@%S61f1i2U3_H!#OF$Ui2V2B!#O6$!#a$$2n2011!#`A&!s/&!sF$9i2W3_H!#P5$W!sSEX3_H!s3%X!sSEY2_H!s2$Y!sR=i2Z1rpB212Zi2[2H!$>Z$[!s+$0Q21Q5jQ5m!#P~,0!#7f,p,2LBO3S62f2f1g02S_S63Q!$8J/!s>$T=S64!s\&1!s\+5!s8,!$8t%66f0O3O5!$0{%!tU-62!tU4I!tX$OQ!#9-;mQ!t[9WS67Q65Q66g02U1!$3\+2!vF$5!tP$7!tP-!$2Y%!tA+g02VFS68!tF$Q!#9E03!ts-2!ty%p,2SQg02Wb!#Q,,O2S6!#L@$5Q3E!s%]1VQ1VO2S6:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&DQ2LQ3F!{b%E!s;&F!s-&Gg02Y:S6HO2S6IQ!s-%J!sC&K!s-&L!s-&MQ3FO2S6Ng02ZZS6OQ!s9$Q6OQ!sJ$!s/$K!s/'J!s/'IQ6H!s/$G!s/'F!sA'E!s/'!ts+!s4$C!s='B!s/'A!s/'@!s/'?!s/'>!s/'=!s/'<!s/';!s/':!s/&!#N&$26!#Uq%g02[:S6P!#nq&4g02\XS6Q!s7/^6S6R!s7/_XS6S!s7/a7S6T!s7/bUS6U!s7+!#oz,4g02d4S6V!s7/eSS6W!s7/g2S6X!s7/hQS6Y!s7/j0S6Z!s7/kTS6[!s7/m2S6\!s7/nPS6]!s7-301S6^!s7/1SS6_!s7/31S6`!s7/4OS6a!s7/5mS6!uS,S6c!w4$!y'~!y'~!$DE'Q6P!$@R'4Q6Q!s3/R!s3/S!s3/T!s3/U!s3-3b!s@/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\!s3/]!s3/^!s3/_!s3/`!s3/a!s3/!tw-S6dO3S6e!#5/%43g037O!sF'!#uu,g038nS6f!xs&Q6f!sk+!#6@%Q1WQ14!sl+:M!sl4!s>$;m!wI-!sC&O2!t3+=KS6g!t3+g!t37!sp'>k!sp5!sn+@KS6h!sn+h!sn?A!sn?CHS6i!sn+i!sn?De!sn>FDS6j!sn+j!sn?Gc!sn>IDS6k!sn+k!sn?J!t^?LGS6l!sn+l!sn?Mi!sn6!#J+&g03OFS6m!sq+m!sq,!sK/PeS6!$+w&Q6n!sK9RCS6o!sK+o!sK-!sH'SbS6p!sH+p!sH,S6q!#F'$!u601VQ!$-b%3U@S6!$&i&O2!s=%Q6r!sh+2!tY-!s[+V^S6s!s[4s!s[AX<S6t!s[4t!s[:o!sG&3n!sG9!$Q}-3Y[O3Q!$S_%!$[r%!u{-2!|V'Q!$10$!uf+!s6%g03[9f!vJ$uO3!sJ-!se%Q6uO3!xn'i2\1jpB112\!vo3!t_0\W!t_&XQ1!$T_&9Q1EQ5!#iJ'1f1!tsHf2!tc6f2!tb,!th']1i!th$]!zi5^6!zi7!vN1_!tY=!w|'f1!tY,!w~+f1!tY0!tN0!t12X!t1<!$5c'!t1-!xh,!t15Q1Wg03_!#9^'Q28Q6q!sH%!#Q;&!s$=S6v!#Zg$6eQ6vg03`mS6wQ6NQ3F!s+$E!#=[%3Ff0f0i2^1pn200112^!$-+$12^120i2_1epB012_S6xQ6cQ6df1O6Q25!sp$!$,u'!#9Q,3S6yQ!t;%1V!t;01Vf0!s4$L!vV$Vf1f0i2`1z!tI6`!t]7!tX'z!tX&2!tX%1VQ!#@D'!#;8-3S6{!tXK!s4$K!tf,!taJ!s:11!tu1|!tu&3!tu,!#BL&!#=<-3S6}!tuY!s4$J!u'h!u?@~!u?&4!u?,!#Dv&!|e/3S70!u?&6H!u?06H!u?/6H!u?/!s4+J!s40!#Dn$H!y:%a1c!u>6a!uR^!uf?71!uf&5!uf%6HQ!#Go'!#BW-3S72!ufu!s4$G!ut,!uoJa!uo^!v'@3!v'&6!v',!#K,&!#Ei-3S74!{+g!v',!s4+G!s40F!{VT!v97!vM|5!vM&7!|:,!#Ne&!#IE-3S76!vM~!vM6!s4$EQ!#33f!vo~!vo57!vo&8!vo,!#Rg&!#MC-3S78!vo&!#Pc'!vt-!s:&!vy/!s9'!v~-!s91J!s95!w0$!s91G!s95F!s_5E!s95!#R\+!s>+f0i2b1o!wM6b!waJ!wu~!wuI9!wu&9!wu%!wR+!#Wt&!#RL-3S7:!{k~!{kD!wM2!s9+C!|4Tb!vY^!we~!we5;!we&:!|\,!#\g&!#W;-3S7<!w`~!w`e!s4$BQ!#4|f!x&~!x&q=!x&&;!x&,!#a|&!#KA-3S7>!x&~!x&s!s4$A!x8h!xL~!xL~!xL&?!xL&<!xL,!#g[&!#b#-3S7@!xL~!xL~!s4'@!xZb!xn~!xn~!xnDA!xn&=!xn,!#m\&!#g|-3S7B!xn~!xn~!xn4!s4$?!x|~!x|5!y8~!y8~!y8&C!y8&>!y8+!$`n+!#nC,3S7D!y8~!y8~!y8B!s4$>!yF~!yFI!yZ~!yZ~!yZ&E!yZ&?!#3l+!#zg&!#u+-3S7F!yZ~!yZ~!yZP!s4$=!yh~!yh]!y|~!y|~!y|&G!y|&@!y|,!$%v&!#|7-3S7H!y|~!y|~!y|^!s4$<!z2v!zF~!zF~!zF~S7I!zF&A!zF,!$1O&!$'d-3S7J!zF~!zF~!zFl!s4$;!zT~!zT~!zT&!zh~!zh~!zh&K!zh&B!zh,!$9J&!$3[-3S7L!zh~!zh~!zhz!s4$:Q!zv~!zv-!{2~!{2~!{2~!{29M!{2&C!{2,!$Ag&!$;t-3S7N!{2~!{2~!{2~!{2,Q!$Ij&!s4$!{@5`!{@~!{@$!{T~!{T~!{T~!{T9O!{T&D!{T,!$JN&!$DW-3S7P!{T~!{T~!{T~!{T<1!zH3!{T~!{T~!{T~!{T~!{T?Q!{T&E!{T+!$S3'!$<0-3S7RQ7RQ7PQ7NQ7LQ7JQ7HQ7FQ7DQ7BQ7@Q7>Q7<Q7:Q78Q76Q74Q72Q70Q6}Q6{Q6yp+01fQ3w!$?#,op,1S!$rI$7S!$rj$7TQ1!$sv$!%oM$1SO2S7U!%oJ,1Sg03aJS7VO2S7W!%oE/1SO2O2S7XO2S7Y!sm$5Q7WQ2mO2S7Z!$<3$b]S7[Q3h!#zm83O!s8$O3S7\O2S7]Q1WQ3i!td'5Q12!#fG+O2S7^Q15!#fY,19Q2j!s@%_O2S7`!$Ci/!$u3$!sf0aO3S7b!ul2WO2S7c!ul/WQ3oO2S7d!ug1W!ug%eO2S7f!ud$d!ud&gO2S7hO2S7iO2S7j!$>j$S7kQ!$N^'1!#nR-!wE%l!ue&!sD33oO3O!$pI&lQ7lO1S7m!v1&!#yi,!$W~'!tq$!#t~,!s?,!$Hi'7mQ11!sJ9Q!#zj3!$Xn'!$D3/!ut%nO2S7!v<$pO2S7qO2S7r!$A#$7TQ7rQ1WQ7YQ7q!s:&!y0$7UQ7X!s:%!sr%f0!s:,1WQ7ZQ7p!sW&!s1$1WQ7]Q7o!s:&!s1$1WQ7kQ7n!s:&!s1$!y{$c6Q3sQ1u!$AJ+!{R$7VO5S7sg03dPS7t!sJ'Z!sJ,!xV$5S7uQ3Zp+02HQ7s!%q4-!zt&!%pg2!t6,O3S7vQ2N!$JZ,!tI$!%pH'Q3sO2S7wO3!|+'R!$DT%7x!~u$2S7yQ!tO%!yJ&zf0Q21Q7x!tO27vQ!%q~$!{0${!tA91!tA+|!tA+5l!yc$!t#%!sv63O2S7}!sv94!sv+~!sv+!s@,2Q!$uy$S80O!$t\-!sg-5!sg'81!t_,o!t]-!sT07!sT+2!t=28!t=%8!t=%3O2Q7up+01I!wS,f:f6O3Q!$h@,!$rc,3!~P+Q!$r3$O!$v[3;!$tp;!sU+5w!$pw&v!$oN1!sI$!s$'!$}s%!t<'=!t<7>!t</S84!t?0>!t?+{Q5!%}P$85!sj5?!u$<?!sg+~!u$'}!u$2?!u$,!t~%!t$/A!t$<B!wH%6!s;'!wd$B!w/%!sB&7!$s2587!tM2B!tM'S88O2!t10CO!$vG2C!t-%!s?$S89!t-79!t-2C!t-'!wS&!t''E!t'4F!t'%!$l3$8:!$uf/8;!t-':!t-2!sU$O2S8<!su2G!su%G!sf%=!tz7=!sr2!sR$!tx/!so$I!so%I!so%>!$w#;J!sN%J!s?%!t#0J!t#&1!&+E'1S!&+B,6!}1%!%@s1!&75,S8?O2S8@!u`%Ag03ekS8BQ!&$63Q!&#t%!%4c$5Q!#5T$f3!t9%3!#5M'!$tb%!%~g+8C!$Qv,Q8B!sx-JQ2I!sC/!&%4/8!%pL$!#7F<!sP,EQ2NO3S8F!tj1!v6$1f2!tj&S8G!tm,fMg03fES8HQ!t748E!#66%MO!}p$I!s},MO1f!$Yu'!wc%M!wc%M!{T,JO2Q64!sx$!uU0!u'/!us4g03f`S8K!$=X-1O3Q44!sN1O2O3Q8DeS8LQ8HQ8IQ8Jg03gnS8!$M3$!#{;+F!v\:f0O3S8N!u[&NO2O!%MZ$0f!t7/flO6!#K;'!s%$fQ4eg03hJS8Og03i6S8P!$^?$i_S8QQ1VQ3k!s%'l!yt%RO1S8SO2Q!sQ$Q!sL%8RO2S8T!s4&3lO2S8UO3S8VO3S8Wg03jHS8XO2S8Y!tE%Q8O!sh03kQ8SO1S8ZO2S8[Q!tW'k4S8\!s1&]!s-%l>S8]!&$Z$2S8^!sg,!tq$2S8_O3Q8UO3O3Q8XO2Q1gQ4eO1O3O3S8`Q!%W''3l\S8a!tR$a!t%%m:S8bQ1Vf4O2S8cf2Q!%WK%O4S8df1Q!sD%3O2S8eO4Q!%W\%Q4i!%VH8!%V_9!%U}7Q!%Ux%3mXS8!&=d$<O2S8gg03n;S8hQ!s<&:!ur+iO4Q4vO7S8j!s{@Q8iQ4ug03nbS8k!s7$gQ!%W+$!#34$lO3S8m!st&!%VW-i!u7TQ8mQ8hQ!t5&!u$%;O2S8n!s4'E!u6+oO3S8p!tE&!tCagg03oES8q!tH'n!uW&2zO2S8rO3S8s!t84!wfUQ8n!uU$!wA,t!wAFQ!u\+S8uO7O8S8vO8O8Q4yQ4}pB212;!s+$<!s+$=i2c4__x!%/e$ci2d4__x!#5?$di2e4__x!~@%ei2f4__x!%0d$!v~%!s%+WQ15f3f!w1$w!#58&f3!xb$O!%8?'f4!s7$Q16f!#E/$8x!#K#&f!sF$!%fP$!#?:&f3!|'%yQ11f4!sw$f5!#5}$z!#L%&S8{!#KL-pB112c!s+$d!s+$e!s+$ff0p,1SQ2QfNO1f2Q2P!s/$1fEfFO!%W|$BQ8JeO4!s$%i2g2H!#HR$gi2h1!s1%h!w+$AQ1w!t<-hQ3ifTf0O1Q7jQ1WQ7`Q7!#Q\$!#<F+W!#<F+7d!u9%|!sm2S8}!#8z%7d!#?L0~!s|$bQ7cO2S90O2S91O2S92f0!t;,7bQ7hQ!s:%!s1$1WQ7fQ7g!s:&f!s7$cQ7e!s:%!#N$+!s:'!#T$+!#T:&44!s1'f!tD$3Q!#TW6f0O3S9!sQ&Q94Q!#Md&f!#M\,95!sb-f2!$Pz096Q!#U^2f3!#UV+O2S97Q92i2i3WIF!vM$ii2j4EWB!v[%ji2k3WBK!s3$ki2l3EBW!s3$lf!#:k,!#V_12MQ3Ff0O2O3S98!u,+!s>&1O2!u5-9!si/!sG%2O!u=3:!u=4!sQ&3O2!uE1;!#PWEf5O3!#PL3WQ!#P='d!#@&&9<!#@$&S9=Q92f2!s~A7!s~'9<O2S9>!sQ>8O3Q7{O3S9?!tT2!#PP&d!#PP%S9@!z$%!sp::O3Q7}O3S9A!sp2!#PJ&dQ!#P7$S9B!sH18!v{$C!t='oO2S9D!t;+!sK'!x4$E!sp'!w+$Fp+02Af@f9!vj$!#Ob,!%DR,!#Ob0!%CY$9GQ!#Mc1:!#La25sQ5u!t}%H!tZ%!sj+<!sj%I!sj3=!#MM;!#Oj$5y!sv%JQ1WQ84Q85!u[-!sj&@!sj<AO!#L%+60!#J-/6!#I^%WQ86Q88!t}&!s_'DO!#Lb2E!v<%E!u>%K!#Jz59K!#Jj1E!#FA&!t4$;Q8<!t4,!sz$H!sz%!%Z&$!#Ld5>!sw2I!sw%Q8HQ8}Q91Q1VQ8|Q!#J}$8CfS!#J,4fT!#I|/!{=>T!{h'!#IM/LQ8H!sp&S!#Jn09L!ss>S!&=[$21fL!#3Q$MQ!#Ij'L!#Ij4L!v#%L!vO'S9NO2Q8M!#391SO2S9O!s;,!uW'f!#Hw&!#M'&Kf0!tr%P!#HY%bQ67Q!#J_2!tt$!#bJ$2IfSfSO3S9Qg03olS9R!#K;$9QQ9R!#JS$fSO2O3!#K1&fS!tF7Q9O!#Fh$e!#5],fPO6Q9LeQ8HQ9MQ9NfH!#>h0VQ!#G>+!#G3$Q!#Fm$!s1%bQ1Vf5O2S9Sf3!#G9+O4S9T!#G&Y!#F0G!#CR&g!#Di%2hO2S9UO3S9V!#F'h9VQ8hQ!#EZ4!#B}@!#Bu$!#Bm$!#Be$!#B]$i2m4__x!%q&$m!w%31WQ!#Be-f4O2S9W!#Bg-!w&%XQ8xO2Q!#AzH!s+$mf0Q3op,1W!#Qo%!#B'$MO1f1fDfEO!%rp$BQ9N!#B''!#A}$!#Ax%8HQ8~Q90!&#V%!#kG-9YQ4JQ7^!#6H%7aO2S9Z!ti/S9!&$x0!sd+!&#_39!&%#07a!&#_19]!vR4!#P:1T!s/'_Q8!xv$^!#OK3!{-+!zZF!y1Fo!#Keg!#KZ&8iO3S9_Q8hQ!{%+!t$,!t]@_!t]0S9`!z`W!zX:5Q9Wf!zG,1f2O2S9aQ9X!s:+2f3O2S9bf4!&'{0!zWD!zP%!#YO'!#9[&!zo&f4fD!#Ib&i2n6__sat!%{:$ni2o!s6%!%zC$oQ8H!#H@$f^fWO4O4Q91e!{0&Ui2p3RW!s3%pf!%U-010!%UZ1!s+$W!sLHX!sLHY!sL?2129i2q3ENW!sS$qi2r2E!s2%r!s_+0!t,9i2s3LB!sS%s!sSEt4blk!sT%t!sT712h!sT'!%p,$j!s+$!&`[$li2u2bw!s2$u!#MS$\!#HP+!#GR%!#HN,cQ!#G{,!sE&!#HL1d!#HL4!sO'!#yA+9eO2S9fg040IS9gQ92fGg040hS9hQ3hQ9e!z&%Q9eQ3h!#M;'!#Lx+!sr+2O4S9iO1!#>}%!uY6n10112b01021!&%J$f0fVp+01HfkO!&&]$l!s+$bi2v3W4!%X?$vi2w3WOI!s3$wi2x2Wp!s2$x!y6C!sF'1!wz<y2WL!s2$y!srCi2z2W!%\y$z!z0B1i2{2W!s^%{Q3i!#Pl'!~R&2JQ6:!%Nm'!ss$4Q1f!s;/Q1dQ1Qg041CS9jO2S9kQ9jO4S9l!sP2!%x:+IO1S9mO4S9n!sJ4!&oK3S9o!tA4!&sr$S9pQ1gQ6:O1S9q!&tv&O3S9r!#Ag%!tv4!tM$BO1S9sO2S9tQ9sO4S9u!uZ,2f1O4S9v!#BS'6:Q9nQ!s72o!s73p!s7%9!#j-%!#l7'f3!#61$!#GH'f3O2!%jC&6:Q!tI/3f!zX$wO3Q6w!%S1&:!$1|/0!$:R8!x/$_S9x!sv04f3O4S9yf0!$,o'9sf3!t,@1!t,?z!t,05f4O4S9{!%?c&1VQ9t!#RY$!s3'6O3Q8M!s3%Q1V!tS,7!v[%!#9@&8!vA11O2S9|!#99+0121!sb,!s{-!&;&$!#pB&9t!#ZJ$!#KT+9tO2O2i2|1!~7%|g042TS9}Q6y!sw%g043;S9~!#~:,1S:0Q!s8&!#kY&S:1O3S:2g043YQ2I!uC&2IO1Q9~!sq%O1!#pN$g044>!t}'~f1!sI$!#Ia$!sZ%!|V$3g044[!}V%O3i2}1y!tq$}!s+$h!#l@,:0Q44Q1VQ:0O2!#I?-:1!s?'1O2O<S:3fuO4S:4Q!tw$5<S:5!u<26!#B4%:1O2S:7Q!sG&!uo+8!sF'0O2S:9Q4FQ4GQ4E!$3'+::!sI%!$2G$!sU&!s@%;!#C9&S!&C91:<Q4IQ4KQ4OQ4PQ4VQ4WQ4XQ!&Fj'!sf%=Q4JQ:!&Pm&5Y!sl3>!#Dp/5F!#Di3:?!#Di/!sh0!sF$@Q4QQ4SQ4TQ4UQ4ZQ4[Q4\Q4]Q4^Q4_Q4`Q4a!ue$!&%W':A!uf'2pvO2Q!u\+5W!tn3BQ9YQ9[Q9\Q9]Q4bQ!&F%0!&?A,V!s%:!#o[93kQ8ZO1S:CO1S:DO2S:E!sJ0:CO2S:F!s:'[!#o@%!#Fu%S:G!t%&:G!#oN-!#O32!s+$!#Nw%f2!s<0!#OJ-8O2S:Hf8!#OJ+!s2/S:If3Q8cO4O4f1!sk7!sq-7O2S:J!sq;f8!sS06O2S:K!t:1L!sL-!u0'8Q9SO4S:MO4!#q4E!s=8g045_S:N!#I;U!#n}'>O1S:OO2S:PQ8qQ4t!#QC&6S:Q!#mtC!&H;8:O6S:R!s[R;O6S:S!s[R<O6S:T!ubA4tQ4uQ:P!#K4&:U!&JQ$O8!#LvC!s=9!v6F!#qCU4tQ!#un/E!&:n$:VO1O2S:W!u5+X!v';=O6S:YO7!tM;:T!t~R:U!t9;>O6S:Z!&NY<?O6S:[!w-L!x,E!zo+5!$7Y$:\!v-+]!t,asQ1VQ3[O2S:^!wH-GO2S:_!t3+`!#S:f!t$%`O2S:a!tG&19Q1CO1S:bO2S:cO3S:d!tT$n!tI+e!tI`:_Q8hQ:a!su+f!suD!z{b2;O2S:g!t?+h!y;;@O6S:i!#W5a!y5&!#zb':j!su'g046CS:k!wuZg046gS:l!s7$!#|p&9sO2S:mO3S:nQ:mO3Q8h!x8'DO2S:!#YY'!z3F1KO2S:p!wf$!x]'O7O8!s$1!#XeXi2~4__x6!s4$~i304__x7pB0130i314__x8!s4$!&V|%!s+$?!s+$@!s+$Ai324__p5!sL$2i334__p!sv$33i344__p!sv%4!#>|P25Q1Vf6!#mv$9R!#?|&qQ1Wf9Q1Wf:Q1Wf!#B=%!#<i$r!#Kt$!sQ's!sj&7!sj3tQ1!$N9+f9O2S:uf=O2Q1Wf<!sB'!s}$8O2S:vf>O2f?!t'/Q:rQ15Q3[f6!#[t'8Q:bO2f4!s7$f8f9O!$>-+f8O2fDO2Q:v!#IW+1df8!y@&w!s-$!#Ib-:wO2!#\d3!s+G!#]0=!s+$~pB113!sP$31!s8$!&[=5!sD$2!s+$3!s+$4f0Q1zQ7gQ7eQ7_Q7bQ8~Q8}!#d$+p,1Wp!&xc$l!&=Y,!'-n-2pvQ1QfOfsp+01Ap+03kp+04Up+04Yp+05Bp+05MOG!#^[%35!&Z=$48pB2135i36!s7&9!s7$6i37!s7%50!s7$7i38!s7&1!s7$8i39!s7&2!s7$9i3:!s7&3!s7$:i3;!s7&4!s7$;i3<!s7&5!s7$<i3=!s7&6!s7$=i3>!s7&7!s7$>i3?!s7&!tx%?i3@!s7&!tx%@i3A!s7%6!tx%Ai3B!s7&!tx%Bi3!&_-%6!tx%Ci3!&_-%6!tx%Di3!&_-%6!tx%Ei3!&_-%6!tx%Fi3G5cstr!t2%Gi3H4cstr!s4$Hi3I4ESB!t=%If7f0O!~V%9!s200O!&_j$!s0-i3J2Hk!}|$J!&Q,$!#VJ-w!#VJ2w!#VJ2w!#VJ1!sb,y!sb3y!sb3y!sb+!#Si+5!|t%!#Si+5!#W+0nQ9{!#Un-9xQ9n!#UA+6f5O4S:x!#VH-m!#}0$!sX+z!sX07f6O4S:y!#Us+!{4$!$$P$!s5,8!#Tz&!{R&!#Uy'mf9!#Uy0:!u6'!#Uo:m!ss,Q9!#i4$!$ZX'2pv!#Uq,L!#a/%|!#Q@/1V!#M2&!#M-+bQ1Vf1O2S:z!#JgB!#;U[!#;J,mO2S:{O3S:|Q8hQ!#;:I!#;/$!#@f,}O7S:~!#>;':~!#;2B!vK/f0!tV%;!&BP-f0O2S;!$K#-f1!sM&!w\6112cf!'/G%+05;O!&g+$Bi3K!#kq$!|{%Ki3L!s6%!|o%Lf9!|c-9!|oA!|i8o!{+%!{t0{!{t0!sO+:x!sO2!s7$9R!uY/7!#:J$!u|,7!|C1oQ:y!|C3o!{i,8f7O4S;3!|C,!#8%+!{n$!|J0!s_-9f8O4S;4!|J/!'S}$9!|L,!s7%:!|N,!'Mr%V!t94;!|W1<!|WA!s_-!t'-!'Qv+!|e/!'Ub,!vC$}!|g<!|j6!#U0,2O2S;5f1!#U0,;6!}#w!#uv$!|f+S;7Q!|<$;!#M`+;!#DHI!uM'!|E+f1O2S;!$Vm$S;:Q!|=-9a!|39!#?]$f0!#>1-!#iv$+03WO!&qn$B!|;%!|1&;!{}-;!|1Vp!zr%!{O'!s<+;3!s<$!uF,9!#ek29!{c1pQ;4!{c3p!{&,:f9O4!#8},1]!z{$!{Y0!sU-;f:O!{V-Q1e!zu$!s3+<!#8%'1e!{J+Q1]f=!{C1>!#8tA1]!sq/]!x0/!'bO%!ui&j!{1N!zj\;!#8$G!#M@11\O2S;;O3S;<!{-+=!#OS,!#:$\;<!#:1&iQ;;!#av$!#9}-;=O7!|+IS;!$z\%Q14Q;!#gY$KQ1df0!u6&?!#@-/Q1df1!s@&@Q16f2!s3&A!zB0Q;@!#IZ/!|Q+S;Bf0Q1[p,3inpp+058!|L8=!|@-=!|LL9R!|$0;!#?r+!|$%;!|$%!':K%1!z1&!sr$!#|F,21100!#w-$!sFo11!sF5!tz,2f1O2g047J!t|$g048]S;C!'$[$S;Dei3M3Hin!ud$M!{X%!|?&!x,%9rQ;D!w7-|!s+$1Q!#pQ$:2Q:3fmO4!s0$6Q:7Q:8Q!#mN'::Q!#li=:=Q:>Q:?Q!#k]I:AQ!#k%6Q;>Q!xm4=!xm0!#Ib$!#KQ$!#KF$!#K;$!#K0$:!s+$!{1$3!{1$3=!s+$>!s+$?!s+$@!s+$A!s+$!sz%C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!#3c-Q1]O2S;E!#3g,+02eQ3vQ1WQ!#F&/!#B9%F!#pr+7!'G:%!w|$G!${R&!sZ$!sM$W!sM&d!sM-H!sG&7W!sG11SO2S;I!|X,S;J!$h1$;GQ;J!xI0s!xI~!xIE!#XNE!#?<8!#o02e!#nJ@cf4!#n4,!s2:S;K!s5/O4!#@/v!#Io$!#_[+;L!#J`GiQ8lO3S;M!#J$/O7S;N!#kQ|!#bZ86O6S;O!s[R7O6S;P!s[R8O6S;QQ!#n4+S;R!ud~!ud89O6S;!#pj;;Q!#m-T:RO7Q:S!#lPK!so:hQ:T!#>R,;N!#c|_!#cL5pB0132!s+$3p!#c4J!#4_$0!$M/$!#PU%8?O2S;Tf!$~i$!#b_$4!#b_1;UQ1Wf6Q1Wf7Q1Wf8!#bL%5O2S;VO!#cK-;!$T$%f5!sj3X!#d2'9!#c9/6O2S;Yf;O2f<!sq/!#bj+!t5$Z!#cw$!#<H&4Q9mO!sA$!s7&5!u@&[f4O!#bg@!#bO<!#b7T`!#b7'!#b,$!'ib,S!#XF$GfMfqp+05@O?p!#;Z~!#;ZIg04:2S;\!#;0&p,1SQ8?O4S;]eQ;]!#9v/t!#9v,g04;>g04;cQ1!+/J+;^O!'eE$2g04<CQ;^O1S;_O2!#?p~!#?p9!#:/5!#\#D!#r]F!#Zz';!#v,+;`!#ZuG!'0f$2!#QT$a!#ZA0Q;_fD!#Z<&!wd$!y+~!y+/i3N5cstr!#[?$N!s+$!#Ao15Q12!+2[$;beQ;bg04<cS;c!yM'!#B0$!w64!#=6%!w;,!#u9D:{!#_M'!vl9!$3W%!~N$!$A-$BS;dQ:!#Ft~!#FtC!z&X!yU-!#xJF!#b}&!#P|$e!#?=&!z5BS;f!z8'!vV$16!#OB'g!#N{0S;hf0Q1[fF!zC~!zC<!s+$!z42!$qn'!#gX'1f0Q;F!#Gx$iQ1WQ!+4:&;E!s;%jg04>?S;kQ1lQ!+9E&!s@$lO1S;m!s=$oQ1u!$b7,f2O3O1S;np+050f2!#5J/xO4S;o!yr~!yrH!#H,=;5f1Q8eO4S;p!%$+uQ;<!#G'1q!#G'A!$`U,!#Wi+o!#Wi%!#G3,r!#ClB;qQ8uO7S;sO8S;t!{N$!'V{%{Q4|O4S;up!#AqE!v`-WQ15Q;?!$g2/;?Q;A!#?Q$S;v!sJ'@!%3A+8x!#X68!#>o$S;w!|E%H!#RO$fF!$Pa%!|M~!|MGO2Q!zv~!zvM!#`,S!x|:!%&TH:|!zf+xO7S;y!#=8+y!#gqPWQ15!#gn$!#3h%0O2S;zO2S;{!sD&!%9U,;2!y:9f0fH!#D$%!#XS~!#XSM;leO4i3O2HypB013OQ1lQ;jO1S;|!#K+$!$gI%O7Q!#DF+!$TT';}Q;c!s4%!#DZ%!#6,/v!#\l~!#\lEfQ!#:d&G!#:d~!#:dN!#AJd8l!#AJH8?!#AJ-~!{,'!+N2%!#;i%<!#Ma%p,1S!{D,!%D+%<1Q9hQ;mQ!#;S$1!#;S1yO4!#;P~!#;P[!#;@,!#8v%!#SZGQ!#7a2G!#7a~!#7aNf>f2f0O2!$ia$!}Z%<1O1S<2!}Z5!}D0O4S<3Q3if<!#jL$!$~G$}Q91!sP/WQ7aO4S<4f0!$}m&W!$rn%!s:%!s1$!%4]&!s:%!s1%!#qc$3oQ1V!sw0f0!$k]%`!~~/WQ3o!yX/p+01FO4S<5!#3+~!#3+MV!#3+~!#3+Lfmf=!%9o2!~1$3oO2S<6!%8p'!$wT1!#3df!#tw%_O2S<7!#<+&<!#;r;Q4J!#3j'<9!xK3KO4S<:!#ht~!#htMQ!#G^>!#h_&!#hX<;5!%ID-!s2GS<;O!%IYZ;`Q4w!$I\D!#dK-!#e+rx!tj<!#gi;;PQ!$V#5;`!#ceQ!#cY6!x76WQ1Xf!#bw+!%_=%<<!#b6+<=!sB&3!sB&>!sB-?!#c>84O2S<@!#bK05Q12f3!#ao9!#Ix0!'y,8!$DP'7_p,1W!%%Y,GfXfdO!'xY$!#9_~!#9_F4Q9Z!}y3LO4S<A!}y~!}yW!s%8!$e7<!s%+:DO1S<BO1S<CO1S<!s5$EO1S<FO2S<G!sb'\!s+$!%Up&<DO2S<H!%Uk%S<I!$eR&<J!tD&<J!$eR_:Hf9!#3I,!s218cO4S<K!#u|?:J!s[/S<L!sj3!sL%K!%6{1<M!sB+!s+0bQ1Vf9O2S<N!tg>9SO4S<O!$e`\Q<!$]{c!$\i+EQ!$a'$!#:Q'P!#_5N!$a`+<QO8O8S<R!#r<Y<PQ:S!%2LbnQ8q!tb/S!#8V~!#8VA!$d/<:Y!s@<ZQ!$gWL!$bjD!$]5+!vmX!$c%-3\O2S<T!vx+U!woak!t-$_Q:cO3S<V!$al0<W!t'`<T!su$!$d}'<X!vFO!#PVE!#nx'<YO8S<Z!$_'2!$_/\!s+$~pB0130!s+$1i3P4__x!$6y$P!#=|N!s%74JQ:u!#=F%9O2S<[!#=&-Q1WQ:uf:!#>X+!$H'+f9!#yq1<\!s?&:!s?3]Q1Wf?Q1Wf@Q1WfA!t>&;O2S<^!#>^0!s?$:O2S<_!$^K+!tg$`!#yx%;!$^N$<O2S<aQ15f;!s2%bQ<^Q<^!#??7!s+S!$^'S3P!#@AH!#K$,7a!$]q&!+lk$!$]t02pvQ3of3fHfMfYfep+01Wp+02Yp+04Ap+04kp+04op+05cO!+L>$!#A+~!#A+EpB!+Mj'Y!s+$!%5o20!%5o2!}S$!#Y-+W!#Y-+!%a<%<c!#Y-/@!#Y-0p+01I!$6z~!$6zL!|f1!#mg=!s1%!#>~1!#u$Cr!#:Ud!$2U,;s!$/Lk!uv8;vQ;UQ!$,a$!#J0&Wf9Q;Y!$,P6df3Q1\!$iY%8zO2S<d!}LR!}-0!}$-p,1W!#\v/fVfbO!{i$!#\z~!#\zI<!#\z5cO1S<e!#\z27af1!$HU%X!s+$y!%E#10!%G1A!sL:i3Q2FW!tM$Q!sR?212!$q_${Q3iQ<!+Hk%g04>Z!,'<02S<fg04?:S<gQ2EQ1lQ2EO1S<hO2S<iQ!s<%<h!#ix,!%?s6<jf0Q2Ep+04jf0O1Q2WQ1WQ2FQ2VQ!sC%!s1$!~j2A!~j~!~j\!s%/!#Mo6<EO2S<k!s:&<H!%{v-S<l!#M-&l!#M-+S<m!#M19!#Kd%I!%1d':J!$B{/<nO4S<o!#MQ'!#Ma&8Q:KO4S<p!#M2,:M!#4RP!%1~:!#{aU8n!$|C0<qQ;xO7O6!#E9`o!%3$/S<r!#I`Z!%4`\?O2S<s!%4X2<t!#JYC!%4=;!%3z<!%3_H<!%|y&S<u!$DQ'<v!w0`!%/Z-55!#PX,w!s}C<Y!#Kfk2<O2S<x!tJ+y!#Kfe<TQ:c!$[6%!#Jl+z!#Kc`xQ8hQ!#M_,{!vCN!$^q:!$M#KoO3S<|!$M#1!#L'|!s8$!#?$E!s%0WQ11!#~p%;zO2!#Jw'Q<>Q<\!%'5%!%&A$f=Q<_!#?K-S<}Q<[Q<@!#Ji%8O2S<~!#Ji%:Q:bO2S=0f;O2Q15f:f;O2S=1!%&--f9!$Vg$=2!$]h$!s`%!sO%3!$fn$!#K-~!#K-0!#@x?!#Jj:!$jU2!$Fo%KfZp+01Lp+02Np+046p+04`p+04dp+05XODp!#A_~!#A_IQ<j!yk%Yi3R2X!yY$3R!#JxBi3S2O!z3%Sf0O1Q<hQ!$AM+!#?Z3Q;d!#}#/{!#?0~!#?0F!{_$!$@HS!#:8Wn!#:,2=4!#5#C!#py<pO7S=5!sg+<Y!#3EI>S=6!un&!#VD$0!#VD1=7Q1WQ;a!$2:%!+w~$2S=8!|b:>S=9f0Q1z!$wR,Fp+05H!$#s~!$#sLQ1VQ!$Ab$!,OW+!$;E+!&Q,$=:Q;kQ;m!up$n!,OW/!$58'!,KX'=;O2S=<!$,6%f0O!$,:0~O4S==!{<~!{<KV!{B7!#S%38e!#EU-S=>!#S+E!#=yC!|-W9U!|-4?!|-Z!#AkB8hQ9U!#>F&=@Q4x!$]3-y!#<yW>!w=0;{Q<?!y['!#wH$=A!$Z=$WQ!&>G-Q9mO2!#:z;!#:V6>!|{3!$<N&fIp+05K!%sa&!{d$!$<U~!$<UEp!#Sw'=:O1!#St1!#9'+i3T1s!%f%$3T00!%ne$_111!+qN$3TQ<jQ<fQ!#R72!#9S2!$=:&=B!#R5'k!#R53!sC%!s1$1WQ2GQ2U!s:&!s1$!$1P~!$1PC!#y,H!#R?3!#R4/_!#R4+=C!sP&=C!#x<C!#vS::O2S=Df:!#vG,!s2-S=Ef4!sV&<Nf6!#R#-!#R\3:Q:H!%_/5!sE'5Q:JO4!#Rk~!#Rk?!%$g%!$Ng$S=F!#n//!#SNG!$OP&8g!$ON,!#SSbi!#SS0=G!#SSY!#RZE!#v5X!#R,+!#MfCw!#RLe!#7_,H!t?D!#:GC!#PbD!#P5D!tV-!%7l\=F!z$I!yz$=F!&85+!%/@+!#Pg~!#Pg/3Pi3U5__x1!s;%U!#;G%B!#P|O!s%%!$o]$d!%01%!$]{+9bO2!#Q9/<!#F,%;!#F,2I!#QE$1Wf>!#uU%1Q1!#tf$=J!#i~/<^Q:v!#QV%:O2S=!,=C$6f<!#uA$=O2S=LQ15f<!s2%MQ=J!%9:-!s[$NQ1df;!$ay$=O!#Q`&Q=O!sp%1\O2O2!#Qf~!#Qf6!#un$3Up!#QrZ2pv!%-1+!#R$2fGfOf_p+01Qp+02Sp+04;p+04ep+04ip+05]OFp!#?]~!#?]J=B!{#%Xi3V2X!$x`$V!#l3Q!#RI9p!#RC3!#?f7!#J'/|O4S=P!$Ib~!$IbB=6Q!#N^9I!#N^~!#N^M!v>~!v>F!$Lz,M!$lf~!$lfP23Q;jQ9hQ;nQ=;!#}2%!#Q&$2!%;M$O3!#qL2@O4S=Q!#Q/~!#Q/O!%4}Kc!#D@$!&m3E!#}5E!#Q/U:g!#Q/1!#Q+Y:hQ;O!#PW-!#~<`!#~&71WQ;Zf6O2Q!#}RT!~c2!$ky/!#PJ$L!&Ld&!zG$!$Hd~!$HdAp!#PF$!$eg3!#7%+!#P<?=B!#P<E!$[v+=R!#P='l!#P=4R!#P=5R!#P=&g04?ZS=S!t++1SO2Q<g!#\Z+!%@0%=Tg04@AS=U!s>2V!sV%=TQ=!%N|'|!sC'WQ15Q8@!sY&O2S=XO2S=Yf0Q=TQ64Q=WQ=X!~g3J!#}5~!#}5t<H!#}>0CO2S=Z!#}5/=[!#R#&[!#R#I:I!%A0/2Q!#|b4!#4708Q:JO4S=\!$ITG!#fgB!&Q,-=!$CtC!#O;D!#xwh!ta,^!sug!%}R'=_!u6D!$ELC!$DiD!$D<D!tV-!&UB$O8O8S=`O!#v^~!#v^L!,U2%S=aQ<<Q<}Q;VQ:rQ<`Q<aQ!$AN$15Q=Nf;!#uA~!#uAO!#JI9!%<~$!#JD2FfRfcp+01Up+02Wp+04?!#J?&4mp+05a!#uA~!#uALO3i3W1L!x9$Wf0O1Q=VQ=S!#6h-Q<gQ=XQ=U!#6}0b!s@,bQ!#7-$XQ67!#7-8MO4S=c!#F[~!#F[B!z7&!%#iT!$$cEnQ8l!#Vw%!$2_'=d!}7+=d!%#UP5Q16f0!$wi$!%Gw%;Tf!%#:9!#<2,fF!%#>~!%#>LO3i3X1R!yj$X!yj%bQ9gQ=Yf6!&rL%2T!&n7/!&rU,!'<,$8FQ!->+$!v8$2fmQ!'<H?mO2S=eO3S=!-9S$1Q2Pfm!-?K>m!&qi$mO1O2S=g!#uQ$hO2Q!';N$=fQ=hQ!';I@!';9'n!';9,i!uN-!{_%6Q!{_~!{_E!#\mHf!$dm8<FO1S=i!'<^':E!#?r0j!#@O3!$dt3:FO!';V/S=k!#@O&!s/+j!#@X-S=l!#@_A<L!#@_1!#@M0!$cx'Hf5Q<N!&no$f!$rJ2!#A'29Q:K!sQ%!~pg!$9>$<O2S=m!%Za$=ng04@]S=o!#3'+!#?`_8iQ=oQ=m!srK!#P4l!&GX+`!|M%p!#zM3q!t],!$>BV!#kB<!#BjD=!';3'=r!#kUKY!#D3e!wQ+S=s!#B}M!t?W=!#G~$!'@Kg=mQ8qQ!'@,5!yG:!&Hf`!&H:%!yX%>O2S=!#r-+u!tJDf!vvO!y[9<!%D8$!#G9+vO!#m6~!$ct6!#78F=UQ16f7!#>C+=Uf2f8O2Q!$by$<!#lY,!$bo73O2S=w!#lW+16f=!'BI'6f8O2S=!'BI+>!t<%2zO2S=yO3!#m1%<!$>|'>!#m-$!sf$5f>!s/%!t7$!x3$z!#<e$!#mD$Q11f=Q16f<f>!$'X=000S={!#IN~!#IN&!$cq6!#l{M2Qp+01D!#?5'Q2P!s7&fFfIfffup+01Xp+02Zfzf{p+04Bp+04lp+050p+05d!$cu~!$cuLQ=h!''I'!&u=&!#C%$i3Y1li3Z1g!#\=13Y1113Z!sf$Tp!#JE'!sL?Q=Rei3[2X!%gf$!,Nl$X!#n8~!#n8,!%Dx6}O4S=|!#n9~!#n9\J!#n9~!#n9M!%Cj$23Q<1Q;k!#k353!#k3&fE!$a;1!%?/3p!#bzIRQ3if@!%?C5!xD7!%?N%=}!%?N4!s:%!%?N0!s:$!%?N6!t&8!%?Y,!#d]GWQ3oO4S=~!#d]&5;!#d]4~!#d]5~!$5t'!#dX-W!#dX4WO2S>0Q!#dS-!s9$1!sQ%>0Q>1!#dS-!sC$!%~I'!#TT&>3O2S>4f0Q>0Q64Q>2Q>!#p<3YO4S>!$7R~!$7Rd<m!#J-8c!#cU2!#cP2!#J%,!$6h+>6O4f3Q!#cgH!#c:f!#bCD!#HV9<rO6S>!#ISZ!s_/!$`3o=^!%'fU!#b[-!#b]~!#b]D!#bT%@Q;XQ!&^E$!$/[-!&^;0Q=JQ=KQ=LQ!$/&%5Q=3f<!#bu]!#@SY!#@M>S!#b{<W!#b{8Ufbfrp+01dp+04Np+058p+05<p+060OEp!#\6~!#\6Kp!#bu+>1Q=S!#52-Q<gQ>3Q=U!#5G08!s@+>8Q!#5P$3Q67!#5P8\!#r}~!#r}W!%W4<!|o:9!#NNC!#R;D!$Y4E!s_E!$DV9!%J#X<Y!#3g3!#o,+!$P]S!~{B5Q;9!$ZA,1O2Q<=!$Q'$!$~J/!%IO49Xf6!~h@!$Q+7!}~<!#J|$!'Eq%FfXfefu!$~9~!$~9M!}A%!#fL$>8Q9gQ>4!'gE593Q!'fu-95Q96g04ADS>9Q97O1!$?T$12!,U3$!,V{$k!s+$!'em%98Q99Q9:Q>9Q9;O1!'dD%9=Q9R!'cL$!'b|$9?Q9@Q9Rf0Q9AQ!'aV$9CQ9D!s:&EQ9FfJ!#h='f@!'[c5A!'[cJA!'[c&!#hc/9!'[c+@!'[c0>:!ss>@!'[c'9O2O3S>;!#i&+9!#i&85qO2O2S><!'[]6@O2S>=!'[]1AQ!'[CA@!'[C-@f@O3S>>Q!'[>&!s1$!'[>%@!'[>/@Q!'[>6>=!'[>5=O6Q>:eQ8HQ>;Q><f5!#6~120!$&}~!$&}f!#>m$l!$U=C:J!$U,/!#hm6!#Ep0:Q<NO4f:Q>6!#hm?!s\3=D!s\$!#hztGO2S>?!%Fg&]!zX%@Q!#h}q>?!srg!#eF$!sr+S>A!#H,Y!t4@>?!#iM2>B!#HWZB!#HWC!$V0X>A!#HWJ!#hbD!v'A@!#h@l!vw%!#h@4!#ea~!#ea&!$Sh^!#ej$8f9O2S>C!#el+9O2Q<_Q=I!#d{%<!$S^1>DQ!%J'7=O2S>E!#K32!#eF%f?O2Q!#ex,?Q=yO3Q!#d_~!#d_2!$RbA!#@7%!#dh@fO!#de-fOO1fZf]flfyp+01Jp+02;fFfG!$Ra&5Op+05Sp+06GO!%H,$!#^X~!#^XF><!#db,!yH$q!s+$r!#cXGs!sLHt!sL7!'^l@!s+$!'^f'9cQ9dQ>9Q9fO1fUQ9i!tz&!'\s=0!'\s-tp+01f!$A&%pB!'\v+!#gL-!#gBf~!}b$!#g<~!#g<8WQ3o!$&i~!$&iM!#3q,!$O>7<;!&uI-!#]7C!#N|C<!#vXC!$iI-!#:xO!$j&D4w!#P&W!$j&L!sj;`Q;P!#9T,!%']$!#9NQ!%\UH=7Q=8Q<?Q;WQ1WQ=Af9O2Q;V!#7?Q!%YA81z!&Tx9fFfIfVffp+05YO!u>%!#6&~!#6&Eftf@!&#b1!&#W=!%~14RO4S>F!}Y~!}YO!#Z7?!#Hf0!#J76=>!$v~-!%}}/!$w>O!{E=!%&J/!~{;!%+#C:!$JnC!%Y_O!u<Q=@Q;!%oW-;!#gJ^!&bk<!xD<WQ1Xf3!#[7%!#g6$!-TE'!&a7$>Gf<O2Q>G!#BJ]!&`L;!~=1!%}v%!$\F,!%~$-KfNf[fkp+05^O!}b$!$\K~!$\KH!%~15SO4S>H!}y~!}y]!s%8!$@H9=iO1O2Q!%}E'!$?H+!%}7S<N!%'y:f:Q9SO!'cV@:H!sd<3Q<n!s9$!#3w%E!#UoM!%zA_T!#3~~!#3~+!%zX~!%zXD!#S}>!s@;[!%zXo!$[0~!$[0+!#7@<!'[0/!%x08O!#TS~!#TS0!#7vG!s%7!/9-&f:O2S>IQ<_!#7Y-Q1WQ>If;O2Q;UQ<_!#Su%4f<O3Q>D!s5&=!#U%0Q1WfBQ1WfCQ1WfDQ=z!#Tt/>E!$;F%;!$;F'=!$;F$>!$;F$=!s/%!#9^&=O2fIO2Q>EQ>E!#9^I!s+M!#UTm!#:Z?!%x7K!#NS+!%xA,LfOfPf\flp+01^p+04Hp+052p+056p+05_p+05jOLp!#;@~!#;@IpB!%xEV23Q<c!$5s8B!$5s'?!$5s2e!$5sX!%pN$i3\3WP!|o%\!sh$!%pUCi3]2W!#T|$]!#TLF!%pUN=}!zT%g04B[S>J!y%$!-fH%!/m3$!%WU'+01mp+04J!%$c~!%$cE!#3M%!$a-y!%e1&!#k&5!sfIm!$an2>K!#78HS>!,?h%!$af':b!$af+!'T6$sO2!$am8S>Mf0!~9'p+04\!';]~!';]N!wn2!#Ac%!ws,!#mmA8h!&xDF5!&xD3>N!$/c&5=O<Q;\Q9kQ9j!{4'O4S>OQ!{V&Q22!{T,!#]>2+01!vo$KQ!$EG~!$EGD>LQ!xR3]!xR~!xRO!v7~!v7E!#?U&!%c-S!%aW,;`O8S>P!%aXG>Q!t@'WQ1X!%m#$a!}G4>S>R!$J<1!$J:$!wx~!wxM!#=^&3X!|%0!{a2O4S>SQ!#8b6!&`Q%!|%'LQ!%`b~!%`bC!|%7^!|%~!|%P=!#;q~!#;qF!{~T!',PM8hQ!',BK!t[$!'4Q%Q!',52!%?J$!/Ok&!|+~!|+K7f@!|%-!%^{'>TQ!%?+~!%?+F!#Y8Y<B!$rR+FQ8W!$qu+>U!sX&>U!%3FI=E!#XD/!%]a4!#Xw%Jf4!%]l%!$O6;!sR+K!sy/O4!$r+3:!s62!$rg+O!&VnZ!{DF!&ij+>V!#TeAg04D<!s?7O5S>W!|aO!&/4'O8!+;f[!$qfE!+:$<!#FgD=p!$l`&aO2S>X!&,e1!t$X>XQ8q!us,Q!$rKL!u#F:\Q=mO3S>Y!tw1!#[YB!&Vi`!'TT$>Y!t<K!$IpC!+:#D!$p`E!$Wa+!%_y9!$w=B!uM%:!%_9~!%_90p!#\q4!#\VG!+OH+!%9,2!#\4%8!$272Z!$qA&Q!%9d$!,MI-f:f;O3Q<[!$JS216f7f8!'P1%!&1\$;[Q=NO2Q!&1]$=0f6O2Q=1Q<_Q14fD!s\&:!$qv%df9Q9s!$ph@!s+D!#\Dgf!+}d&!+^/$2S>[!%H>%>\Q8}Q7a!+rx,v!+kN$vO1!%;N:Q1Qf2fYf\p+01Kfmp+045p+04_p+04cp+05W!$WA~!$WALQ14Q>\Q15Q8@!+[S%e!#GA,!%L}&>]eQ>]Q3ifE!$i\5!sT+!$iQ%>^!$iQ4!s:%!$iQ0!s:$!'%y7!sw+!$iF,!#r>1OO4S>_!$/l~!$/lU!#?x?=ZQ8W!#?e'`!#?e&`!%w-O:Kf7!#?k,!%2^>7!#?w+!sY-O!%2cF7!#rn%O!$Hg`!&@+$!&g2'!#7kC!$F[8=GO6S>a!#>QY!s_/!$$P9!$gH<!$g|>:j!$F1~!$F1,!&G@$!vdL!#@VFt!#a#+n!s}g:aQ8hQ!%/%'!v/D_!#<zCT!ypH!+L&r!#<x22!&keX5Q9af4!$_e-!+Jx&Wf<!$_e2<[!#;u+5!#;u-B!#<{$!+I-~!+I-'!$7Z:5Q>[!$w~%!$km-!&ij9p!%P,$fKfSfhp+01Zp+04Dp+04n!#pS'fOCp!#;@~!#;@J!#:V/3oO4e!&`:Y!#n]H!&``@!#n]0>!&oq%Q3ifF!%#=7!'h$'!#<a&b!#<a5b!#<a5b!%#4;!sy,!#<c+fLf=O!sy$!'|['8@!x~&;IO2S>cO2S>d!sH&>c!tk33oO4f0!sB%f!uX%Yi3^1!v}$3^!v1C!wX/W!wXM!$H]S!wXEb!wX,G!wX81SQ8?!wW-e!wW6e!wW6e!wW<!sx+!wV-M!wV$!w73!tJ,!w60!#Jk$^!ubI!w1~!w1Re!w1%g04D`S>f!#3[$2O2g04EBS>gQ3hQ41!s=+S>hO2Q>hQ43Q!sC$g04EeS>iQ!,%K$!,&E'!,&&'!,%f'9pQ!,&<2!#Fp'jQ43Q4f!,%s$>kf1Q9q!sT5!x\%Q9qO3S>l!0H\0O!,&N'!/%t$hQ8HQ1WQ>O!s+$S!s+$T!s+$]Q4MO2S>mO2S>nO2S>o!$&v%WQ<j!x[$}!s+$!sO'pO2S>qO2S>!/kY$WQ=B!s+$R!sG&sO2S>!+]+&<3!s<&uQ1WQ4M!s4&vO2S>wO2S>x!,Jl$>OQ>of:!s1$SQ>n!$m0$>TQ>mf8!s1$]Q4Mf7g04G5S>y!#\x'8HQ>rQ>xQ8HQ<jQ>qf>Q8HQ;}Q>pfA!s1$!s`$CQ!s['!sY$tQ>wQ8HQ=BQ>sf=!s1$RQ4Mf<!sN&!sL$uQ>v!t#$3Q4Mf@!sA$Q8H!u>%Q>y!s7$S>z!t\+!xiP>jQ!,/A-!&E%&{!~C$3if6!$s1$^f6f1O1Q>bf=f2O1Q=}fBf3O1Q<4f8f4O1Q>e!xO?1WQ>^!w?&{O2S>|O2S>}O2S>~!xZ;1WQ>b!sZ%?0O2S?1O2S?2O2S?3!xe31WQ=}!sR&4O2S?5O2S?6!t#'!sV$<4!sG&7O2S?8!sB&>e!s<&9Q!y%$?:O2S?;O2S?<!y-,~f?!y-'}!xL%>TQ>|!w|%>]Q>{f<!s1$^Q4Mf4!xW+!x5'?3Q?<!y6&?2fC!y6&?1fF!y6&?0fH!sh$bQ4Mf3Q!yv1?6Q?;!y8$BQ?5fB!s1$RQ?4!yv%!ur$f2!yv0?8Q?!{3$<3Q?7fE!s1$4Q4Mf1!yv-!um$!tF$eQ4Mf0!yv%!ye,O4i3_2H!+^o$_i3`2H!+_4$`i3a2H!'x0$ai3b2H0!s2$bpB2129!zET>l!zE:n10212012Z!,;v&!$00+2!#6>$ZQ!#5FWg04GQg04H`!%l2,1WO3S?=O1Q8?O4Q43Q>kQ41g04J2Q?=O1S?>Q12O2!#5h4Q?>!#5g+!#5d<e!t|Jg04KAQ?=!,L^$??!sh,S?@eQ?@g04LSp!0y{-g!0z$'t0p,2t1p,2t2p,2s0p,2s1!0@Y&!155$?!0@i'!1'c&S?Bp,2a2p,2a3p,2a4p,2a5p,2a6p,2a7p,2s!sv$3p,2s4p,2s5p,2s6p,2s!sD$8p,2s9p,3s10!s+$!tR$3p,2t4p,2t5p,2t6OOg04MZQ1O!0?f$?CQ2sO2Q44Q2s!0;r&4NF!w8&DO2S?E!$jd$2sg04OXS?Ff0g04PcS?GQ?CQ19Q54O1S?HQ>yg04QFS?IQ?CQ?HO2dO3O2Q?E!,{B%sQ?B!st'Q?Ff1Q!sj+2iO1S?JQ>yQ!se&J!se+BO3g04QiS?K!tu+!0zm$?L!wI$g04RES?M!s3$O1!1'g$!t1%2!t1'_!t%,1_!t%+LO3Q!s|/2uO2S?N!xL$Q!sw$ra!sw13!u&,1;O1!s|-!s7%!t%+NO3Q!#7A$4cQ11Q2uQ4=O2O2Q2wg04S]!0ze+!sK/g04TPQ1P!,_U%!'Yz~!'YzC!|n$!#zsS!$Yj=!#U|?nQ4ug04U9S?!~8$<7Q1PO3S?!,-I'?QO7S?!$N;+?R!#{PG!/[}+4=O2S?S!w8%;a!&dj$!s;%T!#{l32u!+%x~!+%xNi3c2RR!s2$cp+04?O4g04U\Q2uO1!y9~!y9K!#b]4Y!#b>+S?U!#b?=!#yZ+!s6%9S!%JK/?V!#bB55!,:#,!&<\E!&T]a!&~b%!'HA'?!'J:aV!$@A9!#_?Vn!#v`O!#t<,>K!#]Lb!xg3!&{x'!$A;+5!$AL$3!$Nu$3f6O2Q;Y!sC+9sO2!%=XA!}E+!#\A:!-#-$!$3Q$!&Ob$Q!#[h,+01Vp+04@p+04j!#[X'!'=$~!'=$M!#r\%!,^U+9jO!16e%?XeQ?XQ!'`L~!'`LCQ!#8KW!|+-:}!#7DG!yK$0O2Q9|!#7#2!x7-4A!#71~!#71LQ15Q;C!,v/-S?YeQ?Yg04Vl!$Ey$!0|G/!1$+/Wp+02<!,OF%1!'iw'Q2oQ3s!,y>+e!$HYf8r!~u'!$HY:4R!$HQ&!zI$2Q3sO2eQ8H!%C}%7yO2Q7u!%CB%7y!&+7$!%B7,7vQ=eO!-PY7m!-OB%O3S?ZQ!-OB$=gO2S?[O2fiQ8HQ?ZQ?[fefd!#L_$fcO4p+03Gp+03BO>g04XI!0YW$!|0+??O3g04Y]!vw$!#zu&P!s;$[5p,1mO1Q!#wG~!#wGF!#5p2!#;e5O!$8,+!,o,'S?\!sE&?\!#wDC<Mf2Q<O!#vT,<K!'fc-O!$6gZ!$6:CQ!$5w,:XO!$5M\!&l7ES!$5M]<sQ:P!#su$!'=''!suX!,OO$!'fQ'!&m>o!'>cbiQ8hQ!#GT+OQ2k!#BQ$]!#v_g_!#@9O!&nBf;L!sH,!ti@|!up$!u]'O!$5'~!$5'%!&Wq4!s%2!$4q$>I!#@L-Q:t!#w'&Q15Q>C!,7X$!$4T&9f:O3Q:v!#wB/!'be'!+]\$f5!-hE$?^Q15f9!,BH,9!#B>$:O2S?_!sC%!s2$!'c@&8!$Y]$9!sW%=!1$g4!s+P!$4bY2>!#nR$!$4<'!%@A;abp,2pvf2!#wm2f!#CE02p+05c!#ww~!#wwM!#CJ$?D!w1$!wo&aeQ?a!%r}&Q!1dG$?b!s7$!$ns$!1DrE5H!-Z6+!s$1S?c!sy&d!sv&;EQ1K!#fM%!+fJ$Eg04\K!y?'g04]]!tD7EQ!1kg$!s$-2!t&$!ss1Q2^!sq'Q2^Q1\!sL8g04^nS?e!sQ+?eQ!0mt$!sQ&!sN,`ES?f!sN,f!sN/!s$'S?gO2S?h!-B7/6!$rV&!-k6%1!t<&;E!-k1+?!%BS$0S?jO2S?kO2S?lQ11Q1\!&a\$O2S?mp+05HQ?bQ!%5H~!%5HCQ!#>`F!$P%%[!$Op-!%&0A!#S606!$7,+!'-W@6!%&08!$6o,cO4!sj1!#T'd!'woa!#SV$!'&+'!t<DX!t<`9UQ8hQ!,1Y'!srC!'w}J;;!'w}0?nO8O8S?o!#:mfQ!y{5;!#N6&4!#9C'6!,Te/6f7!s/&Q1df4!&~L%Q;Y!|W%!#TeG!#9,I!#Tq,!#I`,!$t{%!,+j'1]p+04Gp+051p+055!&17$iO!v#%!$\u~!$\uFB!,1q&Q?lQ14Q?hQ?kQ?mf0Q?hQ1WQ?dQ?g!s7&!s1$!$DH1XO!+i-~!+i-x!#Q;@sQ1VQ?cO2!|@9?n!#UtI?cQ;!&@?&\f1!#e}2!+Np'!$bn~!$bnLB!%$d'9!%$d>013b!yE%k!#;#%?j!y4%21Q?iQ1WQ65!#;2+1!#;20!-}z%!sV%JQ21f3!0g$%!sY,4!sY1!-}J+!sE%5!sx2o!sv'!sE%7!sd23O2!0g;79p+05I!0g;49Q!0hk'9!ti'!s5+!0hh$f!0g;%!tb$1Q!-Sq$!0r\'!#Xf'!-U3&!-S&'5r!u@'9GQ9H!u+%9IQ9J!|b3e!&sF~!&sFxV!#Uc'p!#Uc&p!$N%I:L!,|T/2Q<o!#=`-ef8Q!,|'H!'?6D!#;4:!'$CVW!'$C;!$LMU!$dn<<Q!$Lgl!$bHD!$aTD!&S6O!#>F+!#R;t!&6}S8Q!$_`$!$J</!$_N0:v!#l}+7O2Q?_Q?`Q15f9Q1df7!#?4&<[!#7{%9!#QM~!#QM22!&PXTQ2PfT!$^i'!+'`%~p+020p+032p+04Zp+05Dp+05HfLp+06<!&s&~!&s&L!#:0$i3d2B!xd%d!%;tAZ!sL$`!s+$a!$A^@3!0zy%!sLH0!sL7!%k++!#;V$!,Lh'0!,M02!sF'0!sF6Q?mg04aZp!2$w,p+04b!#8`2Q!#BD~!#BDD!%%3450!&rT~!&rTM!1go%g04c7S?qQ!1mx$!$/<%9kO2g04d7S?rQ9jO1O4!0h1&g04dWS?s!2,='!/B%$4S?tQ!/F-$!sB/!$Ib$!}r%S?u!sB/!%7R'?vO2S?w!t^%Q!tY,?AQ?rQ9m!tL+S?xp+03LQ?tQ?wQ1WQ?uQ?vQ?xf0!s1%g04e^!t,/f0Q>NO5i3e3WR!{O%!#5y$!$J/cQ?xg04g:!t<%!%og34junkp,3OUTQ!%Z?~!%Z?CQ>QQ!%4]7_!zG~!zGO6!xg4!$;3%!&6W&?r!%4e,!xz'g04hUQ3_Q3`Q3s!s]$!1z9?!1zf$p+03HO=g04j3!yz%=!sL$!sv$kES?y!x=%!'Os$3inbp+05RO4g04l^S?z!tq&!sH/O4Q!s]%Q1eQ1h!#tN$4Q!sR+!s=%!si$mj!u$%p!1yz2!sv%Q1[!%@163mp,3CURp+05F!u3$oAQ2C!sk-!sc<!t%$1S!tD%O;g050U!tb$5=!1I['p+02oO4g051m!u%'5=Q8Z!1J6+5Q8HQ1Z!#I/%;_Q2{O2S?!,%D$WQ!2Fb2!sD%|O2S?}Q!1F`$!1FR$!1FD%VO2S?~O2S@0O2S@1O2S@2O2p+05UQ8HQ?{Q@2Q!&X2M!|+/!|P;!#R~~!#R~G;eQ4u!#qr/1aO1O3S@3!#\K3!$;=C!sn1?O1!'eO'S@4!#SnG1!%KM$!#fZ$cO!'xe%!x%$@5!#Sx0Q;!%Ud%!$&o~!$&oL8HQ?}Q@1!zS$yQ?|Q!&^M~!&^MC!#6_;e!%@5~!%@5M!|W~!|WE!%I8[!#}P:p!|+G!|a+S@6O7S@!|i,!|+E!s+$!#xI'Wf1!$D8$1cO2O2S@8Q!|,1!#K$$f0Q1y!xm~!xm]!$V=$5LQ@0!s/$JQ5K!|?~!|?O5K!1^K'p+036!|>~!|>z!$2m|!|>n?Q!#e\-Q!{fIS@9!{i/?SO2Q?T!{_5S@:f0!yl$!x8~!x8Z!{a&OQ?~!s/$MQ5N!{a~!{aPN!1fS'p+032!{a~!{a~!{aqQ@9Q!yd%M!v;~!v;\!yd&RQ5V!s/$PQ5Q!yd~!ydPQ!1l^'p+02n!yd~!yd~!yd{P!v;~!v;\!yd&TQ5U!vFs!v:-!vR/!#9g~!#9g-!#B|=g0535Q1VQ@3!#xt$!$%7+@;Q4p!#:F,@;!#C-QQ15Q5Sf0!%pd+5S!#y32!#C2'5U!#R]/j!|?~!|?~!|?C!xw~!xw/!#H+-6!#?DJ<!t=&@8!+Jn%c!wq7S@=f0!|4$!wt~!wtZ!$vx+O4!2vB%!#Xp%g053XS@>!,u6,Q2{O2Q@2O2O!2jM%!2en'550Q3NO1S@?!#}e%1Q!sb$Q@?O2S@@!sb%1!-_`+g056I!sZ&A!$%_$@A!sL$!sN1Q58g057f!sQ&BO1S@C!sV&C!$mr&!sV0:Q!sL%D!sL&D!sL8@!sL&E!sL&E!sL/5Q5SQ5>!sI&F!sI&F!#MV%!s$/eg059>!tk&GeQ@G!2/y%5D!sp&!/kA%!2/t+!~6$!s4'Q19Q3]O1S@HO2S@IO2S@Jp+02i!sk$!2cr$5Q!2eY&5B!2e@%1O2S@KO!20`@1!2wi3@Jf0!sv83O2!ssB4!ss4>f!u=+g05:_S@LO2Q>g!$%=&!uY'@LO3S@MQ41!s:02S@NO2Q@N!%2m%@M!th/43!s1'f1Q49!s6-!sn/g05<8S@Og05=PS@PO!v6$Q!uK%!1OX%!2_N/!$D1'!s5':OO1S@R!$EL8O2S@S!tI:Q!tD$>lS@!/In$@U!tD4!tJ/!s%1!tD%V!tD=W!tD@@IS@X!sO%Y!tD1!uS1!tA/!uZ?Z!t<@AaS@[!sO%\!t<-!vl/!2cf7?O1S@]!tD=^!tD@C@S@_!sO%`!tD1!vu/!tS1!t<?a!t<@D]S@b!sO%c!uZ7:!uf4:Q@VO1S@dO1S@e!tB9f!tB@F9S@g!sO%h!yR@!t<%!t2:i!t2=Q8]Q2!2yy$@jO2S@k!vg7!s%4@d!t86!t:$l!t:-g05GUg05H3S@mQ?H!#57,S@nQ@m!tX-HO2S@oO2S@p!tP%g05HP!2>_,O2S@qQ!2th%!%-L0S@r!s73s!s701S@t!s73u!s73v!s73w!s73x!s73y!s73z!s71!#68%9O2S@{O3Q@Ji3f2ZMpB113ff1!#5#29Q@{O3g05IhS@|Q1VQ@!&5f$!#8u-f0O2Q15f0!vS&!-\u&`S@~Q8H!#9G-@LO2SA0Q15Q@L!sU%A1Q25g05JFSA2g05JlSA3g05KRSA4O3Q8MQA2QA3!s+$2p-0f0Q4M!-O{$n0112a0003!uZ%!tE$_Q>yQA!-XK$9RQ9gQ9Rf0O2SA5pB!&?w'hQA0dQ25Q!tC$L8SA6Q!t>/6!t>/9R!tA%!t>G!t41SA7QA1dO4!yO+!%G,'Yi3g2E!-nc$g!$S'$lQ@MO1!#:C-Q@OQ!#8q$!#:C6!sB&3SA8Q@QO2Q@Q!#:7%A8!#:7;@SQ!y>3!y,&=O2SA9!y,$!y#+!so1@SQ!sG%!xz%!tN%Q!xU5!u''SA:!xZ$!sO'!x_$;QA7QA:d!s,$;!v:;h3Ek!$,f$h!v;'A8!v;6T!v;>!0CQ$A<Q@UO2Q@U!v;'<!v;=WQ!|d3!v;&AO2SA=!v;2!so0@WQ!sG%!v;+T!v;;!#<m$A>!v;'T!v;+?!v4$>!v;%?!v;;i3Ek!$cx$i!v;+<!v;6X!v;>X!v;%@Q@YO2Q@Y!v;'@!v;=ZQ!#422!v;&EO2SAA!v;2!so0@ZQ!sG%!v;+X!v;;!#>d$AB!v;'X!v;+C!v4$B!v;%C!v;;j3Ek!&w4$j!v;+@!v;6[!v;>[!v;%DQ@\O2Q@\!v;'D!v;=^Q!#7X2!v;&IO2SAE!v;2!so0@^Q!sG%!v;+[!v;;!#@c$AF!v;'[!v;+G!v4$F!v;%G!v;;k3Ek!'?L$k!v;+D!v;6_!v;>_!v;%HQ@`O2Q@`!v;'H!v;=aQ!#:~2!v;&MO2SAI!v;2!so0@aQ!sG%!v;+_!v;;!#BZ$AJ!v;'_!v;+K!v4$J!v;%K!v;;l3Ek!&P`$l!v;+H!v;6b!v;>b!v;%LQ@cO2Q@c!v;'L!v;=fQ!#>L2!v;&QO2SAM!v;2!so0@fQ!sG%!v;+b!v;;!#DY$AN!v;'b!v;+O!v4$N!v;%O!v;;m3Ek!/5K$m!v;+L!v;6g!v;>g!v;%PQ@hO2Q@!%YL&AP!v;=iQ!#Ar2!v;&UO2SAQ!v;2!so0@iQ!sG%!v;+g!v;;!#FR$AR!v;'g!v;+S!v4$R!v;%S!v;;n3Ek!s3$3n!v;+P!v;3j!v69jO3SATQ@kO2Q@k!v1'T!v1=lQ!#E62!v1&YO2SAU!v12!so0@lQ!sG%!v1%j!v+6jO2SAV!v#$j!uz&W!us$V!uz%W!uz;o3Ek!&Yn$o!uz+TO1Q@pQ43Q!3%8'@pf0O3SAXQ43QAX!u]=!#H'9!ub&]O2SAY!ub-i3p2EL!s2$p!3#b'@p!2'1'!uy+q!sh&\O2SAZO3g05L^Q@nQ@of!'Kg+43Q@n!$@M$A[!s7'o!s7&\!#Yk$A[QA\!#WG$!s1%1!$N;$!sg+m!$?n$!$Bb%5!&]U$!$B4%A]!-9H$0!%2{$!sU%!3$c,A!%km&A^!%<D$!$Nu'g05MA!s`%!3$`8!wX$!/iJ$8SA_!te&A]pB!3$Y+SA`f0!#Lr-f2!'z/$!#M,/QA_Q!sO$!zm,Hf3O3Q@!-H|$!$6ip!%@u$!$bo$@H!,Ce+A!%}5D!$chEH!#ir1!$WgB!szF!0K&'!t#1Aa!&>f%!$7uC@}!w9%!#jZ$!#Ml/2!#Ml$2!v$%2!$ST4!w\-f1f3!#et&i3q2L!%\2$q!#KQ$i3r2L!%\8$r!#Kc+3q!s+$!'<N?213!/oh$Y!sR$p!|d-D!|d1!}a&QAZO3SAb!'SF%!sA0!s6'!s-$!#Mo,!';o-!z~-_SAcQ>yQAY!#O1,@Jf0!$:m%!u;%fQAb!~a+!';:$p!2tw2!-yJ$3!2yc$!#b&/@rQ!#6-/e!#4m+!%^UG!sq/sQ!#:+/e!#8\+!sqTtQ!#>4/!sq%m!sqXuQ!#B</!sq%l!sqXvQ!#FD/!sq%k!sqXwQ!#JL/!sq%j!sqXxQ!#NT/!sq%i!sqXyQ!#R\/!sq%h!sqXzQ!#YV%!sq/g!sqW!#ie'5O2!sx/!3Ps$!}Q+f!$RvGO!$\A6!$Zy$Q@JQ;k!2}Y+Q1Wg05MaSAdQ3eO1SAe!s9%O:SA!2EQ'!#4a$!0wa/!+?U$!sR%P!1DI&g05Q!2?4&O2O2SAgO2SAhO2SAi!#;-&i!tL,!#;/'SK!s8'+03NO4!sL$WQAeQA!2mG%!s1%!%z}%!3<K+VQ25Q3IQ!3Hf%f0O2!$PA%!v$$`g05T!2CC'12p+03T!$R2$3IQ3e!sR&Q8M!s6%Q3IQAd!#3R$012]f2!s}'6QAd!tr',2SQQ!2WA'6Ng05VQSA!2EC'A!2EC,SAkQ!28b&!s1%14Q28Q!3j,+!0tm$5WQ28f3!sJ$wQ6!28~$!28G&0O6Q!28&/!27-&1O6Q!26i/!25P&2O6Q!253/!23P&3O6Q!233-!21%'4O6Q!20d-!2-='5O6Q!2,x-!2'/'6O6Q!2&j-!2#W'7O6Q!2#:3!1z~'8O6Q!1z\-!1vX'9O6Q!1v;-!1qm':O6Q!1qP-!1l`';O6Q!1lC-!1g1'<O6Q!1fl-!1a8'=O6Q!1`s-!1Zu'>O6Q!1ZX-!1T8'?O6Q!1Ss-!1M1'@O6Q!1Ll-!1E`'AO6Q!1EC-!1=m'BO6Q!1=P-!15X'CO6Q!15;-!1,C'DO6Q!1+~c!#I}%!2T5,1!,M;+27!|9'f[!1-P+fDO6i3s4_H1!/^f$si3t4_H1!#Ip$ti3u4_H1!#Lz$ui3v4_H1!#PE$vi3w4_H1!#Sh$wi3x4_H1!#W3$xi3y4_H1!#ZV$yi3z4_H1!#]y$zi3{4_H!,12%{i3|3_H!#><$|i3}3_H!tX%}i3~3_H!tW%~i403_H!tV$40i413_H!tU$41i423_H!tT$42i433_H!tS$4!ue%!&R1$!&,{$!&6f$Yi443EMD!sK$4f!/9d5!s0~!s0~!s0'i453EC2pB21!#Nd$1!141/7O3SAlQ8H!#5?+Q1WQ@GQ1WQAl!$$2+!#~u+!$#l$Am!#~w$Am!#FB%SAn!$$]'!3zP7Q19!3[X$Ao!sV%pO2SAqO2SArO2SAs!&+W$@GQArf@!ta$lQAqf0!s1$nQApf?!$ma2j!%1#~!%1#z!%ph[!#MV'!v`$!$}B%7SA!%T2+At!#K_BSAuQ1!%p]'5f0!ss%2Q!%pZ%5f1!s8&!#KU-SAvf0!x7'p+063!$\f~!$\fL!$2H-!{#,As!&,S$3RQ3YQ3GQ3Pg05Wlg05YHp,2FR!3h9$2SAwfW!$hB-!3lu,Q1QQ2u!$g{&!'eU%!$z&'3_Q3`fVfUfTfSfRp+04jfQ!z]3mO4SAx!$Qp~!$QpD!%#09!%-t$YQ?UO3SAyQ!&UTB?V!%r1/Az!%rK'8c!s@1{!'TY1!%r>H!s=:!%\ND!/::<!/81<;S!%[Go!&i'a8o!%XU/!srC=!-BNO!#3YD!%Yv3SA|!%-^a!%-LH;WQ<@Q=wQ!%Xc$4!%sa+f6!%X4N!%,SB!%,A/SA}!%,D5!%W_+!%$C$1Gp+028p+03:!%,%+p+06D!'V7~!'V7LfPfOfNp+05nfMp+02`fLp+04HfKfJfIfXfop+05ZQ!#4,:!#4#-!#49%!#;gy!s%-!&#'G4Q!%~n%!#3IR!%~aa8g!}=P!%Pp@!%eK$g!~1K^!}gI9_!$sm22X!$sm,!}u'~!%~Mof4!}C$Q15Q9bf5O2Q;VQ11Q9X!3gX3!}OMSB0!%PA'!}0&!+GL3!}9'!}4$64!}4%!|h$!$O{~!$O{G11!/k'+Q@AO!3iV$SB1eQ!#>-q!$P>PQ@<Q@=!$o_469!$ST~!$STM!$M,$1cO2SB2ep+05hfHQ;k!1OV%9h!1Os%9h!1P`%9h!1Pr$p+03b!&Bd&fGQ1hfFg05ZfSB3fEfD!v<0!%|gC!#m'V!-pm,3_O2SB4!~<'!s^@B4!}j$!&:]&!'G;>!%MY&3_!$N`$3_!$O'%!%}x&!vc$!/d_%SB5!uj~!uj6`O2SB6!ujI6!ujU`!uj&`!uj@7!39B%dQ!47k$ei464HASKpB014!#zM$3Q8HQ3WQ3XQ!47k'3UQ9gQ!46}$Q8MQ3E!47p,O2SB8!47u%2!#I~2O5QB!$;-/!48S/!3ym$MQ!/v$%B9!#YN%^f0Q6O!48|-6OQ3IQ3J!t-$g05\Kg05]oQ3NO1Q@[O2O4!#p\&O4SB:g05_T!t`8!+CK31o!-,O~!-,Oe!'Hx$!/=6A>!%'876;!$\H~!$\HM!2h/%!xt8QB:O3Q@K!#gz$!sI+!#v5&cQ>yQB9!$D442146!$G7$!zy&!&eC$!yY%YfVO4O4i475SAFES!sU$7i483SYT!s3$8i493SYi!sg$9f0O1!#h/-!#Zr829!#S+'qO2SB;O2f7!#Yn%B;!&Y`$!sJ/g05`!3,A%!#j3%f3!$jF$!#Z1$>!zJ3i!#Z1~!#Z1DAuQ!#WR22!#WR~!#WRTg05bF!#3l33!#WW4cYQAwp+06:p+069p+068p+067p+066p+065!#AO'3!u_$p+061p+060fV!#W}]!#W{%fQp+04ifP!xQ3lO4SB<!#W}~!#W}Z!#Wo9!#Jy&!%v%&A{!#Wd'!sA'5!',N'!#WW`!'CND!#WWY!'B<i!-M</2!$0U+B=!#a{+!#UUoSB>Q!#SzHFp+027p+039p+05Cp+05Gp+06C!#Sz~!#SzMOfNfMp+05mfLp+02_fKp+04GfJfIfHfWfnp+05YQ!|&;!#Sz~!#SzScf2QAz!{UL!y6/!#Pn[SB?Q!#O_I7!xq'!#51$C!#O_~!#O_MB1eQ!#5Qq!#OHi8!#OH~!#OHM!#O=%gfG!#O=Ja!#O='FQ1hfEQB3!1d\%4f!zG%1hQ1h!08\%1Q@@QAo!$tr%A!$fz,@!$fW&!&iB$!sc,O2O3SB@fDfCQB5QB7f2Q;kQ!$-h+AgQ9hg05do!$/5$BAQAhp+03_!te$1f0Oq!#K7&p!#K/Bg05fK!#=P%<p+06;p!#=ZIf3fX!#=M]W!#nN&p+04kfR!#=M2nO4SBB!#B{~!#B{B!#8YKHp+029p+03;p+05Ep+05Ip+06E!#8Y~!#8YMQfPfOp+05ofNp+02afMp+04IfLfKfJfYfpp+05[Q!w6;!#8Y~!#8Y+!#6mL9!w,'!zN%E!#6m~!#6mRB!#6m~!#6mZ:!#6m~!#6mTifI!#6mJc!#6m'HQ1hfGQB3QB@fFfE!#5s%4!#5s5Q!#5i'a!sa$!#Y|$r!#YH%!#5k-!#Qy%i4:5ASKWB!sA$:fU!#R&$;4SAF!uD$4;i4<3LX!#Qt$<f0!0AH?Yi4=3EC1!sS$=!$@8&!0AW'!$@^'i4>3SQ1!t/$>i4?2U!#S1$!w'$2!$W5%!sk$?!$AK1!1BP44@2MR!sd$@i4A2Z!wW$4Ai4B3ZD!s}%Bi4C3ZS!s@%Ci4D4HPA!wy$4Di4E3HL!s3%Ei4F2I!ss%Fi4G4SOKo!s4$Gi4H4SOKz!s4$Hi4I4SOKf!s4$Ii4J4INP!t_$4Ji4K6STRM4!yx$4Ki4L2I!tI%Li4M3BOK!s3$Mi4N4HTOP!s4$Ni4O3H!u3&Oi4P3RAk!s3$Pi4Q2G!vJ%Qi4R2G!$2E$Ri4S3G1!s?%Si4T3G1!tQ%Ti4U2R!s2%Ui4V3APX!s3$Vi4W3ASW!s3$Wi4X3AZ!s3%Xi4Y3AF!s3%Yi4Z3AF!#Wq$Zi4[3AFI!s3$[i4\3AFO!s3$\i4]3AFZ!s3$]i4^3AO!sg%^i4_3AO!sg%_i4`3A!+hq$4`i4a3AZ!sg%ai4b3AI!sZ%bi4c3AI!sZ%ci4d3AZ!sZ%di4e2N!||$4ei4f3AZ!sL%fi4g3AP!#Z8$gi4h3AP!z9%h!$GK1!yL6i4INI'!sn$ii4j3IM!}h$4ji4k3WIN!s3$ki4l3FB!t=%!+go$Xi4m3RS!$9r$m!t6?0!t6$n3RS!$::$n!sSC!{]%!syEo3RS!u^%o!u^C!sY$ki4p3ENS!sY$pi4q2E!s2%q!|k?!t:%r3LB!sS%!1L1D4s4blk!sT%!1L27!+kn,9!stBYi4t2WP!sr$t!#3O<!vW-i!vWEu3S!1I^$4u!sSEv2SI!sR$vi4w2S!s>$4w!s^C!tyCi4x2S8!sr$x!zcEy4ES!&+y$4!/rW$t!s+$u!s+$v!s+$w!s+$x!s+$!sJ%z!t8$j!s2${!s+$|!s+$}!s+$~!st$!sz%!y[%!|N%!$Ap;f!$A1~!$A1e!s0U!uN%i4z3EC!v#%z!w}=i4{3SQ!#6K${i4|2HL!s2$|i4}4HLB!s@%}i4~3HL!#4S$~i503Z!$Gu$50i513Z!$Gt$51!|RD523Z!$H;$52!sSE33Z!$HZ$53!{7D543Z!$Hy$54!sSE53Z!$I@$55!sSE63Z!$I_$56!sSE73Z!$I~$57!|;D582Z!wu$58!sRE92Z!|g$59!tSE:2Z!we%:!sRE;2Z!x+%;!sRE<2Z!x'%<!sRE=2Z!x&%=!sRE>2Z!x%%>!u~E?2Z!x$%?!sRE@2Z!x#%@!tR?2!sR$A4CARTpB215Ai5B3H0!s3%Bi5C3IVT!sn$Ci5D2AP!s2$D!{#EE2WR!sR$E!sREF2BK!sR$F!sREG3RG!t_%G!sSC!s+$W!sLH!1a[e!sL+!|eFH2ZS!u:$H!x7?!wc%I3OUI!sS$Ii5J3O!+R%$5J!xEEK4ATLO!x8$Ki5L3ID!tC%Li5M3CFG!s3$M!w9EN3AN!yb%N!sSEO3AN!tp%O!u~EP3SCH!sS$P!sSEQ3FRM!sS$Q!sSER3RAE!sS$R!sSES2T!{>%S!sRET4SP!#8B%T!sTEU2AB!sR$U!sREV4SP!sT&V!sTEW4LOS!u+%!1i~Ci5X3ATL!sS$!{PDi5Y2S!|p%!#F0D5Z2M!z[%Z!sRE[3AUX!sS$[!sSE\3ER!#3G$\!sSE]3AEF!sS$]!sSE^3LB!t$%^!sSE_2H!w'%_!sR?!|~%`2B!v&%`i5a2E!sj$5ai5b4MSGC!s4$bpB014<i5c3O!xZ&ci5d3ODJ!s3$di5e3FL!tm%ei5f4OUT!s4%fi5g3OP!x4%gi5h4OC!#75%hi5i4IN!sj&ii5j3IN!s\%ji5k3IN!tf%ki5l3PAD!s3$li5m2N!#:F$mi5n4INB!t`%ni5o3IN!s3%oi5p4PV!t{&pi5q3PV!t&%qi5r3PV!t&%ri5s3PV!uk%si5t3URO!s3$ti5u4CARi!s4$ui5v5POST!v/%vi5w3RC!s3%wi5x4PAD!s4%xi5y6ENTRY!s6%yi5z8DISPAT!#3;%zi5{4LL2!sF%{i5|4LL1!s4%|i5}3CB!s3%}i5~7CLPINVc!s7$~i607FASTOK!s7$60i615FF!s5'1o").
Qed.

    (** the R case's L1 (the statement infl_R composes) *)
    Lemma infl_L1_R :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      forall (ans : option (Prog.blk * (Z -> Z))),
      InflateCarDef.CAR ist -> ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_JR ans.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ans CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK.
      exact (proj1 (infl_L1 FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR
                      PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI) ans HASK).
    Qed.

    (** the W case's L1 (       's infl_G_core takes both conjuncts): J6U's run of the twin to the zalloc call, and
        the apartness. inflate_stmtU's premises as infl_L1_R's, the twin's ask in place of its no-ask *)
    Lemma infl_L1_W :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      LXS4 ist ->
      rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some sz ->
      infl_JW sz /\ infl_APX.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ans sz CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK.
      destruct (infl_L1 FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC CARi URO PV0 PVI PVR
                  PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB (or_intror LXi) MSGC E0 BI) as (_ & LW & APX).
      exact (conj (LW ASKWB ans sz HASK) APX).
    Qed.

    (** THE R CASE from inflate_stmtU's premises (a SYNC entry included): L1 feeds infl_R_core. Still named: J6U's model
        statements (FFOKc .. POSTC, as ICall6 takes them), SEQ_INFL16, LXS4 of ist unless SYNC, FP1 (the msg cell and the
        result's msg in the table),
        fit 6, fit 7, and the model result's ranges / consumed / byte output *)
    Lemma infl_R :
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt ->
      (forall ans' s1 s2 zc fl, InflateCarDef.CAR s1 -> InflateInvCall.zcall_ok zc -> zlength (zc_input zc) + 4 < 2 ^ 32 ->
         InflateIeq.SEQ s1 s2 ->
         snd (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl) = snd (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)
         /\ InflateIeqApi.RZS (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl)) (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))
         /\ zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s2 zc fl))))
            = zs_data_type (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans' s1 zc fl))))) ->
      forall (ans : option (Prog.blk * (Z -> Z))),
      InflateCarDef.CAR ist -> ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      0 <= out_cap < 2^31 -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      outp + out_cap <= ab ->
      is_mode ist = SYNC \/ LXS4 ist ->
      rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))] ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      inp + zlength inb < 2^63 ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = None ->
      infl_goal.
    Proof.
      intros FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC SEQ16 ans CARi URO PV0 PVI PVR PVAB
             INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI MR HASK.
      exact (infl_R_core ans SEQ16 CARi HASK
               (infl_L1_R FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ans CARi URO PV0 PVI PVR
                  PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI HASK)
               MR INBB N4 PVI PV0 PVR PVAB OPL OUTR OCAP
               (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB).
    Qed.
  End RPost.
  End Case.
End ZiInfl.
