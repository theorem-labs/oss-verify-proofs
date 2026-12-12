(*         (P3, the DP lift):       's DU/Zi/ZiInflDU.v ported to the plain build by renames (               ), then the P patches. *)
(*        (Part D, the inflate DU lift's D case,           ;        's YES       ): the denied window request of
   ZiStmt2DP.inflate_stmtP at hp = 0, the twin of        's ZiInflWP.infl_G_core. zliftD replays [ZD tick] (no malloc);
   the machine runs J6U to the zalloc call (L1-W's infl_JW), the hook's denial (HookRawP.zalloc_hook_denied: a0 = 0,
   the client cells kept), then ICallN6p.inflate_fl_denied to ra with Z_MEM_ERROR. The model's hooked result is the MEM
   return over the leave's lv_pre (ZiInflHmWU.hm_ask_den); SEQ_INFL16D carries it to the twin, whose leave is J6U's
   (lv_pre_leave). The exit keeps the blocks: no grant, no free. infl_D_hp0 then proves it from inflate_stmtP's own
   premises at hp = 0, as        's ZiInflGU does for G. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require ZRepP AddrP RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require ZtHrepP.   (*      ZtHrepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD DslMonad DslPrimD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (*      LibRepP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2 Require ArmStmtP.   (*      ArmStmtP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiRepP HookRawP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sp Require Import ZiStmtDP ZiStmt2DP HookP.   (*      ZiStmtDP ZiStmt2DP HookP -> Tr2 *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmU ZiInflHmWU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiInflLiftP ZiInflProofP H_updwinP ZiInflWP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiInflMsgP ZiInflRP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateResultOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflInvC InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require InflCtx6p Callee6cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require CalleeKits6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import ZiCopyWalkPLem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CkP Require Import BridgeKit RegsFull.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require Import FlGen6p FlInf6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier InflateCarInflate InflateInvCall InflateIeqApi InflateIeqHarness InflateIeq16 InflateIeq16D InflateInvApi InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiInflCarP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiSeqR ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepQ.   (*       's keeps of the requested pair on the hooked row *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P Require ICall6p ICall6Bp ICallN6p InflCtx6p Infl6Bp Infl6Cp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require ZiInitCellP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflDP () := KReplay.lz_vm "#%?}I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state!t/i6ZIface4ZRet!sxi8GzHeader9gz_h!s0$00C!t#f=!v&&CarDef3CAR!wJ25Logic2eq00I!xt=Z!t\i!w`07is!ua$!z;>Z01!yI<4prod!u'@N!u'Y2DU2Zi9ZiInflHmU3ibw!usg:!us&Ieq3SEQ!ti]6ZiSeqR3rqpC9!skU3Lib5Frame5wmono!tWW4D17b2DP5DPImg5psegsC;!sn]2Sp7PSpPres5rpresC!xe;3ap!ulX6Malloc<!s,%Blocks5blockC56Stdlib6ZArith6BinInt1Z3subC!#6;?;bv_unsigne!{,A!#5uG1C<!v`]3Tr22Sp5HookP6hook_X!xH\3J6P7FlInf6p7FL_IREPK!ssbGen6p5iptrs01C!ssg9izs_cells!u_lMSGA!x~=addC!#95l;zr_consumed!{8W4!sy$Prelim7zlength!tmn9zr_output!s{n7zr_strm!ufW2E16MemRel4cellK!#3$;nat!}#/!sE71!uJn<zs_data_typeC8!s~U<ExSmall!st$5holds!#=;73and00!z]<2le!#42?3!#87_ZRepP5zmsgP!vZn6zs_msgK!#DFB!wvo;zs_total_in!vk>t!~f=pow!yVr!t^%o!|zp8zs_adler!u?=opp!z$,5Lists7ListDef6Forall!#B?-!#D^-o!#EvY!yf'=R!#<w$_iface=rclient_range!#;Me9ZiStmt2DP;zi_hook_pre!u#m5RHEAP!sv\7DslSpec7LibRepP7lbl_rel!#5mV!sr'6DState8d_blocks!#A[]8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7_5VmRep>!uP$inj!#>pa!#Fs':PAEF_BLOCK!sse8!ss$EXT!#IGZ4Step8rw!uTe:!{O&Rep6RERRNO!#7D;4list02I!#KKZCells4cell00K!skf2!txB1!v6_;!v6&Tree8rauxv_ok!wu[3Mem7mem_inv!#O&`3st!tT\8RunConst4ATOP!#6ue8!#6u$DP:ZI_STACK_P!#9t;6modulo!#Mx@7Z_to_bv!{8j4RATP!vM[2FP4frm0!#7Le9d_sched32!ssi!#:9$n!#<$o9ZI2_TICKS!trf5d_cfg!so_7Arm!sw$ids_okI4!ym&7Sorting;Permutation!s2/!#93`7LibInvD8inf_blk!#X4`Zi6ZiRepP8srep_inf!#?%k4bmap!xnp:zi_cursor!#KU82ex!#DL3!#6p2!#7}g5!#[S;6!#RT%!t3V4Spec5Stdio8to_bytes!#4Y<to_nat!#6fc7ATOP_lo!sojhi!zLi;!zL'_at!#P3d8z!su$hz!sqfgzh_addr!u^b4IS6P;is6_scalars!zUXJ6S8ISLayout7is_!#]a\!#j6?9iset_head!ulg:is6_array!#e&2!#VS%no!{>X!#Z++5!#EI[!#[k:arr_len!vxw_wind!#Tmo!t|$get!}Ai:isk!#Rd$!#9`i=isk!#Ox%!}IiHOOK_HDR!tmi6isk_wr!ssi9isk_apar!wSj7isk!#Hp^3Mem5wr_a!t^kIS_SIZE!x4e;grant_at!y&Z!|u@;is_self_blk!tye<o!tz~e=!~q+!t|$!xWV!#s_68blk!#:V$!swosize!y__3Tr2!#\`'bmap_InC!#Gm&!#a4$4List2In!#8y8iff!wGg4Prog3blk!#fuC2!x^t8is_wbits!t$y!wi$!t$xnext!t$yhave!x^87f_equa!#px<!$&a$!#ws`6IRep6p7ISREP6p!sr`!#xg&4ip_!spi7ip!#t^$!tekw!x2t4HEAD!s|t7is_mod!{3u4SYNC!vmc!#}F$IRANGES!urxlens!t#xwork!}~xcodes!#7u69in_or_appK!#r%:1K!#yf;!#db_!#pC0<!#rD&!#O8e8!$6]$WP9rcl_wid!#JMX!tw9B!#t=/!t}%!vw'9micromega;ZifyClasses7rew_iff!#V@;4of_N!skB5mkrel!#718iff_sym!t-34Znat3N2Z7inj_iff!xQ9eq01!sa<9is_nonneg!tn69SatDivModCZ_mod!sP&!sW'!ue;>pow_po!t#'!#\-74True!$$^=:pow!t6C7div_mod!#{%<mul!sC=div!sC<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!#KXZ9LiaTuning9zify_doneI!xd5:ZM!z_,!uf$!t2$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#bw<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!$P0-!sF81!t@A=!t@0C!y}<4findK!{6M2!vpD5Psatz06!sOK2!tLN1!|\@3!sD@1!|\F8!sJF5!yjI5!z\E3!t<F6!sJF!snG7!#9G75False00!#?Akstk_chain!#@;mr!#@;$!#Bi;2!#@U^!#{0,5RLIBC!ssj4RCTX!srj:RSSP_GUARD!sxj8RGOT_SSP!#A39x!#68E!}u&!#7O>3Pol!#7&J!#=7[!#uN$8cells_a!$?&<6of!#t@^!t5%:!t5%siz!#UW86eq_!#<9>3nat!#CG,5!tq$8PeanoNat3Nat3add!sF?7add_0_r!#Es75Z2Nat2id!#y;f1!}zk<!#u5$of_stk!$bMs7codeptr!$^nylast!#R5xrap!t#t;is_havedic!#^:xflag!#U=xdmax!u%xtotal!u%xhold!t#x!#eEw:!#ZC$c!#]:v;is_dist!t'x7is_!#fKw7is_san!u$ybac!#]Mg!$i;,:live_chec!#^Oy!t$k!u&-;!u&$!$^jl!t%-9hlen_liv!x/u9!|:%!u&u!v,%offset!u+x!t%m!u+-8!u+$wa!#4Ct6is!s~k!|74extra!|7x!t$l!u&-<!|7'!#8K~!t&k!u--=!u-$dist!u/x!#9P&!u0v!{<%dyn!y:xn!#;R|!$7Pv!u%$di!#Fkyha!#7Ku7LENLEN!#t}uorder_!#3BuCODE!u%k!#>W4ode!|2s3WDW!$O4f4oblk!#S978!#S9$_!#c'+!$Pn6@!s2-_ref!#IGW!%'S/4SEQ!$;Li>!$ID,_hz!#pL<eqb!#S[j:!$F2'0!$F3f9is6_lensA!stlworkA!$Gwk!{C$!suc:!v\%CarPA!$C}+_of_ca!#|Nk6stk_wr!{S89False_ind!u@m>!$Aj%!u=r@out!$iR$!#ZX%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(*                          speed (proof only; FOR G10, author          ),      step 1 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.

(** two returns over icalls that agree as returns agree at any code *)
Lemma zret_mem_eq : forall c1 c2 r1 r2 r, zret_of_icall c1 r1 = zret_of_icall c2 r2 -> zret_of_icall c1 r = zret_of_icall c2 r.
Proof.
  intros c1 c2 r1 r2 r H.
  pose proof (f_equal zr_consumed H) as H1. pose proof (f_equal zr_output H) as H2. pose proof (f_equal zr_strm H) as H3.
  unfold zret_of_icall in *. cbn [zr_consumed zr_output zr_strm] in H1, H2, H3. rewrite H1, H2, H3. reflexivity.
Qed.

(** J6U's leave (Infl6Cp.sL / cL over Infl6B's RESTORE) is the bridge's lv_pre, at the MEM return *)
(*               speed: the stream / output of a zret do not depend on its return code; by these, ZS1 / ZO1 below cost
   the kernel nothing (their reflexivity compared lv_ret flush wp with Z_MEM_ERROR first: ~0.8 s at the Qed) *)
Lemma zret_strm_rc : forall c r1 r2, zr_strm (zret_of_icall c r1) = zr_strm (zret_of_icall c r2).
Proof. intros c r1 r2. reflexivity. Qed.
Lemma zret_output_rc : forall c r1 r2, zr_output (zret_of_icall c r1) = zr_output (zret_of_icall c r2).
Proof. intros c r1 r2. reflexivity. Qed.
Lemma lv_pre_leave : forall (v : InflCtx6p.icv) sx cx rx,
  ir_in rx = InflCtx6p.cv_NI v - 4 -> 0 <= ir_out rx - ir_left rx < 2 ^ 32 ->
  fst (InflateHmBridge.lv_pre (mkW sx cx rx)) = Infl6Cp.sL (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx
  /\ zret_of_icall (snd (InflateHmBridge.lv_pre (mkW sx cx rx))) Z_MEM_ERROR
     = zret_of_icall (Infl6Cp.cL v (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) Z_MEM_ERROR.
Proof.
  intros v sx cx rx HI HO.
  pose proof (InflateHmBridge.leave_tail_U 0 (mkW sx cx rx) (fun s => s)
                (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)) as E1.
  rewrite Infl6Bp.RESTORE_eq in E1. cbn [w_s w_c w_r] in E1.
  rewrite (Infl6Cp.leave_tail_eq v 0 (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx eq_refl eq_refl eq_refl HI HO) in E1.
  pose proof (f_equal fst E1) as EA. pose proof (f_equal snd E1) as EB. cbn [fst snd] in EA, EB.
  split; [symmetry; exact EA|].
  symmetry. exact (zret_mem_eq _ _ _ _ Z_MEM_ERROR EB).
Qed.

(** the windows and blocks of J6U's MEM exit are the leave's *)
Lemma ibw_sL_mem : forall s c r, ZiInflHmU.ibw (iset_mode (Infl6Cp.sL (Infl6Bp.sR s r) c r) MEM) = ZiInflHmU.ibw s.
Proof. intros s c r. unfold Infl6Cp.sL, Infl6Bp.sT, Infl6Bp.sR. destruct (Infl6Bp.noupd _ _); destruct s; reflexivity. Qed.

Lemma head_sL_mem : forall s c r, is_head (iset_mode (Infl6Cp.sL (Infl6Bp.sR s r) c r) MEM) = is_head s.
Proof. intros s c r. unfold Infl6Cp.sL, Infl6Bp.sT, Infl6Bp.sR. destruct (Infl6Bp.noupd _ _); destruct s; reflexivity. Qed.
Lemma head_set : forall s h, is_head (iset_head s h) = h. Proof. intros [] h; reflexivity. Qed.
Lemma whd_head0 : forall w, is_head (w_s w) = 0 -> InflatePHead.whd w 0 = w.
Proof. intros [s c r] H. unfold InflatePHead.whd. cbn [w_s w_c w_r] in *. rewrite (ZiInflWP.iset_head0 s H). reflexivity. Qed.
Lemma went_head : forall s zc, is_head (w_s (InflateHmBridge.went s zc)) = is_head s.
Proof.
  intros s zc. unfold InflateHmBridge.went, LOAD, wset_r. cbv zeta. cbn [w_s].
  destruct (is_mode s =? TYPE); [destruct s; reflexivity| reflexivity].
Qed.
(** the loop keeps the head *)
Lemma loop_head0 : forall iv flush w w', is_head (w_s w) = 0 -> snd (InflateArms.inf_loop iv flush w) = w' -> is_head (w_s w') = 0.
Proof.
  intros iv flush w w' H E. pose proof (InflatePHead.inf_loop_head iv flush w 0) as HL. rewrite (whd_head0 w H) in HL.
  pose proof (f_equal (fun p => is_head (w_s (snd p))) HL) as HH. cbv beta in HH. rewrite E in HH.
  unfold InflatePHead.whd in HH. cbn [w_s snd] in HH. rewrite head_set in HH. exact HH.
Qed.
Lemma live_length_mem0 : forall X, InflateIeq.live_length (iset_mode X MEM) = false. Proof. intros []; reflexivity. Qed.
Lemma live_length_mem : forall X l, InflateIeq.live_length (iset_length (iset_mode X MEM) l) = false.
Proof. intros [] l; reflexivity. Qed.
Lemma length_mem : forall X, is_length (iset_mode X MEM) = is_length X. Proof. intros []; reflexivity. Qed.
Lemma length_sR : forall s r, is_length (Infl6Bp.sR s r) = is_length s. Proof. intros [] r; reflexivity. Qed.
Lemma length_twice : forall X l, iset_length (iset_length X l) (is_length X) = X. Proof. intros [] l; reflexivity. Qed.
Lemma sd_blocks_selfD : forall dd : DS, sd_blocks dd (d_blocks dd) = dd. Proof. intros []. reflexivity. Qed.
Local Ltac inlk := cbn [In]; repeat (first [ left; reflexivity | right ]).

Section ZiInflD.
  Context {rc : runConstT}.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).

    (** the goal's model step: the hooked run asks once, the schedule denies; the result is the MEM return over the
        hooked leave's lv_pre *)
    Lemma infl_D_model : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      exists wh wp hd1 items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
        /\ InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist (mkZCall inb out_cap z)) = (InflateArms.SLeave, wp)
        /\ InflateHmBridge.srel wh wp
        /\ InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
             (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
           = Prog.MRet (((iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM,
                          zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR), hd1),
                        ZiInflHmWU.hk_after req_fa items 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
    Proof.
      intros ans sz CARi ZC N4 ASK AEB.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      exact (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
               (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB).
    Qed.

    Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).   (* sT: the twin's state (srep_inf's SEQ witness) *)
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].

    #[local] Abbreviation wR0 := (ZiInflWP.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

    (** the D post's P half: J6U's MEM exit state sJ as srep's twin over the same blocks (no window); the z_stream, the
        state block and the output are writable and defined at the exit (entry wr_at, J6U's wmono, the hook's rpres) *)
    Lemma infl_D_P : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (hd' : GzHeader.gz_header) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = 0 -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 272) hook_X m1 m3 -> wmono psegs m3 m4 ->
      FL_IREP m4 (IP pv S W) sJ ->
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
      ltac2:(KReplay.run1z (kr_t_ZiInflDP ()) [] "#1?Gp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=Q!s%$g002]S1>g004>g005PQ!s3$6if0O1g008?S1?g008YS1@g0097S1Af1!sB$:PS1BO3Q!sG$:nS1CQ1Cg00;NS1DQ1;Q1DO1O2S1EQ1@O2S1Fg00;lS1Gf2O1Q1Gp,2sTO1O3g00=4S1Hf6f3O2Q1?Q1CQ1@!s]&Ig00>GS1Jf4O1Q1Jf7O1!tE$Q1@p,1WQ1BO3S1Kg00?LS1Lg00@PS1Mp,1mf<!t+$AXg00Beg00CBS1Np,2LBp,3LBLO3S1Og00DPS1Pg00DmS1QQ19p,2spO2S1Rg00EWS1S!wT2F5S1T!vy&!s$'S1UO2S1Vg00FZS1Wf=f<O5Q1LQ1M!s2$3g00GjS1Xf=g00I7p,2pvp,1Sp,1WO3S1Yf9!sK$JDg00KSS1Zf>!sK$g00L`S1[p,3inpg00M=S1\f<O1O2Q!u0$NTS1]!v1$3inbO2S1^Q!sH,[p,4outpQ!sJ$g00O\S1_!sD%S1`!sk$p,7out_capQ1`O2g00Q1S1af<O1p,1SQ!uz,T!s+'!s//T!zq1!s8%!zo&bO1S1c!s2%dO1S1e!vV/!v`/fQ!w11!t>-!s5/d!sf9O1S1gO;g00RDQ1Mf?!up$2pv!s|1!t|+!tm&hO1S1iO1S1j!sn&2S1kg00SGS1lQ!s%'g00SfS1m!s[%nO1S1oO1S1pg00TES1qQ1af=!sf$5g00U]Q1Mf@!w@+_f>O1O4g00VdS1rg00W?S1sQ1B!w\%Q1_f?!tJ%tO2Q1sQ1t!wZ,O2O2Q1rQ1sg00W[S1uQ1!{w$\f@!xR%s!s2&Q1^!sS%?!}<$@!}d$X9S1vg00YAS1wQ1afA!u<%x!sD$ZSS1y!tQ$ZQ1xO1O2O3!t;%Q1Bg00[5S1zQ1afB!s\%{!y5$\LS1|Q1{g00\hS1}!w''!vt&~!s6$8O1S20O2S21!u9,!s|%]ES22Q1afC!sW$2!~[$|Q23Q!sR5^]S24Q1afD!sR%5!sR&5!sR0g00`1Q1}Q!tK&!xW%b!sY%6O1S27O2S2!tb$9Q!ww%E!sD%:!sw&:Q28O2!uV$`NS2;!#47$!tY+f!uA$<Q1|f0!yk-8!sk%=!vY$2i201bpB0120S2>Q1_fF!#5>%`oS2?!sp$!zV-eO1S2@O2S2A!{d7!s%'!t+$!{U32B!xi&!s^=!s%0!}q5!wt%2CO1S2DO1S2E!t55!tA1F!u1$!vC&aIS2Gp,2LBQ1R!uJ%2@O4Q!u],!{e$!{//S2HQ!u-'2F!sG&!x3$2GQ1O!sn$!s[34!wE%!sm1Ip,3PREg00bap,2rcp,1dp,2st!#81,p,1mp,4errvp,2rap,2spp,2tpp,2fcp,2lop,2abO=Q!}L$d:!sr&2stQ1Op,1mO4S2J!sD%eJg00f[g00ggS2Kg00i0S2Lg00j1S2Mp,1dO4S2N!#9V%2S2O!s_%k4Q2LQ2MQ1Mg00lEg00mR!tk%1dO7S2P!sN%n]S2QQ!#:^$g00ocS2Rg0111S2Sg011QS2Tg012VS2U!uN&O1g013[S2VQ2TO1O3O4S2W!su$14;!v8'm!u\%3S2X!sA%5L!t5&O2S2Y!s:%6PS2Z!s=&!v9$Q1RO4S2[!|o'17RS2\!sz$O1!sH$O2S2]!|/'[!s9$g018XO2Q1RO2S2^!sC'R!tP%2S2_!s9%!s6$!}f4iO1S2`!z&%aO2S2!sY$c!sY$?Q1@g019oS2dQ1R!s\$!~7$eO2!#>H$2f!sO':!xT$g01:OS2gQ19g01;5O2O3S2h!st+Q2dQ!#>2&raO2Q1~!sq+i!v3%<AS2j!yD$O1!s^$!#4F'1=AQ2K!xG%!xi'k!#3P%k!uO-7O1S2lO2O2O2S2m!sh/>N!sh4nO2S2o!sK$|Q1[Q2ng01?[O2Q28O2S2pQ1rQ!#4I$2>g01A2!si2O3S2qg01B;Q2NQ!sv%rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35!vD%CFS36Q1Dg01D1S37p,3istO1Q37fO!#C:$rg01E>S38fPg01FMS39Q!|9-3:p,2HA!#5p%afNO1fOO6!s^%G[S3;fP!sC&!#A@%Q1\fN!#A;%Q!#A$$N!#A$6Q1_!s?%S3<O!#@{13<O2O6g01I3S3=g01IMS3>Q1<O1S3?Q3?Q!}F$fQ!sx'2SQ!}9$ImS3@g01K2S3A!t3&OO1O2g01KRS3B!s7'1O2!s[%Q!sV$LZS3C!#BO1]!sf/O2O1f0O2Q!~/,3O4i215junk'pB01!#;<$O2O2f0Q2JQ!wK$Q2OQ34Q1rQ!wO$Q!wJ1S!wJ&Q38fTQ!w23RO1fS!w2$Q3;fT!w,5R!w,1R!w,;!s?$S3D!w,4DO2O6Q3=Q!vs/U!vs0Q3@Q!vi+S!t0$!vd%S!vd2Q!v_<S!v_=!vV5!vM'2PQ33!vV;W!vV-X!vV4VO1fW!vV+X!vV5V!vV1V!vV;!s?$S3E!vV4E!vV7Y!vV=W!vV-W!vVLW!vVO!vM'2WQ32!vV;[!vV-\!vV4ZO1f[!vV+\!vV5Z!vV1Z!vV;!s?$S3F!vV4F!vV7]!vV=[!vV-[!vVL[!vVO!vM'2XQ31!vV;_!vV-`!vV4^O1f_!vV+`!vV5^!vV1^!vV;!s?$S3G!vV4G!vV7a!vV=_!vV-_!vVL_!vVO!vM'2YQ30!vV;c!vV-d!vV4bO1fc!vV+d!vV5b!vV1b!vV;!s?$S3H!vV4H!vV7e!vV=c!vV-c!vVLc!vVO!vM'2[Q2~!vV;g!vV-h!vV4fO1fg!vV+h!vV5f!vV1f!vV;!s?$S3I!vV4I!vV7i!vV=g!vV-g!vVLg!vVO!vM'2]Q2}!vV;k!vV-l!vV4jO1fk!vV+l!vV5j!vV1j!vV;!s?$S3J!vV4J!vV7m!vV=k!vV-k!vVLk!vVO!vM'2^Q2|!vV;o!vV-p!vV4nO1fo!vV+p!vV5n!vV1n!vV;!s?$S3K!vV4K!vV7q!vV=o!vV-o!vVLo!vVO!vM'2_Q2{!vV;s!vV-t!vV4rO1fs!vV+t!vV5r!vV1r!vV;!s?$S3L!vV4L!vV7u!vV=s!vV-s!vVLs!vVO!vM'2cQ2z!vV;w!vV-x!vV4vO1fw!vV+x!vV5v!vV1v!vV;!s?$S3M!vV4M!vV7y!vV=w!vV-w!vVLw!vVO!vM'2fQ2y!vV;{!vV-|!vV4zO1f{!vV+|!vV5z!vV1z!vV;!s?$S3N!vV4N!vV7}!vV={!vV-{!vVL{!vVO!vM'2hQ2x!vV:p+01@!vY,p+01A!v\4~O1!sN%!v_&!sL$!vb5~!vb1~!vb;!s?$S3O!vb4O!vb6p+01B!ve<!u5'!vh&!s5'!vkH!sb+!vnK!ve'2iQ2w!vn>D!vn1E!vn3p+01C!vq%D!vq/E!vq4!sP&!vt-!s8-!vw4!sB+S3P!vz4P!vz:F!vz@D!vz1D!vzOD!vzO!vq'!#]P+2v!w%>H!w%1I!w%7G!w%%H!w%/I!w%8G!w%4G!w%>!sB$S3Q!w%4Q!w%:J!w%@H!w%1H!w%OH!w%O!vx22mQ2u!w%>L!w%1M!w%7K!w%%L!w%/M!w%8K!w%4K!w%>!sB$S3R!w%4R!w%:N!w%@L!w%1L!w%OL!w%O!vq'2oQ2t!vz>P!vz1Q!vz7O!vz%P!vz/Q!vz8O!vz4O!vz>!sB$S3S!vz4S!vz:R!vz@P!vz1P!vzOP!vzO!vq'2pQ2s!vz>T!vz1U!vz7S!vz%T!vz/U!vz8S!vz4S!vz>!sB$S3T!vz4T!vz:V!vz@T!vz1T!vzOT!vzO!vq'2qQ2r!vz>X!vz1Y!vz7W!vz%X!vz/Y!vz8W!vz4W!vz>!sB$S3U!vz4U!vz:Z!vz@X!vz1X!vzOX!vzOqQ2rg01M:!#t4%!#{FN!s%DT!s%:!sA>!s%$26!uf$!s$2S3V!s=7!s$QQ!#vn'O2g01NC!un-!sA+!ux~!ux&TQ!uCgO2p,3SAtg01OLp,1m!{X0p,1zp,2sT!$5+&Q1BO9!#r_$P^S3WQ1fQ1g!#z<%!$5S'zO6S3!#zt%QiS3Y!sx$Q1A!$8r%!#wu$3Z!sH%S4S3[!#|h%Sg01TDS3\!su'WO2S3]g01UOS3^!sf$Q1BO2O4S3_!sf%VjS3`!sf'!t0%3S3a!sC%X9S3bQ1KO1S3cg01XRS3d!#|?'1W!wn$3O1Q1lQ1mO1g01YVS3e!#zv$ZiS3f!$:w&2S3gg01\DS3hQ1@Q!s@-O7!$<y%3!#zA%]WS3j!ud+rg01^hS3kg01`<S3!#]5%!vu,O5S3m!sN%aGS3n!vo&!sG,!v,$O5S3o!sL%bTS3p!w9/W!t;%4S3qg01cdS3r!t013S3sO2S3tO2S3uO2S3vO2S3wO2S3xO2S3yO2S3zO2S3{!#5w=_!#5w0`!#5w6^!#5w$_!#5w-`!#5w7^!#5w3^!#5w=!#jA%|!#5w3|!#5w9a!#5w?_!#5w0!#jJK!sb+!#5wI3XQ!vq&ZQ3z!vz>c!vz1d!vz7b!vz%c!vz/d!vz8b!vz4b!vz>!#je%}!vz4}!vz:e!vz@c!vz1c!vzO!#jqN!vq,_Q3y!vz>g!vz1h!vz7f!vz%g!vz/h!vz8f!vz4f!vz>!#k1%~!vz4~!vz:i!vz@g!vz1g!vzO!#k=N!vq,aQ3!#YU>k!vz1l!vz7j!vz%k!vz/l!vz8j!vz4j!vz>!#kU$40!vz340!vz:m!vz@k!vz1k!vzO!#kaN!vq,iQ3!#Ya>o!vz020!vz7n!vz%o!vz-20!vz8n!vz4n!vz>!#ky$41!vz41!vz921!vz@o!vz1o!vzO!#l,N!vq,!#<p'3!#Ya=23!w%14!w%622!w%$23!w%/4!w%722!w%3!s8'!w%7!sB%S42!w%42!w%:5!w%?!uA$!w%,!s5$!w%K!sb%!w%K!vx3mQ3!#Ya=27!w%18!w%76!w%%7!w%/8!w%86!w%46!w%>!sB$S43!w%43!w%:9!w%@7!w%17!w%O7!w%O!vq+oQ3!#Ya=2;!vz1<!vz7:!vz%;!vz/<!vz8:!vz4:!vz>!sB$S44!vz44!vz:=!vz@;!vz1;!vzO;!vzO!#Gl%e2S45!#J'+Sg01f4S46O4S47!vH$cQ!sG/WQ3gO4!#Ia%48!sB/2!$M?%S49O2S4:!wzA?!wz1@!wz7>!wz%?!wz/@!wz8>!wz4>!wz>!sB$S4;!wz4;!wz:A!wz@?!wz1?!wzO?!wzK!w9%f0Q47Q4:Q1rQ48Q49!w'AC!w'1D!w'7B!w'%C!w'/D!w'8B!w'4B!w'>!sB$S4!$Es34<!w':E!w'@C!w'1C!w'OC!w'U!vz/qQ3!#bk=2G!w'1H!w'7F!w'%G!w'/H!w'8F!w'4F!w'>!sB$S4=!w'4=!w':I!w'@G!w'1G!w'OGO!#4+MqQ1r!$YG%2Ap,1SO2!$Ss&1SQ46O2S4!$gN$O2O2S4?Q3c!sY2WO2S4@!s\+WQ3gO2S4A!s\+!sS&4>!sS'B!s5$!t=&!x],S4C!xOAK!xO1L!xO7J!xO%K!xO/L!xO8J!xO4J!xO>!sB$S4!$KB34D!xO:M!xO@K!xO1K!xOOK!|TU?Q!vz$fEQ!#Zz&gBS4EQ3lQ3:g01hPS4F!#A~%!xh'5S4Gg01imS4H!sO+k<S4I!sO,!x[$5S4J!w|>!#q602!#q662!#q6$2!#q6-2!#q672!#q632!#q6=!sB%S4!$7P34K!w|:!#q6?2!#q602!#q6N2!#q6N4GQ3=Q1N!s%$r!$k5&NO1Q!$W|,Q!wx+O3S4LQ1yQ1Nf0!$k#'!$tt%SQ1[g01l[S4Mf0O1Q3l!sI%sQ4>Q1[Q!s=%g01mlS4Nf0!vQ%O!t[%S4Pi223blk!ts$2Q!xY@T!xY1!#rm62!#rm$2!#rm-2!#rm72!#rm32!#rm=!sB%S4!#~h34!#~h92!#rm?!uA$!xY-T!xYOT!}WT1NQ4P!xY2!xA+1!xA7Q4Mf1!x<91O1Q4Nf1!tT&!wzB!#sm02!#sm62!#sm$2!#sm-2!#sm72!#sm32!#sm=!sB%S4!$#a34!$#a92!#sm?2!#sm02!#smN2X!wzU!wq63!wq;4!wq94!wq%4!wq+!sa65!sa95!sa%5!sa%!xRA\!xR1]!xR7[!xR%\!xR/]!xR8[!xR4[!xR>!sB$S4!$%934!$%992^!xR@\!xR1\!xRO\!xRX!wR/7!wR98!wR%8!wR+g01o=!#7P5f:f6O5g020MS4TQ1Nf:!%+\&fB!#A3%!$mQ&p!%%P&5O1S4UO2S4V!#t\$4WQ!$mA%|Q1B!#A}$S4X!#BF'!$uY/!sC%YO2S4ZO2S4!$p}%!sM$bO2S4\Q1rg020dS4]Q1K!{>%g021=S4^O1Q!#>-'g022JS4_Q4^!vU$2S4`!yB$cQ!$nx/22lS4a!#t?'!t;$!s5'Q1SQ2`!vF&!uc+3g!$o7%!s]-!|V&!u[,W!#Dx+A!uX1W!|K'!sA%b!x51Q!#F,%!$r>$24FS4b!t\+!vm$c!u<'!t[$!sD,3gO3!tw'3bQ4cO1S4d!u`%g025`S4e!sR'!s\+!tV$g027:S4f!sD6!te+4dQ1|Q!sJ8!tX'!t+,!#x-'3!sd%!s+%!u]%S4gO2S4hO2S4iO2S4jQ!~i=b!~i1c!~i7a!~i%b!~i/c!~i8a!~i4a!~i>!sB$S4k!~i4k!~i:d!~i@b!~i1b!~iObO!#BlMWQ!vq%4[Q4i!vz>f!vz1g!vz7e!vz%f!vz/g!vz8e!vz4e!vz>!sB$S4l!vz4l!vz:h!vz@f!vz1f!vzOf!vzO!vq'4\Q4h!vz>j!vz1k!vz7i!vz%j!vz/k!vz8i!vz4i!vz>!sB$S4m!vz4m!vz:l!vz@j!vz1j!vzOj!vzO!vq'4`Q4g!vz>n!vz1o!vz7m!vz%n!vz/o!vz8m!vz4m!vz>!sB$S4n!vz4n!vz930!vz@n!vz1n!vzOn!vzO`Q4gg028TS4oQ1F!sl$FQ1CQ1E!s2$@f0f0i231pi241zn2001123000120123124i251e!t$$5g0291S4pQ1CQ4^Q1;!#<R$2S4qQ1@Q4p!s<-Q4F!t|&Q4I!u-'4Q3eQ!$2#$!u@'S4rO4!sa$!sj9!#9Q&!#=u&O4Q3gO4S4sp+02kO6!#9|&rQ3gO3Q!u^&!%Gd$!uc1!s:%f0!s9$!%H0'!s>+1f0i261ni271o!v$36127!v<7!v7%!u6>+02o!uz+o!uz4!#wM$4Q!uE%l!uE&!th&!s[+!uu-!uX+D!uS1D!uN5Df1f1!u?n30!tb'30!u?3!s8$!u?,m!u?&D!s`/!#U_+!sB01!sB6!uw/32!uw2!#Bl%!tK-!#wl%gO3p+02jQ1Xp+038Q1Yp+034O3!#Dk$9QS4tp+039g02:]Q1YO1S4ug02;g!s3&vg02=4!s3&wp+035O5Q!#Dg&g02>>S4xg02?TS4y!sF%1!#C[%!s5'g02@mS4zO2O2g02BC!su&{O2!#55<39!#55/3:!#55538O1!sQ%!#55+!sL$!#55338!#552!s8'!#556!sB%S4!$8634!$8693;!#55>!uA$!#55+!s5$!#55J!sb%!#55J!x;$;Q4uQ4vQ!wu%7!wu%3[p+03<Q4uQ3\!sD%O2S4}!ud%!%2A$d!uC&<Q1[Q4u!%LQ32Q1hO1S4~O1S50!u;$!u?$S51Q1~Q1n!$EI5!sS%2O1S53O1S54!s[%S55Q3h!#IQ$CPS56!w<+O7!tZK!s+$2CO1S57!t[+!ta+8!ta<1TQ14O1S59!tZ':!s/';!tc+DiS5<!tcX!v8-!t[+=!sQ$!tC$>Q1p!s_-T!s/-j!s_1S5?!t]+FBS5@!t]3b!#89&w!#M$$5AO1S5B!tv,=!sA$!$E50!#3-/!ys$S5CQ!$D~'!z0+7!#NE+4]Q5A!#45%!#Pj&!tY%Q!#Pe,Q5B!t^&5C!#O~+!sv+3!#Lj-O!#PV&!#R2$x!#32%9!#3A09O1Q!#3<$Q!#32A=!#320>!#326<!#32$=!#32->!#327<!#323<!#32=!%XA$5!#my35!#my93?!#32?=!#320!%Na$!#32I=!#32J!#Xx'!~u%>Q4uQ!~j%:!~j2?Q!~;+!}i'Q!}d%;!|#6?Q!}-+!|Z'Q!|U%!sT:=Q!{w%!{Q'Q!{L%!sT-!{6/@!{6C!wR&E!{60<!{6J;!{6<E!{60<!{6=!tx-!vU;<!v#6@!vU<!sT:!vU:<!vU9A!vUC!yN$S5F!vU0=!vUJ<!vU<F!vU0=!vU7!~c6!{g%!~c+=!~cLA!~c1B!~c7@!~c%A!~c/B!~c8!%^B%!~c-!s8&!~c8!sB$S5!%;B35G!~c:C!~c@AO!~c0A!~cO!sb$!~cQ!y?'B!zt<>!zF6C!zt<?!sT9!zt:?!zt9D!ztC!w:&H!zt0@!ztJ?!zt<H!zt0@!zt;!tv-!u};@!u}6D!u}<@!u}9E!u}C!x^$S5I!u}0A!u}J@!u}<I!u}0A!u}5!}q6!zu%!}q+A!}qLE!}q1F!}q7D!}q%E!}q/F!}q8!$|@$!}q/!s8&!}q8!%s[$5!%;U35J!}q:G!}q@EO!}q0E!}qO!sb$!}qYF!zD<B!zD6G!zD<C!zD9H!zDC!vd&K!zD0D!zDJC!zD<K!zD0D!zD9!tt-!uM;D!uM9I!uMC!wX$S5L!uM0E!uMJD!uM<L!uM0E!uM3!|i6E!|i1E!|iLI!|i1J!|i7H!|i%I!|i/J!|i8H!|i4H!|i>!sB$S5!%:`35M!|i:K!|i@I!|i1I!|iOI!|i]J!yl<F!yl9L!ylC!v6&N!yl0H!ylJG!yl<N!yl0H!yl7!tu/M!tuC!vR$S5O!tu0I!tuJH!tu<O!tu0I!tu1!{a6I!{a1I!{aLM!{a1N!{a7L!{a%M!{a/N!{a8L!{a4L!{a>!sB$S5!%8335!%8393O!{a@M!{a1M!{aOM!{aT!y</O!y<C!$@b%h!s82!y9FK!y9;!t,/!w'&!yH-L!yH5!t/:L!t/GM!t/4M!t//!zO6M!zO1M!zOLQ!zO1R!zO7P!zO%Q!zO/R!zO8P!zO4P!zO>!sB$S5!$;o35!$;o93S!zO@Q!zO1Q!zOOQ!zOT!xN:N!xNGP!xN4P!xNBP!xN1P!xN5!sW2Q!sW1Q!sW/!x}>U!x}1V!x}7T!x}%U!x}/V!x}8T!x}4T!x}>!sB$S5!$<r35!$<r93W!x}@U!x}1U!x}OU!x}Kf0!w?3S!w?1S!w?1NQ!$6k$0p,2LBO3S5Sg02G\S5TQ!&<c/f1g02H:!sU&1!sU&!s5,!$7Q%0O3O5i283Hb0!th$8i292!s2&9Q1NQ5S!s['Q1O!$1k,!sE$@Q1@!&,g'f1f0O4S5U!&-V'f2f!vQ$!$59'f!uk$S5V!sa$rQ1sf4!vA$!&2I$[f4f3!v7%S5Wg02HTS5Xg02Ho!t1$Vf1O3S5YQ3bQ1Wf!#gy%Zg02JF!sG$OQ1R!sM$g02KX!te&5f4f1f3f0O7!v_-!uD$S5[f0i2:1H!ug$:!s+$0g02M5S5\!}0$!#tq&\O!#tq4@g02M\S5]!sJ,O1S5^Q!s8%!sR&1S5_O3S5`g02N:S5aQ1D!uv$?!#uX$5]!ss%O1!s?$Dg02N_!#?@&]f1!sI$f0!tD+D!w/$3g02O<!s1$2O3i2;1y!u4$;i2<1x!s1$<S5b!u4-5^g02O]S5c!t$$^O2!#|k,5_Q!s>&_O2S5dO<fZO4S5eQ!u-$P7S5f!sr&]!uJ%g!xR$BQ!ut+!s>$O2S5hQ!sR%!uv,i!sR'!t'$jg02PZ!$TL$UO2S5k!sE%!$ZT,B!s@$!s1'VO2S5l!z9+000S5mg02QKS5nQ1~Q2aO2S5o!$<P$Q1~O2S5p!sd&2a!yv$!s1$b!#7#&!sl'q!sK&!sY%rg02R3S5sg02ROS5t!t&%f1O3pB0000i2=2Ha!v{$=S5uQ5rQ5s!t6'!t'/!sF$vQ!tl&7O2S5wQ!ta,7!ta,8!ta3x!s|&!tL&7!tL,!tF'y!tF18!tF3z!tF'0O2S5{!tF-0!tF,!wp$|!tI1}!tI10!tI5~!tI11!tI260!tI&!#:4$!%'&$61!tP,!s>%!%&K$!ws&!#:d,h!#65$!tc062!tc0!sO%iO1!tj463!tj0!s~/i!s~2!sU$4g02S3!zD,65!#t,,U!#t,$66O1!s9%!$V~'2STQ4Ug02T1!sb-7O2!ze$!#5w&S68g02TN!sI-9!ug&!{?%rQ5lQ1|Q4V!s7$!tk'S6:g02U5!s^-;!sM$!t_$!#=?$!s4$4V!#8t%V!%<h$!sf+<g02U\!sf-=Q6!$/g&67!uM$!sQ'>g02VB!sQ-?!sQ,4V!}D$!sR+@g02Vhg02WD!sW-AeS6BQ6AQ65Q68Q69Q6:Q6;Q6<Q6=Q6>Q6?Q6!tF%@!ty$!#9#$Vg02XPS6CO1Q3>Q6CO1g02Y<S6DQ1@f!yK$Eg02YZS6F!&H+%2Z8S6Gg02Z\S6H!s;'[GS6Ig02[fS6JQ6Jg02\FS6Kg02\fS6L!#7J$]Q!s-%^4S6M!tS$3O2S6Ng02^WS6O!s9$UO2O3g02_:S6PQ6NO4g02_aS6QO7g02`AQ!tE&Q6KO2S6Rg02`cf0f2Q5cg02aUS6Sg02b5S6TO2Q1?Q!s6%Uf0f2O2Q6TO3dg02c!#?K$Bf1O3O4S6Ui2>4__ffpB212>i2?8__varmap!s8$?i2@5__wit!s5$@i2A4__x1!{^$!sr%sQ1Pf0!u:$f0!xz$12Af0Q1RO1i2B7__arith!sf$Bi2C1r!s1$Ci2D1q!s1$Di2E2H9!s2$Ei2F2H8!s2$Fi2G2H7!s2$Gi2H2H6!s2$Hi2I2H5!s2$I!tO$VQ1RO2ei2J2H4!s>$Ji2K2H3!s2$Ki2L2H2!s2$Li2M2H1!s2$Mi2N2H0!s2$N!s+$:i2O7__sat1!sU%Oi2P!s7&!sr%Pi2Q!s7&!t7%Qi2R!s7&!t`%Ri2S!s7&!t}%Si2T!s7&!uB%Ti2U!s7&!u_%Ui2V!s7&!u|%Vi2W!s7%2!tm%Wi2X5cstr!s5%Xi2Y4cst!vi%Yi2Z4SBJ!sB%ZO8Q5eQ5`Q5gQ5hQ5iQ5jQ5kQ5mQ5oQ5qQ5uQ5vQ5wQ5xQ5yQ5zQ5{Q5}Q5~Q60Q61Q62Q63Q64!|iC!}5Qp-0!};&!}A&SQ6Cg02c`S6Vg02dLS6W!|;%e5S6X!sM$pO2Q!s<$Q!s7&oO2S6Y!s4'!#SG$O2S6ZO3!|Q$e^S6[O2S6\!t/%Q!s/,V!sp1lQ1pO1!t-,!s{+mO2S6]O3O3Q!sq%^!sh'^Q2VQ6C!#Gv%3O3!#3I,fJS6_!so$!s+,g02fhS6`!}r$f4!sA'DQ1@f2O2S6af4Q!sE&O4O4!sI,!s+%!s_,!sY$3O2S6b!sM%!s[-1!sU5!sk>4O2!sh3O4Q!#5B+gFS6c!#3v+IQ6J!s%$Kg02gjS6d!sB7Q6G!s=9L!tQ$!#5O$2Q2DO1S6eO2S6fQ!#5@%Q6QO7!sfBNg02hNS6gg02i5S6h!s<$f!t#&2EO2O3S6i!ss&O7Q4_Q6JO1Q!u@<iXS6j!u@Vi!u,$O!tE$BO2S6k!u8I!sX%FO2S6l!si$f!t{KQ!w8X!#9N$!tp$mQ6g!vH&52O2!tF&g02j<S6n!sk7f6O6!tf,g02j`!t:9j!u#mh!u,-!&`Z7!%XH-!$95059O1S6oO1!s$?S6pO2S6q!t2&4UO2O3!zBP!ve$!tu%q!tx,57O1S6rO2O3!x@,!wy^S!uc4T!v%=6!ujCsO2S6t!u][t!tc&5>!uU0O7O6O8O8O8Q6RQ6UpB212>!s+$?!s+$@!#>]$i2[4__x2!s4$[i2\4__x3!s4$\i2]4__x!#W9$]i2^4__p!#?=$^!#8w2!#T[$2!#T[/2!#T[&!#UG+3f4!#UG0!$bU'1|Q1Bf3O2f6!sW&!$e=$[Q6p!#D|%u!&nY$|f3!s=&6rO2S6v!si+sQ6s!sJ1s!v6$S6w!tW%g02kD!#J]-!s+212A!s+$[!s+$\!s+$]!s+$^f0Q4ZfNfOp,1SfKfJfLp+01BO!#>]$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$IQ3b!uV,6ufC!u#%CQ!u@3!s?,!u5&O1e!si$J!s+$K!s+$L!s+$M!s+$!#AW%!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$!y+%V!s+$W!s+$X!s+$Y!s+$ZQ5ZeO4i2_2H!#V:$_!#V@&`2HO!s2$`i2a3HR!#RQ$ai2b2n!#N-$bi2c2a!s2%c!y:&5UQ!#Zx$5WQ1rQ5YQ5Z!#N4/;!wU4b!s+$cg02kaS6x!#[+$Q1Wp,1mp+03]p+03\p+03!&fJ%2@p+01Fp+03Ap+03Pp+03Op+03!#^S$!sI$g02m3!&d^%O!&da,p+03@f1O!$5r%4O?Q!&_o$!t--AO4g02nES6y!z^$R!#W<%!zp,!&g+N!#4H$z!#3#>!#XD&!{u&p!$p;&!so112Q!&r/2S6{O2S6|Q2F!sf%!}<%6|g02n_!}8%1[g02ol!u'7TQ!%[H%!s$,2!tZ%!st1Q2R!sr'Q2R!|~$!sM7g0318S6}!sR+6}!~5$!sR+!sO-2JS6~!sO,~!sO0!s$,S70!%+l/5!$rP'Mf0!vW,!ts$!%'m&!zO$0S71O2S72O2Q6yQ70Q72g033ZS73Q1NQ71fvQ5X!#aA%vQ1O!#i'$!t%%v!t%2!$up$vO1Q4N!&9x$!uF$!#eH3vQ6y!sy'!#eF0v!#eF'kO3O5Q!#b91X!#b96!#_>+X!x[$74Q5_O3S75Q!#ax>!#a$'XO1Q74!#`c%74!#`{3dO<fVO4Q75Q!#`h'YO1O!%s0$!#`e,!s;$S76O2!#L5S!#[R-!$oJ$!#[O1c!#[O9d!#[O4!#[L5e!#[L4!#[I;!$ml$77!#[L0!#Ms}!#L^0g0344!s-&!#m>$u!&rt$2Q6ZO3Q6]!#LW%!#LK+!#LE&!#Ja&af1Q6b!#JE+!#F%o!#Ev,1!&yT%2S78!#@='!#Ey85!#Ey-!t^<!#EID78!#@s%6{O2S79!#DC%!#A7$N!tf'!&vF%!#A<+S7:!tK`78g035>!t7-!#J@$l!t2-!t/,!vuWNQ6PQ!ve,7:O7!#C;F!#C3$!#C'$!#Bm6!#B+&1O2!#AE$!#p{$!v]$Q1[f1!#BU&?Q1@f3!sC%!uM%!#CO%!#C-$!s^%4!s^+3f5!#6D&!#AsI!#Am$Q4Np+01Q!%Ai&M!s4&f}p+01Hp+01IO!#Yn$!#A~N!#78&!sf%!#7;5!s?&!tM&!$4~&2!#A{~!#A{3O4O4O3O3!&|F,1SQ6{O4!#852Y!#85776!#7~%;!#7~HYO1!sZ$!#7~$6!#7~7WO4Q7;!#7~+Z!#7~6!s;$!#7{ac!#7{6d!#7{,!#6o/!#7l8f!#7lMf!#l74!#7iw!#7'%!#7%+E!#6tZ!#6783O6Q!#XIW!#4X&!#5z'!#XIIl!#Q5/O7S7<!#52,7<!#4@G!#44'rf1!#OY+0!#3E$!#OZ,!$E^&!sI+1!sI4!x53A!#3T+Xp,1Sf~O!#fj$!#36N!#F0+BO2Q4YO2S7=!#Mh~!#Mh47=Q!#L45`p+03_p+03^!~|&p+01Nf0p+03Sp+03Rp+03Qf!#t=$6{!$&%$!#Ke-!s_&|O4p,3OUT!$-D%,!%v96C!$,l+O1p,4junk!$,]-S7>O4Q1rg035e!sl27>O4S7?!%dt-!s?$g036lS7@g037LQ7>O1O1O4S7A!sP4!tK-4S7Bf0Q7?Q7Ag038US7Cg0391S7Dg039P!tz2Q1mO2Q7D!sz4Q7@f0O1!$/d%6f0!s_2g03:!s:3O1O6!so7!sM4S7EO4Q7CQ1@Q7E!~i$!s\2f0!tH&4f0!sb,g03:T!$3--!#8=0a!#IL@a!tI%F!#8L%G!#8LHaO1Q7F!#8L&F!#8L7_O4Q7G!#8L+b!#8L6b!#8Lek!#8L6l!#II9m!#IIGn!#8[Mn!#8[~!#zJ+!#8XS!#H7B!#7/,S7H!#7'+H!#7'B!t^$<!v$%f!$&Y0A!zW/!y?%!#v;$!#6>OI!#Ap~!#Ap42O6Q7Bf0i2d2W!sw%d!s+'012di2e2_!$6X$e!$4W$n20010!s#$12!s/&!tc%Q7B!#6x6b!v&$p+03`!#4M3!#6}$Dp+03Up+03Tp+03Sf5!sO4p+03C!sR$!#7:0!sy'Q2HO4p!&+7$XQ1r!#7B+Q1!'Dq,!#AN$2SQ2Tg03;2S7IQ2gQ19!#XH%1!$>#,4S7J!sp920!$?''!sf'Q1f!se5K!tW<5:!tW,!sj-g!sj5L!sj=4!sj8B!sj5M!u=:e!se6zp,1z!~4$!sk2N!tW=3!tW722!sp;O!sp2k!sa&2U!tS'q!sa;P!xI=2Q12Q6zO1S7!$Im0!t`,4!s};RQ1rQ3=Q!#OB+!%4K$@O1Q1vQ1w!s_&1Q1yQ1@!$=F$!tV9!tK$!tI3!sW$!tB0O2i2f2m!#fS$fO2S7S!tR':Q1:!s/H!v%9B!tL-f4!tD1!sY94U!sY+2Uf3!sYG1S!w1$!t9/2!s^G2l!t9/1!sY2!xG?!#eO&!t@-0!vq3!s$%i2g2rs!vw$gO2i2h2ao!s4$hO2i2i2n!s4%iO2i2j2ai!s4$jO2i2k2n!s4%kO2S7T!xw$r!#;<&!|#+Q1|!s4+!'S\%S7U!sS0!{b,Q1|!s4+!sS+V!sS14!sS04!sS2!%YU'sQ2!|%/!tU$!s4&!'T:%S7XQ!#W?&!v^$O2S7Y!{6'!%Ze$!x_+1BO3S7Z!#J=$!w4&!#=p$U!#JX$1O2S7[O2S7\O2S7]O2S7^O2S7_O2S7`O2S7aO2S7bO2S7cO2S7dO2S7eO2S7!{8$gO2S7hO2S7iO2S7!%U_=3!%U_03!%U_63!%U_$3!%U_-3!%U_73!%U_33!%U_=!sB%S7!%U_37!%U_93!%U_?3!%U_03!%U_N3!%U_N7JQ!vq%7KQ7!%U_=3!%U_03!%U_63!%U_$3!%U_-3!%U_73!%U_33!%U_=!#fq&!%U_37!%U_93!%U_?3!%U_03!%U_N3!%U_N!vq+7LQ7!%U_=3!%U_03!%U_63!%U_$3!%U_-3!%U_73!%U_33!%U_=!sB%S7!%U_37!%U_93!%U_?3!%U_03!%U_N3!%U_N!vq+7MQ7!%U_=3!%U_03!%U_63!%U_$3!%U_-3!%U_73!%U_33!%U_=!sB%S7!%U_37!%U_94!%U_?3!%U_03!%U_N3!%U_N!vq+7NQ7f!vz=42!vz043!vz641!vz$42!vz-43!vz741!vz3!s8'!vz7!sB%S7o!vz4o!vz:4!vz?!uA$!vz,!s5$!vzK!sb%!vzK!vq'7OQ7e!vz>6!vz17!vz75!vz%6!vz/7!vz85!vz45!vz>!sB$S7p!vz4p!vz:8!vz@6!vz16!vzO6!vzO!vq'7PQ7d!vz>:!vz1;!vz79!vz%:!vz/;!vz89!vz49!vz>!%Jt$7q!vz4q!vz:<!vz@:!vz1:!vzO:!vzO!vq'7RQ7c!vz>>!vz1?!vz7=!vz%>!vz/?!vz8=!vz4=!vz>!%C1$7r!vz4r!vz:@!vz@>!vz1>!vzO>!vzO!vq'7SQ7b!vz>B!vz1C!vz7A!vz%B!vz/C!vz8A!vz4A!vz>!%<8$7s!vz4s!vz:D!vz@B!vz1B!vzOB!vzO!vq'7TQ7a!vz>F!vz1G!vz7E!vz%F!vz/G!vz8E!vz4E!vz>!%6G$7t!vz4t!vz:H!vz@F!vz1F!vzOF!vzO!vq'7UQ7`!vz>J!vz1K!vz7I!vz%J!vz/K!vz8I!vz4I!vz>!%1^$7u!vz4u!vz:L!vz@J!vz1J!vzOJ!vzO!vq'7VQ7_!vz>N!vz1O!vz7M!vz%N!vz/O!vz8M!vz4M!vz>!sB$S7v!vz4v!vz:P!vz@N!vz1N!vzON!vzO!vq'7WQ7^!vz>R!vz1S!vz7Q!vz%R!vz/S!vz8Q!vz4Q!vz>!sB$S7w!vz4w!vz:T!vz@R!vz1R!vzOR!vzO!vq'7XQ7]!vz>V!vz1W!vz7U!vz%V!vz/W!vz8U!vz4U!vz>!sB$S7x!vz4x!vz:X!vz@V!vz1V!vzOV!vzO!vq'7YQ7\!vz>Z!vz1[!vz7Y!vz%Z!vz/[!vz8Y!vz4Y!vz>!sB$S7y!vz4y!vz:\!vz@Z!vz1Z!vzOZ!vzO!vq'7ZQ7[!vz>^!vz1_!vz7]!vz%^!vz/_!vz8]!vz4]!vz>!sB$S7z!vz4z!vz:`!vz@^!vz1^!vzO^!vzOZQ7[g03<7!'9F%+04b!v,$!$RA$!vR$`O1!v;3`!ue%{!v>0!s;&|!vA:!sE&}O2S7~!vD2}O2S80fvf5f1f0p+04Sp+04Rp+04Np+04!#>>%+04Kp+04JOE!x-$W!u,AO6!xQ&!sC%Q7{Q7|Q7~Q80O6O2!si3c!si3a!si-!#hX74!#hX34!#hX=!sB%S81!y<381O!#Y|&!{A9!'4O04!'4O64!'4O$4!'4O-4!'4O74!'4O34!'4O=!sB%S82!u'42!{A:!'4O?4!'4O04!'4ON4!'4OO!xG-e!xG3c!xG-f!vB8d!vB4d!vB>!sB$S8!&{q383O2O6p+04!#sF$sQ1BQ7!v/1e!uK$1S8!$Id%84!sg,O2O2Q5X!y,;!'6Z04!'6Z64!'6Z$4gO6S85!y0,!'6]74!'6]34!'6]=!sB%S86!ul46O2O6S87!y36!'6`?!uG$2S88!y6,!'6c%S89!y9I!'6fES8:O2S8;O2p,2SQQ1H!vu%!$7J$!$`t$!+Y1$!s%YIQ1@O2S8<!s-&=!s-&>!s-&?!s-&@!s-&A!s-&B!s-&C!s-&D!s-&E!%J]&O2S8F!s;&G!s-&Hg03=LS8IO2S8JQ!s-%K!sC&L!s-&M!s-&NQ4^O2S8OQ4pQ!s4$!s/$MQ!&87$!sV$!s/$K!s/'JQ8I!s/$H!s/'G!sA'F!s/'!tn+!s4$D!s='C!s/'B!s/'A!s/'@!s/'?!s/'>!s/'=!s/'<!s/&!vm$!s/$!s\%y!$<9%g03>gS8P!$=S&4g03@@S8Q!s7/AYS8R!s7/C6S8S!s7/DPS8T!s7/EiS8U!s7+!'MQ+O4Q!&UF+4!&R^,4!&RN,4!&Rd+O4!&:K,4g03GCS8V!s7/H\S8W!s7/J5S8X!s7/KQS8Y!s7/LnS8Z!s7/NGS8[!s7/O`S8\!tQ-!$@k'4S8]!vw$!xe~!xe~y!#5Q'8P!s1'O4Q8Q!s3/R!s3/S!s3/T!s3/U!s3-1A!s3-4a!s3/b!s3/f!s3/e!s3/I!t%/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\!t6/F!s3,S8^O3S8!+Oc$!%9y$3Q9S8`!sI'Q6TO!%L,'3RSS8!&]i'8!uZ,!%VI,!&\a$!so$SmS8b!so4!sA$UHS8c!wR-!sF&O2!t9+VaS8d!t9+d!t97!ss'X<S8e!ss5!sq+YWS8!&\]'8f!sq?[2S8g!sq>\JS8h!sq+h!sq?]bS8i!sq>_<S8!'<r'8j!sq?`VS8k!sq>b2S8l!sq+l!sq?cNS8m!sq>dkS8n!sq+n!sq?fHS8o!sq7r!st+g`S8p!st+p!st,!sK/i:S8q!sK+q!sK9jSS8r!sK+r!sK/!sH&kmS8s!sH+s!sH,S8t!#CR$!u90!%^c'56!#5/&2!s8-!sc&!&o=-!sD'<!sV4<!sV@@!sV4@!sV:g!%`F+!sG8!w2,g03mFS8uO3Q1@!},$!+d/%!uo-!$g:'!&-G+!v<&!s6$g03n_f!v>$vO3!sJ-!se%Q8vO3!xe'i2l1jpB112l!vc3!tb/408S8w!tb%2<!~i$|f1Q1SQ6o!#?[$x!s8%!ttGf2!td6f2!tc,!ti'm1i!ti$m!za441RS8y!za7!vR1Z!t\=!x''f1!t\,!x,+f1!t\0!tQ1!t10!#8D,!t13!'bb'!t1-!xo,!t15Q1rg042lS8z!wr+!wQ3Q4zO3Q8t!s^%!#L:&!s$=S8{!#J8:iO1O3f0Q8_Q8{Q4oQ8OQ4^Q8OQ1C!#>A&^f0f0!&UZ5!$U&$5S8|Q8]Q8^f1O6Q1?!sZ$!&Z#+!#:,+3S8}!t1&1@!t101@!&W4$!#?Q$1@f1!t?84!tS?~!tS&2O!%Qm&!#@n'!#;g-3S90!tSK!s4$L!taT!s:11!tu091!tu&3!tu,!#Bv&!#=k-3S92!tuY!s4$K!u'h!u?@3!u?&4!u?,!#EH&!}%/3S94!u?&8I!u?08I!u?/8I!u?/!s4+K!s40J!sj$I!&_a$n1c!u>6n!uR^!uf@5!uf&5!uf%8IQ!#HA'!#C--3S96!ufu!s4$H!ut,!uoJn!uo^!v'@7!v'&6!v',!#KW&!#F@-3S98!{+g!v',!s4+H!s40G!{VT!v97!vM|9!vM&7!|:,!#O7&!#It-3S9:!vM~!vM6!s4$FQ!#33f!vo~!vo5;!vo&8!vo,!#S9&!#Mr-3S9<!vo'!#Q:%!vt0!s:%!vy0!s9&!v~/!s90K!s95!w0%!s90H!s95G!s_5F!s95!#S3+!s>+!w\87!w\J!wp~!wpI=!wp&9!wp&!&$o+!#>_&I!wu/>!{f~!{fD!wH3!s9'D!|/T7!vY^!we~!we5?!we&:!|W+!'0m,e!w`/@!w`~!w`e!s4$C!wnT!v:7!x&~!x&qA!x&&;!x&,!'65+!#XV,S9B!x&~!x&s!s4$B!x8h!xL~!xL~!xL&C!xL&<!xL,!'<q'!#bQ,3S9D!xL~!xL~!s4'A!xZb!xn~!xn~!xnDE!xn&=!xn,!#er'!#hN,3S9F!xn~!xn~!xn4!s4$@!x|~!x|5!y8~!y8~!y8&G!y8&>!y8+!+B^,A!y8/H!y8~!y8~!y8B!s4$?!yF~!yFI!yZ~!yZ~!yZ&I!yZ&?!#M_+!#zs&!#uV-3S9J!yZ~!yZ~!yZP!s4$>!yh~!yh]!y|~!y|~!y|&K!y|&@!y|,!$&&&!#|a-3S9L!y|~!y|~!y|^!s4$=!z2v!zF~!zF~!zF~S9M!zF&A!zF,!$1[&!$+6-3S9N!zF~!zF~!zFl!s4$<!zT~!zT~!zT&!zh~!zh~!zh&O!zh&B!zh,!$9V&!$4,-3S9P!zh~!zh~!zhzQ!$AO&!s4$!zv~0!{2~!{2~!{2~!{2<Q!{2&C!{2,!$As&!$<F-3S9R!{2~!{2~!{2~!{2,!s4$!sz+!{@54!{@~!{@$!{T~!{T~!{T~!{T9S!{T&D!{T,!$JZ&!$E%-3S9T!{T~!{T~!{T~!{T<!'b53!{T~!{T~!{T~!{T~!{T?U!{T&E!#c++!$S?&!$<G-3S9VQ9VQ9TQ9RQ9PQ9NQ9LQ9JQ9HQ9FQ9DQ9BQ9@Q9>Q9<Q9:Q98Q96Q94Q92Q90Q8}p+05OQ1Hp+05Vp+05!&;/&?Q!$Vf~!$Vf~!$Vf%+05!~{&!s0%!$P}$!s2,R!s2-S!s2-T!s2-U!s2,1A!s2,4a!s2-b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2-!wy~!wy~!wy'W!wy+W!u]%Q!s2-R!s2-S!s2-T!s2-U!s2,!wy%!s2%!wy%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+!$K3'6SQ8`!s=&!$P/,Q8!u2$UO1!s0&XO!$US7Q8b!sc36SQ!$UH$!t:&!$UG0Q8d!t#+d!t#6!sg&e!sg4!se'f!se+f!se=g!se<h!se+h!se=i!se<j!se+j!se=k!se<l!se+l!se=m!se<n!se+n!se=o!se6!$O&&8p!sh+p!sh+!sE-q!sE+q!sE7r!sE+r!sE-!sB%s!sB+s!sB+S9!+9p%!$PZ2!$T,'!#3I%2!s80WO1O2S9XO!$TA6!sX3<!sX-Y!sX6@!sX4@!sX-Z!sX53f!sX33f!sX-[O!$TV0!{d&!$TP8+05Y!$RY8!s]'!$T@/+05Z!s;&S9\!$Ot/!$T=6!sj'!$T7/!$T$,!su%!tL:X!$T#2+05[!s:%S9]!$T%0!$S|7Q!$Sw$!z$2!$Sv2!ux;!wK'!$Su0!u$%f!yQ$^!$SwK!z,&!$Sv5+05V!$Sv2!t`%!t2%_!$Sx3Q8z!vv'!w-34zO3Q9W!sW%O!$SqC!$Sn9!|$%f0Q!#@|~!#@|~!#@|/V!#<%'V!#9e$Q!s2-R!s2-S!s2-T!s2-U!s2,!#<%$!s2%!#<%$!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2-!wy~!wy~!wy'Y!wy+Y!u]%Q!s2-R!s2-S!s2-T!s2-U!s2,!wy%!s2%!wy%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9`O!#A#3Z!#A#6XO!#A#&[!#A#?Z!#A#9Z!#A#:!t#$d!t#6!#A#1Z!#A#8!se$f!se=g!se<!#@u&!s0&[!#A#?Z!#A#8!se$j!se=k!se<!#@u&!s0&[!#A#?Z!#A#8!se$n!se=o!se6!#@A'!#@u&!s0&[!#A#6!sE$q!sE7!#@u&!s0&[!#A#3!sB$s!sB+S9aO!#A#79X!#@p/!#=,$!t8-9Y!#@^/!sF5Z!#@L/!sF5[!#@:/!sF4!v@+!#@7<\!#<1/9\!#>X/]O!$m>0!#?z>Z!#?zA]!t71]!t70^!$li6!#?fAZ!#?f@!uO2^!#?U/]!$lKQ!xX&!sv-_!#?A/\!$l89!#?>%Z!#?>1Z!#?>'a!sW%O!#?>D!#bI$4^Q8|Q4!#:&~!#:&~!#:&$X!#:&'X!#7f$Q!s2-R!s2-S!s2-T!s2-U!s2,!#:&$!s2%4a!s2-b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2-!wy~!wy~!wy'[!wy+[!u]%Q!s2-R!s2-S!s2-T!s2-U!s2,!wy%!s2%4a!s2-b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9b!$u#0!x:%!sI-3!#ln,~Q9`!ve$!xS~!xS~!xS$\!xS+\!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9c!$y#0!#Dk$!sU-!xS-9!wR%!xP~!xP~!xP$Z!xP+Z!v4%Q!s2-R!s2-S!s2-T!s2-U!s2,!xP%!s2%!xP%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2-!wy~!wy~!wy']!wy+]!u]%Q!s2-R!s2-S!s2-T!s2-U!s2,!wy%!s2%!wy%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9d!%%U0!x:%!sa-!}K/3Q9b!ve$!xS~!xS~!xS$^!xS+^!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9e!%+i0!#<C$!sm-!xS'8IQ95Q9c!ve$!xS~!xS~!xS$_!xS+_!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9f!%/V0!#<C$!sy-!xS/7Q9d!ve$!xS~!xS~!xS$`!xS+`!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9g!%1~0!#7K$!t,-!#7U-9Q9e!ve$!xS~!xS~!xS$a!xS+a!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9h!%4+0!#7K$!t9-!xS/;Q9f!ve$!xS~!xS~!xS$b!xS+b!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9i!%5h0!#7K$!tE-!xS+!wT&9=Q9g!vj$!xX~!xX~!xX$c!xX+c!v<%Q!s2-R!s2-S!s2-T!s2-U!s2,!xX%!s2%!xX%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9j!%6P5!#7U$!tV-!~2/?Q9h!vj$!xX~!xX~!xX$d!xX+d!v<%Q!s2-R!s2-S!s2-T!s2-U!s2,!xX%!s2%!xX%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9k!%7C0!#7U$!t]-!xS/AQ9i!ve$!xS~!xS~!xS$e!xS+e!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9l!%7l0!#7U$!ti-!xS/CQ9j!ve$!xS~!xS~!xS$f!xS+f!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9m!%7s0!#7K$!tu-!xS/EQ9k!ve$!xS~!xS~!xS$g!xS+g!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9n!%7X0!#7K$!u%-!xS/GQ9l!ve$!xS~!xS~!xS$h!xS+h!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!vP%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9o!%6s0!#7K$!u5-!xS/IQ9m!ve$!xS~!xS~!xS$i!xS+i!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!vD%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9p!%5l0!#7K$!uA-!xS/KQ9n!ve$!xS~!xS~!xS$j!xS+j!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9q!%4C0!#7K$!uM-!xS/MQ9o!ve$!xS~!xS~!xS$k!xS+k!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9r!%2P0!#7K$!uY-!xS/OQ9p!ve$!xS~!xS~!xS$l!xS+l!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+S9s!%0;0!#7K$!ue-!xS/QQ9q!ve$!xS~!xS~!xS$m!xS+m!v7%Q!s2-R!s2-S!s2-T!s2-U!s2,!xS%!s2%!xS%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+!%,Y0!#7H$!un-!xP/SQ9r!vb$!xP~!xP~!xP$n!xP+!,cS$!u`%!s2&R!s2-S!s2-T!s2-U!s2,!xP%!s2%!xP%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+!%&U0!#7E$!uz-!xP/UQ9s!vb$!xP~!xP~!xP$o!uT+!,f%$!xP%!s2&R!s2-S!s2-T!s2-U!s2,!xP%!s2%!xP%!s2&b!s2-f!s2-e!s2-I!sz-V!s2-W!s2-X!s2-Y!s2-Z!s2-[!s2-\!t--F!s2+!%#Q0!#7B$!v+,!$Sp'!#5:+!s0$6!+nq+@!x~,!s0%61!sB/!v`'!s0%62!sB/R!sp&!s0&3!sB/S!sp&!s0&4!sB/T!sp&!s0&5!sB/U!sp&!s0&6!sB-!wX$64!#P$&6!04w,!wh%65!#Uq&68!sB/b!sp&!s0&9!sB/f!sp&!s0&:!sB/e!sp&!s0&;!sB+!#m:-69!s0+<!u?/V!su&!s0&=!sB/W!su&!s0&!'7H%!#~o+6<O!#~o%6?!sB/Y!sp&!s0&@!sz/Z!sp&!s0&A!sB/[!sp&!s0&B!sB/\!sp&!s0&!-U[%!$Ht+6AO!$Ht%6!/E]$7C!sB,BO1Q4^!$kl%2S!s?&!$kr%g044?S9tQ!&#z,1O3S9u!sQ%f0Q!sC%+06!'/y$3O!+Lm$0Q7C!w+2BO!&'J'!t=&!sm'!tY&CO1Q9t!+w2$!sm&7g045HS9vQ!'s@$!%fK&D!sh2!tW/C!tW06Q9vQ!,o5,!sh'!s8&!tW5!sG&!tW3Q9v!v:1!vT,!tS4!si%!v+0!tS%!v+'!si'!v,=!sH'!v-7f!sS%O2!t:,fgO6!u3,f_O6!w;,p+03@!sE%!s7,A!sH+EO1f8!sE+EO1f0O6!$ql96EO1O3ei2o4ESBq!ta$oi2p4_H17!s4$pi2q4_H16!s4$qi2r4_H15!s4$ri2s4_H1!&g6$si2t4_H1!uO%ti2u4_H1!+E9$ui2v4_H1!+S5$vi2w4EW!t>&wi2x4_H1!%6p$xi2y3_H9!s3$yi2z3_H8!s3$zi2{3_H!te%{i2|3_H!td%|i2}3_H!tc%}i2~3_H!tb%~i303_H!ta$30i313_H!t`$31i323_H!t_$32i333_H!tP$3!u6%ef0O!+k:$:!s0~!s0~!s05!uN%i343ECJ!ua$4f1f0O2n2111!'sn1i354SQ!+kg$35i364ESB!v?%!w;%p!s+$!x1%r!s+$!'g/$t!s+$u!s+$vi374EW!s^&!x$%!,&K$!+SH$z!s+${!s+$|!s+$}!s+$~!sV$!s\%!wh&p!wa~!wa~!waR83EC!um%8!wa?93SQ!w`%9Q5XQ85Q8;Q73Q1>!s%$rg046TS9wp+04hf0O2Q!'q$'!s/4g047ZS9x!&x2$Q3lp+04!/%664jO1f3f2!tg$<i3:1h!tx$:O2i3;1W!s3$;O2i3<1S!s3$<O2O2i3=2s'!s6$=p+04dQ5XQ!ti%g!s6$!tl@Q!tg2!'a,64!'a,$4g!tj'!te'!t`'!t[%S9y!&xQ$1H!tK01?Q1IQ1J!s6%1!s0&gO1O3p+04`p+04_O4!v~$@Q9yp,1S!s3&!tw>j!tw7h!tw%fp,1S!ty7p,1W!t%,!sx2i!sx7g!sx%ep!/;&%!sz,Q1BQ5X!&}S/h!&}S2fO1O!'$r$!/@,+!u|'BO3S9!/3^$[!sc&1SQ3]Q3^!sJ$!+kq$9{O4S9!/pg$`!sM+!sk%3S9!/tX$c!,J''4i!/?W6!$rB-!&}[$S9~!$n=-!&}p%!/?H&:0!s}$j!tz+rQ3k!-bI$!s9$p!/?9+:!sD%n!ti%!sC/!v&$O5S:!'-;$!/?01!t$$4S:3Q3r!sz13S:4O2S:5O2S:6O2S:7O2S:8O2S:9O2S::O2S:;O2f!z'$9zQ:;Q9v!xB$BQ1@Q6Sp-0g048of0!,,}%?!sD'BO!$u3$|!0Hf%!$t2&!'{g$!wj$f0O!'{b%!+#g$!sW,!ss%5|!$p^$n!++i&2!++e$012!+X-&!tC%!xY'p+04bO6Q9ze!u#$|Q::!u#$>!xV&>!xp&i!xp&!+8-'mp+01ZQ9{g049L!vE%!ss$2O6!sq$}Q:9Q5Xg04:_p!y32!#4U$;m!s>3S:<g04=;!s>5=O2p+01VQ5XQ:<Q:=p+01Rp+01NO4O4!s=$0Q:8p+01J!{b$!y8+:7g04>J!tq+c!~h%:1Q:!#D~$!#Ec11rQ!-i\&f0!um$46O5Q!-iG&!#BH$4e!-iB%9~O5!}y%!#EtB1rQ4G!sm+!t%$!se07!y@&3g!wn$!sT0Q!-j_/f0!s[+4p+02_!|S0dO1!vK%a!#DE&!xX&1b!#DH&!s7'cO6Q:1!xi$:2Q:5Q5X!+=h%!~S+6{O!,}j$c!s@,i!u1'4S:>!}N'?!s`02!/#6&:@O2g04?fS:A!s|/fyQ!+9#3!+}y$!+9++!+8mD79!+IK'!+8]8!'2K%6{O2f!+5V$BO!u]$:?Q:@Q3cg04A5S:BQ:>!';9$_O1O2i3>2H!#:t$>Q!u/+!uK%f|!u0g!+Y7%@!+{$'!u8B2@!u8/!{Z$:2!x$%3Q:!{g$!-vg-!-v[/9~O2S:!']{$O2O2!sG$BQ1sQ:Cp!+gr'S:!+rn&!-u~$cQ:BQ:D!v4-!v-%O4Q:3eg04AT!|b%,!/Ng-+04cp+02J!z/$!zE%8!,'<$!s$/!#;#2!'63>!#6~'Q1BO<e!sk-85!ux$87Q8:f1g04B!#3Y&4o!+:6/!'6%+fwp+04Wf0O!'5nE!'5E>7@Q8!-5f$!'5;=!t16j!'6y?hO1O2S:E!'6y+hO!'=1A7@Q:E!tWA!tU6k!tU@iO!'>]/iO!'>]M!sb$!v5Af0!tZ0!'{x?4j!v1%F!t],j!v1GF!v1;Q73!v'3n!tO@l!v'1l!v'Ol!v'Cf1f0O4i3?2OC!|n$?!s>-!+CL+1!%b{$<!+CL&!~`$O4i3@3OL'pB213@i3A3CU!#OD$Ai3B3ZS!s3%B!#Jn'!ss-!#Jn&C1a!se$Ci3D2PB!sW$Di3E2P8!s2$E!tX7!sc%!tx$:i3F2P!#L#$F!sRC!s+$u!sL+1!sL>v!sLHx!sLHy!sLHz!#N51!sL9{!sLH|!t@H}!sLH~!sLG30!sLH1!sLH2!uZG33!v$He!t@?2!yV$G3SKO!zC$Gi3H3WR!s3%Hi3I3SKS!s3$Ii3J2S!s?%Ji3K2R!s>%Ki3L3SKP!s3$Li3M3CLR!s3$Mi3N3LIB!s3$N!uN%!u-1!zd;i3O3WL!|J%O!u;2!sY<P3W!#YP%P!sSEQ3L3!sS%Q!vcCi3R3L2!sS%R!sSES3L1!sS%S!sSET3S!u&&T!y-C!uJ?!x4%U3LN!ss%Ui3V3WB!s3%Vi3W3S!s3&W!#XYHX2V4!sV$X!teCi3Y2V!#`q$Y!sREZ2V!xq%Z!v:E[2V!#\m$[!{#E\3IN!zM%\!u9']3EN!#XX$]i3^2E!s2%^!y1E_3LB!sS%_!sSE`4blk!sT%`!sT7!#9$&!x0Ia3IVT!ss$a!s+$0i3b3AP!t-%b!y8_!t|%c3WRP!ss$c!s+$1!sYEd3WR!tN%d!sSC!ssEe3BLK!ss$!~-Ff3RG!v'%f!sSC!sL$2!sLH3!vdC!s+$e!{1Eg3GA!s3$3g!sSEh3ZS!sS%h!sS'1!{3<i2AH!{2$ii3j2AL!s2$ji3k3ID!wQ%!/7>$t!ugG!#>',!w0<l3AN!tl%l!v<H!#>X~!#>XA!sL@{!sLH!#>Xii3m4LOS!|]%m!sTEn3ATL!sS$n!tOH!#?[~!#?[A!sL@!|Olo2H!v[%o!sR?!{y%p3O!#ka%pi3q4OUTR!s4$qi3r3OUI!s3$ri3s3PV!s@%si3t3PV!s@%ti3u2F!#H%$ui3v2Q!#:|$vi3w2Q!#:\$wi3x2Q!#:<$xi3y2Q!#9t$yi3z3MSG!s3$zi3{2C!t0%{i3|2O!xA%|i3}3H!#Jq$3}i3~3DT!s3%~i403IZ!s3$40i413IR!s3%1i423WM!s3%2i433RP!tY$43i443WM!tN$44i452W!us$45i463RQJ!s3$6i473S!s3&7i483I!#={$48i493H0!s3%9i4:4CAR!s4%:i4;2s!s2%;i4<3hd'!s3$<i4=2zr!s2$=i4>4ist!s@%>i4?2m!tu%?i4@2m!tt%@i4A2m!ts%Ao").
Qed.

    (** THE D CASE: the hooked run asks, the schedule denies *)
    Lemma infl_D_core : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      zalloc_hook_denied ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofP.infl_JW m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
        pv flush inp outp out_cap inb z sT S W sz ->
      ZiInflProofP.infl_APX sp pv inp outp out_cap inb sT S W ->
      DP.Tr2.ArmStmtP.prelro_cells0 m ->
      (* inflate_stmtP's placement premises *)
      (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (* the model's result facts at the hooks' would-be grant (       's G premise): the denied result carries the same
         z_stream and output (the leave's lv_pre) *)
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      ZiInflProofP.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
    Proof.
      intros ans sz ZAD CARi ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      destruct (infl_D_model ans sz CARi ZC N4 ASK AEB) as (wh & wp & hd1 & items & Esz & IR32 & ELp & SRL & RUN).
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_P in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      unfold ZiInflProofP.infl_goal, zliftD. apply implM_getD'. cbv beta.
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
      (* the window's size: 2 ^ wbits, wbits 8 .. 23 *)
      assert (IB : 0 <= items <= 2 ^ 23).
      { pose proof TW as TW'. destruct TW' as (spx & sx0 & cx0 & rx0 & pdx & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6P.InflCtx6p.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (ZiInflWP.infl_W_hookpre d st LB LBL HA m ra sp tp fc lo ab pv outp out_cap errv z sT S W PRE SAt m1 nout
                  NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & HPRE).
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
      (* J6U's call state at the hook's return memory *)
      assert (TW3 : ICall6p.TWF wR0 regs' (FlGen6p.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
                      AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook items m3).
      { exact (ZiInflWP.infl_W_twf3 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3 t4 t5 t6 fc lo ab pv flush inp outp out_cap errv inb z sT S W PRE SAt regs' items m1 m3
                 TW RP3' ST3' PVI PVR OPL OUTR INI INR). }
      assert (RK : FlGen6p.rkeep regs' RH FlGen6p.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6p.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      (* J6U's denied run from the hook's return (updatewindow + 0x50 on P) to ra *)
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinP.P_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinP.P_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6p.inflate_fl_denied (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6p.IP pv S W) sT (mkZCall inb out_cap z) flush
                  (bv_unsigned sp) (bv_unsigned ra) inp outp AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook items
                  TW3 RK G2 G1 eq_refl eq_refl ltac:(lia) ltac:(lia)) as (regs4 & m4 & sx & cx & rx & DEN).
      cbv zeta in DEN.
      destruct DEN as (EL2 & LN2 & WB2 & MS4 & FM4 & E10 & E2' & E1' & RK4 & NO4 & EN4 & CR4 & IR4 & IZ4 & HO4 & DT4).
      eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
      intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done. cbv beta.
      (* ---- the model: the hooked MEM result against J6U's ---- *)
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateInvCall.zcall_NO _ ZC) as HNO. cbn [zc_avail_out] in HNO.
      (* J6U's leave is the twin's plain leave; its regs' ranges come from TWF's RINV *)
      pose proof TW3 as TW3'. destruct TW3' as (sp0 & sx0 & cx0 & rx0 & pdx & T). cbv zeta in T.
      destruct T as (_ & _ & EQL & _ & _ & _ & _ & _ & _ & SRx & RIv & _).
      rewrite EL2 in EQL. injection EQL as Ex Ec Er. subst sx0 cx0 rx0.
      unfold InflateInv.RINV in RIv.
      cbn [InflCallC.rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIv.
      destruct RIv as (_ & _ & _ & _ & RL0 & _ & Rin & Rlo & _).
      set (vD := ICallN6p.cvD wR0 (FlGen6p.IP pv S W) (mkZCall inb out_cap z) flush (bv_unsigned sp) inp outp
                   AddrP.f_fa_zalloc_hook AddrP.f_fa_zfree_hook) in *.
      assert (HI : ir_in rx = InflCtx6p.cv_NI vD - 4).
      { unfold vD, ICallN6p.cvD, ICall6p.cvW. cbn [InflCtx6p.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
      assert (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32).
      { cbn [zc_avail_out] in Rlo. lia. }
      destruct (lv_pre_leave vD sx cx rx HI HO) as (LS & LZ).
      assert (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                    = (InflateArms.SLeave, mkW sx cx rx)) by (rewrite InflateHmBridge.went_W1M; exact EL2).
      destruct (InflateIeq16D.SEQ_INFL16D ist sT (mkZCall inb out_cap z) flush wp (mkW sx cx rx) CARi ZC N4' SQ ELp ELt)
        as ((ZEQ & SQR) & EDT).
      (* the hooked leave against the plain one: equal up to a dead length *)
      assert (BR : InflateHmBridge.brel
                     (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR)
                     (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wp)) Z_MEM_ERROR)).
      { destruct SRL as [-> | (l & -> & _ & Ll)]; [apply InflateHmBridge.brel_refl|].
        rewrite InflateHmBridge.lv_pre_len. cbn [fst snd]. rewrite InflateCarInflate.mode_length.
        apply InflateHmBridge.brel_len. right. split; [apply live_length_mem0| exact Ll]. }
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. rewrite InflateHmBridge.lv_pre_len. reflexivity. }
      pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => ltac:(discriminate X)) SQR) as SQJ.   (* F1: MEM is no NAME / COMMENT *) cbn [fst] in SQJ. rewrite LS in SQJ.
      assert (EZ : zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR
                   = zret_of_icall (Infl6Cp.cL vD (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT). }
      set (ist' := iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) in *.
      set (zr := zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR) in *.
      set (sJ := iset_mode (Infl6Cp.sL (Infl6Bp.sR sx rx) (Infl6Bp.cR cx rx) rx) MEM) in *.
      rewrite <- EZ in E10, EN4, CR4, IZ4, HO4, DT4.
      (* the model result's facts (MR, at the would-be grant: same z_stream and output, leave_same) *)
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in ASK.
        rewrite Hc in ASK. cbn in ASK. discriminate ASK. }
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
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
      assert (ZS1 : zr_strm (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_strm zr)
        by (unfold zr; rewrite ESN; apply zret_strm_rc).
      assert (ZO1 : zr_output (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_output zr)
        by (unfold zr; rewrite ESN; apply zret_output_rc).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
      (* J6U's exit state: the carrier (car_inflate on the twin's own denied run), the head, the blocks *)
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
      assert (H0T : is_head sT = 0).
      { unfold ZRepP.gzh_addr in GA0. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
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
      { unfold sJ. rewrite <- LS.
        destruct SRt as [-> | (l & -> & _ & _)]; [exact CW|].
        rewrite InflateHmBridge.lv_pre_len in CW. cbn [fst] in CW. rewrite InflateCarInflate.mode_length in CW.
        assert (LR : 0 <= is_length (iset_mode (fst (InflateHmBridge.lv_pre (mkW sx cx rx))) MEM) < 2 ^ 32).
        { destruct (InflateHmBridge.lv_pre_fields (mkW sx cx rx)) as (_ & _ & _ & _ & ELn & _).
          rewrite Infl6Bp.RESTORE_eq in ELn. cbn [w_s] in ELn. rewrite length_mem, ELn, length_sR.
          destruct SRx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LNR & _). exact LNR. }
        pose proof (InflateCarInflate.car_set_length _ _ CW (live_length_mem _ _) LR) as C2.
        rewrite length_twice in C2. exact C2. }
      assert (H0J : is_head sJ = 0).
      { unfold sJ. rewrite head_sL_mem.
        exact (loop_head0 ivar_16 flush _ (mkW sx cx rx) ltac:(rewrite went_head; exact H0T) ltac:(rewrite ELt; reflexivity)). }
      assert (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT).
      { unfold sJ. rewrite ibw_sL_mem.
        pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))) as K.
        rewrite ELt, ZiInflHmU.ibw_went in K. cbn [snd w_s] in K. exact K. }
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
      clear RS2 SP16 RAE.   (*               speed, as           on the twins: dead mod facts out of every later lia *)
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      set (W4 := [(S, S + 7176)]).
      assert (MU4' : munch W4 m3 m4).
      { revert MU4. unfold U2Kit.fm_ivs, FlGen6p.wz, FlGen6p.iblocks, FlGen6p.FL_ISTATE_N.
        cbn [map fst snd FlGen6p.ip_p FlGen6p.ip_w FlGen6p.ip_strm]. rewrite W0. cbn [Z.eqb map fst snd app].
        rewrite !unsigned_lit by lia. intros MU; exact MU. }
      assert (DJ4 : forall A0 n, AddrP.img_lo <= A0 -> A0 + n <= AddrP.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. repeat split; lia. }
      assert (OFF4 : forall a, AddrP.img_lo <= a < AddrP.img_hi -> outside W4 a).
      { intros a Ha. unfold W4. cbn [outside]. repeat split; lia. }
      unfold zi_hook_post.
      exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv.
      exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zr; cbn [zr_rc zret_of_icall]; try unfold Z_MEM_ERROR; lia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd, sd_blocks_selfD; reflexivity|].
      split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
      split; [intros b []|].
      split; [constructor|].
      split; [cbn; first [exact I | constructor | reflexivity]|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app].
        eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
        unfold W4. constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; lia]|].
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
      { (* the stack at the exit: [lo, sp - 272) the hook's, [sp - 272, sp) the entry's through rpres *)
        assert (ST1 : stk psegs m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
        assert (ST3h : stk psegs m3 (bv_unsigned sp - 272) (bv_unsigned sp)).
        { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
          destruct (STW1 a ltac:(first [solve [clear - Ha LOSP; lia] | lia])) as (WV1 & bb & MR1).
          assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 272) a) by (left; first [solve [clear - Ha; lia] | lia]).
          assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; first [solve [clear - Ha ATL LOSP AL; lia] | lia]).
          destruct (RP3' a ltac:(first [solve [clear - Ha RSP; lia] | lia]) CLa NXa) as (E3 & W3).
          split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
        apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
        exact (stk_merge psegs m3 lo (bv_unsigned sp - 272) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
      split.
      { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL.
        repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
      split.
      { (* every client cell outside the statement's write set: the entry .. the call (      's infl_rpres_R), the hook
           (its rpres, hook_X inside zi2X), the rest of the call (the state block, in the stream's blocks) *)
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        eapply rpres_trans.
        { eapply ZiInflProofP.infl_rpres_R; try eassumption; try lia; congruence. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
        eapply rpres_of_munch'; [exact MU4'| exact WM4|].
        intros a Ha HC HX. unfold W4. cbn [outside].
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hx. apply HX. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| first [solve [clear - Hx ES ENS; lia] | lia]]. }
        repeat split; first [solve [clear - XS; lia] | lia]. }
      (* ---- THE P PREDICATE: infl_D_P at J6U's exit state ---- *)
      rewrite <- EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
      (*               speed: IZ4 / NO4 in infl_D_P's own words (Prelim.zlength for ZIface.zlength, the IP fields), so
         neither the call below nor the Qed converts them (zi2        2.6 s for IZ4 alone at the call) *)
      assert (EZL_ : forall (A : Type) (l : list A), ZIface.zlength l = Prelim.zlength l) by reflexivity.
      rewrite (EZL_ _ inb), (EZL_ _ (zr_output zr)) in IZ4. rewrite (EZL_ _ (zr_output zr)) in NO4. clear EZL_.
      cbn [ip_strm ip_p] in IZ4.   (* explicit instances: `rewrite !EZL_` stops after one (zi4      ) *)
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's. The twin: the loop's exit from the
         twin's entry (ELt), then the leave's first part; the model: the hooked row keeps the pair (ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - unfold sJ. rewrite <- LS. rewrite ZiKeepRq.rqp_set_mode, ZiKeepRq.lv_pre_rqp.
          exact (ZiKeepRq.went_loop_rqp _ _ _ _ _ _ ELt).
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      destruct (infl_D_P m1 m3 m4 ist' zr hd1 sJ CARJ H0J IBJ SQJ RQJ W0 WM1 RP3' WM4 IR4 IZ4 DT4 HO4
                  NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR (proj1 OCAP)) as (PM & SR4 & CU4 & OC4).
      split; [reflexivity|]. split; [exact PM|]. split; [exact SR4|]. split; [exact CU4|]. split; [exact OC4|].
      split; [exact CR4|].
      (*               speed: this conjunct is NO4's upper half; its lia cost ~3.7 s at the Qed (zi9 variants: Qed 5.57 ->
         1.83 s without it), so NO4 is used directly, the lia kept as the fallback *)
      split; [first [exact (proj2 NO4) | unfold ZIface.zlength, Prelim.zlength in *; lia]|].
      split; [intros NE; exfalso; exact (NE eq_refl)| exact FB].
    Qed.
  End Case.

  (** THE D CASE at hp = 0: inflate_stmtP's premises (hp := 0; the output's apartness without the header record and
      the hooks' cells, which the case does not read), and the named rest *)
  Lemma infl_D_hp0 :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (sz : Z),
      (* the call layer's statements, as ICall6p takes them (P: the loop and crc32 for J6U's six arm statements;
         askwb for the run to the zalloc call), and the hook's denial *)
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState, @InflCtx6p.loop_stmt fx') ->
      (forall fx' : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState, @Callee6cp.crc32_run6pj fx' CalleeKits6p.ROM6p) ->
      InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookRawP.zalloc_hook_denied ->
      (* inflate_stmtP's premises at hp = 0 *)
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepP.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      InflateCarDef.CAR ist -> DP.Tr2.ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrP.img_lo \/ AddrP.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrP.img_lo \/ AddrP.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB *)
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrP.img_lo \/ AddrP.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      (* named: LXS4 of ist off SYNC (ztinv r5); the case: the call asks, the schedule denies *)
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofP.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk sz
           LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD
           PRE SR HAT CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR OAB FLR ODJ E0
           LXi ASKi AEB.
    (* fit 7: the input ends below ab <= 2^47 *)
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    (* the twin and its witnesses *)
    unfold ZiRepP.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    (* the head: the twin's is ist's (SEQ), so head_at at 0 makes the witness 0 *)
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    assert (Eh : h = 0).
    { pose proof SAt as (_ & GA & _). unfold ZRepP.gzh_addr in GA. unfold head_at in HAT. rewrite EHD in GA.
      revert GA HAT. destruct (is_head ist =? 0); intros GA HAT; [exact GA|].
      destruct GA as (_ & GA1 & GA2). rewrite HAT in GA1. injection GA1 as E1. lia. }
    subst h.
    (* the msg cell in J6U's form (FP1) *)
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgP.zmsgP_msg6p (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegs m (pv + AddrP.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
    (* the call's ranges; the twin asks the same (SEQ_INFL16) *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite EASK; exact ASKi).
    (* J6U's run of the twin to the zalloc call, and the apartness (L1) *)
    destruct (ZiInflProofP.infl_L1 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist sT S W junk PRE SQ SAt CUR OUT
                LOOP6 CRC6 DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI)
      as (_ & LW & APX).
    (* the model result's facts at the hooks' would-be grant (infl_result_ok): the denied result has the same z_stream *)
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepP.zmsgP (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgP.zmsgP_msg6p. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRP.zmsgP_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4 | exact FB]. }
    exact (infl_D_core d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ RQ SAt OUT
             None sz ZAD CARi ZC N4G ASKi AEB (LW ASKWB None sz HASK) APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.
End ZiInflD.
