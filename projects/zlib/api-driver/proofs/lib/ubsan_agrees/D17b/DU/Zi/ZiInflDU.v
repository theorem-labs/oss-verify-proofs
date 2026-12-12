(*        (Part D, the inflate DU lift's D case,           ;        's YES       ): the denied window request of
   ZiStmt2DU.inflate_stmtU at hp = 0, the twin of        's ZiInflWU.infl_G_core. zliftD replays [ZD tick] (no malloc);
   the machine runs J6U to the zalloc call (L1-W's infl_JW), the hook's denial (HookRawU.zalloc_hook_denied: a0 = 0,
   the client cells kept), then ICallN6.inflate_fl_denied to ra with Z_MEM_ERROR. The model's hooked result is the MEM
   return over the leave's lv_pre (ZiInflHmWU.hm_ask_den); SEQ_INFL16D carries it to the twin, whose leave is J6U's
   (lv_pre_leave). The exit keeps the blocks: no grant, no free. infl_D_hp0 then proves it from inflate_stmtU's own
   premises at hp = 0, as        's ZiInflGU does for G. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiRepU HookRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmWU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflProofU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_updwinU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflWU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflMsgU ZiInflRU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateResultOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CkP Require Import BridgeKit RegsFull.
Require OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi InflateIeqHarness InflateIeq16 InflateIeq16D InflateInvApi InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtKeepQ.   (*       's keeps of the requested pair on the hooked row *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require ICall6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require ICall6B. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require ICallN6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInitCellU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflDU () := KReplay.lz_vm "#%AxI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state!t/i6ZIface4ZRet!sxi8GzHeader9gz_h!s0$00C!t#f=!v&&CarDef3CAR!wJ25Logic2eq00I!xt=Z!t\i!w`07is!ua$!z;>Z01!yI<4prod!u'@N!u'Y2DU2Zi9ZiInflHmU3ibw!usg:!us&Ieq3SEQ!ti]6ZiSeqR3rqpC9!skU3Lib5Frame5wmono!tWW4D17b2DU5DUImg5psegsC;!sn]2Sp7USpPres5rpresC!xe;3ap!ulX6Malloc<!s,%Blocks5blockC56Stdlib6ZArith6BinInt1Z3subC!#6;?;bv_unsigne!{,A!#5uG1C<!v`]3Tr22Sp5HookU6hook_X!xH\3J6U7FlInf6u7FL_IREPK!ssbGen6u5iptrs01C!ssg9izs_cells!u_lMSGA!x~=addC!#95l;zr_consumed!{8W4!sy$Prelim7zlength!tmn9zr_output!s{n7zr_strm!ufW2E16MemRel4cell!xb]D6U6Segs6u8s6u_segsK!#3u;nat!}t/!sE71!v?n<zs_data_typeC8!s~U<ExSmall!st$5holds!#>073and00!{R<2le!#5#?3!#4ZfZRepU5zmsgU!van6zs_msgK!#EBB!w}o;zs_total_in!vr>t!#3b<pow!y]r!t^%o!}vp8zs_adler!u?=opp!z/,5Lists7ListDef6Forall!#C;-!#EZ-o!#FrY!ym'=R!#=s$_iface=rclient_range!zmf9ZiStmt2DU;zi_hook_pre!u#m5RHEAP!#A|^3Tr27LibRepP7lbl_rel!#6hV7Dsl!xj$DState8d_blocks!#BV]8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7_5VmRep>!uP$inj!#?ka!#Gn':PAEF_BLOCK!sse8!ss$EXT!#JBZ4Step8rw!uTe:!{N&Rep6RERRNO!#7C;4list02I!#LFZCells4cell00K!skf2!txB1!v6_;!v6&Tree8rauxv_ok!wu[3Mem7mem_inv!#O}`3st!tT\8RunConst4ATOP!#6te8!#6t$DU:ZI_STACK_U!#9s;6modulo!#Ns@7Z_to_bv!{8j4RATP!vM[2FP4frm0!#7Le9d_sched32!ssi!#:8$n!#<#o9ZI2_TICKS!trf5d_cfg!so_7Arm!sw$ids_okI4!ym&7Sorting;Permutation!s2/!#93`7LibInvD8inf_blk!#Y/`Zi6ZiRepU8srep_inf!#?$j4bmap!xmp:zi_cursor!#KZ82ex!#DJ3!#6o2!#7|g5!#\M;6!#SN%!t3V4Spec5Stdio8to_bytes!#4X<to_nat!#6ec7ATOP_lo!sojhi!zKi;!zK'_at!#P8k8z!s|$hz!sxmgzh_addr!#VK\J6U3IS6;is6_scalars!z`XJ6S8ISLayout7is_!#^f\!#k;?9iset_head!uid:is6_array!#f+2!#V`%no!{FX!#[-+5!#EP[!#\m:arr_len!vuw_wind!#Tso!t|$get!}Ii:isk!#Rj$!#9gi=isk!#P#%!}JjHookU8HOOK_HDR!tti6isk_wr!ssi9isk_apar!wZj7isk!#H~^3Mem5wr_a!t^kIS_SIZE!#6_k;grant_at_hz!}'t;is_self_blk!u$l<o!u%~e=!#3-'!u'$!xeV!#tv68blk!#:e$!swosize!#\|kbmap_InC!#H1&!#aO$4List2In!#968iff!wGg4Prog3blk!#g8C2!x^t8is_wbits!t$y!wi$!t$xnext!t$yhave!x^87f_equal!#Yh<prod!#y2a5IRep66ISREP6!sp`!#y|&4ip_p!sph7ip!#us$!tekw!x0t4HEAD!s|t7is_mod!{1u4SYNC!vmc!#~[$IRANGES!urxlens!t#xwork!}|xcodes!#7s69in_or_appK!#rB:1K!#z-;!#d|_!#p\0<!#r]&add!#D+b8!$7r$WU9rcl_wid!#J`X!tw9B!#tV/!t}%!vw'9micromega;ZifyClasses7rew_iff!#V[;4of_N!skB5mkrel!#7/8iff_sym!t-34Znat3N2Z7inj_iff!xQ9eq01!sa<9is_nonneg!tn69SatDivModCZ_mod!sP&!sW'!ue;>pow_po!t#'!#\I74True!$$~=:pow!t6C7div_mod!#{B<mul!sC=div!sC<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!#KdZ9LiaTuning9zify_done!#`l;:comparison!wm>7!sL%eI!yS5:ZM!{N,!s\$!ty$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#d%<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr04!sIE2!sIE!tbE3Op203K!uqA1!vX<8B!uJ&C!y%@CZ!sT$Checker_sou!w5?bool!$R4-!sF81!t@A=!t@0C!y}<4findK!{6M2!vpD5Psatz06!sOK2!tLN1!|\@3!sD@1!|\F8!sJF5!yjI5!z\E3!t<F6!sJF!snG7!#:675False00!#@0kstk_chain!#A&mr!#A&$!#CX;2!#AD^!#|9,5RLIBC!ssj4RCTX!srj:RSSP_GUARD!sxj8RGOT_SSP!#Az9x!#68E!}u&!#7O>3Pol!#7&J!#=~[!#vX$8cells_a!$@2<6of!#uJ^!t5%:!t5%siz!#VD86eq_!#<9>3nat!#?G,5!tq$8PeanoNat3Nat3add!sF?7add_0_r!#Fb75Z2Nat2id!#zEf1!}zk<!#v8$of_stk!$dQs7codeptr!$`rylast!#R|xrap!t#t;is_havedic!#_#xflag!#V+xdmax!u%xtotal!u%xhold!t#x!#f2w:!#[2$c!#^%v;is_dist!t'x7is_!#g8w7is_san!u$ybac!#^<g!$k?,:live_chec!#_>y!t$k!u&-;!u&$!$`nl!t%-9hlen_liv!x/u9!|:%!u&u!v,%offset!u+x!t%m!u+-8!u+$wa!#4Ct6is!s~k!|74extra!|7x!t$l!u&-<!|7'!#8K~!t&k!u--=!u-$dist!u/x!#9P&!u0v!{<%dyn!y:xn!#;R|!$8Rv!u%$di!#Fkyha!#7Ku7LENLEN!#uluorder_!#3BuCODE!u%k!#>W4ode!|2s3WDW!$P=f4oblk!#S978!#S9$_!#c'+!$Qw6@!s2-_ref!#IGW!%,W/4SEQ!$<Gi>!$JN,_hz!#q;<eqb!#S[j:!$G1'!$n4\!$G2&9is6_lensA!sqiwork!sqe:is6!{:%A!vSb:!vS%CarUA!$Dv+_of_ca!#}4k6stk_wr!{J89False_ind!u@m>!$B\%!u=r@out!$jR$!#ZO%".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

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

(** J6U's leave (Infl6C.sL / cL over Infl6B's RESTORE) is the bridge's lv_pre, at the MEM return *)
Lemma lv_pre_leave : forall (v : InflCtx6.icv) sx cx rx,
  ir_in rx = InflCtx6.cv_NI v - 4 -> 0 <= ir_out rx - ir_left rx < 2 ^ 32 ->
  fst (InflateHmBridge.lv_pre (mkW sx cx rx)) = Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx
  /\ zret_of_icall (snd (InflateHmBridge.lv_pre (mkW sx cx rx))) Z_MEM_ERROR
     = zret_of_icall (Infl6C.cL v (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR.
Proof.
  intros v sx cx rx HI HO.
  pose proof (InflateHmBridge.leave_tail_U 0 (mkW sx cx rx) (fun s => s)
                (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)) as E1.
  rewrite Infl6B.RESTORE_eq in E1. cbn [w_s w_c w_r] in E1.
  rewrite (Infl6C.leave_tail_eq v 0 (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx eq_refl eq_refl eq_refl HI HO) in E1.
  pose proof (f_equal fst E1) as EA. pose proof (f_equal snd E1) as EB. cbn [fst snd] in EA, EB.
  split; [symmetry; exact EA|].
  symmetry. exact (zret_mem_eq _ _ _ _ Z_MEM_ERROR EB).
Qed.

(** the windows and blocks of J6U's MEM exit are the leave's *)
Lemma ibw_sL_mem : forall s c r, ZiInflHmU.ibw (iset_mode (Infl6C.sL (Infl6B.sR s r) c r) MEM) = ZiInflHmU.ibw s.
Proof. intros s c r. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR. destruct (Infl6B.noupd _ _); destruct s; reflexivity. Qed.

Lemma head_sL_mem : forall s c r, is_head (iset_mode (Infl6C.sL (Infl6B.sR s r) c r) MEM) = is_head s.
Proof. intros s c r. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR. destruct (Infl6B.noupd _ _); destruct s; reflexivity. Qed.
Lemma head_set : forall s h, is_head (iset_head s h) = h. Proof. intros [] h; reflexivity. Qed.
Lemma whd_head0 : forall w, is_head (w_s w) = 0 -> InflatePHead.whd w 0 = w.
Proof. intros [s c r] H. unfold InflatePHead.whd. cbn [w_s w_c w_r] in *. rewrite (ZiInflWU.iset_head0 s H). reflexivity. Qed.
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
Lemma length_sR : forall s r, is_length (Infl6B.sR s r) = is_length s. Proof. intros [] r; reflexivity. Qed.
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

    #[local] Abbreviation wR0 := (ZiInflWU.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

    (** the D post's P half: J6U's MEM exit state sJ as srep's twin over the same blocks (no window); the z_stream, the
        state block and the output are writable and defined at the exit (entry wr_at, J6U's wmono, the hook's rpres) *)
    Lemma infl_D_P : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (hd' : GzHeader.gz_header) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = 0 -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> wmono psegs m3 m4 ->
      FL_IREP m4 (IP pv S W) sJ ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook ->
      MemRel.cell Segs6u.s6u_segs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds Segs6u.s6u_segs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap -> -4 <= zr_consumed zr <= zlength inb ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      0 <= out_cap ->
      Permutation (inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks d) LBL) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflDU ()) [] "#1NBp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15!s\%<O1pB1!t=$=Q!s%$g002]S1>g004>g005PQ!s3$6if0O1g008?S1?g008YS1@g0097S1Af1!sB$:PS1BO3Q!sG$:nS1CQ1Cg00;NS1DQ1;Q1DO1O2S1EQ1@O2S1Fg00;lS1Gf2O1Q1Gp,2sTO1O3g00=4S1Hf6f3O2Q1?Q1CQ1@!s]&Ig00>GS1Jf4O1Q1Jf7O1!tE$Q1@p,1WQ1BO3S1Kg00?LS1Lg00@PS1Mp,1mf<!t+$AXg00Beg00CBS1Np,2LBp,3LBLO3S1Og00DPS1Pg00DmS1QQ19p,2spO2S1Rg00EWS1SQ!wZ7F5S1T!s4$!w`&UO1S1VO1S1WO1S1XO1S1YO1!sC%ZO2S1[g00FZS1\f=f<O5Q1LQ1M!s2$3g00GjS1]f=g00I7p,2pvp,1Sp,1WO3S1^f9!sK$JDg00KSS1_f>!sK$g00L`S1`p,3inpg00M=S1af<O1O2Q!uN$NTS1b!vO$3inbO2S1cQ!sH,`p,4outpQ!sJ$g00O\S1d!sD%S1e!sk$p,7out_capQ1eO2g00Q1S1ff<O1p,1SQ!v@,T!s%72!s+-!s/+!vS&gO1S1hO1S1i!s7%j!vP%!s$3S1k!t5=!s;+!sc<lO;g00RDg00SGS1mf?!up$2pvQ!xM0TQ!x5%nO1S1o!sf&2S1pg00TTS1qQ!s%'g00U3S1r!t-%sO1S1tO1S1ug00URS1vQ1ff=!sf$5g00VjQ1mf@!w3+df>O1O4g00X1S1wg00XLS1xQ1B!wO%Q1df?!tJ%yO2Q1xQ1y!wM,O2O2Q1wQ1xg00XhS1zQ1!|0$af@!xE%x!s2&Q1c!sS%?!}M$@!}u$YFS1{g00ZUS1|Q1ffA!u<%}!sD$[gS1~!tQ$_Q1}O1O2O3!t;%Q1Bg00\IS20Q1ffB!s\$21!y$$]`S22Q21g00^<S23!vv'!xV%24!s6$8O1S25O2S26!u9,!s|%^YS27Q1ffC!sW%8O2Q22Q28Q!sR5`1S29Q1ffD!sR%:!sR&:!sR0g00aEQ23Q!tK&!yH/!td&;!s,%<O1S2=O2S2>O1S2?Q!x+%E!sD%@!t+&@Q2>O2!uc$abS2A!#4U$!tf+f0O2S2BQ22f0!yk-8!sk%C!vf$2i201bpB0120S2DQ1dfF!#5\%bCS2E!sp$!zV72Q2;O1S2F!st%GO1S2HO1S2IO2S2JQ!#4R6!s_'CO!{w52K!y;&!s^=!sj0H!s\%L!sq5!s?%M!u&$!v<&b]S2!#6g$Q1R!uC%2IO4Q!uV,!{k$!{5/S2OQ!tb'2M!sG&!x9$2NQ1O!sn$!s[34!w>%!sm1Pp,3PREg00d5p,2rcp,1dp,2st!#8H,p,1mp,4errvp,2rap,2spp,2tpp,2fcp,2lop,2abO=Q!}R$eN!sr&2stQ1Op,1mO4S2Q!sD%f^g00gng00i:S2Rg00jCS2Sg00kDS2Tp,1dO4S2U!#9m%2S2V!s_%lGQ2SQ2TQ1Mg00mXg00ne!tk%1dO7S2W!sN$100S2XQ!#:u$g0116S2Yg012DS2Zg012dS2[g013iS2\!uN&O1g014nS2]Q2[O1O3O4S2^!su%5!uD'1m!u\%3S2_!sA%6_!t5&O2S2`!s:%7cS2a!s=&!v9$Q1RO4S2b!|u'18eS2c!sz$O1!sH$O2S2d!|$'`!s9$g019kO2Q1RO2S2e!sC'R!tP%2S2f!s9%!s6$!}l4nO1S2g!z&%hO2S2iO2S2j!sY$?Q1@g01;BS2kQ1R!s\$6O1S2lO2!#>_$2m!sO':!xT$g01;bS2nQ19g01<HO2O3S2o!st+Q2kQ!#>I&raO2Q24!sq+p!v3%=TS2q!yD$O1!s^$!#4L'1>TQ2R!xG%!xi'r!#3I%r!uO-7O1S2sO2O2O2S2t!sh/?a!sh4uO2S2vQ1wQ22Q1`Q2ug01@nO2Q2>O2S2!tP$!#4B$2Dg01BE!si2O3S2xg01CNQ2UQ!sv%yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30O2S31O2S32O2S33O2S34O2S35O2S36O2S37O2S38O2S39O2S3:O2S3;O2S3<!vD%DYS3=Q1Dg01EDS3>p,3istO1Q3>fO!#CQ$wg01FQS3?fPg01G`S3@Q!|9-3Ap,2HA!#5i%ffNO1fOO6!s^%HmS3BfP!sC&!#A9%Q1afN!#A4%Q!#@y$N!#@y6Q1d!s?%S3C!#@t23CO2O6g01JES3Dg01J_S3EQ1<O1S3FQ3FQ!}F$fQ!sx'2ZQ!}9$K?S3Gg01LDS3H!t3&OO1O2g01LdS3I!s7'1O2!s[%Q!sV$MlS3J!#BH1b!sf/O2O1f0O2Q!~/,3O4i215junk'pB012!sM%2O2f0Q2QQ!wK$Q2VQ3;Q1wQ!wO$Q!wJ1S!wJ&Q3?fTQ!w23RO1fS!w2$Q3BfT!w,5R!w,1R!w,;!s?$S3K!w,4KO2O6Q3DQ!vs/U!vs0Q3GQ!vi+S!t0$!vd%S!vd2Q!v_<S!v_=!vV5!vM'2WQ3:!vV;W!vV-X!vV4VO1fW!vV+X!vV5V!vV1V!vV;!s?$S3L!vV4L!vV7Y!vV=W!vV-W!vVLW!vVO!vM'2^Q39!vV;[!vV-\!vV4ZO1f[!vV+\!vV5Z!vV1Z!vV;!s?$S3M!vV4M!vV7]!vV=[!vV-[!vVL[!vVO!vM'2_Q38!vV;_!vV-`!vV4^O1f_!vV+`!vV5^!vV1^!vV;!s?$S3N!vV4N!vV7a!vV=_!vV-_!vVL_!vVO!vM'2`Q37!vV;c!vV-d!vV4bO1fc!vV+d!vV5b!vV1b!vV;!s?$S3O!vV4O!vV7e!vV=c!vV-c!vVLc!vVO!vM'2bQ36!vV;g!vV-h!vV4fO1fg!vV+h!vV5f!vV1f!vV;!s?$S3P!vV4P!vV7i!vV=g!vV-g!vVLg!vVO!vM'2dQ35!vV;k!vV-l!vV4jO1fk!vV+l!vV5j!vV1j!vV;!s?$S3Q!vV4Q!vV7m!vV=k!vV-k!vVLk!vVO!vM'2eQ34!vV;o!vV-p!vV4nO1fo!vV+p!vV5n!vV1n!vV;!s?$S3R!vV4R!vV7q!vV=o!vV-o!vVLo!vVO!vM'2fQ33!vV;s!vV-t!vV4rO1fs!vV+t!vV5r!vV1r!vV;!s?$S3S!vV4S!vV7u!vV=s!vV-s!vVLs!vVO!vM'2jQ32!vV;w!vV-x!vV4vO1fw!vV+x!vV5v!vV1v!vV;!s?$S3T!vV4T!vV7y!vV=w!vV-w!vVLw!vVO!vM'2mQ31!vV;{!vV-|!vV4zO1f{!vV+|!vV5z!vV1z!vV;!s?$S3U!vV4U!vV7}!vV={!vV-{!vVL{!vVO!vM'2oQ30!vV:p+01@!vY,p+01A!v\4~O1!sN%!v_&!sL$!vb5~!vb1~!vb;!s?$S3V!vb4V!vb6p+01B!ve<!u5'!vh&!s5'!vkH!sb+!vnK!ve'2pQ2~!vn>D!vn1E!vn3p+01C!vq%D!vq/E!vq4!sP&!vt-!s8-!vw4!sB+S3W!vz4W!vz:F!vz@D!vz1D!vzOD!vzO!vq'!#]P+2}!w%>H!w%1I!w%7G!w%%H!w%/I!w%8G!w%4G!w%>!sB$S3X!w%4X!w%:J!w%@H!w%1H!w%OH!w%O!vx22tQ2|!w%>L!w%1M!w%7K!w%%L!w%/M!w%8K!w%4K!w%>!sB$S3Y!w%4Y!w%:N!w%@L!w%1L!w%OL!w%O!vq'2vQ2{!vz>P!vz1Q!vz7O!vz%P!vz/Q!vz8O!vz4O!vz>!sB$S3Z!vz4Z!vz:R!vz@P!vz1P!vzOP!vzO!vq'2wQ2z!vz>T!vz1U!vz7S!vz%T!vz/U!vz8S!vz4S!vz>!sB$S3[!vz4[!vz:V!vz@T!vz1T!vzOT!vzO!vq'2xQ2y!vz>X!vz1Y!vz7W!vz%X!vz/Y!vz8W!vz4W!vz>!sB$S3\!vz4\!vz:Z!vz@X!vz1X!vzOX!vzOxQ2yg01NL!#t4%!#zzM!s%ET!s%:!sA>!s%$2<!uf$!s$2S3]!s=7!s$QQ!#vn'O2g01OU!un-!sA+!ux~!ux&TQ!uCgO2p,3SAtg01P^p,1m!{X0p,1zp,2sT!$4}&Q1BO9!#r_$R0S3^Q1kQ1l!#z<%!$5L'zO6S3!#zt%SBS3`!sx$Q1A!$91%!#wu$3a!sH%TTS3b!#|h%Sg01UaS3c!su'WO2S3dg01VlS3e!sf$Q1BO2O4S3f!sf%XGS3g!sf'!t0%3S3h!sC%YSS3iQ1KO1S3jg01YlS3kQ!sR$m!uG%SQ13O1Q1qQ1rO1g01[0S3l!#zv$\CS3m!$;6&2S3ng01]^S3oQ1@Q!s@-O7!$=8%3!#zA%_1S3q!ud+wg01`BS3rg01aVS3s!w'%!vu,O5S3t!sN%bhS3u!vo&!sG,!v,$O5S3v!sL%d5S3w!w9/W!t;%4S3xg01eES3y!t013S3zO2S3{O2S3|O2S3}O2S3~O2S40O2S41O2S42O2S43!#5w=_!#5w0`!#5w6^!#5w$_!#5w-`!#5w7^!#5w3^!#5w=!#jA$44!#5w244!#5w9a!#5w?_!#5w0!#jJK!sb+!#5wI3_Q!vq&aQ42!vz>c!vz1d!vz7b!vz%c!vz/d!vz8b!vz4b!vz>!#je$45!vz45!vz:e!vz@c!vz1c!vzO!#jqN!vq,fQ41!vz>g!vz1h!vz7f!vz%g!vz/h!vz8f!vz4f!vz>!#k1$46!vz46!vz:i!vz@g!vz1g!vzO!#k=N!vq,hQ4!#YU>k!vz1l!vz7j!vz%k!vz/l!vz8j!vz4j!vz>!#kU$47!vz47!vz:m!vz@k!vz1k!vzO!#kaN!vq,pQ3!#Ya>o!vz020!vz7n!vz%o!vz-20!vz8n!vz4n!vz>!#ky$48!vz48!vz921!vz@o!vz1o!vzO!#l,N!vq,!#<p'3!#Ya=23!w%14!w%622!w%$23!w%/4!w%722!w%3!s8'!w%7!sB%S49!w%49!w%:5!w%?!uA$!w%,!s5$!w%K!sb%!w%K!vx3tQ3!#Ya=27!w%18!w%76!w%%7!w%/8!w%86!w%46!w%>!sB$S4:!w%4:!w%:9!w%@7!w%17!w%O7!w%O!vq+vQ3!#Ya=2;!vz1<!vz7:!vz%;!vz/<!vz8:!vz4:!vz>!sB$S4;!vz4;!vz:=!vz@;!vz1;!vzO;!vzO!#Gl%fSS4<!$GD'1Sg01gUS4=O4S4>!vH$jQ!sG/WQ3nO4!#Ia%4?!sB/2!$M?%S4@O2S4A!wzA?!wz1@!wz7>!wz%?!wz/@!wz8>!wz4>!wz>!sB$S4B!wz4B!wz:A!wz@?!wz1?!wzO?!wzK!w9%f0Q4>Q4AQ1wQ4?Q4@!w'AC!w'1D!w'7B!w'%C!w'/D!w'8B!w'4B!w'>!sB$S4!$Es34C!w':E!w'@C!w'1C!w'OC!w'U!vz/xQ3!#bk=2G!w'1H!w'7F!w'%G!w'/H!w'8F!w'4F!w'>!sB$S4D!w'4D!w':I!w'@G!w'1G!w'OGO!#4+MxQ1w!$YG%2Jp,1SO2!$Ss&1SQ4=O2S4!#v%$O2O2S4FQ3j!sY2WO2S4G!s\+WQ3nO2S4H!s\+!sS&4E!sS'I!s5$H!t=%!x],S4J!xOAK!xO1L!xO7J!xO%K!xO/L!xO8J!xO4J!xO>!sB$S4!$KB34K!xO:M!xO@K!xO1K!xOOK!|TUFQ!vz$fEQ!#Zz&hcS4LQ3sQ3Ag01j8S4M!#A~%!xh'5S4Ng01kUS4O!sO+lkS4P!sO,!x[$5S4Q!w|>!#q602!#q662!#q6$2!#q6-2!#q672!#q632!#q6=!sB%S4!$7P34R!w|:!#q6?2!#q602!#q6N2!#q6N4NQ3DQ1N!s%$w!$k;&NO1Q!$W|,Q!wx+O3S4SQ1~Q1Nf0!$k,'!$u3%SQ1`g01nJS4Tf0O1Q3s!sI%xQ4EQ1`Q!s=%g01o[S4Uf0!vQ%V!t[%S4Wi223blk!ts$2Q!xY@!#rm02!#rm62!#rm$2!#rm-2!#rm72!#rm32!#rm=!sB%S4!#~h34!#~h92!#rm?2!#rm02!#rmN2T!}WT1NQ4W!xY2!xA+1!xA7Q4Tf1!x<91O1Q4Uf1!tT&!wzB!#sm02!#sm62!#sm$2!#sm-2!#sm72!#sm32!#sm=!sB%S4!$#a34!$#a92!#sm?2!#sm02!#smN2X!wzU!wq63!wq;4!wq94!wq%4!wq+!sa65!sa95!sa%5!sa%!xRA\!xR1]!xR7[!xR%\!xR/]!xR8[!xR4[!xR>!sB$S4!$%934!$%992^!xR@\!xR1\!xRO\!xRX!wR/7!wR98!wR%8!wR+g020l!#7P5f:f6O5g022<S4[Q1Nf:!%+s&fB!#A3%!$mQ&p!%%I&5O1S4\O2S4]!#t\$4^!sN$!$l2$B!#A}$S4_!#BF'!$uY/!sC%`O2S4aO2S4!$p}%!sM$iO2S4cQ1wg022SS4dQ1K!{>%g022lS4eO1Q!#>-'g0249S4fQ4e!vU$2S4g!yB$!$pN$!$n6'24[S4h!#t?'!t;$!s5'Q1SQ2!#fx%!uc,3n!$o7%!s]-!|V&!u[,W!#Dx+H!uX1W!|K'!sA%i!x51Q!#F,%!$r>$265S4i!t\+!vm$j!u<'!t[$!sD,3nO3!tw'3iQ4jO1S4k!u`%g027OS4l!sR'!s\+!tV$g028iS4m!sD6!te+4kQ22Q!sJ8!tX'!t+,!#x-'3!sd%!s+%!u]%S4nO2S4oO2S4pO2S4qQ!~i=b!~i1c!~i7a!~i%b!~i/c!~i8a!~i4a!~i>!sB$S4r!~i4r!~i:d!~i@b!~i1b!~iObO!#BlM^Q!vq%4bQ4p!vz>f!vz1g!vz7e!vz%f!vz/g!vz8e!vz4e!vz>!sB$S4s!vz4s!vz:h!vz@f!vz1f!vzOf!vzO!vq'4cQ4o!vz>j!vz1k!vz7i!vz%j!vz/k!vz8i!vz4i!vz>!sB$S4t!vz4t!vz:l!vz@j!vz1j!vzOj!vzO!vq'4gQ4n!vz>n!vz1o!vz7m!vz%n!vz/o!vz8m!vz4m!vz>!sB$S4u!vz4u!vz930!vz@n!vz1n!vzOn!vzOgQ4ng02:CS4vQ1F!sl$FQ1CQ1E!s2$@f0f0i231pi241zn2001123000120123124i251e!t$$5g02:`S4wQ1CQ4eQ1;!#<R$2S4xQ1@Q4w!s<-Q4M!t|&Q4P!u-'4Q3lQ!$2#$!u@'S4yO4!sa$!sj9!#9Q&!#=u&O4Q3nO4S4zp+02kO6!#9|&yQ3nO3Q!u^&!%G{$!uc1!s:%f0!s9$!%HG'!s>+1f0i261ni271o!v$36127!v<7!v7%!u6>+02o!uz+o!uz4!#wM$4Q!uE%l!uE&!th&!s[+!uu-!uX+D!uS1D!uN5Df1f1!u?n30!tb'30!u?3!s8$!u?,m!u?&D!s`/!#U_+!sB01!sB6!uw/32!uw2!#Bl%!tK-!#wl%nO3p+02jQ1]p+038Q1^p+034O3!#Dk$;@S4{p+039g02<JQ1^O1S4|g02=T!s3&}g02>a!s3&~p+035O5Q!#Dg&g02?kS50g02AAS51!sF%1!#C[$!s5+g02BZS5!};$g02D0!su%53O!$4:=39!#55/3:!#55538O!t2$9!#55,3:!#55638!#552!s8'!#556!sB%S5!$8635!$8693;!#55>!uA$!#55+!s5$!#55J!sb%!#55J!x;$;Q4|Q4}Q!wu%7!wu%3bp+03<Q4|Q3c!sD%O2S55!ud%!$qQ$kQ1!yT$<Q1`Q4|!%LJ3VO1S56!u3$!u7$S57Q24Q1sQ1ZQ3o!#Hw$E=S58!vb+O7!t$H!s++gO1S59!t1+!t7+:!t7'S!$Et64O1S5!#x:$1S5!$HF%S5=!tc+FVS5>!tcX!uf-!t[+?!sQ$!tC$@Q1u!s_-!%P\-o!s_1S5A!t]+GoS5B!t]3i!#7_&~!#LN$5CO1S5D!tv,=!sA$!$D[0!~T0!yA$S5EQ!$DL'!yV+7!#Mk+4dQ5C!#3[%!#P8&!tY%Q!#P3,Q5D!t^&5E!#OL+!sv+3!#L8-O!#O|&w!~U$0!~X&9!~g19O1Q!~b%Q!~XB=!~X1>!~X7<!~X%=!~X/>!~X8<!~X4<!~X>!%W`$5F!~X4F!~X:?!~X@=!~X1!%U$$!~XJ=!~XK!#XF'!~C%>Q4|Q!~8%:!~82?Q!}i4Q!}d%;!|#6?Q!}-+!|Z'Q!|U%!sT:?Q!{w%!{Q'Q!{L%!sT-!{6/@!{6C!wR&G!{60<!{6J;!{6<G!{60<!{6=!tx-!vU;<!v#6@!vU<!sT:!vU:<!vU9A!vUC!yN$S5H!vU0=!vUJ<!vU<H!vU0=!vU7!~c6!{g%!~c+=!~cLA!~c1B!~c7@!~c%A!~c/B!~c8!%]n%!~c-!s8&!~c8!sB$S5I!~c4I!~c:C!~c@AO!~c0A!~cO!sb$!~cQ!y?'B!zt<>!zF6C!zt<?!sT9!zt:?!zt9D!ztC!w:&J!zt0@!ztJ?!zt<J!zt0@!zt;!tv-!u};@!u}6D!u}<@!u}9E!u}C!x^$S5K!u}0A!u}J@!u}<K!u}0A!u}5!}q6!zu%!}q+A!}qLE!}q1F!}q7D!}q%E!}q/F!}q8!${f$!}q/!s8&!}q8!%s@$5!%Lc35L!}q:G!}q@EO!}q0E!}qO!sb$!}qYF!zD<B!zD6G!zD<C!zD9H!zDC!vd&M!zD0D!zDJC!zD<M!zD0D!zD9!tt-!uM;D!uM9I!uMC!wX$S5N!uM0E!uMJD!uM<N!uM0E!uM3!|i6E!|i1E!|iLI!|i1J!|i7H!|i%I!|i/J!|i8H!|i4H!|i>!sB$S5!%Kn35O!|i:K!|i@I!|i1I!|iOI!|i]J!yl<F!yl9L!ylC!v6&P!yl0H!ylJG!yl<P!yl0H!yl7!tu/M!tuC!vR$S5Q!tu0I!tuJH!tu<Q!tu0I!tu1!{a6I!{a1I!{aLM!{a1N!{a7L!{a%M!{a/N!{a8L!{a4L!{a>!sB$S5!$9G35!$9G93O!{a@M!{a1M!{aOM!{aT!y</O!y<C!$@0%o!s82!y9FK!y9;!t,/!w'%!yH/L!yH5!t/:L!t/GM!t/4M!t//!zO6M!zO1M!zOLQ!zO1R!zO7P!zO%Q!zO/R!zO8P!zO4P!zO>!sB$S5!%Mj35S!zO:S!zO@Q!zO1Q!zOOQ!zOT!xN:N!xNGP!xN4P!xNBP!xN1P!xN5!sW2Q!sW1Q!sW/!x}>U!x}1V!x}7T!x}%U!x}/V!x}8T!x}4T!x}>!sB$S5!%P935T!x}:W!x}@U!x}1U!x}OU!x}Kf0!w?3S!w?1S!w?1NQ!$69$0p,2LBO3S5Ug02IIS5VQ!&<H/f1g02Ig!sU&1!sU&!s5,!$6w%0O3O5i283Hb0!th$8i292!s2&9Q1NQ5U!s['Q1O!$19,!sE$@Q1@!&,5'f1f0O4S5W!&,|'f2f!vQ$!$4_'f!u@$S5X!sa$wQ1xf4!vA%!v$$`f4f3!v7%S5Yg02JAS5Zg02J\!t1$[f1O3S5[Q3iQ1\f!#gy%\g02L3!sG$OQ1R!sM$g02ME!te&5f4f1f3f0O7!v_-!uD$S5]f0i2:1H!ug$:!s+$0g02NbS5^!}0$!#t?&\O!#t?4@g02OIS5_!sJ,O1S5`Q!s8%!sR&1S5aO3S5bg02OgS5cQ1D!uv$?!#t~$5_!ss%O1!s?$Dg02PL!#?@&_f1!sI$f0!tD+D!w/$3g02Pi!s1$2O3i2;1y!u4$;i2<1x!s1$<S5d!u4-5`g02QJS5e!t$$`O2!#|9,5aQ!s>&aO2S5fO<fZO4S5gQ!u-$QdS5h!sr&]!uJ%i!xR$BQ!ut+!%4u$2S5jQ!sR%!uv,k!sR'!t'$lg02RG!$Sr$\O2S5m!sE%!$Yz,B!s@$!s1']O2S5n!z9+000S5og02S8S5pQ24Q2hO2S5q!$;v$Q24O2S5r!sd&2h!yv$!s1$i!$Yf'5s!s/'t!sN'!s\$ug02S`S5vg02T<S5w!t,%f1O3pB0000i2=2Ha!v~$=S5xQ5uQ5v!si'iO2S5y!|2-=S5zQ!tr&=O2S5{Q!tg,=!tg,>!tg,|!s/'}!t&&!tR&=!tR,!tL'~!tL1>O2S60!tL061!tL'5O2S62!tL-5!tL,6O2S6!~9&S6!$jx&65!tO15!tO466!tO1!sn$7!tO18!tO&!#:F$!%&b$69!tV,!s>%!%&'$!t]&!#:v,h!#6G$!xi06:!tf0!sO%iO1!tm5;!tm13!sU0!s~0!sU$<g02T`!zV,6=!#t?,\!#t?$6>O1!s9%!$V^'2UAQ4\g02U^!sb-?O2!zw$!#61&S6@g02V;!sI-A!ug&!s4%BQ1wQ5nQ22Q4]!s:$O2S6C!sd'Dg02Vb!sd-E!sP$!te$2Q!$DZ$4\!tA$Q1xQ!$GV$!$b>+6Fg02WI!sf-GQ6>!uS&6?!uS$!sQ'Hg02Wo!sQ-I!sQ,4]!}\$!sR+Jg02XUg02Y1!sW-KeS6LQ6Kf4Q5eg02Z=S6Mg02ZcS6N!ui'O2Q6BeS6OO1S6PQ6Cf1!xD$uf9f0f1O2i2>1!|x%>S6QQ5u!x7541!x7+!sL$Rf:Q5eQ6MQ!t6%24!#<%$reS6SO1S6T!z5/!sd%!z5542!y5/S6Uf4!th&>!th%!tc'VQ5uQ!{X$!s5$Wf?Q!t5%XQ64f7!s[&C!s[1Y!s[$0!s['ZfD!s[&[Q5|f:!s[&H!s[1\!{1$y!s[']fI!s[&^Q5sQ6=Q6@Q6AQ6DQ6EQ6FQ6GQ6HQ6IQ6J!xM$@!y$$@f5Q!w6%_!yI$!&GQ%!z''`Q1@Q2]g02[DS6aO1Q3EQ6aO1g02\0S6bQ1@f!}w$cg02\NS6d!&L>%2\lS6eg02]PS6f!s;'^;S6gg02^ZS6hQ6hg02_:S6ig02_ZS6j!#<0$`E!s-&hS6kQ1@Q13O2S6lg02aKS6m!s9$ZO2O3g02anS6nQ6lO4g02bUS6oO7g02c5Q!tE&Q6iO2S6pg02cWf0f2!z@%dIS6qg02diS6rO2Q1?Q!s6$eIf0f!zI$rO3dg02f5!t>$Bf1O3O4S6si2?4__ffpB212?i2@8__varmap!s8$@i2A5__wit!s5$Ai2B4__x1!x#$B!sr$xQ1Pf0!u:$f0!zj&Bf0Q1RO1i2C7__arith!sf$Ci2D2H6!s2$Di2E1r!s1$Ei2F1q!s1$Fi2G2H9!s2$Gi2H2H8!s2$Hi2I2H7!s2$I!sf'J2H5!s2$Ji2K7__sat1!sa%Ki2L!s7&!sf%Li2M2z!tT%Mi2N!sC&!sw%Ni2O!s7&!tj%O!sN'P!s=&!t5%Pi2Q!s7&4!s7$Q!sN'R!s=&3!s7$Ri2S!s7&2!s7$S!sN'T2H0!s2$!}`%[Q1RO2ei2U2H!sx%Ui2V2H!sm%Vi2W2H!sh%Wi2X2H1!s2$X!sh%!s+$:!t--R!tb-P!s+$!u>%N!s+$L!s+$Ki2Y!ti%2!tW%Yi2Z5cstr!s5%Zi2[4cst!w_%[i2\4SBJ!sB%\O8Q5gQ5bQ5iQ5jQ5kQ5lQ5mQ5oQ5qQ5tQ5xQ5zQ5{Q5}Q5~Q61Q62Q65Q66Q68Q69Q6:Q6;Q6<!~2CLQ6KQ!#65,6QQ6RQ6TQ!#4\&6VQ6WQ!#48,6YQ6ZQ!#3l,6\Q6]Q!#3HQQ6_Q6`p-0!{A$!s%'2ZQ6ag02fTS6tg02g@S6u!~5%giS6v!sM$uO2Q!s<$Q!s7&tO2S6w!s4'!#Z#$O2S6xO3!~K$hRS6yO2S6z!t/%Q!s/,t!sp1qQ1uO1!t-,!s{+rO2S6{O3O3Q!sq%|!sh'|Q2]Q6a!#NV%3O3!#5C,i>S6}!so$!s+,g02i\S6~Q1@O1f4!sA'bQ1@f2O2S70f4Q!sE&O4O4!sI,!s+%!s_,!sY$3O2S71!sM%!s[-1!sU5!sk>4O2!sh3O4Q!#7<+j:S72!#5p+gQ6h!s%$ig02j^S73!sB7Q6e!s=9j!tQ$!#7I$2Q1hO1S74O2S75Q!#7:%Q6oO7!sfBlg02kBS76g02kiS77Q1@Q75!t#'iO2O3S78!ss&O7Q4fQ6hO1Q!u@<lLS79!u@U78!u,$mQ1@Q2KO2S7:!u8I!sX%MO2S7;Q6nQ75!t{KQ!w8X!#;H$BO2S7<Q76!vH'WO2!tF&g02m0S7=!sk7f6O6!tf,g02mT!th99!u#l!xA%!u,&!%^~CT!$@K,TQ5;O1S7>O1!s$?S7?O2S7!t2'4\O2O3!zBPQ76!tu&7!tx-59O1S7AO2O3!x@,!wy^!$@a7!%aB-!uu25!umAO1S7!xt$C!ub[C!th&5@!uZ0O7O6O8O8O8Q6pQ6spB212?!s+$@!s+$A!#@\$i2]4__x!#Ek$]i2^4__x3!s4$^i2_4__x!#]v$_i2`4__p!#A<$!#8|3!#[@$2!#[@/2!#[@&!#\++3f4!#\+0!$h`'22Q1Bf3O2f6!sW&!$kH$`Q7?!#KI$7Df3!t+%3!s=&7AO2S7E!si'1xQ7B!sJ1B!v6$S7F!tW%g02n8!#Q0-!s+212B!s+$]!s+$^!s+$_!s+$`f0Q4af\f]p,1SfYfXfZp+01PO!#BI$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!sJ-J!s+$K!s+$!#@3$M!s+$!#@E$O!s8-!#@c$Q!s8-!#A%$S!s8-TQ3i!vR,7DfC!u{%CQ!v<3!s?,!v1&O1e!si$U!s+$V!s+$W!s+$!#BP_!s+$Y!s+$Z!s+$[!s+$\Q5\eO4i2a2H!#]s$!#Ot$;i2b2HO!s2$bi2c3HR!s?%ci2d2n!#UU$di2e2a!s2%e!z6&5WQ!#bY$5YQ1wQ5[Q5\!#U[/;!xQ4d!s+$eg02nUS7G!#be$Q1\p,!#sR$]p+03\p+03[!#i9$2Ip+01Fp+03Ap+03Pp+03Op+03!#f4$!sI$g02og!&ke%O!&kh,p+03@f1O7!se$O4O?Q!&fv$!t--JO4g0319S7H!{Z$R!#^u%!{l,!%nqK74!#3[$I!#3v:!#_x&!|l&p!$w=&!#7c,!&nO-S7JO2S7KQ2M!}^&!~%$7Kg03!%;e+g032`!tt7TQ!&pk$!s$-2!tP%!st1Q2Y!sr'Q2Y!}k$!sM7g033lS7L!sR+7L!~z$!sR+!sO-5>S7M!sO,M!sO0!s$,S7!%3d05]!v:&!%2g$!vM'!ts$!%2e&!z@$0S7OO2S7PO2Q7HQ7NQ7Pg036NS7QQ1NQ7OfvQ5Z!#hk%vQ1O!#pU$!t%%v!t%2!$|h$vO1Q4U!&@p$!uF$!#lr3vQ7H!sy'!#lp0v!#lp'kO3O5Q!#ic1X!#ic6!#fh+X!x[%RQ5aO3S7SQ!#iJ>!#hR'XO1Q7R!#h5%7R!#hM3fO<fVO4Q7SQ!#h:'YO1O!%z$$!#h7,!s;$S7TO2!#MwS!#bj-!$vB$!#bg1c!#bg9d!#bg4!#bd5e!#bd4!#ba;!$i[$7U!#bd0!#O]U!#^V63!$mr$7V!#^Y&Q!#^80!sF%!u^6!$j]$7W!td'!#PZ~!#PZ6!#OE0g036h!s-%7Q!sH$z!&~w$2Q6xO3Q6{!#O>%!#O2+!#O+&!#MH%70f1Q71!#M++!#Hhn!#H]/!'&G%2S7X!#Bw&!#H`95!#H`-!t^;!#H0E7X!#CU%!#6u$Y!#G&$!#HL%l!tf'!'&I%!#Cv+S7Z!tKaXg0382!t7-!#M#$s!t2-!t/,!#GdVl!u>$!ve,ZO7!#EuF!#Em$!#Ee$!#EO6!#Df&1O2!':H$!#zB$!v]$Q1`f1!#E7&?Q1@f3!sC%!uM%!#F1%!#Eh$!s^%4!s^+3f5!#89&!#DUI!#DO$Q4Up!%y{$!#jY$T!s4'+01Lp+01Vp+01WO!#_i$!#Dc~!#DcF!#:+&p+01I!#:/6!s?&!uL&!$?D&2!#D`~!#D`3O4O4O3O3!'-2,1SQ7JO4!#;%2Y!#;%77T!#:r%[!#:rHYO1!sZ$!#:r$T!#:r7WO4Q7[!#:r+Z!#:r6!s;$!#:oac!#:o6d!#87,!#9c/!#:`8f!#:`MfO!#vC3!#:]^7WO2S7\!#:N8n!#:N9o!tR/!#:K~!#:K0!#9e%!#9c+c!#9VY!#8q93O6Q!#]jW!#7:&!#8\'!#]jH!#]_$!#VQ'O7S7]!#7l-]!#6zG!#6n'wf1!#Tu+0!#6#$!#Tv,!$Q_&!sI+1!sI4!yp3B!#66+_p,1Sp+01MO!#lt$!#5p~!#5pF!#K^+KO2Q4`O2S7^!#S/~!#S/47^Q!#QS5`p+03_p+03!$$$$7Jp+01Nf0p+03Sp+03Rp+03Qf3!sE&!$7%$!#Q+-!s_&KO4p,3OUT!$;D%,!&&_6J!$:l+O1p,4junkO!$:],S7_O4Q1wg038Y!sl27_O4S7`!%qB-!s?$g039`S7ag03:@Q7!&7D$4S7b!sP4!tK-4S7cf0Q7`Q7bg03;IS7dg03;eS7eg03<D!tz2Q1rO2Q7e!sz4Q7af0O1!$<d%6f0!s_2g03<d!s:2O1O6!so7!sM4S7fO4Q7d!}6$fQ1@!s\4f0!tH&4f0!sb,g03=H!$@--!#:w0a!#Nz@a!tI%g!#;-%h!#;-HaO1Q7g!#;-&g!#;-7_O4Q7h!#;-+b!#;-6b!#;-ek!#;-6l!#;--V!#;-Cn!#;-;7\!#NNu46O!$,~,!#:{1!sC%!$,]57!#:{~!#:{5!#:xX!#M9B!#9O-S7i!#9K+i!#9KB!t^$B!vI%!$/3$!#8^+!{x/!#>G$!#~E$!#8[~!#8[GP!#Fo~!#Fo42O6Q7cf0i2f2W!s_%f!s+'012fi2g2_!$Eu$g!$Ct$n20010!s#$12!s/&!tc%Q7c!#9=6b!~`$p+03`!#6j3!#9B$Dp+03Up+03Tp+03Sf5!sO4p+03C!sR$!#9W0!$NI'2OO4p!&:z$!$3c$!#9_&Q1!'SU+!%x+%2ZQ2[g03=fS7jQ2nQ19!#`;%1!$MD,4S7k!sp9!$@K$ZQ2[Q!sf'Q1k!se5l!tW<5<!tW,!sj-l!sj5m!sj<1Y!sj8B!sj5n!u=:l!se520p,1zO1!sk5o!tW=X!tW727!sp;p!sp2!#>C&2\!u:'v!sa;q!tS=!#g-&!#w+$rO1S7!'$/0!th,9!t,;tQ1wQ3!#:m$!#sn$!%C>$@O1Q1{Q1|!s_&1Q1~Q1@!$Lk$!t^9!tK$!tI3!sW$!tB0O2i2h2m!#n?$hO2S7u!tR':Q1:!s/H!v19B!tL-f4!tD1!sY94\!sY+2\f3!sYG1SQ7r!u_0f2!s^G2s!t9/1!sY2!t69I!t610!vg3!s$%i2i2rs!vm$iO2i2j2ao!s4$jO2i2k2n!s4%kO2i2l2ai!s4$lO2i2m2n!s4%mO2S7vQ!$]+'1B!{}-Q22!s4+!'bK%S7w!sS17!sS07!sS2x!sS19!sS09!sS2y!sS,2?!|#-Q22!s4+!'bt%S7!&hk$!%f3$2pvO2S7{!{+'!%iN$!xU+1BO3S7|!#MW$!wZ&!#>y$!$GA$26O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=Q!$`E<!%dH03!%dH63!%dH$3!%dH-3!%dH73!%dH33!%dH=!sB%S8>O!$`E18>!$`E9!%dH?3!%dH03!%dHN3!%dHN7kQ!vq%7lQ8<!vz>!%dH03!%dH63!%dH$3!%dH-3!%dH7!#n4$!vz0e!vz>!#nb$8?!vz4?!vz:!%dH?3!%dH03!%dHN3!%dHN!vq+7mQ8;!vz>!%dH03!%dH63!%dH$3!%dH-3!%dH73!%dH33!%dH=!sB%S8@!vz4@!vz:!%dH?3!%dH03!%dHN3!%dHN!vq+7nQ8:!vz>!%dH03!%dH63!%dH$3!%dH-3!%dH73!%dH33!%dH=!#uT%8A!vz4A!vz94!%dH?3!%dH03!%dHN3!%dHN!vq+7oQ89!vz=42!vz043!vz641!vz$42!vz-43!vz7!$Wl%!vz-!s8'!vz7!sB%S8!&JW38!&JW944!vz?!$Xy$!vz+!s5$!vzK!$Y]&!vzI!vq'7pQ88!vz>6!vz17!vz75!vz%6!vz/7!vz85!vz45!vz>!sB$S8!&JN38!&JN948!vz@6!vz16!vzO6!vzO!vq'7qQ87!vz>:!vz1;!vz79!vz%:!vz/;!vz89!vz49!vz>!%Z7$8!&JE38!&JE94<!vz@:!vz1:!vzO:!vzO!vq'7tQ86!vz>>!vz1?!vz7=!vz%>!vz/?!vz8=!vz4=!vz>!%RL$8E!vz4E!vz:@!vz@>!vz1>!vzO>!vzO!vq'7uQ85!vz>B!vz1C!vz7A!vz%B!vz/C!vz8A!vz4A!vz>!%KS$8!%^K38!%^K94D!vz@B!vz1B!vzOB!vzO!vq'7vQ84!vz>F!vz1G!vz7E!vz%F!vz/G!vz8E!vz4E!vz>!%Eb$8G!vz4G!vz:H!vz@F!vz1F!vzOF!vzO!vq'7wQ8!%/u=4J!vz1K!vz7I!vz%J!vz/K!vz8I!vz4I!vz>!%@y$8H!vz4H!vz:L!vz@J!vz1J!vzOJ!vzO!vq'7xQ8!%9p=4N!vz1O!vz7M!vz%N!vz/O!vz8M!vz4M!vz>!sB$S8!%^Z38!%^Z94P!vz@N!vz1N!vzON!vzO!vq'7yQ8!'',=4R!vz1S!vz7Q!vz%R!vz/S!vz8Q!vz4Q!vz>!sB$S8J!vz4J!vz:T!vz@R!vz1R!vzOR!vzO!vq'7zQ8!'',=4V!vz1W!vz7U!vz%V!vz/W!vz8U!vz4U!vz>!sB$S8!&`X38!&`X94X!vz@V!vz1V!vzOV!vzO!vq'7{Q7!'',=4Z!vz1[!vz7Y!vz%Z!vz/[!vz8Y!vz4Y!vz>!sB$S8!%_[38!%_[94\!vz@Z!vz1Z!vzOZ!vzO!vq'7|Q7!'&~=4^!vz1_!vz7]!vz%^!vz/_!vz8]!vz4]!vz>!sB$S8!+,d38M!vz:`!vz@^!vz1^!vzO^!vzO|Q7}g03>k!'H/%+04b!v,$!$Z$$!vR$`O1!v;3`!ue%N!v>0!s;&O!vA:!sE&PO2S8Q!vD2!s;$Rfvf5f1f0p+04Sp+04Rp+04Np+04!#>>%+04Kp+04JOE!x-$^!u,AO6!xQ&!sC%Q8NQ8OQ8QQ8RO6O2!si3c!si3a!si-!#hX74!#hX34!#hX=!sB%S8!%Ov38!%Ov$!{A=!'C804!'C864!'C8$4!'C8-4!'C874!'C834!'C8=!sB%S8!%K|38!%K|94!'C8?4!'C804!'C8N4!'C8O!xG-e!xG3c!xG-f!vB8d!vB4d!vB>!sB$S8!'t{38UO2O6p+04UQ!#rn'7a!v/0e!uK$1S8VO2Q1xQ8V!sg,O2O2Q5Z!y,;!'EC04!'EC64!'EC$4gO6S8W!y0,!'EF74!'EF34!'EF=!sB%S8!&lD38XO2O6S8Y!y36!'EI?!uG$2S8Z!y6,!'EL%S8[!y9I!'EOES8\O2S8]O2p,2SQQ1H!vu%!$9e$!$h[$!+h1$!s%YIQ1@O2S8^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!%Yx&O2S8h!s;&i!s-&jg03@@S8kO2S8lQ!s-%m!sC&n!s-&o!s-&pQ4eO2S8qQ4wQ!s4$!s/$oQ!&Fx$!sV$!s/$m!s/'lQ8k!s/$j!s/'i!sA'h!s/'!tn+!s4$f!s='e!s/'d!s/'c!s/'b!s/'a!s/'`!s/'_!s/'^!s/&!vm$!s/$!$pp$1!$>T%g03A[S8r!$?n&4g03C4S8s!s7/DMS8t!s7/EjS8u!s7/GDS8v!s7/H]S8w!s7+!'\:+O4Q!&d/+4!&aG,4!&a7,4!&aM+O4!&I4,4g03J7S8x!s7/KPS8y!s7/LiS8z!s7/NES8{!s7/ObS8|!s7/Q;S8}!s7/RTS8~!tQ-!$C-'4S90!vw$!xe~!xe~1!#5Q'8r!s1'O4Q8s!s3/t!s3/u!s3/v!s3/w!s3-1A!s3-4h!s3/i!s3/m!s3/l!s3/P!t%/x!s3/y!s3/z!s3/{!s3/|!s3/}!s3/~!t6/M!s3,S91O3S9!#4Y&6qg03SmS93!sI'Q6rO!%[H'3UGS94!xv&Q94!sn+!%ed,!&kJ$!so$VaS95!so4!sA$X<S96!wR-!sF&O2!t9+YUS97!t9+7!t97!ss'[0S98!ss5!sq+\KS99!sq+9!sq?]fS9:!sq>_>S9;!sq+;!sq?`VS9<!sq>b0S9=!sq+=!sq?cJS9>!sq>dfS9?!sq+?!sq?fBS9@!sq>g_S9!#4W&Q9A!sq?i<S9B!sq7w!st+jTS9C!st+C!st,!sK/knS9D!sK+D!sK9mGS9E!sK+E!sK/!sH&naS9F!sH+F!sH,S9G!#CR$!u90!%m~'58!#5/&2!s8-!sc&!&}~-!sD'>!sV4>!sV@B!sV4B!sV:n!%oa+!sG8!w2,g040:S9HO3Q1!$mE$!%R>%!uo-!$m6'!&=b+!v<&!s6$g041Sf!v>$IO3!sJ-!se%Q9IO3!xe'i2n1jpB112n!vc3!tb02lS9J!tb%2BQ2EQ22f1Q1SQ7!'I:$9K!s8%!ttGf2!td6f2!tc,!ti'o1i!ti$o!za444FS9L!za7!vR0!#66,!t\4!x''f1!t\,!x,+f1!t\0!tQ1!t10!#8D,!t13!'qK'!t1-!xo,!t15Q1wg045`S9!#7n'!wQ4Q52O3Q9G!s^%!#L:&!s$=S9N!#J8:iO1O3f0Q92Q9NQ4vQ8qQ4eQ8qQ1C!#>A&ef0f0!&dC5!$WT$5S9OQ90Q91f1O6Q1?!sZ$!&hh+!#:,+3S9P!t1&1@!t101@!&eu$!#?Q$1@f1!t?84!tS?Q!tS&2O!&ij&!#@n'!#;g-3S9R!tSK!s4$n!taT!s:11!tu1S!tu&3!tu,!#Bv&!#=k-3S9T!tuY!s4$m!u'h!u?@U!u?&4!u?,!#EH&!}%/3S9V!u?&8k!u?08k!u?/8k!u?/!s4+m!s40l!sj$k!&nJ$p1c!u>6p!uR^!uf@W!uf&5!uf%8kQ!#HA'!#C--3S9X!ufu!s4$j!ut,!uoJp!uo^!v'@Y!v'&6!v',!#KW&!#F@-3S9Z!{+g!v',!s4+j!s40i!{VT!v97!vM|[!vM&7!|:,!#O7&!#It-3S9\!vM~!vM6!s4$hQ!#33f!vo~!vo5]!vo&8!vo,!#S9&!#Mr-3S9^!vo'!#Q:%!vt0!s:%!vy0!s9&!v~/!s90m!s95!w0%!s90j!s95i!s_5h!s95!#S3+!s>+!w\87!w\J!wp~!wpI_!wp&9!wp&!&82+!#>_&P!wu/`!{f~!{fD!wH3!s9'f!|/T7!vY^!we~!we5a!we&:!|W+!'?V,l!w`/b!w`~!w`e!s4$e!wnT!v:7!x&~!x&qc!x&&;!x&,!'Dv+m!x&/d!x&~!x&s!s4$d!x8h!xL~!xL~!xL&e!xL&<!xL,!'KZ'!#bQ,3S9f!xL~!xL~!s4'c!xZb!xn~!xn~!xnDg!xn&=!xn,!'SF'!#hN,3S9h!xn~!xn~!xn4!s4$b!x|~!x|5!y8~!y8~!y8&i!y8&>!y8+!+QG,!#fZ,S9j!y8~!y8~!y8B!s4$a!yF~!yFI!yZ~!yZ~!yZ&k!yZ&?!#M_+!#zs&!#uV-3S9l!yZ~!yZ~!yZP!s4$`!yh~!yh]!y|~!y|~!y|&m!y|&@!y|,!$&&&!#|a-3S9n!y|~!y|~!y|^!s4$_!z2v!zF~!zF~!zF~S9o!zF&A!zF,!$1[&!$+6-3S9p!zF~!zF~!zFl!s4$^!zT~!zT~!zT&!zh~!zh~!zh&q!zh&B!zh,!$9V&!$4,-3S9r!zh~!zh~!zhzQ!$AO&!s4$!zv~0!{2~!{2~!{2~!{2<s!{2&C!{2,!$As&!$<F-3S9t!{2~!{2~!{2~!{2,!s4$@!s4'!{@54!{@~!{@$!{T~!{T~!{T~!{T9u!{T&D!{T,!$JZ&!$E%-3S9v!{T~!{T~!{T~!{T<!'pv3!{T~!{T~!{T~!{T~!{T?w!{T&E!{T+!$S?'!$<G-3S9xQ9xQ9vQ9tQ9rQ9pQ9nQ9lQ9jQ9hQ9fQ9dQ9bQ9`Q9^Q9\Q9ZQ9XQ9VQ9TQ9RQ9Pp+05OQ1Hp+05Vp+05!&Bn&?Q!$Vf~!$Vf~!$Vf%+05!~{&!s0%!$P}$!s2,t!s2-u!s2-v!s2-w!s2,1A!s2,4h!s2-i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2-!wy~!wy~!wy'W!wy+W!u]%s!s2-t!s2-u!s2-v!s2-w!s2,!wy%!s2%!wy%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+!$K3'6qQ93!s=&!$P/,Q94p+05U!$UT$+05XO!$US7Q95!sc36qQ!$UH$!t:&!$UG0Q97!t#+7!t#6!sg&8!sg4!se'9!se+9!se=:!se<;!se+;!se=<!se<=!se+=!se=>!se<?!se+?!se=@!se<A!se+A!se=B!se6!$O&&9C!sh+C!sh+!sE-D!sE+D!sE7E!sE+E!sE-!sB%F!sB+F!sB+S9yO!$T?@!#3I%2!s80W!$PQ$zO!$TA6!sX3>!sX-{!sX6B!sX4B!sX-|!sX53m!sX33m!sX-}O!$TV0!{d&!$TP8+05Y!$RY8!s]'!$T@/+05Z!s;&S9~!$Ot/!$T=6!sj'!$T7/!$T$,!su%!tL:X!$T#2+05[!s:%S:0!$T%0!$S|7Q!$Sw$!z$2!$Sv2!ux;!wK'!$Su0!u$%f1O3S:1!$SwK!z,&!$Sv5+05V!$Sv2!t`%!t2%2!$Sx3Q9!#5{&!w-4!$Sq$!':h%O!$SqC!$Sn9!|$%f0Q!#@|~!#@|~!#@|/V!#<%'V!#9e$s!s2-t!s2-u!s2-v!s2-w!s2,!#<%$!s2%!#<%$!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2-!wy~!wy~!wy'Y!wy+Y!u]%s!s2-t!s2-u!s2-v!s2-w!s2,!wy%!s2%!wy%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:3O!#A#3Z!#A#6X!#A#'[!#A#?Z!#A#9Z!#A#:X!#A#'[!#A#?Z!#A#8X!#A#'[!#A#?Z!#A#8X!#A#'[!#A#?Z!#A#8X!#A#'[!#A#?Z!#A#8X!#A#'[!#A#?Z!#A#8X!#A#'[!#A#?Z!#A#;X!#A#'[!#A#6X!#A#'[!#A#6X!#A#'[!#A#3X!#A#'!sB$S:!%~q%!#=D29z!#@p/!#=,$!t8/{!#@^/!sF5|!#@L/!sF5}!#@:/!sF4!v@+!#@7<\!#<1/9~!#>X/]O!$m>0!#?z>Z!#?zA]!t70:0!t70^!$li6!#?fAZ!#?f@!uO1:1!#?U/]!$lKQ!xX&!sv-!'j3/5\!$l89!#?>%Z!#?>1Z!#?>&:!'Pp%O!#?>D!#bI$4eQ9OQ4!#:&~!#:&~!#:&$X!#:&'X!#7f$s!s2-t!s2-u!s2-v!s2-w!s2,1!#M&'!#:&&!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2-!wy~!wy~!wy'[!wy+[!u]%s!s2-t!s2-u!s2-v!s2-w!s2,1!#7|'!wy'!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:5!$u#0!x:%!sI-3!#ln+9QQ:3!ve$!xS~!xS~!xS$\!xS+\!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:6!$y#0!#Dk$!sU-!xS/S!vb$!xP~!xP~!xP$Z!xP+Z!v4%s!s2-t!s2-u!s2-v!s2-w!s2,!xP%!s2%!xP%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2-!wy~!wy~!wy']!wy+]!u]%s!s2-t!s2-u!s2-v!s2-w!s2,!wy%!s2%!wy%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:7!%%U0!x:%!sa-!}K/UQ:5!ve$!xS~!xS~!xS$^!xS+^!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:8!%+i0!#<C$!sm-!xS'8kQ9WQ:6!ve$!xS~!xS~!xS$_!xS+_!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:9!%/V0!#<C$!sy-!xS/YQ:7!ve$!xS~!xS~!xS$`!xS+`!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S::!%1~0!#7K$!t,-!#7U-[Q:8!ve$!xS~!xS~!xS$a!xS+a!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:;!%4+0!#7K$!t9-!xS/]Q:9!ve$!xS~!xS~!xS$b!xS+b!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:<!%5h0!#7K$!tE-!xS+!wT&9_Q::!vj$!xX~!xX~!xX$c!xX+c!v<%s!s2-t!s2-u!s2-v!s2-w!s2,!xX%!s2%!xX%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:=!%6P5!#7U$!tV-!~2/aQ:;!vj$!xX~!xX~!xX$d!xX+d!v<%s!s2-t!s2-u!s2-v!s2-w!s2,!xX%!s2%!xX%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:>!%7C0!#7U$!t]-!xS/cQ:<!ve$!xS~!xS~!xS$e!xS+e!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:?!%7l0!#7U$!ti-!xS/eQ:=!ve$!xS~!xS~!xS$f!xS+f!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:@!%7s0!#7K$!tu-!xS/gQ:>!ve$!xS~!xS~!xS$g!xS+g!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:A!%7X0!#7K$!u%-!xS/iQ:?!ve$!xS~!xS~!xS$h!xS+h!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!vP%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:B!%6s0!#7K$!u5-!xS/kQ:!ve%!xS~!xS~!xS$i!xS+i!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!vD%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:C!%5l0!#7K$!uA-!xS/mQ:A!ve$!xS~!xS~!xS$j!xS+j!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:D!%4C0!#7K$!uM-!xS/oQ:B!ve$!xS~!xS~!xS$k!xS+k!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:E!%2P0!#7K$!uY-!xS/qQ:C!ve$!xS~!xS~!xS$l!xS+l!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+S:F!%0;0!#7K$!ue-!xS/sQ:D!ve$!xS~!xS~!xS$m!xS+m!v7%s!s2-t!s2-u!s2-v!s2-w!s2,!xS%!s2%!xS%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+!%,Y0!#7H$!un-!xP/uQ:E!vb$!xP~!xP~!xP$n!xP+!,r<$!u`%!s2&t!s2-u!s2-v!s2-w!s2,!xP%!s2%!xP%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+!%&U0!#7E$!uz-!xP/wQ:F!vb$!xP~!xP~!xP$o!uT+!,tj$!xP%!s2&t!s2-u!s2-v!s2-w!s2,!xP%!s2%!xP%!s2&i!s2-m!s2-l!s2-P!sz-x!s2-y!s2-z!s2-{!s2-|!s2-}!s2-~!t--M!s2+!%#Q0!#7B$!v+,!$Sp'!#5:+!s0$6!+~4+@!x~,!s0%61!sB/!v`'!s0%62!sB/t!sp&!s0&3!sB/u!sp&!s0&4!sB/v!sp&!s0&5!sB/w!sp&!s0&6!sB-!wX$64!#P$&6!0Cw,!wh%65!#Uq&68!sB/i!sp&!s0&9!sB/m!sp&!s0&:!sB/l!sp&!s0&;!sB+!#m:-69!s0+<!u?/x!su&!s0&=!sB/y!su&!s0&!'7H%!#~o+6<O!#~o%6?!sB/{!sp&!s0&@!sz/|!sp&!s0&A!sB/}!sp&!s0&B!sB/~!sp&!s0&!-dD%!$Ht+6AO!$Ht%6!/TF$7d!sB,BO1Q4e!$kl%2Z!s?&!$kr%g0473S:GQ!&#z,1O3S:H!sQ%f0Q!sC%+06!'/y$3O!+UK$0Q7d!w+2BO!&'J'!t=&!sm'!tY&CO1Q:G!,-M$!sm&7g048<S:IQ!'u[$!%fK&D!sh2!tW/C!tW06Q:IQ!,}v,!sh'!s8&!tW5!sG&!tW3Q:I!v:1!vT,!tS4!si%!v+0!tS%!v+'!si'!v,=!sH'!v-7Z!sS%O2!t:,fgO6!u3,f_O6!w;,p+03@!sE%!s7,A!sH+EO!&2T$!sE%EO1f0O6!$ql96EO1O3ei2q4ESBq!ta$qi2r4_H17!s4$ri2s4_H16!s4$si2t4_H15!s4$ti2u4_H1!&g6$ui2v4_H1!uO%vi2w4_H1!+M&$wi2x4_H1!+[k$xi2y4EW!t>&yi2z4_H1!%6p$zi2{3_H9!s3${i2|3_H8!s3$|i2}3_H!te%}i2~3_H!td%~i303_H!tc$30i313_H!tb$31i323_H!ta$32i333_H!t`$33i343_H!t_$34i353_H!tP$3!uR%gf0O!+sg$:!s0~!s0~!s05!uN%i363ECJ!ua$6f1f0O2n2111!'sl1i374SQ!+uB$37i384ESB!v?%!wU%r!s+$!'f{$t!s+$u!s+$v!s+$w!s+$xi394EW!s^&!xB%z!s+${!s+$|!s+$}!s+$~!sJ$!sP%!w\%!wo&!s+$!x=%!wa~!wa~!waN:3EC!uy%:!wa?;3SQ!w`%;Q5ZQ8WQ8]Q7QQ1>!s%$wg049HS:Jp+04hf0O2Q!'pv'!s/4g04:NS:K!&x2$Q3sp+04!/7w64jO1f3f2!tg$<i3<1h!tx$<O2i3=1W!s3$=O2i3>1S!s3$>O2O2i3?2s'!s6$!&|`%5ZQ!ti%g!s6$!tl@Q!tg2!'a,64!'a,$4g!tj'!te'!t`'!t[%S:L!&xQ$1H!tK01?Q1IQ1!t`$dO1!s0&gO1O3p+04`p+04_O4!v~$@Q:L!+5|$Q!twBj!tw7h!tw%fp,1S!ty7p,1W!t%,!sx2i!sx7g!sx%ep!/Ik%!sz,Q1BQ5Z!&}S/h!&}S2fO1O!'$r$!/Nn+!u|'BO3S:M!sC$b!sc&1SQ3dQ3e!sJ$!+tT$:NO4S:O!sM$g!sM+!sk%3S:P!s?$j!,YF'4i!/N@6!$rB-4eO1O2S:!,_]/!s;%!/N1':R!s}$q!tz+wQ3r!-q2$!s9$p!/Mz+:S!sD$u!ti%!sC/!v&$O5S:T!sH$!/Mq1!t$$4S:UQ3y!sz13S:VO2S:WO2S:XO2S:YO2S:ZO2S:[O2S:\O2S:]O2f!z'$:MQ:]Q:I!xB$BQ1@Q6qp-0g04;cf0!,=$%?!sD'BO3Q!'s]&!}n$!$t2%!'{]$!wj$f0O!'{X%!+#e$!sW,!ss%6!+pj%n!++g&2!++c$0124!+7{%!tC%!xY'p+04bO6Q:Me!u#$OQ:\!u#$>!xV&>!xp&i!xp&!+:I'op+01ZQ:Ng04<@!vE%!ss$2O6!sq$PQ:[Q5Zg04=!y&$!y3/!#4U$>^!s>3S:^g04?i!s>5_O2p+01V!t%$^Q:_p+01Rp+01NO4O4!s=$RQ:Zp+01J!{b$!y8+:Yg04A5!tq+c!~h%:SQ:XQ!#Ec51wQ!-xE&f0!um$4=O5Q!-x0&!#BH$4e!-x'%:QO5!}y%!#EtB1wQ4N!sm+!t%$!se07!y@&3n!wn$!sT0Q!-yH/f0!s[+4p+02_!|S0dO1!vK%a!#DE&!xX&1b!#DH&!s7'cO6Q:S!xi%TQ:WQ5Z!+@'%!~S+7JO!'Ul$j!s@,i!u1'4S:`!}N'a!s`02!/5w&:bO2g04BQS:c!s|/fyQ!+9y3!,-\$!+9~'!+9gE7Y!+Le'!+9W8!'2K&JO2f!+5T$CO5!uf$aQ:bQ3jg04C`S:dQ:`!';9$_O1O2i3@2H!#:t$@Q!u/+!uK%f|!u0g!+_3%I!,'c'!u8B2I!u8/!{Z$:T!x$%UQ:!{~$!/,P-!/,D/:QO2S:!'6}$O2O2!sG$IQ1xQ:ep!+oc'S:f!$}w%!/+g$jQ:dQ:f!v4-!v-%O4Q:Ueg04D!#=j$!zW$!#6;-cp+02J!z/$!zE%8!,3w$!s$/!#;#2!'63>!#6~'Q1BO<e!sk-8W!ux$8YQ8\f1g04EX!wq&4o!+:4/!'6%+fwp+04Wf0O7!'5nD!'5E>7aQ8ZO1!'5;@!t16j!'6y?h!#;H$g!'6y+hO!'=1A7aQ:g!tWA!tU6k!tU@iO!'>]/iO!'>]M!sb$!v5Af0!tZ0!'{x?4j!v1%h!t],j!v1Gh!v1;Q7Q!v'3n!tO@l!v'1l!v'Ol!v'Cf1f0O4i3A2OC!|n$A!s>-!+CJ+1!%b{$<!+CJ&!~`$O4i3B3OL'pB213Bi3C3CU!#OD$Ci3D3ZS!s3%D!#Jn'!ss-!#>_$!ss$>i3E2PB!sR$Ei3F2P8!s2$F!tS7!s^'012:i3G2P!#Kz$G!sRC!s+$w!sL+1!sL>x!sLHz!sLH{!sLH|!#N01!sL9}!sLH~!t@G30!sLH1!sLH2!sLH3!sLH4!uZG35!v$Hg!t@?2!yV$H3SKO!z}$Hi3I3WR!s3%Ii3J3SKS!s3$Ji3K2S!s?%Ki3L2R!s>%Li3M3SKP!s3$Mi3N3CLR!s3$Ni3O3LIB!s3$O!uN%!u-1!zd;i3P3WL!|E%P!u;2!sY<Q3W!#YK%Q!sSER3L3!sS%R!vcCi3S3L2!sS%S!sSET3L1!sS%T!sSEU3S!u&&U!y-C!uJ?!x4%V3LN!ss%Vi3W3WB!s3%Wi3X3S!s3&X!#XTHY2V!wq%Y!teCi3Z2V!#[h$Z!sRE[2V!#@N$[!v:E\2V!#\t$\!{#E]3IN!zM%]!u9'^3EN!#XS$^i3_2E!s2%_!y1E`3LB!sS%`!sSEa4blk!sT%a!sT7!#8{&!x0Ib3IVT!ss$b!s+$2i3c3AP!t-%c!y8_!t|%d3WR!|^$3d!s+$3!sYEe3WR!tN%e!sSC!ssEf3BLK!ss$f!sSEg3RG!v'%!~[D!sL$4!sLH5!vdC!s+$g!{1Eh3GA!s3$3h!sSEi3ZS!sS%!,xS%!{_9!xt%j2AH!{2$ji3k2AL!s2$ki3l3ID!wQ%l!s~$v!ugG!#>',!w0<m3AN!tl%m!v<H!#>X~!#>XA!sL@}!sLH!#>Xii3n4LOS!|]%n!sTEo3ATL!sS$o!tOH!#?[~!#?[A!sL@!|Olp2H!v[%p!sR?!{y%q3O!#k\%qi3r4OUTR!s4$ri3s3OUI!s3$si3t3PV!s@%ti3u3PV!s@%ui3v2F!#H%$vi3w2Q!#:|$wi3x2Q!#:\$xi3y2Q!#:<$yi3z2Q!#9t$zi3{3MSG!s3${i3|2C!t0%|i3}2O!xA%}i3~3H!#Jl$3~i403DT!s3$40i413IZ!s3%1i423IR!s3%2i433WM!s3%3i443RP!tY$44i453WM!tN$45i462W!us$46i473RQJ!s3$7i483S!s3&8i493I!#={$49i4:3H0!s3%:i4;4CAR!s4%;i4<2s!s2%<i4=3hd'!s3$=i4>2zr!s2$>i4?4ist!s@%?i4@2m!tu%@i4A2m!tt%Ai4B2m!ts%Bo").
Qed.

    (** THE D CASE: the hooked run asks, the schedule denies *)
    Lemma infl_D_core : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      zalloc_hook_denied ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofU.infl_JW m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
        pv flush inp outp out_cap inb z sT S W sz ->
      ZiInflProofU.infl_APX sp pv inp outp out_cap inb sT S W ->
      ArmStmtP.prelro_cells0 m ->
      (* inflate_stmtU's placement premises *)
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (* the model's result facts at the hooks' would-be grant (       's G premise): the denied result carries the same
         z_stream and output (the leave's lv_pre) *)
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      ZiInflProofU.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
    Proof.
      intros ans sz ZAD CARi ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      destruct (infl_D_model ans sz CARi ZC N4 ASK AEB) as (wh & wp & hd1 & items & Esz & IR32 & ELp & SRL & RUN).
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      unfold ZiInflProofU.infl_goal, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWU.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 320)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the window's size: 2 ^ wbits, wbits 8 .. 23 *)
      assert (IB : 0 <= items <= 2 ^ 23).
      { pose proof TW as TW'. destruct TW' as (spx & sx0 & cx0 & rx0 & pdx & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (ZiInflWU.infl_W_hookpre d st LB LBL HA m ra sp tp fc lo ab pv outp out_cap errv z sT S W PRE SAt m1 nout
                  NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & HPRE).
      (* the hook denies: a0 = 0, the client cells kept, the tick *)
      eapply evt_cut.
      { exact (ZAD d st (LB ++ LBL) m1 (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp x5 x6 x7
                 x8 x9 x10 (Z_to_bv 64 AddrU.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                 x30 x31 FR fc lo ab items 1 errv HPRE ltac:(lia) ltac:(lia) ltac:(unfold HOOK_HDR; lia) AEB). }
      intros ms3 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                  & E3' & FRM3 & HP3 & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      set (RH := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6').
      (* J6U's call state at the hook's return memory *)
      assert (TW3 : ICall6.TWF wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
                      AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m3).
      { exact (ZiInflWU.infl_W_twf3 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3 t4 t5 t6 fc lo ab pv flush inp outp out_cap errv inb z sT S W PRE SAt regs' items m1 m3
                 TW RP3' ST3' PVI PVR OPL OUTR INI INR). }
      assert (RK : FlGen6u.rkeep regs' RH FlGen6u.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6u.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      (* J6U's denied run from the hook's return (updatewindow + 0x70) to ra *)
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6.inflate_fl_denied (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush
                  (bv_unsigned sp) (bv_unsigned ra) inp outp AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items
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
      set (vD := ICallN6.cvD wR0 (FlGen6u.IP pv S W) (mkZCall inb out_cap z) flush (bv_unsigned sp) inp outp
                   AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook) in *.
      assert (HI : ir_in rx = InflCtx6.cv_NI vD - 4).
      { unfold vD, ICallN6.cvD, ICall6.cvW. cbn [InflCtx6.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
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
                   = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT). }
      set (ist' := iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) in *.
      set (zr := zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR) in *.
      set (sJ := iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM) in *.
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
        by (unfold zr; rewrite ESN; reflexivity).
      assert (ZO1 : zr_output (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_output zr)
        by (unfold zr; rewrite ESN; reflexivity).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
      (* J6U's exit state: the carrier (car_inflate on the twin's own denied run), the head, the blocks *)
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA0. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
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
          rewrite Infl6B.RESTORE_eq in ELn. cbn [w_s] in ELn. rewrite length_mem, ELn, length_sR.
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
      destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in SI, S47, ES, ENS.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
        as (RS1 & RS2 & RS3 & RS4 & RS5).
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      set (W4 := [(S, S + 7176)]).
      assert (MU4' : munch W4 m3 m4).
      { revert MU4. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks, FlGen6u.FL_ISTATE_N.
        cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm]. rewrite W0. cbn [Z.eqb map fst snd app].
        rewrite !unsigned_lit by lia. intros MU; exact MU. }
      assert (DJ4 : forall A0 n, AddrU.img_lo <= A0 -> A0 + n <= AddrU.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. repeat split; lia. }
      assert (OFF4 : forall a, AddrU.img_lo <= a < AddrU.img_hi -> outside W4 a).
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
      { (* the stack at the exit: [lo, sp - 320) the hook's, [sp - 320, sp) the entry's through rpres *)
        assert (ST1 : stk psegs m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
        assert (ST3h : stk psegs m3 (bv_unsigned sp - 320) (bv_unsigned sp)).
        { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
          destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
          assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) a) by (left; lia).
          assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
          destruct (RP3' a ltac:(lia) CLa NXa) as (E3 & W3).
          split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
        apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
        exact (stk_merge psegs m3 lo (bv_unsigned sp - 320) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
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
        { eapply ZiInflProofU.infl_rpres_R; try eassumption; try lia; congruence. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
        eapply rpres_of_munch'; [exact MU4'| exact WM4|].
        intros a Ha HC HX. unfold W4. cbn [outside].
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hx. apply HX. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| lia]. }
        repeat split; lia. }
      (* ---- THE P PREDICATE: infl_D_P at J6U's exit state ---- *)
      rewrite <- EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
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
      split; [exact CR4|]. split; [unfold ZIface.zlength, Prelim.zlength in *; lia|].
      split; [intros NE; exfalso; exact (NE eq_refl)| exact FB].
    Qed.
  End Case.

  (** THE D CASE at hp = 0: inflate_stmtU's premises (hp := 0; the output's apartness without the header record and
      the hooks' cells, which the case does not read), and the named rest *)
  Lemma infl_D_hp0 :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (sz : Z),
      (* J6U's model statements, as ICall6 takes them (askwb for the run to the zalloc call), and the hook's denial *)
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookRawU.zalloc_hook_denied ->
      (* inflate_stmtU's premises at hp = 0 *)
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      InflateCarDef.CAR ist -> ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB *)
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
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
      ZiInflProofU.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk sz
           FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD
           PRE SR HAT CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR OAB FLR ODJ E0
           LXi ASKi AEB.
    (* fit 7: the input ends below ab <= 2^47 *)
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    (* the twin and its witnesses *)
    unfold ZiRepU.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    (* the head: the twin's is ist's (SEQ), so head_at at 0 makes the witness 0 *)
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    assert (Eh : h = 0).
    { pose proof SAt as (_ & GA & _). unfold ZRepU.gzh_addr in GA. unfold head_at in HAT. rewrite EHD in GA.
      revert GA HAT. destruct (is_head ist =? 0); intros GA HAT; [exact GA|].
      destruct GA as (_ & GA1 & GA2). rewrite HAT in GA1. injection GA1 as E1. lia. }
    subst h.
    (* the msg cell in J6U's form (FP1) *)
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgU.zmsgU_msg6 (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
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
    destruct (ZiInflProofU.infl_L1 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist sT S W junk PRE SQ SAt CUR OUT
                FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI)
      as (_ & LW & APX).
    (* the model result's facts at the hooks' would-be grant (infl_result_ok): the denied result has the same z_stream *)
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgU.zmsgU_msg6. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRU.zmsgU_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4 | exact FB]. }
    exact (infl_D_core d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ RQ SAt OUT
             None sz ZAD CARi ZC N4G ASKi AEB (LW ASKWB None sz HASK) APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.
End ZiInflD.
