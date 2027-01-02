(*         (Part D, the inflate DU lift's W case,           ;                       ,       's YES       ): the
   window-request cases of ZiStmt2DU.inflate_stmtU on pc-inflate's srep_inf, as the twins of       's
   ZiInflProofU.infl_R_core:
   - G (granted): zliftD replays [ZA b req], one malloc event between ICall6.inflate_fl_W's run (to the zalloc hook
     call) and ICall6B.inflate_fl_inb's (from the hook's return to ra); the grant's block joins the blocks at the exit;
   - D (denied): [ZD tick], the hook's denial, then ICallN6.inflate_fl_denied (Z_MEM_ERROR):       's file, on this one.
   J6U's run to the hook comes in as a hypothesis (      's L1 supplies it), as infl_JR does for the R case. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI: the      re-point of U_RELRO_LO / U_RELRO_HI *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiInflHmWU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflProofU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_updwinU.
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
     InflateCarInflate InflateInvCall InflateIeqApi InflateIeqHarness InflateIeq16.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require ICall6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require ICall6B. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U Require ICallN6. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiInitCellU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflWU () := KReplay.lz_vm "##x8I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf$5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!uU>Z01C89OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees5Frame9frame_modK!uO;4list02!uo<4prod!wG/!sF81C!x2@7Z_to_bv!uz<3sub!siA;bv_unsigned!vM@!xWH1C:!vrU4D17b3J6U7FlGen6u2wz!snh7iblocksK!ssg5iptrs01!w2=pow!u,W8ZlibSpec6zmodel<InflateState8is_wbits!{h82or!{g>3addC<!uqZ2DU3Tr22Sp8ZiStmtDU;ZSTRM_SIZE'!}+>t!x&\2DU=RMalloc_iface=rclient_rangeC!|:;3appC9!tCU6!t:%<!s,%B!yB$5!yI$!stW3Lib!~}%5munch!~yB1!~y=bool!#5J3!sf3!xf>eqb!zGg6ZIface7arr_len!{Bt9is_window!w5bwmono!z4_5DUImg5psegsC;!sn]2Zi8HookRawU9hook_preR!sxb9H_updwinU:U_UW_RA_ZA!~6f9!~6%2DU;zi_!t|'!}sm5RHEAP!us_3Tr27LibRepP7lbl_rel!yAW7Dsl!zC$D!#6R$d_!#8f$!#3:]8ProgDeps4bptrI8!tcYZlib2zt00!sg_4zobj00!v7_5VmRep>!uP$inj_cells!|_e:PAEF_BLOCK!sse8!ss$EXT!#33Z4Step8rw!uTe:!{N&Rep6RERRNOI!#4oZCells4cell00K!skf2!uN_;!uN&Tree8rauxv_o!#;Q[3Mem7mem_inv!#8-`3st!tT\8RunConst4ATOP!#ADn:ZI_STACK_U!#Bz8eq!#=:=6modulo!zDj4RATP!vA[2FP4frm0!#6Xe9d_sched32!ssi!#9D$n!#;3o9ZI2_TICKS!w},5Lists7ListDef6Forall0!v0g5d_cfg!so_7Arm!sw$ids!}E^!{o+7ATOP_lo!#?|a<ZiInfl!s_$U9infl_fm_RC4!{W&9micromega9SatDivModCZ_mod_nonneg!s,&!|0<>pow_pos!sN&!|r84True!|t>:pow!t6C7div_modC!#Va7not!#H6<mul!sC=di!#TE<=mod!uR$bound!sMAneg!sM25!vu$8PreOmega1Z;div_0_r_ext!sL>mod!sL'I!wm5:ZM!s1';!tV%!xJ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!#M\;3nat!sEC1!u2N!sR76VarMap1t03!sD@!sbA2I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'0C!su;5eKind!#Pd<uni!t\?4kind!u`8!t|34K!t|L!su77EnvRing5PExpr!yjF3Op2!wg8!sp27!sIE1K!v=A!sF=!#cO&2!t3E3!wi<8B!v7&!sH6!zv-CZ!sT$Checker_soun!#bg2!#?j+!uI>bool01!t:A=!t:0C!{0<4find!y3F5!sJF3!xaI5!#f?V7StoreOk9mem_grows!#;On<infl_image_R!#>}e:s!#A;+!xO76eq_indI!t8e6dstate00C=!v,`8!v,%WU7!s/&4Case?!u>,_self!w:o;!w:$heap_R!{l83and01!v^88!v^%_r!#E9e5HookU<HOOK!#J7&!tB85proj1!#M%`9stk_split!#3uD!#756!#;K:!}0E!#=-%4!tF>3Pol!#3}-!#mc53!~dF7!~dI!#99E!#3zF6!#E775False!#J$X3Lib6M!|k$<!#pp&_!wx9!w%85!sOK7".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(*           speed (     step 1): lia without the div/mod cleanup pass *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.CatSim.

(** the call at updatewindow + 0x6c: `jalr a3`, strm->zalloc = dsl.c's hook, ra := updatewindow + 0x70 *)
Lemma zw_jalr : forall (Q : machine_state -> Prop) (m : mem) F fc
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 AddrU.f_fa_zalloc_hook)
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 AddrU.f_fa_zalloc_hook) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 AddrU.f_fa_zalloc_hook)
                       x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) fc None m (seg_rom psegs)).
Proof.
  intros Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 K.
  unfold H_updwinU.U_UW_RA_ZA in K. zstep. try rewrite ret_pc_even by (cbn; lia). exact K.
Qed.

(** a client address of a list stays one for a longer list and a lower stack pointer *)
Lemma rcl_widen : forall (LB1 LB2 : list block) SP SP' a, rclient_addr LB1 SP a -> (forall b, In b LB1 -> In b LB2) -> SP' <= SP ->
  rclient_addr LB2 SP' a.
Proof.
  intros LB1 LB2 SP SP' a [H|[H|(b & Hb & H1)]] HI HS; [left; lia| right; left; exact H| right; right; exists b; split; [apply HI; exact Hb| exact H1]].
Qed.

Local Ltac inl := cbn [In]; repeat (first [ left; reflexivity | right ]).

Lemma rcr_widen : forall (LB1 LB2 : list block) SP A n, rclient_range LB1 SP A n -> (forall b, In b LB1 -> In b LB2) ->
  rclient_range LB2 SP A n.
Proof.
  intros LB1 LB2 SP A n [H|[H|(b & Hb & H1)]] HI; [left; exact H| right; left; exact H| right; right; exists b; split; [apply HI; exact Hb| exact H1]].
Qed.

(** *** the exit's model facts on the granted path *)
(** the ask does not read the answer *)
Lemma inf_leave_p_ask : forall a a' flush w,
  snd (HarnessFacts.inf_leave_p a flush w) = snd (HarnessFacts.inf_leave_p a' flush w).
Proof.
  intros a a' flush w. unfold HarnessFacts.inf_leave_p. cbv zeta.
  destruct (HarnessFacts.leave_need _ _ _ _); [| reflexivity].
  destruct (is_window_blk (w_s (RESTORE w))); reflexivity.
Qed.

Lemma inflate_p_ask : forall iv a a' s zc flush,
  snd (HarnessFacts.inflate_p iv a s zc flush) = snd (HarnessFacts.inflate_p iv a' s zc flush).
Proof.
  intros iv a a' s zc flush. destruct (Inflate.inflateStateCheck s) eqn:Hc.
  { unfold HarnessFacts.inflate_p. rewrite Hc. reflexivity. }
  rewrite (InflateHmBridge.inflate_p_went iv a s zc flush Hc), (InflateHmBridge.inflate_p_went iv a' s zc flush Hc).
  destruct (InflateArms.inf_loop iv flush (InflateHmBridge.went s zc)) as [stop w].
  destruct stop as [|rc]; cbv beta iota; [apply inf_leave_p_ask| reflexivity].
Qed.

(** a granted ask: the exit state's window is the answer's block, its length the ask, the struct's block the entry's *)
Lemma inflate_p_ask_ibw : forall iv b g s zc flush sz, snd (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush) = Some sz ->
  is_self_blk (fst (fst (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush))) = is_self_blk s
  /\ is_window_blk (fst (fst (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush))) = Some b
  /\ sz = mul32 (arr_len (is_window (fst (fst (HarnessFacts.inflate_p iv (Some (b, g)) s zc flush))))) 1.
Proof.
  intros iv b g s zc flush sz H. destruct (Inflate.inflateStateCheck s) eqn:Hc.
  { exfalso. unfold HarnessFacts.inflate_p in H. rewrite Hc in H. cbn in H. discriminate H. }
  rewrite (InflateHmBridge.inflate_p_went iv (Some (b, g)) s zc flush Hc) in H |- *.
  pose proof (ZiInflHmU.inf_loop_ibw iv flush (InflateHmBridge.went s zc)) as K. rewrite ZiInflHmU.ibw_went in K.
  revert H K. destruct (InflateArms.inf_loop iv flush (InflateHmBridge.went s zc)) as [stop w]. cbn [snd]. intros H K.
  destruct stop as [|rc]; cbv beta iota in H |- *; [| cbn [snd] in H; discriminate H].
  unfold HarnessFacts.inf_leave_p in H |- *. cbv zeta in H |- *.
  destruct (HarnessFacts.leave_need _ _ _ _); [| cbv beta iota in H; cbn [snd] in H; discriminate H].
  destruct (is_window_blk (w_s (RESTORE w))) eqn:EW; cbv beta iota in H |- *; [cbn [snd] in H; discriminate H|].
  cbn [snd] in H. injection H as <-. cbn [fst].
  match goal with |- context [HarnessFacts.leave_tail ?fl ?s1 ?c ?r] => pose proof (ZiInflHmU.ibw_leave_tail fl s1 c r) as E1 end.
  match goal with |- context [HarnessFacts.uw_core ?s1 ?src ?e ?cp] => pose proof (ZiInflHmU.ibw_uw_core s1 src e cp) as E2 end.
  rewrite E2 in E1. pose proof (ZiInflHmU.ibw_restore w) as E3. rewrite K in E3.
  unfold ZiInflHmU.ibw in E1, E3. injection E1 as F1 F2 F3. injection E3 as G1 _ _.
  rewrite F1, F2, F3. unfold ZiInflHmU.ibw in K. injection K as K1 _ _.
  split; [exact K1| split; reflexivity].
Qed.

(** a zero head id: the scalars at `iset_head s 0` are the state's own *)
Lemma iset_head0 : forall s, is_head s = 0 -> iset_head s 0 = s.
Proof. intros [] H; cbn in H |- *; subst; reflexivity. Qed.

(** an id the block map finds is in its table *)
Lemma bmap_key : forall bl LBL b blk, bmap bl LBL b = Some blk -> In b (map fst bl).
Proof.
  induction bl as [|[b' pn] bl IH]; intros [|blk0 LBL] b blk H; cbn in H; try discriminate H.
  destruct (b' =? b)%N eqn:E; [apply N.eqb_eq in E; subst b'; left; reflexivity| right; eapply IH; exact H].
Qed.

(** isk_inv of a state with a fresh window at [W] (the carrier gives the window's size and cursor facts) *)
Lemma isk_inv_new : forall s S W, InflateCarDef.CAR s ->
  S mod 8 = 0 -> (0 < S /\ (S + ZiRepU.IS_SIZE <= AddrU.img_lo \/ AddrU.img_hi <= S)) -> S + ZiRepU.IS_SIZE <= 2^47 ->
  is_window_blk s <> None -> W <> 0 -> (0 < W /\ (W + arr_len (is_window s) <= AddrU.img_lo \/ AddrU.img_hi <= W)) ->
  W + arr_len (is_window s) <= 2^47 -> ZiRepU.isk_inv s S W.
Proof.
  intros s S W (((SR & _ & WN) & SI & _) & _) V1 V2 V3 NB HW P1 P2.
  unfold InflateInv.SRNGq in SR. unfold InflateInv.sinv in SI. cbv zeta in SI.
  ZiInflCarU.hsimpl_in SR. ZiInflCarU.hsimpl_in WN. ZiInflCarU.hsimpl_in SI.
  destruct SR as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A34 & _).
  destruct SI as (S1 & S2 & _).
  unfold ZiRepU.isk_inv.
  destruct (is_window_blk s) as [b|] eqn:EB; [| exfalso; apply NB; reflexivity].
  destruct WN as (WL & WS).
  split; [exact V1|]. split; [exact V2|]. split; [exact V3|].
  split; [split; intros H; [exfalso; exact (HW H)| discriminate H]|].
  split; [intros _; split; [lia|]; split; [exact WL|]; split; [exact P1| exact P2]|].
  split; [destruct WS as [WS|WS]; [left; exact WS| right; split; [exact HW| rewrite WL; exact WS]]|].
  split; [intros _; lia| exact A34].
Qed.

(** *** memory at the exit, from a range that is writable there (off the image: writable = defined) *)
Lemma wview_off : forall (M : mem) y, 0 <= y < 2 ^ 64 -> (y + 1 <= AddrU.img_lo \/ AddrU.img_hi <= y) ->
  wview psegs M (wa y) = M (wa y).
Proof. intros M y Hy Ho. apply ref_wview_overlay. rewrite wa_unsigned by lia. exact Ho. Qed.

Lemma stk_wr : forall (M : mem) a n, stk psegs M a (a + n) -> 0 <= n -> wr_at psegs M a n.
Proof. intros M a n (K0 & K1 & K) Hn. split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (K (a + i) ltac:(lia))). Qed.

(** the z_stream at the exit: J6U's izs_cells and data_type cell, the struct's 112 bytes writable and defined *)
Lemma zsrep_of_stk : forall za zf (m' : mem) pv S z' inp ai outp ao,
  stk psegs m' pv (pv + 112) -> 0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 ->
  izs_cells FL_MSGA m' pv inp ai outp ao z' S za zf -> MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type z') ->
  ZRepU.zmsgU (zs_msg z') = Some (FL_MSGA (zs_msg z')) ->
  0 <= zs_total_in z' < 2^64 -> 0 <= zs_total_out z' < 2^64 -> 0 <= zs_adler z' < 2^64 -> -2^31 <= zs_data_type z' < 2^31 ->
  ZRepU.zsrep_hz za zf m' pv S z' /\ zi_cursors m' pv inp ai outp ao.
Proof.
  intros za zf m' pv S z' inp ai outp ao SK P0 P8 PB IZ DT MSG R1 R2 R3 R4.
  pose proof SK as (K0 & K1 & K).
  assert (WR : forall o n, 0 <= o -> o + n <= 112 -> 0 <= n -> wr_at psegs m' (pv + o) n).
  { intros o n H1 H2 H3. split; [lia|]. split; [lia|]. intros i Hi. exact (proj1 (K (pv + o + i) ltac:(lia))). }
  assert (HC8 : forall o v, 0 <= o -> o + 8 <= 112 -> MemRel.cell Segs6u.s6u_segs m' (pv + o) 8 v ->
                  rw_cells psegs m' (pv + o) [C8 (Z_to_bv 64 v)]).
  { intros o v H1 H2 C. pose proof (WR o 8 H1 H2 ltac:(lia)) as W.
    split; [| exact W]. apply CellBridge.cell_ro_cells_C8; [exact C| lia| lia]. }
  assert (HC4 : forall o v, 0 <= o -> o + 4 <= 112 -> MemRel.cell Segs6u.s6u_segs m' (pv + o) 4 v ->
                  rw_cells psegs m' (pv + o) [C4 (Z_to_bv 64 v)]).
  { intros o v H1 H2 C. pose proof (WR o 4 H1 H2 ltac:(lia)) as W.
    split; [| exact W]. apply CellBridge.cell_ro_cells_C4; [exact C| lia| lia]. }
  unfold izs_cells, ExSmallIface.cell8, ExSmallIface.cell4 in IZ.
  destruct IZ as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96).
  rewrite <- (Z.add_0_r pv) in Z0.
  (* the reserved word: some bytes, writable *)
  assert (RS : exists rs : word, rw_cells psegs m' (pv + 104) [C8 rs]).
  { destruct (stk_split psegs m' pv (pv + 104) (pv + 112) SK ltac:(lia)) as [_ SKr].
    replace (pv + 112) with (pv + 104 + 8) in SKr by lia.
    destruct (stk_carve psegs m' (pv + 104) (pv + 104 + 8) 8 SKr ltac:(lia)) as (_ & junk & JK).
    replace (pv + 104 + 8 - Z.of_nat 8) with (pv + 104) in JK by lia.
    pose proof JK as [[WF _] _]. cbn in WF. destruct WF as [LJ _].
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Step.rw_cells_read psegs m' (pv + 104) [CB 8 junk] 0 (CB 8 junk) JK eq_refl)
      as RJ.
    rewrite Z.add_0_r in RJ. cbn [cbytes csize] in RJ.
    exists (Z_to_bv 64 (bytes_le_to_Z junk)). split; [| exact (WR 104 8 ltac:(lia) ltac:(lia) ltac:(lia))].
    apply CellBridge.cell_ro_cells_C8; [| lia | lia]. apply CellBridge.cell_ov.
    rewrite <- LJ, ZiInitCellU.le_roundtrip. rewrite LJ. exact RJ. }
  destruct RS as (rs & CRS).
  split; [| split; [| split; [| split]]].
  - unfold ZRepU.zsrep_hz.
    split; [apply HC8; [lia| lia| exact Z56]|]. split; [apply HC8; [lia| lia| exact Z64]|].
    split; [apply HC8; [lia| lia| exact Z72]|]. split; [apply HC8; [lia| lia| exact Z80]|].
    split; [apply HC8; [lia| lia| exact Z16]|]. split; [apply HC8; [lia| lia| exact Z40]|].
    split; [apply HC4; [lia| lia| exact DT]|]. split; [apply HC8; [lia| lia| exact Z96]|].
    split; [exists (FL_MSGA (zs_msg z')); split; [exact MSG| apply HC8; [lia| lia| exact Z48]]|].
    split.
    { exists (Z_to_bv 64 inp), (Z_to_bv 64 ai), (Z_to_bv 64 outp), (Z_to_bv 64 ao), rs.
      split; [apply HC8; [lia| lia| exact Z0]|]. split; [apply HC4; [lia| lia| exact Z8]|].
      split; [apply HC8; [lia| lia| exact Z24]|]. split; [apply HC4; [lia| lia| exact Z32]| exact CRS]. }
    split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
    split; [exact P0|]. split; [exact P8| exact PB].
  - apply HC8; [lia| lia| exact Z0].
  - apply HC4; [lia| lia| exact Z8].
  - apply HC8; [lia| lia| exact Z24].
  - apply HC4; [lia| lia| exact Z32].
Qed.

(** the output buffer at the exit: J6U's written bytes (holds) in front, some writable bytes behind *)
Lemma out_cells_of_stk : forall (m' : mem) outp out_cap (out : list Z),
  stk psegs m' outp (outp + out_cap) -> ExSmallIface.holds Segs6u.s6u_segs m' outp out ->
  0 <= Z.of_nat (length out) <= out_cap ->
  exists junk', rw_cells psegs m' outp [CB (length out) (to_bytes out);
                                        CB (Z.to_nat (out_cap - Z.of_nat (length out))) junk'].
Proof.
  intros m' outp out_cap out SK HO OL.
  destruct (stk_split psegs m' outp (outp + Z.of_nat (length out)) (outp + out_cap) SK ltac:(lia)) as [SK1 SK2].
  destruct (stk_carve psegs m' (outp + Z.of_nat (length out)) (outp + out_cap) (Z.to_nat (out_cap - Z.of_nat (length out)))
              SK2 ltac:(lia)) as (_ & junk' & JK).
  replace (outp + out_cap - Z.of_nat (Z.to_nat (out_cap - Z.of_nat (length out)))) with (outp + Z.of_nat (length out)) in JK
    by lia.
  exists junk'. apply ZiInflProofU.rw_CB_join; [| exact JK].
  pose proof SK1 as (K0 & K1 & K).
  split; [split|].
  - cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    apply CellBridge.ov_bytes_at; [lia| unfold to_bytes; rewrite length_map; lia|].
    unfold to_bytes. rewrite length_map. rewrite OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.PropExec.ov_rdn. exact HO.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [lia|]. split; [lia|].
    intros i Hi. exact (proj1 (K (outp + i) ltac:(lia))).
Qed.

Section ZiInflW.
  Context {rc : runConstT}.

  (** a client range of one list is a write the heap allows for a longer list *)
  Lemma rcw_of_range : forall (LB1 LB2 : list block) SP A n k, rclient_range LB1 SP A n -> (forall b, In b LB1 -> In b LB2) ->
    0 <= k <= n -> ATOP <= SP -> rclient_write_ok LB2 (A, A + k).
  Proof.
    intros LB1 LB2 SP A n k [H|[H|(b & Hb & H1 & H2)]] HI Hk AT; unfold rclient_write_ok; cbn [fst snd].
    - left. lia.
    - right; left. destruct H as (H1 & H2 & H3 & _ & H5 & H6). repeat split; lia.
    - right; right. exists b. split; [apply HI; exact Hb| lia].
  Qed.

  (** a range writable at entry, off the image, kept by both J6U runs (wmono) and by the hook (its rpres, the range
      a client one outside X), is writable and defined at the exit *)
  Lemma stk_chain : forall (LB' : list block) SP (X : Z -> Prop) (m0 m1 m3 m4 : mem) a n,
    wr_at psegs m0 a n -> (a + n <= AddrU.img_lo \/ AddrU.img_hi <= a) -> wmono psegs m0 m1 -> rpres LB' SP X m1 m3 ->
    wmono psegs m3 m4 -> (forall y, a <= y < a + n -> rclient_addr LB' SP y /\ ~ X y) -> stk psegs m4 a (a + n).
  Proof.
    intros LB' SP X m0 m1 m3 m4 a n (W0 & W1 & W) HO WM1 RP WM4 CL.
    split; [lia|]. split; [lia|]. intros y Hy.
    assert (Hy' : 0 <= y < 2 ^ 64) by lia.
    assert (Ho : y + 1 <= AddrU.img_lo \/ AddrU.img_hi <= y) by lia.
    pose proof (W (y - a) ltac:(lia)) as Wy. replace (a + (y - a)) with y in Wy by lia.
    pose proof (WM1 _ Wy) as Wy1. destruct (CL y Hy) as [CLy NXy]. destruct (RP y Hy' CLy NXy) as (E3 & W3).
    pose proof (WM4 _ (W3 Wy1)) as Wy4. split; [exact Wy4|].
    rewrite (wview_off m4 y Hy' Ho) in Wy4. unfold mrd. destruct (m4 (wa y)) as [bb|]; [exists bb; reflexivity| contradiction].
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).
    Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).   (* sT: the twin's state (srep_inf's SEQ witness) *)
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].

    Definition wR0 : bvmap 5 word := mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6.

    (** J6U's run of the twin up to the zalloc call: ICall6.inflate_fl_W's conclusion at s := sT, regs := wR0,
        q := IP pv S W, zc := mkZCall inb out_cap z, fa / ff := dsl.c's hooks *)
    Definition infl_JW (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m1
             ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)))
        /\ W = 0
        /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs))
        /\ getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
        /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
        /\ getr regs' 3 = gp /\ getr regs' 4 = tp
        /\ ICall6.TWF wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
             AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m1.

    (** the goal's model step: the hooked run asks once, the schedule grants; zliftD replays one malloc *)
    Lemma infl_G_model : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      exists x items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
        /\ InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
             (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
           = Prog.MRet (x, ZiInflHmWU.hk_after req_fa items 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
        /\ InflateHmBridge.brel (fst x)
             (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z) flush))
        /\ InflateHmBridge.htie (fst x)   (* F1 *)
             (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z) flush)).
    Proof.
      intros ans sz CARi ZC N4 ASK AEB.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      exact (ZiInflHmWU.hm_ask_grant req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
               (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB).
    Qed.

    (** J6U's run to the call site, then the call: the hook's entry with ra = updatewindow + 0x70 *)
    Lemma infl_W_tohook : forall (Q : machine_state -> Prop) (regs' : bvmap 5 word) (m1 : mem),
      OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                      (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs)) ->
      getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         regs' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 (Z_to_bv 64 AddrU.f_fa_zalloc_hook)
                     x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         evt psegs Q (MS (mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
                              (Z_to_bv 64 AddrU.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                              x29 x30 x31)
                        FR (Z_to_bv 64 AddrU.f_fa_zalloc_hook) fc None m1 (seg_rom psegs))) ->
      evt psegs Q (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).
    Proof.
      intros Q regs' m1 MS1 E13 K.
      eapply evt_cut; [| intros ms' H'; exact H'].
      eapply (evt_of_msteps_mkR psegs (fun ms => evt psegs Q ms) wR0 FR _ _ fc m m1 (seg_rom psegs) regs');
        [unfold wR0; apply rfull_mkR| exact MS1|].
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      subst regs'. assert (E : x13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook) by exact E13. subst x13.
      apply zw_jalr. exact (K x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28
                             x29 x30 x31 eq_refl).
    Qed.

    Lemma sd_alloc_n_self : forall dd : DS, sd_alloc_n dd (d_alloc_n dd) = dd.
    Proof. intros []. reflexivity. Qed.

    (** the hook's PRE at the call:       's R-exit transport (infl_fm_R, infl_heap_R, infl_image_R) at J6U's memory there *)
    Lemma infl_W_hookpre : forall (m1 : mem) (nout : Z),
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Frame.frame_mod m m1
        ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> outp + out_cap <= ab ->
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1 /\ wmono psegs m m1
      /\ hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) tp fc lo ab.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflWU ()) [] "#&7Dp%1p%2p%3p%4p%5p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;g003;S1<g003VS1=g0042S1>f0O2S1?Q1=f0p,7out_capO2O2g004Pp,1mf2g005TS1@g0064S1AQ1:Q1;O2S1Bg006TS1C!s9%g0074S1DQ19g007ZS1Eg0087S1FQ19p,2spO2S1Gg008aS1H!ug29?S1I!s4$I!s%$!us&JO1S1K!uL%!s$%S1LO2S1MO2Q1LO4Q1@Q1BQ!tT'Q!tO$p,2pvO2Q!t40!sl&S1NO1S1O!sa<4outpO2f1O4g009dg00:lg00<!s}%p,1Sp,1WO3g00=FS1P!t5'!u%&Qg00=cS1Rp,2sTO1O2S1SO2O1O3!s$%g00?=S1TQ!wQ$?WS1U!t$$g00@4S1VO2S1W!u21!s%88!t>%X!v<1Y!s/'ZO2Q1=!snF!s%%N!s\%[!st/!s~/\!vs&!y4$ALS1]Q1>!s:&g00AhS1^p,2LBQ1G!s=$Q1VO4!tP$Wp,2abO2Q1<Q!s]&!w'&S1_Q!v#$Q1U!s;&!zH/S1`Q!u>+\!s\+O2S1aO2S1bQ1^g00C@S1cg00C]!tO$p,3LBLO3S1d!tZ$!s}3!tc%`!tc&f2Q1b!th$_Q1aQ!|5$DkS1eQ1cQ1A!y/$!{V$f!yF$f!yF$;!s%$MQ1GO4S1g!s@2!uu&!xD%Q1OO2O4S1h!sL4!tg$!up,f;O2!zT&!sL/1S!sI$1S!x91IQ!wr02!zl$EoS1iQ1fO1S1jO3S1k!z1+FOS1lg00FoS1m!sI$g00GOp,1WQ1>O2Q1j!tI5W!tI%Wg00Gl!~C%I?!{>+!t}%jO3n010!s#$2!#57$nO3p,1mf<O3!vo%JZS1og00K^S1p!sA'g00LfS1qp,2rcp,1dp,2stQ1df<p,4errvQ!#3U&N8S1rO2S1s!s9%Q1EQ1G!{B:!#3M$!}D&tO1S1u!{11vO2S1wO2S1xp,2tpp,2fcp,2lo!y&%<O2O2f0!y$%p,3PREg00OL!tw1!z&-p,1m!u%&p,2rap,2sp!t%8=!v-%PeS1y!su&!uj%p,1mO4S1z!sG%R5g00SEg00TQS1{g00UZS1|g00V[S1}p,1dO4S1~!{R&2S20!s_%W^S21Q1|Q1}Q1pg00XoS22g00Z<S2!w\$!sb$7S24!sW%[GS25Q!w\%g00\MS26Q1@g00][S27g00^`!uR&O1Q1iQ27O1O3S28O4S29!sk%_eS2:!v='m!ua%3S2;!sD%a6S2<!t1&O2S2!u{&b:S2>!s=&!vA$!|]%2?!}D$=g00c<S2@!s}$O1!sH$O2S2A!sE%!|n%log00dBO2Q1GO2S2B!sC'G!~=&S2C!s9%!s6$Q1PQ1Q!yN$I!s%'tO1S2D!y0$2EO1S2FO2S2!st$H!tw%eYS2I!{d%f3S2J!z9'6O1S2KO2S2LQ1>O3S2MQ1<Q2IQ1:!xl$!z~+fSO2O3S2N!sF';Q2JQ!#;`&raO2S2OQ1QO2S2P!sr&Q!tK%g_S2R!y]$O1!u@$!uV%>g00h_Q1{!xZ%!y#&2SO2Q1]Q2S!u`-7O1S2TO2S2UO2O2S2V!sk/il!sk4WO2S2X!#7T&UQ2Wg00k9O2!v]4J!vU%YO1S2ZO2S2[O2S2\!u0%lP!#6#&<Q1?Q1]f0!sa$X!#3B$i201bpB0120g00m1!tU2O3S2]g00n:Q1~Q!tb%^O2S2_O2S2`O2S2!vU$!xR$cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2!zG$nO2S2!yk$p!ts$!#8B$!#87'!#7~'!#7aD@!#5b$!#6m%Q!#5X'AO3!t$$o!{N&!s7%!#5I5A!#5I'sQ!#4EBzQ!t~%20Q2o!u/bD!u/:E!u/3E!u/:E!u/M!t~+24Q2n!u/bH!u/:I!u/3I!u/:I!u/N!t~'29Q2m!u/bL!u/:M!u/3M!u/:M!u/N!t~'2;Q2l!u/bP!u/:Q!u/3Q!u/:Q!u/N!t~'2=Q2k!u/bT!u/:U!u/3U!u/:U!u/N!t~'2?Q2j!u/bX!u/:Y!u/3Y!u/:Y!u/N!t~'2AQ2i!u/b\!u/:]!u/3]!u/:]!u/N!t~'2BQ2h!u/b`!u/:a!u/3a!u/:a!u/N!t~'2CQ2g!u/bd!u/:e!u/3e!u/:e!u/N!t~'2HQ2f!u/bh!u/:i!u/3i!u/:i!u/N!t~'2MQ2e!u/bl!u/:m!u/3m!u/:m!u/N!t~'2NQ2d!u/bp!u/:q!u/3q!u/:q!u/N!t~'2QQ2c!u/bt!u/:u!u/3u!u/:u!u/N!t~'!#HK+2b!u6bx!u6:y!u63y!u6:y!u6N!u,22VQ2a!u6b|!u6:}!u63}!u6:}!u6N!t~'2XQ2`!u/ap+01A!u29p+01B!u52!s:+!u85!sA$!u;N!u2'2\Q2_!u;eE!u;=F!u;6F!u;=F!u;N!u2'2]Q2^!u;eI!u;=J!u;6J!u;=J!u;N]Q2^g00oE!sp$O1!#dIN!s%DI!s%:!sA>!s%$2YO1!s$wS2qQ!#Y/'O2g010N!v`1!#]S/2HA!w4$!#]Q?!#is%!x5%!w>%p,1zp,2sT!#j2&!#^j$p,3SAtp+01Np+01Mp+01K!xh$g011dS2rQ1GQ!#Y/$s!#W-$Q1G!#fd%>!s?&t!s4'LO2S2u!#o8$!s+%S2vg012US2wQ1QQ!#X%$x!#h$$!#Y:%y!sd'T!#X^$1>Q2UO2!sl1z!tJ'!sY${g013=S2|g013YS2}!t&%f1O3pB0000i212HapB0121S2~Q2{Q2|!t6'!t'/121S30Q!tl&FO2S31Q!ta,F!ta,G!ta232!s|&!tL&F!tL,!tF&33!tF1G!tF34!tF&!#n=-35!tM,!s>-!vP'S!tT36!tT0!sX+!t[57!t[0!so0!sF$8!t['HQ18O1S39O2S3:!t\,39!tU,PQ1Q!s7$S3;!t`3<!t`039!tY5=!tY0!sh0!sF$>!wV'ZO2S3?!wV-Z!wV,[!tF3@!wV1Z!tF5A!wV1[!tF3BQ2rQ!#`j&3C!sN'OO!xY$!s4&PO2S3D!tI1Eg014=S3F!sd,Gg014^S3H!#ay%1Q!#aa$3IO1!#b4&OQ1Ug0157S3JQ1Qg015TS3K!sk,LO2!t?$O3!t8'Mg0161S3N!sK,O!v>$<Q3DQ1]Q2P!s=$!uQ'S3Pg016XS3Q!sX,R!vb$Q!#ma%!#ap$Q!t7$Q1=!sh$>!sh/Sg017?S3T!sh,UQ3I!u<&3!#d~$!sS'Vg017eS3W!sS,X!sS,2PQ2O!sS,Y!sd$!s=$1;Q3F!#3r'3ZQ!vX+2K!vX&[O1S3\!vn'GQ1UQ3JQ2KQ3K!s_,]O2Q2L!vQ/^Q3N!sF,_!yV'!s4$!#>/$u!vW$L!s:$!um,aQ3Q!s^,b!sJ$!tY$2S3!#GD$!s7$2L!vU&L!vU2dQ3T!sf,eQ3[!vP']!vP0fQ3W!sN,g!sN,2LQ1G!sN,h!s_$!s=%;!s%'@g018KS3ig0197S3jg019cS3kQ1;g01:LS3!#rj$1;5S3mQ3mg01;TS3nO1O1S3oO2S3pQ!sV$Q!sQ$Q3mQ!sD$2S3q!s9'nO2S3rO3S3sO3S3tg01<3S3uO2Q1iQ3iO1O3Q1m!s0$g01<_S3v!tE%==S3wQ1;O1f1Q!s;+[S3xQ1;f2O2S3yf2Q!sJ&O4O4g01>9S3z!s7$g01>WS3{g01?;S3|!s;'?fS3}g01@ES3~Q3~g01@eS40g01AES41Q!sQ&Q3}Q!sG$Q!sB%iS42!tR%BTS43!vb$tO2S44g01C7S45g01C^S46!sL%DAS47!sL$QO2S48Q11Q2EO1O3S49!tz$DdS4:O7g01EDS4;Q3~O1Q3{!tO7Q!tf9Q!ta'EfS4<Q1;Q!tg&3O2S4=Q!tO&OO2O3S4>Q45Q44O4Q4:O7Q!t@'!t%?Q!s[&6!s2$8Q19O3S4?!si&O8O8g01FI!sg+40O2S4@g01Fkf0f2g01G]S4AQ1lg01H7S4BO2!zc$!s6$Wf0f2O2Q4BO3dg01I!#E$$>f1O3O4S4Ci224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6!{^'=f1Q2!#?n&Uf1!v=$!tT$!s7%2!s7$Q!#:<2pB1125!s+$6f0!#Ab+fmp+01bO4i277__arith!t[$7i282r0!s2$8i292q!s2%9i2:2H8!s2$:i2;2H7!s2$;i2<2H6!s2$<i2=2H5!s2$=i2>2H4!s2$>i2?1r!s1$?i2@1q!s1$@i2A2H3!s2$Ai2B2H2!s2$Bi2C2H1!s2$Ci2D2H!tP%Di2E1H!s1$Ei2F7__sat1!tT%Fi2G!s7&!tq%Gi2H!s7&9!s7$Hi2I!s7%2!su%Ii2J!s7&!t:%Ji2K!s7&!tW%Ki2L!s7&!tt%Li2M!s7&!uO%Mi2N!s7&!ul%Ni2O!s7&!v1%Oi2P!s7&!tx%Pi2Q!s7&!tx%Qp+01@Q2sQ2vQ2xQ2zQ2~Q30Q31Q32Q33Q34Q35Q36Q37Q38Q3?Q3@Q3AQ3BQ3CQ3EQ3GQ3MQ3OQ3PQ3RQ3SQ3UQ3VQ3XQ!#9h2ZQ3^Q3_Q3aQ3bQ3dQ3eQ3fQ3gQ!#6m0p-0!z5$!#5B$!#5@&Q!#4s$1O2S4DQ!#4`%!~Z:g01IbS4E!~vT!~]'>O2S4F!}~$=!}p&S4Gg01JFS4H!sf7f3O6!#3$-GO8Q4@Q4C!w/$!xC%!x8%4!|y'R4__p!}/%R!uj'<Q1?f1!#Ii&f1!#Al/!|Z%Rf0Q1=p+01f!$21-!s7%+01eO!t6%!xb%!xW%!zF%:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!u8%D!s+$E!s+$F!s+$G!s+$!{{%I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!y~O:Q3<Q3=Q3>!z2~!z26!#>&+Q3iQ3j!#=C3oO1S4IO2S4JQ3tO3Q!#=-8!#<l$!s+'!#=&%2!{&&4O2S4KO4f!{;'3O2S4LO4!{=B!zyB!#:f$!#Sa$!$1[$4MO2S4N!{-$9!{-+OQ!#<$]Q!#;{%=!t>'!t;&2S4PO3!t8$N!#;u2!t5;!}V:!|n96O6!uvK!t^&Q!t\$P!un+R!#=XK!uY+QO3g01JjS4SQ!#=Z/!~<C!#</$i2S4__x3!s4$Si2T4__x!sH%T!~V1!s%+=f3!#<Z/f3O2f4O2Q1<f6!sE$f4O2!#NX%U!s4%!#<h6!#<n1!s+$S!s+$T!#3L,Q1>p+01hO2!#=5%!#3V&!s<$!#ce&mp+01_p+01gO!#3V$!#3b~!#3bW!s+$P!s+$QON!#_rdM!#_r<N!#_r5N!y>$KQS4T!s9,2!wn%!tYcN!tY=O!tY6OO3Q!tT,O!tRiO!tR=P!tR6P!#by<P!#byL!u%aP!u%=Q!u%6R!vU0R!vU+!sJ/S!sJ0S!vwgS!tt=T!tt6T!vw=T!vwN!sy/U!uK0VO2g01LW!#dCp!#3\'!#dMIW!tY$f5f1!tp$!vG$!w]$p+01Op!y]$!}[$QQ1<Q!$Bu,Q22Q23!si$g01N0!$;A/Q2WO5S4UO7!s\$5Q1!wI$WQ26Q28O4!s<$!$BK%!tS$!vS$!wK$!$BD$+01WO2Q!$B:$!sH&!$B;%!~K%!y$%!t^8XQ!tG4X!tG:X!tG7X!tG/X!tG3!zGeX!zG=Y!zG6Y!zG=!$0%N!vH7Z!vH5[!vH:[!vH7[!vH/[!vH7!s~+\!s~:\!s~7\!s~/\!s~1!wFe\!wF=]!wF6]!wF=!$2@N!v#'^!v#:_!v#7_!v#/_!v#5!sf-`!sf7`!sf/`!sf/!vee`!ve=a!ve6a!ve=!$3vN!ug,b!ug7c!ug/c!ug3!sM+d!sM/d!sM,!v4ed!v4=e!v46e!v4=!$4{N!uN'f!uN/g!uN,g01O>g01OZ!#7M'O3S4VQ4UQ4V!~{9if0O7i2U1dpB012Uf=p,1dg01Pfp,1dO1O6!s_9h!sE$7g01RK!#:{~!#:{Di!t]$fGfC!x}%!v3$!zy$NQ!$Wb2+01i!vG$ScS4W!xtbi!xt=j!xt6jO3S4X!xw;j!xwFS4YO2fHQ4WQ4XQ4YfDg01T>S4Z!tt$w!s+$<!uk7kO4S4[Q!#<;:k!x;%S4\Q!#7u-k!#4t&S4]!#471k!}N&S4^!}&0kO2S4!$'K$!z`'k!u9$f0!#5c%!$Xd31T\O2S4`f0!#4_%=!#cc%!~,&H!s+$!$W1%f0Q2KO2Q1>!~r&!$WO5Q1sO2S4aQ1Q!sP/!$WB-!$VX$!$V90Q1H!#RI%Q2[O2S4bQ2]O2S4cO2S4dO2S4eO2S4f!#@&&!s$5i2V1z!|W$VQ!w[&r!w[&!wD%!w#%!vl%!vX%!vK8Q1w!vL24`Q1wO2S4!$B]$=Q1w!vB&S4!$By$!vE0Q1w!#qI$4i!#t-$4!$GX$!vL0f0!v@-!uM?!uH'W!yq7j!tx&!yn7j!yn'!$K/$!yn'j!yn,!$MQ$!yn,j!yn+!$Ot$!yn'jO2S4n!vI0j!vI,S4o!vL,!vA%!v4/!us7!w`$!ut'S4p!uw$S4qO2S4rO2S4!yZ$tO2S4uO2S4vO2S4!wH$xO2S4yO2S4zO2S4{O2f0!}I$kQ4{f1!s1$lQ4zf;!s1$mQ4yf7!s1$nQ4xf3!s1$oQ4wg01V2Q4o!uI-!}{$!#7q$VM!u^3Q1Gf2!#h'~!#h'V!s%'!#h'2!#`7$yf1!#ut+S4|!#_w`!#\5'!#g{$HQ1YO1S4}O2S4~!#^k%Q!#]5&50!#]3+!#i/V=Q45g01WUS51!s7$Q!tF'vO2S52O3S53!#`$'!sq?5!th1O7!#^'H!vx'=Q1Uf0Q4}O2f1O2S5!#@O$=f1Q1Ef2!t^&5O2Q1=Q55f!}i&!#s84!$h:$lop!#VP$S5!#o=$!#iN~!#iNX1!$i}%!~<%!#`I$!{~$2O2eO7O!|Q$2AQ4vfz!|\$gQ4u!|#~!|#o!{jE!zw/!{uR!$>>B4M!$<w;57O2!|Q%!{<+!zeP54!#zl'57O2Q55!zC7Q!z2~!z2a4ge!ya$hQ4t!ya~!ya~!ya6!#58D!#4E+!z3I!#5b%=Q!#5W$8!#500!#5-Pf0!#w@'Ef1Q1v!$%;$!$${;Q1Gp+01L!#w6~!#w6_4WQ2HQ4sfn!ya$jQ4r!ya'r!#Bp&!$<8%1wO2S59Q!$Dm'4iO2S5:!#n--!z?[F!t:+!$9#+w!$9#0!#DL%5;O2!tH$!$6g&Q3N!sc,`Q1<Q5:Q1]Q4i!$8n/Q3Q!sM,!$8],4i!uW%!#EL$!sU-T!sU,!$8/&5;!$8W,Q3W!sH54iQ1w!sH+5;!s:';!#zO~!#zO'!s%5@Q3ig01X8S5<Q!$9[&XdS5=!s1%YM!s-&n!#v1&5>!#{0,!s%=4IO1S5?O1S5@O1S5AO1S5BO1S5C!#7B$DO1S5E!s2%FO2O3!#|5/5EO2S5G!s:1DO2Q!tg$Q!tS+5BO2S5HO3S5I!#Qj%!u?'!tu,5FO1O2!s<&!sg+5G!tB3CO2S5JQ3q!sp&3jQ3sQ3u!#JP$S5KQ!#~175?O2S5L!s:&4J!sC'p!sp-uO2S5M!sf&!so+!s/?!sS/!#~x&!s$1!$#-8!s+%xQ1;f5O2S5Nf:!#F,+f2!sG07O2!sD/!$#T$!sm46O2S5Of:!s;0:!sa43!sa69O2f8!tM-4!sX/!$$ZD!$10;ZL!#8jU7Q1;!#3&%Pg01[0S5QQ4F!#87&6S5R!#@4I!$#+$!xB$SQ5Q!#@E$g01[WS5T!y%$P!$%1,uO1!#?n$!s8$2DO2S5UO!#?x-!$%:@!#;OWFQ4SQ5P!#;O3!#JU9G!#<FD!su-!u+^!w&K!#='$5S!#='%V!w,+Q!w$6IQ14O1S5W!w0%S5XQ4=!w$~!w$'5Q5V!$-GJ!srF!wt5G!$+t$!t%_!{\%qO2Q45!vQ'!~w$Y!#Pd'Z!t0`5UQ!|V/!$2Wf!tt$5WO2S5[Q4~O3S5\!v@$S!t3g5Y!sr$[!uv+]!suBg01\:!uCa1JO2S5^Q!$4o'!#LN$ZO2!#SuG!sU&\!x4%5^!}>+S5_!v&D!$5YO<O6Q5_!$6W\!{ME!#Hl,!$6+L=!yz0!$5t$!s$3!#HwF!$5|$!$5t$i2W4__x!s@%Wi2X4__x!sH%Xi2Y4__x7!s4$Yi2Z4__x8!s4$Zi2[4__x9!s4$[i2\5__x1!$]'$\!s+$R!#BXD3[g01\^!#D7$S5`!#DN$f7!#FR'f:O2f8!#FE-!$q?$=Q1>!$M-$]f2!#F@0!sl'Q1Ef9!#Y:%a!sw,;O2f3!sw-!#Hs$5aO2!#I%'f5!$830Q1=Q2qf8!$P+%;f<!#hJ%=Q1Uf;!#Z_$<O2Q1=f;f<O2S5b!%Oz'f;f:O2!%Oj,f;O!#xM$fC!sK,<f;!sK1<!#BM$!uc,;O2Q5b!tQ+!#H2-!s+b!$:Y<W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$Rf0Q1_f2f@f1!#\v&!$lh+!#rZ4+02Jf?f7fDfEfO!$;8$Lp+01Xp+01\p+02<p+02Cp+02IO!#Np$7i2]2r!$O$$]i2^2q!s2%^i2_3H1!{I%_i2`3H1!{\%`i2a3H1!sM%ai2b3H1!$Oy$bi2c2H!#Pf$c!s+$!$<L~!$<LWQ4WQ2NQ4qffQ4WQ4pQ4fQ4!%Tw$>O2Q4pe!sI$!#o_'4ef^!s8$VQ4dfZ!s1$XQ4cfV!sf$bQ2]!#XI~!#XI[!#XF2D!#gmi8O3Q4S!$[a,1!$u?$3S5c!#?E3!syI!#_q'3!#FG&SQ!ss+!#6uB!sb$]!#fm$1Q!#t6%!s8&1!#tM1!}N/f0Q2WfkO!sy%!#Xf~!#XfWfN!#L0$!s$?Q4ag01];S5dQ1r!$P~/!#mq3!#M+$!xr+!#<L]!#dg4I!#da0!${j12Q5W!#dp:!#dv&eO2S5f!#@8G5fQ!$L6/7!y5;!#8-'Q5e!y$%5eQ3;O2O2f!#4]$7i2d6__sat!s6%di2e!s6%!#52$e!si,1r!yk&r!si&eO2O6!#|%&xO2Q5dQ1w!$Ut~!$Utb!s%7!#Vl0!#Va/r!#VV'!#U~&!#XE&5I!#X82!#WM%@!#Y\$r!#X&'!#[5%^G!s-%_0Q!#S#%!sK$!sl'!#Wv&5H!#XD0A!#YI'4JQ3p!#W>,!#Y$$!#W]-!#WQ=4Lf6!#Ux,6!s=&5N!$m[0!#W@14K!s\8!sb&O!sC3!#Vsd!#QoK!#F%%!#Qa$XQ5S!#Q>M!#NHbS!#NHP!$ZCa=!$Z$P!u0@\Q!$d6-!vFD!#Np+!#6$\58!#5#H8!#5#1!#K;`!#K3$!#K'$Q!~Q5!#J#'1!#I-+6O2f5!#I-02qf3!#G7'6!#Hb&f4!$Zu&f4f!#|'%1Uf8!#Hu$!s7%f8f9!#H',Q1Ef7!#JI%g!#7,%g!#6B%!#Gqpf0f2f1!#GK3!#oj$f7fgp+01Fp+01Jp!%4+&Rp+01VO!#=p$!$[V~!$[VcQ1<Q59Q1]Q1w!#9y/4YeO4O4i2f3HP'!sS$fi2g9ALLOCINJ!s9%gi2h3ST'!y-$hi2i3MI!s3%if1f0O2n20!%q]$1012!s/$0!#Q#$Ei2j4AUX!sT%j!sTEk4ERR!sT%k!sTC!s+$g!sL=i2l3IM!vW%li2m2MG!sY$mi2n2WM!s2$n!taEo2MU!s2$o!sR'1!t96p3FMR!t9$pi2q2A!wX%qi2r3ID!|l%ri2s3CF!tS%s!tGEt3AN!$p'$t!sSEu3AN!s3%u!sS+1!sS;v3SCH!s3$v!sSEw3FR!vK%w!sSEx3RA!w_%x!sSEy2TP!s2$y!sREz4SP1!#4Z$z!sTE{2AB!s2${!sRE|4SP!sT&|!sTE}4LOS!u+%}!sTE~3ATL!s3$~!sSD302STpB0130!sRE12MI!sR$1!sRE23AUX!sS$2!sSE33ERR!sS$3!sSE48!#3/&!sX$4!sXE53LB!t,%5!sSE62H!w0$36!sR?2!sR$73OU!v0%7i383OP!sl$38!s`E93O!xm%39i3:4OUT!to%:i3;3OP!x,$3;i3<4PV!sO&<i3=3PV!sN%=i3>3PV!t>%>i3?3PV!tX%?i3@2F!|J$3@i3A2NO!s2$Ai3B4nout!s4$Bi3C2m!~G$3Co").
Qed.

    (** J6U's call state at the hook's return memory: the hook keeps every client cell outside hook_X (ICall6.twf_local) *)
    Lemma infl_W_twf3 : forall (regs' : bvmap 5 word) (sz : Z) (m1 m3 : mem),
      ICall6.TWF wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
        AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> stk psegs m3 lo (bv_unsigned sp - 320) ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      ICall6.TWF wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
        AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m3.
    Proof.
      intros regs' sz m1 m3 TW RP ST3 PVI PVR OPL OUTR INI INR.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _).
      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in SI, S47, ES, ENS.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR.
      assert (NX : forall a, (a < AddrU.img_lo \/ AddrU.img_hi <= a) -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
      assert (REF : forall b, In b (LB ++ LBL) -> In b (LB ++ LBL)) by (intros b Hb; exact Hb).
      apply (ICall6.twf_local wR0 regs' _ inp outp sT _ flush _ _ sz m1 m3); [| | exact TW].
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        cbn [FlGen6u.ip_p FlGen6u.ip_strm zc_avail_out zc_input].
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        rewrite <- (Z_to_bv_bv_unsigned a). change (Z_to_bv 64 (bv_unsigned a)) with (wa (bv_unsigned a)).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) (bv_unsigned a)).
        { destruct Ha as [H|[H|[H|[H|H]]]].
          - left. unfold FL_ZWD in H. lia.
          - right; right. exists blkS. split; [apply in_or_app; right; exact INS| unfold FL_ISTATE_N in H; lia].
          - eapply rcl_widen; [eapply rclient_range_addr; [exact PVR| lia]| exact LIB| lia].
          - eapply rcl_widen; [eapply rclient_range_addr; [exact OUTR| exact H]| exact REF| lia].
          - eapply rcl_widen; [eapply rclient_range_addr; [exact INR| cbn [zc_input] in H; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact LIB| lia]. }
        assert (NXa : ~ hook_X (bv_unsigned a)).
        { apply NX. destruct Ha as [H|[H|[H|[H|H]]]]; unfold FL_ZWD, FL_ISTATE_N in H; cbn [zc_input zc_avail_out] in H; unfold ZIface.zlength, Prelim.zlength in *; lia. }
        exact (proj1 (RP (bv_unsigned a) Ra CL NXa)).
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        unfold FL_FRA, FL_ZWD in Ha.
        destruct ST3 as (_ & _ & STW). destruct (STW (bv_unsigned a) ltac:(lia)) as (WV & _).
        rewrite U2Kit.wview_above in WV by lia. unfold wa in WV. rewrite Z_to_bv_bv_unsigned in WV. exact WV.
    Qed.

    (** rod6_clear at the hook's return: J6U's writes are off the image and the hook keeps the RELRO, a client address
        (rclient_addr's seg2 clause) outside hook_X; below seg2 it is mem_inv *)
    Lemma infl_W_rod3 : forall (m1 m3 : mem) (nout : Z),
      munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
             ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> mem_inv psegs m3 -> ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> 0 <= nout ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> nout <= out_cap ->
      InflRod6.rod6_clear m3.
    Proof.
      intros m1 m3 nout MU RP MI3 URO PVI PV0 N0 (OP0 & OUI) NO.
      pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_U in LOSP.
      pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      unfold ZSTRM_SIZE' in PVI.
      apply ZiInflLiftU.du_rod6; [exact MI3|].
      intros a Ha. unfold D17b.DU.RDriver_iface.PRELRO_LO, D17b.DU.RDriver_iface.PRELRO_HI in Ha.
      assert (Ra : 0 <= a < 2 ^ 64) by lia.
      assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) a).
      { right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. lia. }
      assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
      unfold SymEx2Expr.zw. change (Z_to_bv 64 a) with (wa a).
      rewrite (proj1 (RP a Ra CL NXa)). rewrite MU.
      - exact (URO a Ha).
      - rewrite wa_unsigned by lia. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
        destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia.
    Qed.

    (** the G post's P half: J6U's exit state sJ as srep's twin, its window the grant's body at A + HOOK_HDR, the grant
        in front of the block map; the z_stream, the state block and the output are writable and defined at the exit
        (entry wr_at, J6U's wmono, the hook's rpres) *)
    Lemma infl_G_P : forall (m1 m3 m4 : mem) (pst3 : PState) (q : bptr) (A items : Z) (g4 : Z -> Z) (ist' : inflate_state)
        (zr : ZRet) (hd' : GzHeader.gz_header) (n' : Z) (sJ : inflate_state),
      sJ = fst (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)) ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush) = Some items ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 -> 0 <= items <= 2 ^ 23 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> wmono psegs m3 m4 ->
      RHEAP pst3 ((q, A, req_fa items 1) :: LB ++ LBL) m3 -> wr_at psegs m3 (A + HOOK_HDR) items ->
      FL_IREP m4 (IP pv S (A + HOOK_HDR)) sJ ->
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
      [] = @nil N
      /\ Permutation (map fst [(Z.to_N (d_alloc_n d), (q, req_fa items 1))] ++ inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
                           ([(q, A, req_fa items 1)] ++ LBL)) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
      /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
      /\ (0 <> 0 -> ZtHrepU.hrep m4 HA (is_head ist) hd')
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr).
    Proof.
      intros m1 m3 m4 pst3 q A items g4 ist' zr hd' n' sJ ESJ CARi ZC N4 ASKJ SQJ RQJ W0 IB WM1 RP3 WM4 HP3 WRW3 IR4 IZ4 DT4 HO4
             OL CR MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
      (*           speed (     step 3): no mod fact in the context of this proof's lias (the grant's alignment is unused) *)
      clear RA2.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in ES, ENS.
      (*           speed: the state block's alignment (a mod fact) stays inside IVT; its one use takes proj1 IVT *)
      pose proof IVT as (_ & V2 & V3 & V4 & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by exact N4.
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA0. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      assert (CARJ : InflateCarDef.CAR sJ)
        by (rewrite ESJ; exact (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), g4)) sT
                                  (mkZCall inb out_cap z) flush CART ZC N4')).
      assert (H0J : is_head sJ = 0)
        by (rewrite ESJ; exact (ZiInflHmU.head0_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush H0T)).
      assert (IBJ : is_self_blk sJ = is_self_blk sT /\ is_window_blk sJ = Some (Z.to_N (d_alloc_n d))
                    /\ items = mul32 (arr_len (is_window sJ)) 1)
        by (rewrite ESJ; exact (inflate_p_ask_ibw ivar_16 (Z.to_N (d_alloc_n d)) g4 sT (mkZCall inb out_cap z) flush items ASKJ)).
      destruct IBJ as (SBJ & WBJ & LNJ).
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in SCJ, WCJ, WLJ.
      assert (HWA : A + HOOK_HDR <> 0) by (unfold HOOK_HDR; lia).
      assert (LN : arr_len (is_window sJ) = items).
      { pose proof (WLJ HWA) as E. pose proof CARJ as (_ & _ & W15 & _).
        assert (LB0 : 0 <= arr_len (is_window sJ) < 2 ^ 32).
        { rewrite E. destruct (Z_lt_le_dec (is_wbits sJ) 0) as [Hn|Hn]; [rewrite (Z.pow_neg_r 2 _ Hn); lia|].
          split; [apply Z.pow_nonneg; lia|]. apply Z.le_lt_trans with (2 ^ 15); [apply Z.pow_le_mono_r; lia| lia]. }
        rewrite LNJ. unfold mul32. rewrite Z.mul_1_r. symmetry. apply wrap32_id. exact LB0. }
      assert (BNEW : Z.to_N (d_alloc_n d) <> is_self_blk sT).
      { intros E. pose proof IDS as (IDF & _). pose proof (bmap_key _ _ _ _ LBS) as K. rewrite <- E in K.
        apply in_map_iff in K. destruct K as (x0 & Ex0 & Hx0). rewrite Forall_forall in IDF.
        pose proof (IDF x0 Hx0) as L0. cbv beta in L0. rewrite Ex0, Z2N.id in L0 by lia. lia. }
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrU.img_lo \/ AddrU.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - (*           speed (     step 3): over the range facts alone *)
          unfold hook_X, PAEF_BLOCK. first [solve [clear - HO Hy; lia]| lia]. }
      (* the z_stream, the state block and the output: writable and defined at the exit *)
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| lia]).
      assert (SO : S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (WRW : wr_at psegs m4 (A + HOOK_HDR) items) by exact (wr_at_transport psegs m3 m4 _ _ WRW3 WM4).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (32 + items * 1) <= R \/ R + k <= A).
      { (*           speed (     step 3): ATOP <= sp from the stack facts alone *)
        intros R k HRk Hk. exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk
                                    ltac:(first [solve [clear - ATL LOSP AL; lia]| lia])). }
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split; [reflexivity|].
      split.
      { (* the ids: the grant's in front, the window's at the exit *)
        assert (WBT : is_window_blk sT = None) by (apply (proj1 V4); exact W0).
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        assert (E1 : is_window_blk ist = None) by (clear - EWB0 WBT; congruence).
        assert (E2 : is_window_blk ist' = Some (Z.to_N (d_alloc_n d))) by (clear - EWBq WBJ; congruence).
        assert (E3 : is_self_blk ist' = is_self_blk ist) by (clear - ESBq SBJ ESB0; congruence).
        unfold inf_blks. rewrite E1, E2, E3. cbn [map fst app oblk]. apply perm_swap. }
      split.
      { (* srep_inf at the exit: the twin is sJ, the window at A + HOOK_HDR *)
        unfold srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, (A + HOOK_HDR), 0.
        replace (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
          with ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d) by reflexivity.
        change ([(q, A, req_fa items 1)] ++ LBL) with ((q, A, req_fa items 1) :: LBL).
        unfold ZiRepU.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [unfold ZRepU.gzh_addr; rewrite H0J; reflexivity|].
        split; [rewrite (iset_head0 _ H0J); exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarU.isk_ranges_of_car _ CARJ)|].
        split.
        { unfold ZiRepU.isk_blocks_hz. rewrite SBJ, WBJ, LN. split.
          - exists blkS. cbn [bmap]. rewrite (proj2 (N.eqb_neq _ _) BNEW). split; [exact LBS|].
            (*           speed (     step 3): the state block's facts alone *)
            unfold HookU.HOOK_HDR, IS_SIZE, ISLayout.isl_SIZE. first [solve [clear - ES ENS; lia]| lia].
          - cbn [ZRepU.ogrant_at_hz]. exists (q, A, req_fa items 1). cbn [bmap]. rewrite N.eqb_refl.
            split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa, HookU.HOOK_HDR. lia. }
        split.
        { unfold ZiRepU.isk_wr, IS_SIZE, ISLayout.isl_SIZE. rewrite LN.
          split; [exact (stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros _; exact WRW| exact (stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepU.isk_apart. rewrite LN. split; [exact APS|]. intros _.
          pose proof (FRA pv 112 (rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)) as F1.
          pose proof (FRA S 7176 RS ltac:(lia)) as F2.
          (*           speed (     step 3): small context, as       's twin ZiInflWHkU (10.7 s with the whole one) *)
          unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR. split; first [clear - F1 F2; lia | lia]. }
        apply isk_inv_new; [exact CARJ| exact (proj1 IVT)| exact V2| exact V3| rewrite WBJ; discriminate| exact HWA| |].
        (*           speed (     step 3): the grant's range facts alone *)
        - rewrite LN. unfold HookU.HOOK_HDR. first [solve [clear - RA1 RA3 RA5; lia]| lia].
        - rewrite LN. unfold HookU.HOOK_HDR. first [solve [clear - RA4 AH; lia]| lia]. }
      split; [exact CUJ|].
      split.
      { destruct (out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC. }
      split; [exact CR|].
      split; [exact (proj2 OL)|].
      split; [intros NE; exfalso; exact (NE eq_refl)| exact FB].
    Qed.

    (** THE G CASE: infl_goal when the call asks for a window and the schedule grants it *)
    Lemma infl_G_core : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflCallC.postc_stmt -> zalloc_hook_granted ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      infl_JW sz ->
      (*       's L1 apartness (infl_L1_R's APX) and the pristine RELRO at entry *)
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)) ->
      ArmStmtP.prelro_cells0 m ->
      (* inflate_stmtU's placement premises *)
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (* the model's result facts at the hooks' answer (       's InflateResultOk; the msg in the one table = FP1) *)
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      ZiInflProofU.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
    Proof.
      intros ans sz POSTC ZAG CARi ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      destruct (infl_G_model ans sz CARi ZC N4 ASK AEB) as (x & items & Esz & IR32 & RUN & BR & HT).
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      unfold ZiInflProofU.infl_goal, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).
      eapply (infl_W_tohook _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply evt_done.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 320)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the window's size: 2 ^ wbits, wbits 8 .. 23 *)
      assert (IB : 0 <= items <= 2 ^ 23).
      { pose proof TW as TW'. destruct TW' as (spx & sx & cx & rx & pdx & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & HPRE).
      (* the hook grants: one raw malloc *)
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := items) (size := 1);
          [exact HPRE| lia| lia| unfold HOOK_HDR; lia| exact AEB]. }
      cbv beta. intros r pst3 ms3 HR. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HR|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A
                  & E4 & FRM3 & HP3 & SO3 & HDR3 & (body & BODY) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4.
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret. cbv beta.
      (* J6U's run from the hook's return: ICall6B.inflate_fl_inb, the grant's block as the window *)
      set (RH := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 (A + HOOK_HDR)) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                     t3' t4' t5' t6').
      edestruct (@ICall6B.inflate_fl_inb (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush
                   (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook (A + HOOK_HDR)
                   items (Z.to_N (d_alloc_n d))) as (regs4 & m4 & nout4 & g4 & INB).
      13: {
        cbv zeta in INB.
        destruct INB as (Eg & MS4 & NO4 & FM4 & E10 & E2' & E1' & RK4 & (EN4 & CR4 & IR4 & IZ4 & HO4 & DT4)).
        assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
          by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
        rewrite EPC. fold RH.
        eapply evt_cut; [| intros ms' H'; exact H'].
        eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
        intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
        apply evt_done. cbv beta. cbn [fst snd]. apply implM_modify_ret'. apply evt_done. cbv beta.
        (* the model: the hooked result (brel to inflate_p at the hooks' answer) against J6U's (the memory's garbage) *)
        assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
        assert (AQ : InflateIeqHarness.AQ (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) (Some (Z.to_N (d_alloc_n d), g4)))
          by (cbn; reflexivity).
        destruct (InflateIeq16.SEQ_INFL16G _ _ ist sT (mkZCall inb out_cap z) flush AQ CARi ZC N4' SQ) as (EASK & (ZEQ & SQR) & EDT).
        set (pJ := HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush) in *.
        set (pM := HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z) flush) in *.
        destruct x as [[ist' zr] hd']. cbn [fst snd] in BR |- *.
        pose proof BR as (_ & _ & _ & BR4). cbn [snd] in BR4.
        assert (EZ : snd (fst pJ) = zr).
        { rewrite (ZiInflHmU.zret_eq (snd (fst pM)) (snd (fst pJ)) ZEQ EDT). symmetry. exact BR4. }
        assert (H0M : is_head (fst (fst pM)) = 0).   (* F1: htie at head 0 *)
        { apply ZiInflHmU.head0_p.
          assert (H0T : is_head sT = 0).
          { pose proof SAt as (_ & GA0 & _). unfold ZRepU.gzh_addr in GA0.
            destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
          rewrite <- H0T. destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
        pose proof (ZiInflHmU.brel_SEQ (ist', zr) (fst pM) (fst (fst pJ)) BR (HT H0M) SQR) as SQJ. cbn [fst] in SQJ.
        rewrite EZ in E10, EN4, CR4, IZ4, HO4, DT4.
        (* the exit registers: ra, sp, a0 = rc, the callee-saved of the entry *)
        assert (KP : forall r, In r FL_KEEP ->
                  PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                     y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
          by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
        assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
        assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
        assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
        assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inl)).
        assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inl)).
        subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
        cbv zeta in MR. fold pM in MR. rewrite <- BR4 in MR.
        destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & RCV & FB).
        pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                           & SCH & AN0 & AN1 & CFG & IDS).
        unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
        replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
        2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
            pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP. rewrite Z_to_bv_bv_unsigned. exact ERP. }
        (* J6U's writes after the hook: frame, z_stream, output, state block, the grant's window *)
        destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
        pose proof (@ATOP_hi rc) as AH.
        pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl))
          as (RA1 & RA2 & RA3 & RA4 & RA5).
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in SI, S47, ES, ENS.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB. cbn [zc_avail_out zc_input] in NO4. try rewrite Z.mul_1_r in RA1. try rewrite Z.mul_1_r in RA2. try rewrite Z.mul_1_r in RA3. try rewrite Z.mul_1_r in RA4. try rewrite Z.mul_1_r in RA5.
        (*           speed (     step 3): no mod fact in the context of the lias below (alignments of the grant and of
           the state block, sp mod 16, ra even: all spent or unused here) *)
        clear RA2 RS2 SP16 RAE.
        assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320) by (apply unsigned_lit; lia).
        pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
        set (W4 := [(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout4); (S, S + 7176);
                    (A + HOOK_HDR, A + HOOK_HDR + items)]).
        assert (MU4' : munch W4 m3 m4).
        { revert MU4. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks, FlGen6u.FL_ISTATE_N, FL_IFR.
          cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm].
          replace (A + HOOK_HDR =? 0) with false by (symmetry; apply Z.eqb_neq; unfold HOOK_HDR; lia).
          (*           speed (     step 3): these lias and DJ4 / OFF4's over the ranges of the five intervals alone *)
          cbn [map fst snd app]. unfold HOOK_HDR in *.
          rewrite !unsigned_lit by first [solve [clear - RSP LOSP ATL AL AH PV0 PVAB AB OP0 OAB OCAP NO4 RS1 RS3 RS4 ES ENS
                                                         RA1 RA3 RA4 IB SPAB AA; lia]| lia].
          replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU. }
        assert (DJ4 : forall A0 n, AddrU.img_lo <= A0 -> A0 + n <= AddrU.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
        { intros A0 n H1 H2 H3. unfold W4, HOOK_HDR. cbn [disjoint_from].
          repeat split; first [solve [clear - H1 H2 H3 PVI OUI NO4 OP0 LOSP ATL AL RA1 RA3 RA5 RS1 RS3 RS5 ES ENS; lia]| lia]. }
        assert (OFF4 : forall a, AddrU.img_lo <= a < AddrU.img_hi -> outside W4 a).
        { intros a Ha. unfold W4, HOOK_HDR. cbn [outside].
          repeat split; first [solve [clear - Ha PVI OUI NO4 OP0 LOSP ATL AL RA1 RA3 RA5 RS1 RS3 RS5 ES ENS; lia]| lia]. }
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
          unfold W4, HOOK_HDR.
          constructor; [left; cbn [fst]; lia|].
          constructor; [exact (rcw_of_range LB _ (bv_unsigned sp) pv 112 112 PVR INC ltac:(lia) ltac:(lia))|].
          constructor; [exact (rcw_of_range (LB ++ LBL) _ (bv_unsigned sp) outp out_cap nout4 OUTR INC2 ltac:(lia) ltac:(lia))|].
          constructor; [right; right; exists blkS; split; [right; apply in_or_app; right; exact INS| cbn [fst snd]; lia]|].
          constructor; [right; right; exists (q, A, req_fa items 1); split; [left; reflexivity|];
                        cbn [fst snd blk_addr blk_size]; unfold req_fa; lia|].
          constructor. }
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
        { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL, HOOK_HDR.
          (*           speed (     step 3): the intervals' range facts alone *)
          repeat (apply Forall_cons;
                  [cbn [fst snd]; first [solve [clear - PVI OUI NO4 OP0 LOSP ATL AL RA1 RA3 RA5 RS1 RS3 RS5 ES ENS; lia]| lia]|]).
          apply Forall_nil. }
        split.
        { (* every client cell outside the statement's write set: the entry .. the call (      's infl_rpres_R), the
             hook (its rpres, hook_X inside zi2X), the rest of the call (J6U's writes: X or the fresh grant) *)
          pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
          destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
          eapply rpres_trans.
          { eapply ZiInflProofU.infl_rpres_R; try eassumption; try lia; congruence. }
          eapply rpres_trans.
          { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
          eapply rpres_of_munch'; [exact MU4'| exact WM4|].
          intros a Ha HC HX. unfold W4, HOOK_HDR. cbn [outside].
          pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FA. unfold req_fa in FA.
          assert (XP : ~ (pv <= a < pv + 112)).
          { intros Hx. apply HX. left. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. lia. }
          assert (XO : ~ (outp <= a < outp + nout4))
            by (intros Hx; apply HX; right; right; left; first [solve [clear - Hx NO4; lia]| lia]).
          assert (XS : ~ (S <= a < S + 7176)).
          { intros Hx. apply HX. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
            split; [rewrite <- ESB0; exact LBS| first [solve [clear - Hx ES ENS; lia]| lia]]. }
          (*           speed (     step 3): each branch's lia over its own facts (31.7 / 76.6 s with the whole context) *)
          assert (XF : bv_unsigned sp <= a \/ a < bv_unsigned sp - 464).
          { destruct HC as [H|[H|(b & Hb & H1)]];
              [left; first [solve [clear - H; lia]| lia]| right; first [solve [clear - H ATL LOSP AL; lia]| lia]|].
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP Hb) as (B1 & B2 & B3 & B4 & B5).
            right; first [solve [clear - H1 B1 B3 B4 ATL LOSP AL; lia]| lia]. }
          (*           speed (     step 3): small context, as       's twin ZiInflWHkU (22.9 s with the whole one) *)
          repeat split; first [clear - XF XP XO XS FA; lia | lia]. }
        (* THE P PREDICATE: infl_G_P at J6U's exit state *)
        assert (ASKJ : snd pJ = Some items) by (rewrite EASK; unfold pM; rewrite (inflate_p_ask ivar_16 _ ans); exact ASK).
        assert (WRW3 : wr_at psegs m3 (A + HOOK_HDR) items).
        { pose proof BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
          rewrite Z.mul_1_r in WRB. exact WRB. }
        rewrite EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
        (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's (ZiKeepRq: both plain runs keep it) *)
        pose proof (ZiKeepRq.ask_rqp ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) (Some (Z.to_N (d_alloc_n d), g4))
                      (ist', zr) ist sT (mkZCall inb out_cap z) flush BR RQ) as RQJ.
        cbn [fst] in RQJ.
        exact (infl_G_P m1 m3 m4 pst3 q A items g4 ist' zr hd' _ (fst (fst pJ)) eq_refl CARi ZC N4 ASKJ SQJ RQJ W0 IB WM1 RP3' WM4
                 HP3 WRW3 IR4 IZ4 DT4 HO4 NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR (proj1 OCAP)). }
      - rewrite unsigned_lit in RP3, ST3 by (pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _);
                                              unfold ZI_STACK_U in LOSP; pose proof (bv_unsigned_in_range 64 sp) as RS;
                                              change (bv_modulus 64) with (2 ^ 64) in RS; pose proof (@ATOP_lo rc) as AL;
                                              try unfold ATOP_MIN in AL; lia).
        exact (infl_W_twf3 regs' items m1 m3 TW RP3 ST3 PVI PVR OPL OUTR INI INR).
      - intros r Hr. rewrite ER. unfold FL_KEEP in Hr. cbn [In] in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr.
      - change (PropExec.getr wR0 2) with sp. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned.
      - change (PropExec.getr wR0 1) with ra. unfold SymEx2Expr.zw. symmetry. apply Z_to_bv_bv_unsigned.
      - reflexivity.
      - reflexivity.
      - pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_U in LOSP. unfold FL_FRA. lia.
      - pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & SPAB & AB & _). lia.
      - rewrite unsigned_lit in RP3 by (pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & SPAB & AB & _);
                                         unfold ZI_STACK_U in LOSP; pose proof (bv_unsigned_in_range 64 sp) as RS;
                                         change (bv_modulus 64) with (2 ^ 64) in RS; pose proof (@ATOP_lo rc) as AL;
                                         try unfold ATOP_MIN in AL; lia).
        exact (infl_W_rod3 m1 m3 nout MU1 RP3 MI3 URO PVI PV0 ltac:(lia) OPL ltac:(lia)).
      - (* the window block: the grant's body, in a heap block off the image *)
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl)) as RB.
        pose proof RB as (RA1 & RA2 & RA3 & RA4 & RA5).
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
        destruct BODY as (_ & WRB). cbn [cells_size csize] in WRB. rewrite Nat.add_0_r, Z2Nat.id in WRB by lia.
        rewrite Z.mul_1_r in WRB.
        apply (ZiInflLiftU.du_blk_okz HookU.HOOK_HDR
                 (fun b' => if (b' =? Z.to_N (d_alloc_n d))%N then Some (q, A, req_fa items 1) else None)
                 (Z.to_N (d_alloc_n d)) m3 (A + HOOK_HDR) items).
        + intros b' blk Hb. destruct (b' =? Z.to_N (d_alloc_n d))%N; [injection Hb as <-; exact RB| discriminate Hb].
        + unfold HOOK_HDR; reflexivity.
        + unfold HOOK_HDR; lia.
        + exists (q, A, req_fa items 1). rewrite N.eqb_refl. split; [reflexivity|].
          cbn [blk_addr blk_size fst snd]. unfold req_fa, HOOK_HDR. lia.
        + lia.
        + exact WRB.
        + unfold HOOK_HDR. lia.
      - (* the grant apart from the frame, the z_stream, the output, the input and the state block *)
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & ATL & LOSP & _). unfold ZI_STACK_U in LOSP.
        pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl))
          as (RA1 & RA2 & RA3 & RA4 & RA5).
        cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in ES, ENS.
        assert (LIB : forall b, In b LB -> In b (LB ++ LBL)) by (intros b Hb; apply in_or_app; left; exact Hb).
        assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                        A + (32 + items * 1) <= R \/ R + k <= A).
        { intros R k HRk Hk. exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk ltac:(lia)). }
        cbn [all_apart]. split; [| exact APX].
        unfold FlGen6u.iblocks, FlGen6u.FL_ISTATE_N. cbn [FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm zc_avail_out zc_input].
        rewrite W0. cbn [Z.eqb app apart_from_all]. unfold ExSmallIface.apart, HOOK_HDR, FlGen6u.FL_FRA.
        split; [left; lia|].
        split; [destruct (FRA pv 112 (rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)); [left| right]; unfold ZSTRM_SIZE' in *; lia|].
        split; [destruct (FRA outp out_cap OUTR ltac:(lia)); [left| right]; lia|].
        split; [destruct (FRA (inp - 4) (zlength inb + 4) (rcr_widen _ _ _ _ _ INR LIB) ltac:(unfold zlength in *; lia));
                [left| right]; unfold ZIface.zlength, Prelim.zlength in *; lia|].
        split; [| exact I].
        assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176).
        { right; right. exists blkS. split; [apply in_or_app; right; exact INS| lia]. }
        destruct (FRA S 7176 RS ltac:(lia)); [left| right]; lia.
      - exact POSTC.
    Qed.
  End Case.
End ZiInflW.
