(*        (Part D, the inflate DU lift at hp <> 0,           ;          ): THE R CASE's machine side at hp <> 0, as
   ZiInflProofU's RPost does at hp = 0. J6U's frame now also lists the header's writes (ICall6h.hregs6: the struct
   and its present buffers). Each of them is one of the header's ranges (hregs_in), so             's H2 places it:
   a client range, off the image, below ab. The heap, the client frame (zi2X's header clause over the call's exit
   record hd', with J6U's frame narrowed to hd': F3,                    , a named premise until            lands it),
   the image side and the output's tail carry over as at hp = 0. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI: the      re-point of U_RELRO_LO / U_RELRO_HI *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtHrepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require U2Kit.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICall6h InflHdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflHdXU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflProofU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.   (*       's keeps of the requested pair on the hooked row *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeqH InflateIeqHW InflateIeq16 InflatePHead InflateInvApi
  InflateInvC InflateCarrier.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_updwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflWU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflTwfhU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflDU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmWU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICallN6h InflCtx6 Infl6B Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICall6Bh ICall6B InflRod6.   (*          the G case at hp <> 0 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq16D InflateHpTie.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*               speed: flia below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZiInflRHU () := KReplay.lz_vm "#%AfI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C89OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees5Frame9frame_modC!tW;3app!tt<4prod!vL/!sF3list!v%/!sf81C!wW@7Z_to_bvC56Stdlib6ZArith6BinInt1Z3sub!siA;bv_unsigned!xI>Z!w|I1C:!w<Z4D17b3J6U7FlGen6u2wz!ssm7iblocksK!sxl5iptrs01!wA=pow!u7\8ZlibSpec6zmodel<InflateState8is_wbits!v>fICall6h6hregs6!uC<2lt!y3@!u}=2le!vA=addC<!u:_2DU3Tr22Sp9ZiStmt2DU;zi_hook_pre!}U25Logic3and00!v[a2DU=RMalloc_iface5RHEAPC9!s{Z6!sr%<!s,%B!zk$5!zr$C;!v?f7LibRepP7lbl_rel!tv\7Dsl!zV$D!zI%d_!|g%!uoc8ProgDeps4bptrI8!tm^Zlib2zt00!sld4zobj00!vKd5VmRep9aef_cells!z9d5DUImg5pseg!ssk:PAEF_BLOCK!sxj8!sx$EXT!v^\3Lib4Step8rw!vXj:!}k&Rep6RERRNOI!tl_5Cells4cell00K!spk2!#>tA1!u}d;!u}&Tree8rauxv_ok!wn`3Mem7mem_inv!so`!#B]$3st!t^a8RunConst4ATOP!#9\j8!#9\$DU:ZI_STACK_U!#9Z72eq00!#;?;6modulo!{4o4RATP!vP`2FP4frm0!#8jj9d_sched32!sxn!#<`$n!#>tt9ZI2_TICKS!x>,5Lists7ListDef6Forall0!v?l5d_cfg!std7Arm!s|$ids!}|c!}3%5munchC?!w&b2Zi9ZiInflRHU8!s0'4Case6RPostH6Narrow3wl!#Bmd5U2Kit6fm_ivs!u{gwmono!#PT[7StoreOk9mem_grows!#COc2Zi6ZiRepU;srep_inf_at!#DNo4bmap!|kk5ZRepU8z!t{$hz!s}rgzh_addr!#Mzx7is_head!#Myd3IS6;is6_scalars!#>d\J6S8ISLayout7is_!#Q7%!uvx9iset!uxn:is6_arraysC!#NR7not!}k\2E16MemRel5!#DTe3D6U6Segs6u8s6u_segs!#Bo;3na!#Zd>!sE$!wim6ZIface7arr_len!xi|_wind!#Wem!u-/get!#5`m:isk_range!#6^n=isk!#R7%!#4gnHookU8HOOK_HDR!t~n6isk_wr!sxn9isk_apar!wso7isk_inv!#GX8or00!t;oIS_SIZE!#3u8iff!{Dl4Prog3blk!}Fy=!}F+_blk!#3q;!#j5&2!tTy8is_wsize!t,~next!t,~have!#Pbh7ATOP_!#O#e!#F3$Bmunch_of_!#n3+!#n|`7outsideK!#d-;1!{~88eq_ind_rI!#W$@0C!#M;93map!#p?<fst!sC=snd!#S7;8eqb_spec!tf<7reflect!#S|=3eqb!uN=bool!#g<b!#m7-;FL_ISTATE_NC4!ta&9micromega9SatDivModCZ_mod_nonneg!s,&!u:<>pow_pos!sN&!#6H74True!u~>:pow!t6C7div!zF$!vk<mul!sC=di!#tB<=mod!u9$bou!xa>!sM$neg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'!{{82eq01!y4<:comparison!vw>7!sL%eI!x]5:ZM!s1';!s\%!ys$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!|I=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op2!spG3!sIE4!sIE1K!v<A1!v{<8B!um&C!yL@CZ!sT$Checker_soundK!#4{@1!sxA=!sx0C!z$<4find!#8|76!#8|$!#<B_6MState<!$#j&_lit!{>F8!xnI!xKF7!spI5!tcF!sJ7!~W;!{#E5Psatz06!sOK2!tLN!{~7!#3_+3!sD@1!v$F7!w>E5!#:Z75False!#3S7!uB;3!v?K!}}?3Pol!}{/!$$r5!t6L5!sOK7!vhF3!sJF6!#@Dl4ip_p!suqw!#3a'!#DY$4List7map_appI!#MIy!s3%_state00I!#Woq4ZRet!#lw]3Lib8PropExec4getr!#v1fmkRK!$<nC1K!#Da<!$8|A4BvWf!#[Zr5zr_rc!y972In!v4\4!t7$Prelim7zlength!u0s9zr_output!|>hInf6u7FL_IREP!}8m9izs!$%rf!tt3MSGA!vps;zr_consumed!#bZszr_strm!#S_[<ExSmall!zt%holds!#i#e4cell!ubs<zs_data_typ!#ZNy;is_self_!#^5n:!t0&Ieq3SEQ!s~\!#a>'SeqR3rqp!$I`=N!#}fe7LibInvD8in!v/$s!#uAp5zmsgU!y;s6zs_msg!#b-C!#n|s;zs_total_in!{`w!t&%out!t's8zs_adler!#XF<op!#AsfInflHdS5hrep6!$4%s;ZSTRM_SIZE'!t{a!$FC3=rclient!#qH$!$EPpfp!#7f$!s{s!}fo7ZtHrepU3hfp!$/e~!$/e0<infl_regs_Rh!$50t<!$L~'ost!t,u4zi2X!$5ij:s!$81'!#^7'7Sorting;Permutation!s2/!#s|o8!$0h&!vGu:zi_cursors!$>q9x!$Drm5!#ko;6!#Gu%!#Hj_5Stdio8to_bytes!$@x<to_nat!}Ws4hrep!#]Nf2MS!smg6ret_pc!#P_h7seg_rom!#8'c!$O@%RAUXV_CELL!ytl1!u`\!$UF%9!$F7'2wz!vU`3Mem8!zC$_at!spaArr4u64!$Ptd!$Mu-:!$Mu$list!u^d3le8!#{Hh6SECRET!}n=of!}n$!#;K~!#;K/:infl_fm_Rh!#iA5;ZifyClasses7rew_iff!u2<4of!#wY7!sk/5mkrel!#j477iff_sym!t-34Znat3N2Z7inj!tO7!sG+9i!#x-&!#Jgp;grant_at!$B+s<o!t%/!~:b!$cK/8blk!$C-$!s|tsize!#C+~!#C+1!$&q%_app2!#`}e!$'i?2ex!#`x92or!#6|]!#RP24o!#UV^!vb'!$W,,5RLIBC!sxo4RCTX!swo:RSSP_GUARD!s}o8RGOT_SSP!w}<2!t=d>!#Nl/PGRHEAP!$@7$!#Nq$_proof!#O|q<r!t0-!#6179False_ind!}F~!}F2;!}F+ll!tD~!tD28hregs_i!$\pk6ZtRepU;head!$FG%!#oTk8GzHeader9gz_h!s0$00!vJ~!vJ2=infl_image_R!$\=~!$\=1C!tF$post_R!$<@%h!#T|~!#T|6heap!uk~!uk5!w3%rpres!tF~!tF5>!w3/Ph!#T9f<!t=%!sd$U!t-%out!#ok%!t-f:!t-%HdXU;du_hrep_of6!#h}a8ZiHdKept4hrel!ssk6hshortC>!x>~!x>%3wl!#Y?g8HookRawU9!%&c&!$RHg9H_updwinU:U_UW_RA_ZA!v5~!v5'!#K^-!t<~!t<&!#610I!#_<i6d!$%~%!xNh!u-%WU?!#`:+_self!$Xup<HOOK!$va&!w@~!w@'!#7]0!$4I7proj1!#Ipe9stk_split".
Local Ltac flia := first [ solve [ LiaFastL.alia ] | lia ].   (* pruned-context lia first, the plain lia as fallback *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.

(** an interval off the image misses every image address / image range *)
Lemma outside_offimg : forall (W : list (Z * Z)) a,
  Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) W -> AddrU.img_lo <= a < AddrU.img_hi -> outside W a.
Proof.
  intros W a FW Ha. induction FW as [|[lo hi] W' Hx FW' IH]; cbn [outside]; [exact I|].
  cbn [fst snd] in Hx. split; [lia| exact IH].
Qed.

Lemma disjoint_offimg : forall (W : list (Z * Z)) A n,
  Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) W -> AddrU.img_lo <= A -> A + n <= AddrU.img_hi ->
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

  (** the free stack across a denying hook entered at sp - 320: its rpres keeps [sp - 320, sp), wmono the rest (a
      lemma of its own so its lia calls see a small context) *)
  Lemma stk_after_hook : forall (m0 m1 m3 m4 : mem) LBc lo spv,
    stk psegs m0 lo spv -> AddrU.img_hi <= lo -> lo <= spv - 320 -> wmono psegs m0 m1 ->
    rpres LBc (spv - 320) hook_X m1 m3 -> stk psegs m3 lo (spv - 320) -> wmono psegs m3 m4 -> stk psegs m4 lo spv.
  Proof.
    intros m0 m1 m3 m4 LBc lo spv ST HI L1 WM1 RP3 ST3 WM4.
    assert (ST1 : stk psegs m1 lo spv) by (apply U2Kit.stk_wmono with (M := m0); [exact ST| lia| exact WM1]).
    pose proof ST1 as (L0 & L2 & STW1).
    assert (ST3h : stk psegs m3 (spv - 320) spv).
    { split; [lia|]. split; [lia|]. intros a Ha.
      destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
      assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; lia).
      destruct (RP3 a ltac:(lia) ltac:(left; lia) NXa) as (E3 & W3).
      split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
    apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
    exact (stk_merge psegs m3 lo (spv - 320) spv ST3 ST3h ltac:(lia)).
  Qed.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).
    Variable hp : Z.

    (** the statement's implM goal at hp (inflate_stmtU's conclusion; ZiInflProofU.infl_goal at hp) *)
    Definition infl_goal_h : Prop :=
      implM psegs (zliftD raw_malloc raw_free req_fa G0
                     (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) d' st'
             (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
                /\ srep_inf m' L' HA pv (zr_strm zr) ist'
                /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                                 (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
                /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                       CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
                /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
                /\ (hp <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hd')
                /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).

    (** ZiInflProofU.infl_R_shape at hp: the model run keeps the ghost, the machine runs to ra, the post at every exit
        register file *)
    Lemma infl_R_shape_h : forall (x : (inflate_state * ZRet) * GzHeader.gz_header) (R' : bvmap 5 word) (m' : mem),
      InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
        (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (x, mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ->
      OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                   (@OP.mkst (OP.mkFP FR fc) R' (ret_pc ra) m' (seg_rom psegs)) ->
      (forall x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31,
         R' = mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ->
         let '(ir, hd') := x in let '(ist', zr) := ir in
         zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hd') d st LB LBL m
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
           (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
              /\ srep_inf m' L' HA pv (zr_strm zr) ist'
              /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                               (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
              /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                     CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
              /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
              /\ (hp <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hd')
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
    Variables (sT : inflate_state) (S W : Z) (junk : list byte) (hb : InflHdS.hbufs).
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis HP0 : hp <> 0.
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W hp.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].
    (* the header (inflate_stmtU's hrep at hp,             's H2) and the buffer pointers J6U's hrep6 files *)
    Hypothesis HR : ZtHrepU.hrep m HA (is_head ist) hd.
    Hypothesis HAH : HA (is_head ist) = Some hp.
    Hypothesis PX : ZtRepU.obuf_ptr HA (ZtRepU.hkey (is_head ist) 1) (GzHeader.gzh_extra hd) (InflHdS.hb_x hb).
    Hypothesis PN : ZtRepU.obuf_ptr HA (ZtRepU.hkey (is_head ist) 2) (GzHeader.gzh_name hd) (InflHdS.hb_n hb).
    Hypothesis PC : ZtRepU.obuf_ptr HA (ZtRepU.hkey (is_head ist) 3) (GzHeader.gzh_comment hd) (InflHdS.hb_c hb).
    Hypothesis HH2 : forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) ->
      rclient_range LB (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegs m (fst r) (snd r)
      /\ (fst r + snd r <= AddrU.img_lo \/ AddrU.img_hi <= fst r) /\ fst r + snd r <= ab.

    Ltac open_pre := pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                                        & SCH & AN0 & AN1 & CFG & IDS).

  Section Narrow.
    (* the call's exit record (J6U's hd'):                     F3 narrows J6U's header frame to it (          ); a
       named premise of the case until F3 lands *)
    Variable hdx : GzHeader.gz_header.
    Hypothesis HREL : ZiHdKept.hrel hd hdx.
    Hypothesis HSH : ZiHdKept.hshort hdx.

    #[local] Abbreviation LH := (U2Kit.fm_ivs (ICall6h.hregs6 hp hb hdx)).

    (** J6U's write list at hp = 0, as the post reads it *)
    Definition wl0 (nout : Z) : list (Z * Z) :=
      [(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)]
      ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))]).

    (** each header write of the narrowed frame is one of the header's ranges, at the entry record and the exit one
        (a buffer the exit record still has kept its length: hrel with hshort) *)
    Lemma hregs_in : forall iv, In iv LH ->
      exists r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) /\ In r (ZtRepU.head_ranges HA (is_head ist, hdx))
                /\ iv = (fst r, fst r + snd r) /\ 0 <= snd r.
    Proof.
      intros iv Hiv. unfold U2Kit.fm_ivs, ICall6h.hregs6 in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as ((w & n) & <- & Hin). cbn [fst snd].
      pose proof HR as (_ & (s & HS & GC) & OX & ON & OCm). rewrite HAH in HS. injection HS as <-.
      destruct GC as (S0 & S8 & S256 & _).
      pose proof (ZiHdKept.hrel_short hd hdx HREL HSH) as (KX & KN & KC & _).
      destruct Hin as [E|Hin].
      { injection E as <- <-. exists (hp, Z.of_N GzHeader.SIZEOF_gz_header).
        split; [unfold ZtRepU.head_ranges; rewrite HAH; left; reflexivity|].
        split; [unfold ZtRepU.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. rewrite unsigned_lit by lia. split; [reflexivity| lia]. }
      apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [| apply in_app_or in Hin; destruct Hin as [Hin|Hin]].
      - revert Hin. destruct (GzHeader.gzh_extra hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KX. try rewrite El' in KX. destruct KX as (l & El & EL).
        assert (PX' : HA (ZtRepU.hkey (is_head ist) 1) = Some (InflHdS.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepU.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepU.obuf_cells0 in OX. rewrite El in OX. destruct OX as (p & Hp & _ & P0 & PB & _).
        rewrite PX' in Hp. injection Hp as <-.
        exists (InflHdS.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepU.head_ranges, ZtRepU.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        split; [unfold ZtRepU.head_ranges, ZtRepU.obuf_range; rewrite HAH, El', PX', EL; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. rewrite unsigned_lit by lia. unfold ZIface.zlength. rewrite EL. split; [reflexivity| lia].
      - revert Hin. destruct (GzHeader.gzh_name hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KN. try rewrite El' in KN. destruct KN as (l & El & EL).
        assert (PN' : HA (ZtRepU.hkey (is_head ist) 2) = Some (InflHdS.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepU.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepU.obuf_cells0 in ON. rewrite El in ON. destruct ON as (p & Hp & _ & P0 & PB & _).
        rewrite PN' in Hp. injection Hp as <-.
        exists (InflHdS.hb_n hb, Z.of_nat (length l)).
        split; [| split; [| cbn [fst snd]; rewrite unsigned_lit by lia; unfold ZIface.zlength; rewrite EL; split; [reflexivity| lia]]].
        + unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
          unfold ZtRepU.obuf_range. rewrite El, PN'. left. reflexivity.
        + unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
          unfold ZtRepU.obuf_range. rewrite El', PN', EL. left. reflexivity.
      - revert Hin. destruct (GzHeader.gzh_comment hdx) as [l'|] eqn:El'; intros Hin; [| destruct Hin].
        destruct Hin as [E|[]]. injection E as <- <-.
        unfold ZiHdKept.hbuf_kept in KC. try rewrite El' in KC. destruct KC as (l & El & EL).
        assert (PC' : HA (ZtRepU.hkey (is_head ist) 3) = Some (InflHdS.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepU.obuf_ptr in Q; rewrite El in Q; exact Q).
        unfold ZtHrepU.obuf_cells0 in OCm. rewrite El in OCm. destruct OCm as (p & Hp & _ & P0 & PB & _).
        rewrite PC' in Hp. injection Hp as <-.
        exists (InflHdS.hb_c hb, Z.of_nat (length l)).
        split; [| split; [| cbn [fst snd]; rewrite unsigned_lit by lia; unfold ZIface.zlength; rewrite EL; split; [reflexivity| lia]]].
        + unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
          unfold ZtRepU.obuf_range. rewrite El, PC'. left. reflexivity.
        + unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
          unfold ZtRepU.obuf_range. rewrite El', PC', EL. left. reflexivity.
    Qed.

    (** a client range of the caller is a write the heap allows (ZiInflProofU.rcr_write_ok at the range's end) *)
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
      rclient_write_ok (LB ++ LBL) iv /\ (forall a, fst iv <= a < snd iv -> ZtHrepU.hfp HA (is_head ist) hdx a)
      /\ (snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) /\ snd iv <= ab /\ fst iv <= snd iv.
    Proof.
      intros iv Hiv. destruct (hregs_in iv Hiv) as (r & Hr & Hr' & -> & R0). cbn [fst snd].
      destruct (HH2 r Hr) as (RC & _ & RO & RAB). open_pre. unfold ZI_STACK_U in LOSP.
      split.
      { apply rcr_write_ok_h; [| exact R0| lia].
        destruct RC as [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
        right; right. exists b. split; [apply in_or_app; left; exact Hb| lia]. }
      split; [intros a Ha; exists r; split; [exact Hr'| lia]|].
      split; [lia|]. split; [lia| lia].
    Qed.

    (** J6U's frame_mod at hp <> 0 as the post's write list: wl0, then the header's writes *)
    Lemma infl_fm_Rh : forall (m' : mem) (nout : Z),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6h.hregs6 hp hb hdx) ->
      0 < pv -> pv + 112 <= 2^64 -> 0 < outp -> 0 <= nout -> outp + nout < 2^64 ->
      munch (wl0 nout ++ LH) m m' /\ wmono psegs m m' /\ StoreOk.mem_grows m m'.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHU ()) [] "#'/Lp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q15O1!s^%<pB1000g002]S1=g003;p,1mf1g004DS1>g004aS1?Q1:Q1=O2S1@g005AS1AQ!s1%aS1B!sD%g006AS1CQ19g006gS1Dg007DS1EQ19p,2spO2S1Fg007nS1G!uF28LS1H!s4$H!s%$!uR&IO1S1J!u$%!u-'KO2S1LO2S1MQ1KO4S1NQ!t_$Q!tZ'Q!tU$p,2pvO2S1OQ!t=0!su&S1PO1S1QO4S1R!sg:4out!u,$Sf0O4g0091g00:>g00;P!t-$p,1Sp,1WO3S1Tg00<bS1U!t>'!u;&Vg00=?S1Wp,2sTO1O2S1XO2O1S1YO3O3O3g00>^p,2hpp,2hbp,3hdxO3S1Z!sD&?oS1[g00@KS1\!uO&g00@iS1]g00AES1^!s=$Q1QO2S1_Q1UQ1V!tW$!xz$`O2S1aO2Q1[Q1\!uP+Q1]Q1\f4!s?&^!s?&f5O2Q1aO2p,3PREg00Abp,2rcp,1dp,2stp,2LBp,3LBLp,1mp,4errvp,2ra!xZ$p,2tpp,2fcp,2lop,2abO=g00C@S1bg00C[!sw&2stQ!z%$E0!s{-O3p,1mO4S1cQ!sV$FCg00GXg00HiS1dg00J7S1eg00K=S1fp,1dO4S1g!se&2S1h!s_%LEQ1eQ1fg00MVS1ig00Ncg00P5!u/%1dO7S1j!sS%QEQ1ip,1mg00RPQ1Ag00ScS1kg00T!u\'O1g00V7S1lQ1kO1O3O4S1m!sg%VW!vF'm!uj%3S1n!sA%Wm!t&&O2S1o!s:%Y6!s:&!vD$Q1FO4S1pQ1bQ!xF$Z=S1q!sw$O1!sH$O2S1r!sE%!wt$2log00[HO2Q1FO2S1s!sC'F!tM%2S1t!s9%!s6$!y,-H!s%-!zj,u!s,%vO1S1wO1S1xO2S1yO2S1z!u%%\dS1{!~O%]>S1|Q1F!sv$6O1S1}O2S1~Q1\O3S20!tG${Q1:!x|$Q!~{']^O2O3S21!sF'=Q1|Q!#3-&raO2S22Q1VO2S23!sr&4!tK%^oS25!ym$O!sd%!uc%\g00`4Q1d!xY%!x{&26!{=%26!um-7O1S27O2S28O2O2S29!sk/aF!sk4:O2S2;!sK$[Q1^Q2:g00bXO2!vj4IO1S2<O1S2=O1S2>O2S2?O2S2@!u3%d4!ua$=!t?+f0O2S2AQ1[f0!#4R,8!wJ$2BO1O2O2i201bpB0120g00dU!to2O3S2Cg00ecQ1gQ!t|%DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2V!u@%g3S2WQ1>Q1?!uI%O2S2Xg00h<S2Yf8!|0$ijS2ZQ1ZO1S2[!~-%f9O3!sh%k8S2\!{b&f9O3g00lAS2]!s6&2O2O2f0Q1cQ!tB$Q1hQ2UQ1bQ!tF%2XQ2Yf<O1Q!t%+=!t%$Q!s|,=O3Q!sw&=!sw,!sn'1jQ2T!sw3@!sw/A!sw3A!sw,A!sw,!sn'1mQ2S!sw3D!sw/E!sw3E!sw,E!sw,!sn'1nQ2R!sw3H!sw/I!sw3I!sw,I!sw,!sn'1oQ2Q!sw3L!sw/M!sw3M!sw,M!sw,!sn'1pQ2P!sw3P!sw/Q!sw3Q!sw,Q!sw,!sn'1rQ2O!sw3T!sw/U!sw3U!sw,U!sw,!sn'1sQ2N!sw3X!sw/Y!sw3Y!sw,Y!sw,!sn'1tQ2M!sw3\!sw/]!sw3]!sw,]!sw,!sn'1zQ2L!sw3`!sw/a!sw3a!sw,a!sw,!sn+0Q2K!sw3d!sw/e!sw3e!sw,e!sw+!sn,1Q2J!sw3h!sw/i!sw3i!sw,i!sw,!sn+4Q2I!sw3l!sw/m!sw3m!sw,m!sw,!sn+!#8a'2H!s~3p!s~/q!s~3q!s~,q!s~,!su39Q2G!s~3t!s~/u!s~3u!s~,u!s~,!sn+;Q2F!sw3x!sw/y!sw3y!sw,y!sw,!sn+@Q2E!sw3|!sw/}!sw3}!sw,}!sw,!sn+CQ2D!sw2p+01A!sz-p+01B!s}2!s:'!t$%!s4%!t'+CQ2Dp,3SAtg00mLp!#BE$ncQ!#C<,2^p,2HA!#H&&zp,2sT!#H3&p,2hpO9Q1bg0105!#;y,H!s%72Q!#Jq/!s/%!#@v$2_!#Jn'2`!#J}-!s$,!t+=!s;'!s`;!uq$!#J;,zO6S2a!u+%1L!uV$g012c!#J,%!uL%3S2b!sI%4A!sg%1Sg015S!sp'WO2g016!s\%!sZ%2O4S2!#GF$18C!s\'!s}%3S2d!s@%9TS2e!#BF$p,1W!#B/%fO1S2gg019mg01;6!sd&W!um$3O1g01<HS2hg01<gS2i!s8$=FQ1=g01>^S2j!#L<+2kg01@>Q1=Q!s=-O7!#Po$S2l!tW%AVS2m!sE&!s8%Blg01DEQ!xd$!xV,O5S2!#G[$1E\!vl&!xt0pvO5S2!#Gj$1Fn!#NH/!t/%4S2pg01HC!t#13S2qO2S2rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2y!{e6F!{e2G!{e6G!{e0G!{e,aQ!sz&bQ2x!t'6J!t'2K!t'6K!t'0K!t',!sz+cQ2w!t'6N!t'2O!t'6O!t'0O!t',!sz+dQ2v!t'6R!t'2S!t'6S!t'0S!t',!sz+lQ2u!t'6V!t'2W!t'6W!t'0W!t',!sz+!z6+2t!t26Z!t22[!t26[!t20[!t2,!t%3nQ2s!t26^!t22_!t26_!t20_!t2,!sz+oQ2r!t'6b!t'2c!t'6c!t'0c!t',!sz+pQ2q!t'6f!t'2g!t'6g!t'0g!t',!sz'!#ON&p,1SQ1GQ15O1S2zO2S2{!#4A%|Q!#O8%!#WI$1SO2S2}g01IVS2~!#RQ&1Sg01J0O2S30!#Zw0!s%12B!#7:-S3!s/+2!#XE%!sa=!s%0P!s\%3O!#8:7S34!tx%O2S35O2S36!u9$]Q30Q1yO2S37!#4U$KCQ2f!u}$;g01K\S38O1g01Ln!yV&g01NRS39Q38O1O3S3:O2S3;!w1$g!v9']Q1\Q!#\8-3<!s;$!s8'!uM$v!s@%=O2S3>!wC,2kQ1XO3S3?!w/2WO2S3@Q!w&-WQ2kO2S3AQ!vM'!u^$!sO$BO2S3CO2S3D!s?$A!u^&EO2S3FO2S3GO2S3H!#8L%3!#C%$~!tS%g01O4S3J!t}+\O3S3K!u['!tv$!sD,2kO3O!tO$bQ2eQ3KO1S3L!v#%g01PSS3M!sR'!s\+!t~$g01R2S3N!sD6O2!th%Q3LQ1[Q!sJ8!tX'!t+,!sL'O3!sd%!s+%!xf%OO2S3PO2S3QO2S3RO2S3S!|W6j!|W2k!|W6k!|W0k!|W,|Q!sz%36Q3R!t'6n!t'2o!t'6o!t'0o!t'+!zs%2}Q35!t'822!t'123!t'5!s:$!t'+2!w~$!w1'f0!t'037Q3Q!t466!t427!t467!t407!u9,!sz'3;Q3P!t'6:!t'2;!t'6;!t'0;!t',!}<%fQ3:!{<'TQ3:Q2f!s5'U!tC9>!tC2?!tC6?!tC0?!vV23TQ!t'+3IQ3O!t46B!t42C!t46C!t40C!uQ,IQ3Og01SQ!#bF%!#5rN!s%DH!s%:!sA>!s%$2=!#6m8!s$cS3VQ!#e$'O2g01T_!v2'GQ1>Q1@!#ly&!#mk'!#m34Sp+02FO4Q!#l-&Q1ZO3S3Wp+02EO4!wi&2ZQ3W!#J,%+02GO3!wY1GO3!#51%!sR$!tLPG!tL3!t6,H!t63H!x}&!yK1H!yK2I!yK6I!yK0!#\A+!u#VI!u#=J!u#3!#Fx%1:g01V9S3Xf0!t;QL!t;4!#7x$<p+02Nf!#Nb%f1!#7u+i211apB1121!uh-L!wf+!vX/L!vX2M!vX6M!vX0!#^z%!uc$Q1:Q!uHUN!uH?P!uH7!uC4O!{V$W@S3Y!uH3O!uH2P!uH6PO3S3Z!sv-PO2S3[!s{%[S3\g01X9S3]Q2XO1S3^!t0%g01XYS3_Q1@Q2X!uP'!#i}$EQ19g01Y5S3`!ud%f0O3O2S3aQ1^Q3ag01YRS3b!sC/O4i221rpB0122S3c!v`KOO4S3d!vc+S3eO4S3fQ!ti+3cQ1ZO4O3S3gQ3^Q2Wf0!ub'QO3!vR3Q!vR2RO3i232MU!w?$3i241l!ts$4g01Yo!#T%&2g01ZQS3hQ2fg01[4S3i!sB+S3jO2Q3jg01[QS3kQ!sM$!tH,1A!s+$!v_0Q1MO2S3l!vP$lQ1KO2O4S3m!sS:OO2S3n!sS$nQ1Q!sS%o!sS:SO2S3p!sS$pp+02S!sU%q!sU:!#{{$!#G4&r!s^$rg01\1S3s!sa%t!w603_!y&&!ss&!#|j+Q3`!t&%!xc%Q3b!s5-4i252bn!v|$5S3uQ3kQ3^f1Q1l!z;&v!tp2!w$%XO4Q3vO3S3wn010!s#$20000O4O4!y,%O3!xC0T!xf/!wJ9L!#w\$3x!tA42pvQ1_O4S3y!sB44outp!#|_+!t:%!v@$z!u15S!#Lg%!#=-0HQ!#K[-S3{!sf%|!uY&}!{N'~!v=&2Q!v593AO4S40!s]%41!v82!v-1UO3!{E%f1Q2fQ3\!uy'=!vE$!t'0f0Q1^f0!zP'42!sF&!z+5!yy/!u|$!sP't!tK$S43O3S4!wh$!tW-!t@,!wB+!w/IU!t^%5!s['|!t4&6!vP%!t1'VO3S47!~+'61z!z-$6!uk%!xL&!um6!v,$^!s+$KO2S48O4S49!v:;QO2S4:O4S4;Q!uX5!tM'!tH1!uI&!tJ-!t-+!uw4!t7&!vx,43!u\1!t5=1S!t2B!zi4!uL'!~K&4<!vw$!t>Cg01]GS4=Q1FQ1}O2S4>!#RF&F!$,x&!s?$!s1'~O2S4?!#NE-S4@Q4!u%%2zO2S4A!sR%!#4;$!s^&2z!s1,{O2S4B!si1Cg01^8S4DQ1VQ1xO2S4E!#S%$!$#r$4F!tO'x!$#>$1\Q1y!#Hy&S4G!s/'H!sN'!s\$Ig01^`S4Jg01_<S4K!t,%f1O3pB0000i272Ha!v&$7S4LQ4IQ4J!si'!t-+!vP$7S4MQ!to%27O2S4NQ!td+27!td+28!td,O!s/'P!t#&!tO%27!tO,!tI'Q!tI0!sk,!tI'R!tI'>O2S4S!tI->!tI,?!tI,T!s/'U!tI1>!tI5V!tI1?!tI3W!tI&1`O2S4X!tI,1`!wR,a!tI,Y!s/'Z!tI01`!tI5[!w71a!tI3\!tI'!#Yk,4]Q4FQ3<!tH'X!tH,^!s/'_!tH1!sd'!tO5`!tO1XO2S4a!tR1bQ4=Q!$/:&4c!vE'2O2Q4I!s4'3O2S4d!s_+!tS$eg01_`S4f!sd,gQ!#l|&!tf$\O3S4hO1!#[j&2Q1^g01`AS4iQ1Vg01`^S4j!sf,kO2!t:$!#E>&S4lg01a;S4m!sK,n!wh$bQ4dQ1[Q23!s=$!vC,og01abS4p!sX,q!vj$!t_$2Q!#]2%V!t7$Q1]!sh$\!sh/rg01bIS4s!sh,tQ4h!u<&4k!uO$!sS'ug01boS4v!sS,w!sS,23Q2!uD-x!sd$!s=$1=Q4f!#3\,y!vY,2z!vY&z!vY'!#=>%Q4iQ2zQ4j!s^-{O2Q2{!vQ/|Q4m!sG-}!|L'!s4$~!vX$B!vX${!s:$!un+50Q4p!s_,51!sK$z!vT/2z!t:$!vT${!vT152Q4s!sd-3Q4z!vP'{!vP/54Q4v!sO-5!sO,2{p,1S!sP,6!sa$=!t:$=Q4f!#7l'57!z#-}!vL%58!z#+1F!vK&1}Q4j!s\,9O2Q1~!vJ-5:Q4m!sF,;!}&'!s4$<!vI$?!s:$~!s:$!uc,=Q4p!s^,>!sJ$}!yv0}!t8$!|N$~!vH2?Q4s!sc,@Q58!u-&59!vG0AQ4v!sN,B!sN,1~Q1F!sN,C!s_$!s=%=f5g01cUS5Dg01coS5Eg01dUS5F!uP'O2Q5<eO1S5!#~o$!$82&!sA$S5Hf=Q5DQ5EQ!sY%!y:%Q4~!sY$IQ!#gP&f8O2S5JQ1[f8!sK&S5KfE!sc0!}Q%Q4FeS5LO1S5M!sf,@O2S5NQ1[f@!sN&S5OfJQ!sO%PQ4^fM!s3&QQ4YfP!s3&RQ4TfS!s3&SQ4OfV!s3&TQ4G!v#$lg01e6S5UO1Q3]Q5UO1g01ebS5VQ1=f1O2S5Wg01f@S5XQ1=!sE$f^S5Yg01gBS5Z!s;'gmS5[g01hLS5\Q5\g01hlS5]g01iLS5^!#hE$j7S5_!tH$3O2S5`g01jZS5ag01kAS5b!sL%kd!xS$`g01lGS5c!sW$KO2S5dO3S5eQ5dO3O4g01ljS5fO7g01mJQ!t[&Q5]O2S5gg01mlf0f2Q5DQ3kg01n^S5h!#Tb$!s6$o>f0f!xU$hO3dg01oj!t9$\f!$D>$5ii284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1pB012;!sr${!#Bq&Q1D!#HV%!#H[$!#I:$;f0Q1FO1i2<7__arith!sq$<i2=7__sat58!s7$=i2>!s7&6!s7$>i2?!s7&4!s7$?i2@!s7&2!s7$@i2A!s7&0!s7$Ai2B2H!s2%Bi2C2H5!s2$Ci2D3H1!s?%Di2E2r1!s2$Ei2F2q!s2%Fi2G3H13!s3$Gi2H3H1!t6%Hi2I3H1!sM%I!sk'J2H9!s2$Ji2K2r!t'%Ki2L2q!s2%Li2M2H!uT%Mi2N2H7!s2$Ni2O2H!u[%O!tn'P2H!u\%P!s+$2i2Q1q!s1$Qi2R2H!te%Ri2S2H!td%Si2T2H!tc%T!s+$Bi2U1H!s1$Ui2V!v9%4!tO%Vi2W!s7&!u+%W!s+$Ai2X!va&!sp%X!s+$@i2Y!s=&!tG%Y!s+$?i2Z!s=&!vw%Z!s+$>i2[!s=&!uX%[!s+$=i2\!s=&!tA%\i2]!s7%6!v@%]S5j!#7P+48O3S5kg020IS5l!#7f&!#Ll8f0O4S5m!#JL2!#N-'!#R76!#JP%5n!#NI$5o!#NI3!#OT[V!t$%pQ!#OF2W!#R&&!#Le%!t/>3zQ!ta3UO3f!#CI$3Q48f0O!yL%UQ3rg020eS5q!uP$4>Q4@Q4AQ4CQ4EQ4HQ4LQ4MQ4NQ4PQ4QQ4RQ4XQ4ZQ4[Q4\Q4SQ4UQ4VQ4WQ4]Q4_Q4`Q4bQ4cQ4eQ4gQ4lQ4nQ4oQ4qQ4rQ4tQ4uQ4wQ!#@G2yQ4|Q4}Q50Q51Q52Q53Q54Q55Q!#=J157Q5:Q5;Q5=Q5>Q5?Q5@Q5AQ5BQ!#:U0Q5GQ5HQ5IQ5KQ5MQ5OQ5PQ4^Q5QQ4TQ5RQ4YQ5SQ4OQ!#85,Q!#80-Q5WQ!#7t'226S5r!#6:+[Q5\!s%$]Q5Y!s=9^!tU$b!s+$`Q!#7E$3{O2O3g022ZS5sg023AS5t!sI$!#7e$VO2S5uQ11Q1wO1O3S5vO4Q5fO7Q39Q5\O1Q!tUX!t+%\O2S5wg023dS5xQ5`!t&&S5y!t,'g024KS5z!t2VwQ5s!sz,!sSB`Q5xQ!uq&uQ19O3S5{!sa&O7S5|O8S5}O8Q5gQ5i!zn$!#41$!~c%:!#92$S5!x[$1]!#T{%{O2Q1y!#M}&f1!#Av%]Q1\f2O2S60Q1[f!$[6$!#Aw'61!s/%!#9`$S62f0p,1Sfvf{O!#4f$<!#48$!#4U$!#4r$!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$!#6T$I!sJ-J!s+$K!s+$L!s+$M!s+$N!s+$O!sz-!#7x%!s+$Q!s+$R!s+$S!s+$!#7a%!s+$U!s+$V!s+$!#7F%!s+$!#7;%!s+$!#70%!s+$!#6}%!s+$!#6r%!s+$\!s+$]O2O6Q3pQ5q!#4b&!#3-~!#3-~!#3-j!s%;AQ5Ug024oS63g025[S64Q1=g026DS65!tm$h!s%'iO1O1S66O1S67O2S68Q!sT$Q!sO%66O2S69!s4&2iO2S6:O3O3g026mS6;O2S6<!#4b&O3S6=!#Eq+27YS6>!sm$!s+4!#F1$8O2S6?f9g0287S6@!}^$O4f2Q!s2,9!sR&4O2S6AO4f1!so66O2f3!s[0!sJ&!s8%f5!sT09O2S6Bf7!sW,!s$%!#6g&!#53;!s=8g028US6C!#5f[}O2S6DQ5aQ5w!#4&&6S6E!#6j+!sk@!#Hq$IO2S6F!sk$!#Hg$29!yv$6D!sH'vO2O3!s3'HQ14O1S6GO2S6HO3S6I!tI'8S6J!#85`!t1%!yQ$K!uM0S6L!#97e3VO2S6MQ5s!t9'uO2S6N!t3+O!t3awQ5x!t$&2<O2!s}+P!s}`6H!v%2Q!ttab!w1,2_O2S6R!yf'GQ3!~3$SO2S6TO3Q5sQ6F!#=Wf6N!sr$R!#>Kg!#?z'!x2%!~>$UO3!wC${!t0hw!t|$U!sr4}O8!s$,S6V!s/%!#=z@i2^4__x2!s4$^i2_4__x!#G/$_i2`4__x4!s4$`i2a4__x5!s4$ai2b4__x6!s4$bi2c4__x7!s4$ci2d4__x8!s4$di2e4__x9!s4$eQ!#8-;=Q58g029\S6W!#>z&X!#Qr%5!#[i'!#5;$Yf6!#[_+!sJ&8!#\H$6ZQ1]Q3V!#6W$[!#@:%!s\$\!sP&!#ZW$!#@f%8Q6SO2f9O2Q1]f8!s/%[Q1^f7f8O!#@[$!#@r%!sk$]Q6\!#A,+:!sT$f:!#A&/!s+\12;!s+$^!s+$_!s+$`!s+$!$,h$b!s+$c!s+$d!s+$ef0f:!$Qc$1Sf9!$qd$lo!$4I+p+03>!$w3&?f[fhf{p+02Hp+02Tp+02Xp+038p+039p+03:O!#AH$!#Bt~!#Bt~!#BtmnQ5q!#x,$!#Nz~!#Nz~!#Nz~!#4M%!#Nud1Q!#=X$s!#5v6!#KkD6!sz$1]Q4!}<%Q!#K82_f0!$Zv$+03;p+03<!#K?~!#K?~!#K?tlQ5qQ1L!#K;~!#K;~!#K;~!#K8$Q63!#JX/2hQ67O1S6`O2!s?'8Q!#J[$Q!#JV$a!#Kr':9S6bQ!#Km&:eS6c!s1%;N!s-&o!$gn$2S6dQ!#L22!s%$6`O1S6eO1S6f!#LB$gO1S6hO2S6iO!tj+!|W$!sj+6e!|`$6:O3S6jO3!u;+g02<M!s-%=6!uZ$}O2!sN&k!u^4hO1S6lO2S6m!#MT0gO2S6n!s:1f!v-09O3O3S6!#^i%!v7$O2!#Mf+O3!#3R'!#M`@7O2f4!#L>+S6pf8!#L~,8!sM&2O2S6q!#M[95O2S6r!s^2!#M^03!s6'?f6!#MThQ!#LVK`Q5aQ!#Km/s!#DMB!#K5a!#K&$!#Fm'S6t!t?D!#JBC!#Imb!#GS$!wq$uQ5sQ!#`$i`!u`$u!#IOl6FQ!#KB&!#_s+!wS`R!#L69!#a[\e!sr'!sSAe!#KY/O7!#J\0v!#J\F!#JT$!#JL$!#JD$!#J<$!#J4$!#J+$!#I|$Q!#6d:!#IZ'1!#IZ+8O2f5!#IW37!#I,'3Vf3!#be'8O2Q6ZQ1]f8!#b|%]f6!#IF%Q1^f9!#IW$7!s@%9!#I%$!$d/'Df9!#w}$6w!sx%6w!#IBb!#I<O!#I60p,2ab!#I81Q1F!#I/3Lp+02P!#I9+O!#>I$!#@_~!#@_~!#@_l!$LO1!$L''!$DY'!$K9'!$J_:3uQ3v!$I=N3~Q3v!$F\:ei2f2W!#r}$ff0O1Q2gf?!s/$3HQ1bQ3>Q3G!#sx,!u#4!$FZ7U!$FZ0!sP2!$M[0WO2O2S6xQ1^Q6xQ1X!sb$2[O3S6yO3S6z!#vaO5p!s8'|!s/&40!$B|%S6{!#vW9f0!u_&1bQ3?Q3F!uhTY!u+$!tz3Z!#x]]Z!sx%!u%2[!u%/!tx$1bQ3DQ3E!u%T]!u%8^!u%^^!u%8_!u%/D!t~$@Q3C!u%Wa!u%8b!u%^b!u%8c!#|`+1!$hl%!u%'!$Op%XQ!$#;-!u5Je!u58f!u5^f!|w/|!sX41W!$u<%f1!|d+!s$'!tM'g!$#D1!$%l$2k!sj$!$u|&f0O2S6|!$Hu%0126f0Q1Xf9O6!sK,!$CY$6}!#;,$!sn/!$vo$6|!$vc$3B!sk+2Q1Xf:O6!sH'}!sH,!$D~2!#U<3!#G-%!#F~+!#?aE!#BH'!#>u9Q4If!$,-$<O3Q4a!$UO8!$U8Ih!x]+S6~!w9/i!x`^iO2O4S70!xc@6}!#6A&71O3S72!xa1jO3S7!xd1!$UB9!$Rj'4;Q!u:5!sj9!$TdYh!|'8!t5=!$TdC!ve@!t<$S7!|J'4<Q6y!|$3!tJ>W!tJB!t#+5n!uh9!#;--!tFF5jQ5kQ!$4?7!$4/4!y3+5nQ!xn%5!xn4!z>\j!u,$!yh3k!$3iL74Q!t^3i!$3i:6xQ5q!w5$!#[G~!#[G~!#[Gep-0!s%%!w\%!s%-!#[G1i!s/'n!#[7/76!sP&76!#X0O6qf5!#W:,!s22!sO/A!sO;!#X@3!#XF-3O2!t/Kr!t/=!#XO[!#8}F!#}K'5O!#</$5fO7S77!#Y1I!#zp,1HQ6GO1O2S78!#YA+79!#wrh78!#UI%!#W<Ky!#X]f2!uJ+:Q5aQ!uP+S7;!#Z-C!$'>V`!$'327<!u=D!s=9!s_/!#Wo9!s=977g02=_S7=!sE7f7O6O7!sb<!sZ98O6!tSR5yg02>CS7>!vcV!yJ+:!yJ&!$'c$2O2S7?!#Z8H!sX%4O2S7@!#\X/O7O7!u];9O6!sG%O8!z:a!|d$6K!z&+A!su,|!#[j-!#[cZi2g4__p!$Po$gi2h4__p!#F/$hi2i4__p!#;,$i!#7@;60!#[C%5!#ZF&!#[3%1!%s7$!$?K+2O!%<1%f6f7O3!s2&4!#\9$!$#O&!$#L+!s<1bQ1bQ5Jf;O2Q1bf<Q!%@<,f6O2!%@7'!#\_%!%@1+f6O!%-a$!%fo%!sx'!s`$7O2S7B!$#'+!$k6$f7!#\gV!#\[Bg!s+$h!s+$if0Q3EQ3?Q3=Q1XQ2k!#It+p!%QO%f5f]f`fgfof~p+01PO!#Ys$!#v&~!#v&~!#v&mrQ!$NH~!$NH~!$NHm5~Q!$HQ&p+01K!y:%!$HW~!$HW~!$HW~!$HW~!$HW~!$HWf!#Gy<!s%8!#|W9!#{Q2lO1O1S7CO1S7D!s2%EO1!#yn+!s^$7EO2Q6n!#Hm'!t+'<!s/,6=!#M5$!#HpD?f<!#G>,!$HM-<!#H?5:O2!sV04!#HwC6B!#yf-S7F!$H|/!t27;!t22!$I80<O2!$I5T!$FUD!#GmD!#A`\6K!#H+'!#AUI!#AJ$!#@/,G!#H^D!#@S-!sH:!#GyZ6LO6S7H!sdDO!#GqZH!#Gq[!#DY:>O6S7I!#GoS?!#GoS7A!y0b:!y037G!#G&>@!#G&5!$FF&!#F5b!s+$!#zr/!s+$ei2j5__x1!#YW$ji2k!s5$!#F]$ki2l!s5$!#F^$!%Bf$g!#Fj$!#FbA!s%8!$FP6<O2!$FM/6]!#E>%<!#EN'!#E~'9f<!#E~09!$0g$[!$Ec%S7J!t/&=f>!#GU'<!#G?2]Q3V!$F\$!sF$>!$Ga$7K!#Gb3NfD!#Gb$E!#Gb/?!#Gb-?fA!tb1!%Vx%fF!#Gb5>O2S7LQ7K!sc&=!#}t$>!#}t$=f!%2_&^f<f=O!$HM/>O2Q7L!#HE+?!#HE$?!$HJh!#Hu`!$Hh5!s+$j!s+$k!s+$l!#IG?f:!#II5!$IM?R!#@7%f?f5f\!#Ik%|!#Im%p+02\p+02hp+02lp+03Lp+03Mp+03NO!#BW$!$IZ~!$IZ~!$IZ~!$IZ~!$IZ~!$IZ_6^Q!$GM/Op+03P!$GM~!$GM~!$GM~!$GM~!$GM~!$GMc!#;-'!#;1B!#Ht$!$G'%Q!$F~&!$Ey27C!$Ey$!$Et-Q!$EZ17D!#J:+mQ!$D{Ypf9!#H=,9Q!$DU5!#JK'5!sP1!s2/!sI%!s8%f3Q7F!#HjIs!#FXe!#ErDt!#Er~!#ErP;!#f`U<!#EoW!sr9=!tN$7I!#Dv4v!#Dpz!#DC4i2m4__p!$dh$m!|IK!$AA06Y!$A:/7BQ6Z!#B~+6[!sR&:!#CB%M!#CB2!#A[$<!#B;&bf!%}C/f;O2f@O2!&J_&!t4'JQ7MQ1]f:!$B&'8!#dm$]Q1^f;!$d[/;f<O!$B&0;!$B&$7N!#CL$7N!#Bzn!#BbZ!#BP/!s+$m!#BV%C!#BY+!#BS4!$Bj<`!#BF6`p+02d!#BP+O!#;5$!#<'~!#<'~!#<'ki2n2P!tJ%ni2o2W!u:%oi2p3W4!%9B$pQ2kf9O!$mc$p!s+$oi2q3WP!#NS$qf1f0O2n201100001012!s/$0!sF%U!sF'10!sF9i2r3ALW!s3$r!ssCi2s2_H!s2$s!sR?2121Q2!$EGgw!$EGQ41!$EG;!u-$ff0O1i2t1ei2u1nn10212012201021112t1112u!u:$!u@%2!t4,!%o-/!%oy93d!u70!$/>0g02>gQ1TO1Q3sO4!%g\$Q3ig02@6!s>$S7O!%MV$!%go3Q7O!%j}+!%gh2!vB+4!us0PO!%jz9!$11QPO2O4Q!%if&!u,'jQ3vQ!%iDAQ!wE+!ve-f!ts=!%rW$P!%rW1QO3S7P!so-3g!sd/!sA,!wh0>!wJ$e!%~x$7QO4g02AE!z#-!sA$5!$M3$2ZQ7Q!%{w+!s}0f5O1Q3YQ3ZQ3[f4f0O4O4i2v2MG!yk$v!{y1!|z&0!{y,i2w2WM!sL$w!s+$3!sR=!|M%i2x2A!#4k$x!t+%i2y3IWP!s3$y!se+1!se5!}`%z3IW!#Z9$zi2{3IW!#ZU${!}n+0!#37@0!t$<|!%kz$012|!sSE}2SI!s2$}i2~2S!s>%~!#4dK!s~;302S8pB0130!tR=i312IV!sL$1i323_H!u,$32!uz2!t,633_H6!sS$3!sSE43_H5!sS$4!sSE53_H4!sS$5!sSE63_H3!sS$6!sSE73_H!x`$37!w^D383_H!y$$38!sSE93_H!s3$39!sSC!s+$s!x-?2!sy$:3IDS!sy$:i3;3CF!|X$3;!u]E<3AN!u0%<!sSE=3AN!u0%=!u]E>3SCH!sS$>!sSE?3FR!~0$3?!sSE@3RAE!sS$@!sSEA2T!~D$3A!sREB4SP1!zg%B!sTEC2AB!sR$C!sRED4SP!sT&D!sTEE4LOS!u+%E!sTEF3ATL!sS$F!sSEG2ST!sR$G!sREH2MI!sR$H!sREI3AUX!sS$I!sSEJ3ERR!sS$J!sSEK3AEF!sS$K!sSEL3LB!t$%L!sSEM2H!w'%M!sR?!|p%N2O!|5%Ni3O2!{l&Oi3P2O!s2%Pi3Q2P!sJ%Qi3R2!#E&$3Ri3S2F!{B%Si3T4nout!s4$Ti3U2m'!s2$Uo").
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
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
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
                      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *; lia]|].
        constructor.
      - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
        destruct IV as (_ & _ & _ & (IW1 & IW2) & _).
        destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
        destruct WBK as (blkW & LBW & EW & ENW). pose proof (bmap_In _ _ _ _ LBW) as INW.
        constructor; [| constructor].
        right; right. exists blkW. split; [apply in_or_app; right; exact INW| cbn [fst snd]; unfold HookU.HOOK_HDR in *; lia].
      - apply Forall_forall. intros iv Hiv. exact (proj1 (hregs_facts iv Hiv)).
    Qed.

    (** the client frame: wl0's writes as at hp = 0; the header's inside zi2X's header clause (the INPUT record's hfp) *)
    Lemma infl_rpres_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' -> 0 <= nout <= out_cap ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) m m'.
    Proof.
      intros m' nout MU WM NO ESB EWB. open_pre.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL.
      eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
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
      - apply Forall_forall. intros iv Hiv. left. intros a Ha.
        right; right; right; left. split; [exact HP0| exact (proj1 (proj2 (hregs_facts iv Hiv)) a Ha)].
    Qed.

    (** the image side at the exit: every write off the image (the header's by H2), so the     / errno cells, the aux
        vector, the pristine segments and the stack carry over *)
    Lemma infl_image_Rh : forall (m' : mem) (nout : Z),
      munch (wl0 nout ++ LH) m m' -> wmono psegs m m' -> 0 <= nout <= out_cap ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      pv + ZSTRM_SIZE' <= ab -> outp + out_cap <= ab ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) /\ rw_cells psegs m' RERRNO [C4 errv]
      /\ rauxv_ok m' ab /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp).
    Proof.
      intros m' nout MU WM NO PVI PV0 (OP0 & OUI) PVAB OAB. open_pre. unfold ZSTRM_SIZE' in PVAB.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IV).
      destruct IV as (_ & (S0 & SI) & S47 & (IW1 & IW2) & IWP & _).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. unfold ZSTRM_SIZE' in PVI.
      unfold IS_SIZE, ISLayout.isl_SIZE in SI.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      (* every write is off the image, and below ab *)
      assert (FO : Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) (wl0 nout ++ LH)).
      { apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
        - repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). constructor; [cbn [fst snd]; lia| constructor].
        - apply Forall_forall. intros iv Hiv. exact (proj1 (proj2 (proj2 (hregs_facts iv Hiv)))). }
      assert (DJ : forall A n, AddrU.img_lo <= A -> A + n <= AddrU.img_hi -> 0 <= n -> disjoint_from (wl0 nout ++ LH) A n)
        by (intros A n H1 H2 H3; exact (disjoint_offimg _ A n FO H1 H2 H3)).
      assert (OFF : forall a, AddrU.img_lo <= a < AddrU.img_hi -> outside (wl0 nout ++ LH) a)
        by (intros a Ha; exact (outside_offimg _ a FO Ha)).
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
      { pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & WBK).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBS))))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        apply Forall_app. split; [unfold wl0; apply Forall_app; split|].
        - unfold RAUXV_CELL, IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in *.
          repeat (apply Forall_cons; [cbn [fst snd]; flia|]). apply Forall_nil.
        - destruct (Z.eqb_spec W 0) as [W0|W0]; [constructor|].
          destruct (is_window_blk sT) as [bw|] eqn:EBW; [| exfalso; exact (W0 (IW2 eq_refl))].
          destruct WBK as (blkW & LBW & EW & ENW). destruct (IWP W0) as (_ & _ & (WP0 & WI) & _).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkW HP (in_or_app _ _ _ (or_intror (bmap_In _ _ _ _ LBW))))
            as (RW1 & RW2 & RW3 & RW4 & RW5).
          unfold RAUXV_CELL, HookU.HOOK_HDR in *.
          constructor; [cbn [fst snd]; flia| constructor].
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

    (** ZiInflProofU.infl_regs_R *)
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

    (** zi_hook_post's frame half at hp, over the exit record (ZiInflProofU.infl_post_R_frame) *)
    Lemma infl_post_R_frame_h : forall (m' : mem) (WL : list (Z * Z)) (rcv : Z)
        (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop),
      munch WL m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) -> -2^31 <= rcv < 2^31 ->
      RHEAP st (LB ++ LBL) m' ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (d_alloc_n d)) ->
      rw_cells psegs m' RERRNO [C4 errv] -> rauxv_ok m' ab ->
      rpres (LB ++ LBL) (bv_unsigned sp) (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) m m' ->
      P m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [] ->
      zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
        (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      intros m' WL rcv t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' P MU WM MI' ST' RV HP' AEF' ERR' AUX' RP PP.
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

    (** the R post's P half at hp: the exit twin sJ at the head witness hp (du_srep_exit_h), the header (its hrep at the
        exit record given) *)
    Lemma infl_post_R_Ph : forall (m' : mem) (sJ ist' : inflate_state) (zr : ZRet),
      StoreOk.mem_grows m m' -> wmono psegs m m' ->
      FL_IREP m' (IP pv S W) (iset_head sJ hp) -> is_head sJ = is_head sT ->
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
      ZtHrepU.hrep m' HA (is_head ist) hdx ->
      (fun (m' : mem) (L' : N -> option block) (nb : list (N * (bptr * Z))) (fr : list N) =>
          fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
          /\ srep_inf m' L' HA pv (zr_strm zr) ist'
          /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
          /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                 CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
          /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
          /\ (hp <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hdx)
          /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        m' (bmap (d_blocks (sd_alloc_n d (d_alloc_n d))) LBL) [] [].
    Proof.
      intros m' sJ ist' zr MG WM IR EHJ IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL SQ' RQJ EBL OUTC CR OL FB HRP. cbv beta.
      destruct (ZiInflHdXU.du_srep_exit_h _ _ _ m m' _ HA pv z (zr_strm zr) sT sJ S W hp inp (zlength inb) outp out_cap
                  _ _ _ _ SAt CUR MG WM IR EHJ IZ DT MSG R1 R2 R3 R4 RG IV ESB EWB EWL) as [SAt' CUR'].
      split; [reflexivity|]. split; [cbn [map app]; rewrite EBL; apply Permutation_refl|].
      split; [exists sJ; split; [exact (conj SQ' RQJ)| exists S, W, hp; exact SAt']|].
      split; [exact CUR'|]. split; [exact OUTC|]. split; [exact CR|]. split; [exact OL|].
      split; [intros _; exact HRP| exact FB].
    Qed.

    (** THE R POST at hp: J6U's exit (ICall6h.inflate_fl_Rh with the frame narrowed to the exit record, F3), the header's
        hrep6 at the exit record, the model's facts, the placement premises (the output apart from the header: OHF) *)
    Lemma infl_post_Rh : forall (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                                 x25 x26 x27 x28 x29 x30 x31 : word) (m' : mem) (nout : Z) (sJ ist' : inflate_state) (zr : ZRet),
      0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
        (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6h.hregs6 hp hb hdx) ->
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
                (zr_strm zr) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook ->
      ExSmallIface.holds Segs6u.s6u_segs m' outp (zr_output zr) ->
      MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      isk_ranges sJ -> isk_inv sJ S W ->
      is_self_blk sJ = is_self_blk sT -> is_window_blk sJ = is_window_blk sT -> arr_len (is_window sJ) = arr_len (is_window sT) ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> inf_blks ist' = inf_blks ist ->
      is_self_blk sT = is_self_blk ist -> is_window_blk sT = is_window_blk ist ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> -2^31 <= zr_rc zr < 2^31 ->
      -4 <= zr_consumed zr <= zlength inb -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      InflHdS.hrep6 m' hp hb hdx ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepU.hfp HA (is_head ist) hd a) ->
      zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap hp hdx) d st LB LBL m
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (d_alloc_n d)) st
        (fun m' L' nb fr => fr = [] /\ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist')
           /\ srep_inf m' L' HA pv (zr_strm zr) ist'
           /\ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
                            (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
           /\ (exists junk', rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                                  CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
           /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
           /\ (hp <> 0 -> ZtHrepU.hrep m' HA (is_head ist) hdx)
           /\ Forall (fun b => 0 <= b < 256) (zr_output zr))
        (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (ret_pc ra) fc None m' (seg_rom psegs)).
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHU ()) [] "#8hvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3p'4g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:Q!s%~:g002;S1;Q10Q11Q15!ta%<O1pB1!uB$=g002]S1>g02AaS1?Q1?g02CGg00C@S1@g00@iS1Ag00@KS1Bf3O2Q1Af3p,7out_capO2O2g003;S1Cp,1mf5g004DS1Dg004aS1E!t\$>O2S1Fg005AS1GQ!s1%aS1H!sD%g006AS1IQ19g006gS1Jg007DS1KQ19p,2spO2S1Lg007nS1M!w828LS1N!s4$N!s%$!wD&OO1S1PO1S1QO1!s$%S1RO1S1SO2S1TO2Q1SO4S1UQ!tb$Q!t]'Q!tX$p,2pvO2S1VQ!t@0P!sq'WO1S1XO4S1Y!sg:4out!u0$Zf4O4g0091g00:>g00;P!t-$p,1Sp,1WO3S1[g00<bS1\!t>'!u>&]g00=?S1^p,2sTO1O2S1_O2O1S1`O3O3O3g00>^p,2hpp,2hbp,3hdxO3S1a!sD&\dS1b!y'$2D^S1cg02EiS1dfUfTfSfRfQfPfOfNfMfLfKfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f8f7OOg02G0S1e!yx$N!u'/fO1S1g!u@$3O1g02GSS1hg02GoS1iQ!sA,O2dO3O2p,2raO3Q!tu$Q1cQ1dfV!tm_OOQ1e!t6$]Q1hQ!tB&]!t=,sp!t=2W!t?_!t=,!x&%!uv$jO1S1k!tM-k!tM&!y7%g02HRS1lf4O1O2O3!}a$gO1S1mg02IhS1nQ1mf0!yt$m!t--!{J,o!t'-o!t'$!sS44O1S1p!sN-p!sN95O1S1q!sN-q!sN9N!sy&rO1S1s!sV-s!sV92Q!sQ%tO1S1u!sV-u!t-<!sV$vO1S1w!sV-w!t-<j!v'%x!sS-x!t'<!w[$yO1S1z!sV-z!t'<N!x;&{O1S1|O1S1}!s^-}!t6<!sV$~O1S20!sV,20!t6<2!t<'!xI%2!s'$2O1S23O1S24!sk-4!tC;!sV%5O1S26!sV-6!uS>!t6%7O1S28O1S29!s^-9!t6<!sV$:O1S2;!sV-;!sV$g00V7S2<Q1mO1S2=!#4R$!s$;!}90ZfYfX!}?[OOf1O2!sp%p,2ra!~C$p,2gpp,2t!s'$0p,2t1p,2t!~a$0p,2s1Q1V!#7X&5flush!~~$a!s'$3p,2a4p,2a5p,2a6p,2a7p,2s!sf$3p,2s4p,2s5p,2s6p,2s!sD$8p,2s9p,3s10!s+$!tB$3p,2t4p,2t5p,2t6!u$%S2>O3!#='$i201rpB1120!v6$>f9g02J?S2?Q1>g02KLS2@f6!#36$g02Lff;Q1[g016cS2Af9p,2hp!#3S$b!sY$12cS2Bf:O1Q2B!#98&3g02N8S2Cg02OLS2Df=p,2pvg00AES2Ep,3inpg02P^S2Ff9O!vw$JQ!tU$!sC$bO2S2GQ!sC+2E!#;5%f<!sQ$!#>a+f<O2g02R:S2Hf9O1p,1S!{Z-N!s%7!s>%2Q2:!{r%I!#=W&!s$1S2J!sp=!s;'!sc=KO;g02SRg01;6S2Lf>!u:&Q2@f:O1O4g02T^Q2Lf?!uW$2pv!t>-|!sp&2g01<HS2MQ!s%'g01<gS2N!t5%OO1S2PO1S2Qg02UfS2RQ2Hf;!sc$5g01AVS2Sf>O1g01HCS2Tf?!#>V+Q1bg01K\S2Ug02WCS2Vf@O1Q2V!x;+!xY$;Q2U!sh$LnS2WfAO1Q2W!sI1>g01=FS2X!s1%>^S2YfB!x,%XQ1>Q2Y!#?I+2Z!y<$XefBfCO2!sg$EQ1>!#CS$2[g02Z=S2\fDO1Q2\fC!t5&g01X9S2]g02[GS2^O1g02[eS2_!sP%_p,3ist!tc'2U!u@,!s0$!sC'S2`!uN-!uB,!s0$!sh/1;Q1!vZ$2]7g02^KQ2HfF!wA%a!s>$_bS2b!uV$DQ2a!#<Z&@Q1AQ1Bg02`DQ2HfG!sY%cO2g00?oS2dQ2cQ1\Q1]!xc$8O1S2eO2S2fO2O2!sg/a`Q2HfH!sg%gO2Q2dQ2gQ!sO5c=Q2Hf!zO$S2h!sO&h!sO0g02dV!tE-!{3%!yZ$iO1S2jO1S2kO2S2lO1S2mQ!yd%J!sz%n!sz&nQ2l!tK-2mQ1lfK!xY%d!s2&!sI0g02;oS2o!#=s$2pQ2FfL!~U%A!s2&Q2G!#Ie%d4S2q!xz%!uT+f0O2S2rQ2df0!|3-8!tf%s!w<$2i211bpB0121S2tQ2@fM!#4<%e3fR!#F@34g01IVS2u!tS$!}7%g02fCS2vO2S2w!#<&0!s%1!tB$!~L-x!s/'y!uK%!sa>!s%0W!s\%zO!#3J5O1S2{!#JG%!vy&B!s5&g02g`S2|p,2LBQ1L!#3D$2vO4!uC$wp,2ab!wD%!s]&!#JL&2}Q!uh,!s;$!#N--S2~Q!u9'2{!s\+O2S30O2S31Q2|Q1Dg00E0S32!tM$p,3LBLO3S33!tX$!s{34!x4+!t8/Q2d!s5,!yC+!x`&!#8<&0!sN$f0Q2~O2S34O2S35Q1@g019TS36g02i=S37!uu$f1O2O1Q!s<$jRS38g00ncS39g00GXg00HiS3:g00J7S3;g00K=S3<p,1dO4S3=!u=&2S3>!#3N,f1O3O1O2S3?!#<3&21apB112!vC%~!w1+>Q35!tL%kgS3@p,2HAQ2B!sp'p,2hdf1O4!#S&&!sk%g02m;f|f{fzfyfxfwfvfuftfsfrfqfpfofnfmflfkfjfifhfgfffefdfcfbfaf`f_f^Q1lfYO1!#@f&OT!vc$bQ1:f|!#Lh'!s8'{p!#Kc&!s8'zp,2g!s80yp,2t!s80up,2s0!s8/tp,2s1!s8/s!#@u$!t\&!#5]'!sB$kp,2s!s80jp,2s3!s8/ip,2s4!s8/hp,2s5!s8/gp,2s6!s8/fp,2s7!s8/ep,2s8!s8/dp,2s9!s8/c!#As$O!#DO%fb!#A}$O3O2!s$A!si,}!vy4|!vy4{!vy4z!vy4v!vy4u!vy4t!vy,Z!vy3l!vy4k!vy4j!vy4i!vy4h!vy4g!vy4f!vy4e!vy4d!vy2c!vyIg02o2S3Ap,2rcg030QQ3@Q3>!|U$!#Wt%3ist!#3f3!#7~%3hdxO9S3Bp,1!x^$t!#4K,p,1m!#I'9!#Ht%p!#HCXlo!~]$Q1lf[O1g031hQ3:Q3;Q!#3`$g00aF!s80O4S3CO5S3D!ts$Q1=Q2^Q1;Q32!#^{'3EQ2]Q1E!s@$EQ3!#]z%3FO2S3GO1S3HQ2]Q2^O1!w>&!s4&f0Q2<!s0$O3S3IQ1@g033;S3J!sq$DQ2^g01XYQ3G!s1%Y5S3KQ2^Q3FO2f1O4!#Ay/S3LQ2_f`!#AC$!sr$fS3Mf3f2!w],Q2Hf_O1f`O6!sJ%5:S3Nf3!sC&!#Id%Q2Ff_!#I_'G!s5,!#9}'!#Iu$Q2@!s?%S3O!#Ia1Q3OO2!t3'6WS3P!vD$<O1S3QQ3Qg00QES3Rg00MVS3Sf4!t$'1Gg00ScS3Tg0371S3Ug038;S3V!t@&`!#H7$38[S3W!s7'!t{$GQ3TQ!sV$9hS3X!t_1!u$+!sf$O2O1!#:P$<Q3TO1O3O3O4i235junk'pB0123!#3H%!#An$!v4/A!s2&!#A>%!sI&3O!#;z/1@Q36!|f$>!{]$Q1BO3!z6$:Hf4!#9h4!#@v$!yl'YQ!#B6$!#AR$_O!}J6i242fr!ty$4i252n!#B-$5i262L!u9%6i272m!s2%7g03;]S3ZQ1df~f}!#:f\OOp,2FRg03<dS3[!#6Z$1p,2fcg01NRS3\Q1:O1S3]f_g03=oS3^Q3SO1O7ONf!#R/$:p+01@!#7>%g01W[S3_Q1:!s8$Q1:!sK%!#Ud%0p+01A!sX$!u1[!#_}/3O1Q1hO3S3`!#bO81p+01B!tDc!#bX0O3S3a!#bO82p+01C!tBf!t@,k!t@&bO2!#:/+`!#:/&mQ!#b07o!s[$!s:1p!s:6q!s:6s!s:6u!s:6w!s:6x!s:6z!s:6}!s:520!s:64!s:66!s:69!s:6;!s:%!#]DBS3c!x105p+01Fp+01Ep+01D!x@eOOS3df1O2Q!#[]+!#[X&@!|R,E!yg&S3e!s>0D!#@^2!t`%!#@a2~p!#@a2}p!#@a2|!yX,b!#@a2tp!#@a2sp!#@a2rp!#@a2qp!#@a2pp!#@a2op!#@a2np!#@a2mp!#@a2l!#@a1k!#@aFS3fO2Q!#@_%Q!#?~~!#?~@cO1Q!#?S,3EQ!#>|03I!s+$JQ2^Q!#>-$h!#>-%Q!#>%6gO1fhO6!sE$!#=|7g!#=|0g!#=|:!s?$S3g!#=|3g!#=|%Q3PQ3Q!s%$RQ!#=e0!#='$Q!#=V'h!t3$!#=Q$h!#=Q1Q!#=L;h!#=L<!#=C:g!#=C,g!#=C3g!#=C3!#<a0g!#<a6!#<[$!#<U$!#<O$!#<I$S3hQ3ZQ3dp,2FRQ!#;Z0Q3]fgQ!#;H,!#QS&82EK!~/$8i293E1!~<%9i2:2E2!s2$:i2;2E1!s2$;i2<2x1!t?$<!{C%!#iX-!#;b^fbOOQ!#;Q9!t++!#<mc!#;C9!t/+!#<]f!#;50_!#;5+!#7T0!tB+!#7Rjfg!#n2%!#7Q?Dp!#Q'1!#79&!#7N3B!#7N3}p!#7N2|p!#7N2{!uq,a!#7N2sp!#7N2rp!#7N2qp!#7N2pp!#7N2op!#7N2np!#7N2mp!#7N2lp!#7N2k!#7N1j!#Q1H!}`$eQ3f!#7T~!#7TU!~_%!yp-!#>Iq!#3_G!#H%-Gp!z&&!#G|&sp!{e$!{q8!#EW$Jp+01Ip+01H!sh%!u=iOOS3i!|':!tV31!tQyfl!~z4g!|/'!tQ'3i!#4P?f3p+01Kp!vF{!#7$2!~k-L!#3$%S3j!s>0K!#3'2p!xf'0!s;2Fp!#311!t|$!v',j!#342|p!#342{p!#342zp!#342yp!#342xp!#342wp!#342vp!#342up!#342t!#341s!#34DS3k!#CZ~!#CZKk!#CZSp!#CZ>oO1fp!#CZ>o!#CZ0o!#CZ:!s?$S3l!#CZ3l!#CZTp!#CZ,p!#CZKp!#CZTo!#CZ,o!#CZ3l!#CZAo!#CZPm!#7y,!#OF$M!}E%!~g|!#86<o!#Do4!#DD$!#DV$!#Dh$!#D{&=2x!uM%=!#A1:!{U$!#6i{S3n!#8>H!tV+!tQrfk!#8>3f!#8>3n!#Eh@!ti'!#;\{!#8>;K!#D@6J!#8;6Fp!#8;5Ep!#8;5D!v$,i!#8;2{p!#8;2zp!#8;2yp!#8;2xp!#8;2wp!#8;2vp!#8;2up!#8;2tp!#8;2s!#8;1r!#DIF!~M$jQ3k!#8A~!#8AU!#3L/p!yk'!#3O~!#3OM!#D_-N!z4'!#D_&g!#D_$b!{~6!#eg$O!s]%!uE~fs!#QOB!t\$1p+01Pp!ta~!ta,!#R#B!t_$2p+01Qp!td~!td0!#5C3p!#RW@!tr$5p+01Tp+01Sp+01Rp!u%~!u%/OOS3o!#S2DS!#5F%S3p!s>0Op!#5I5Np!#5I5M!v-,r!#5I1p!#5}&!s;3!}k$3!s;2Cp!#5R1!uV%!#5U1!uf%!#5X1!uv$p!#5[2~p!#5[2}p!#5[2|!#5[1{!#5[BS3q!#Fn~!#FnKs!#FnSx!#Fn>wO1fx!#Fn>w!#Fn0w!#Fn:!s?$S3r!#Fn3r!#FnTx!#Fn,x!#FnKx!#FnTw!#Fn,w!#Fn3r!#FnAw!#FnPsQ3ZQ3o!#90:w!#EY98!#ES,:!#c1&>2x3!s~$>!#4,8!z:%!#96~!#96$fr!#98F!t\+!#:q~!#:q-!#EOC!t_'!#:t~!#:t1!#98/o!#98D!tr+!#96~!#964fw!#eAFR!#GU6Np!#925Mp!#925L!v$,q!#925Dp!#925Cp!#925Bp!#925Ap!#925@p!#Gd2~p!#9/2}p!#9/2|p!#9/2{!#9/1z!#GdDQ1@Q3pQ3q!#95~!#95U!#4@$!z28!#@G~!#@G;!#5pG!#Gz-U!zD'!#Gz&t!#e[=!uW,!#Dn$Xp+01Wp+01V!sr%!um~!um4OOS3t!#TsN!u-$1p!u%~!u%Cf|!#4t3w!#UK3t!#6zI!#fm$Yp!wN~!wNF!#U{=W!}'$O3S3u!s>0Vp!#4}5U!v1,z!#4}5Mp!#4}5Lp!#4}5Kp!#4}5Jp!#4}5Ip!#G15Hp!#5$1p!v%$!#5'1p!#X$&9!s;2E!#510p!#70$!#54>S3v!#G;~!#G;K{!#G;R!xt$!#G>=!y7$O!|~$A!#GD=!sM&!#GG,!s8,!#GJ4!sB+S3w!#GM3w!#GMS!u:'!#GP%!s5'!#GSG!sb+!#GVO!ue-A!s5,!#G\1w!#G\@!sj'!#G_Mx!#:E7!#Sh$[p+01Zp!#3S~!#3SB!#:W;p+01@!#h#N?2x!uw%?!#DGD!|Q$!#8]~!#8]ES3y!#:bR!u-+!u%~!u%=f{!#:b3v!#:b3y!#J^J!uA'!#?0~!#?0E!#:b;Vp!#H^5Up!#:_5T!v-,y!#:_5Lp!#:_5Kp!#:_5Jp!#:_5Ip!#:_5Hp!#:_5Gp!#:_5Fp!#:_5Ep!#:_5D!#:_4C!#HmBQ1@Q3uQ3v!#:e~!#:eU!#5L9!z3+!#5O~!#5Os!#I'-Yp!zT&!$/`'0!|p$!|vE^p+01!t'$\!#j@$!uu~!uu7!#X9L!u$'_p!u,+!#I3$!w|~!w|7!#XZL!u$'`p!u,+!#M=$\p!u,~!u,5!#7F2p!#@7'3!#;ZLcp+01bp+01!$#?%!wN-p!uJ~!uJ'OOS3z!#Y;D^p!#71$S3{!s>0]!ut0C!#775Up!#775Tp!#775Sp!#775Rp!#775Qp!#775Pp!#775Op!#775Np!#775M!#774L!#77>S3|!#Jn~!#JnJp!~L$!#JqUI!#JqAH!#Jq$I!#JqAH!#Jq3H!#Jq=!sB$S3}!#Jq3}!#JqWI!#Jq0I!#JqNI!#JqWH!#Jq0H!#Jq3}!#JqDH!#JqP~Q3ZQ3z!#:^=H!#kUN@2x8!t%$@!#4MF!#42-!zs$!#=[~!#=[8!#:iT!#6<-!u''!#<n~!#<n9!#:lP!#8F-!u''!#<q~!#<q9!#:o2@!#:oR!#:j$p+01`!u>+!#:m~!#:m0p!|n$!#m+E!w'$!#Jz2\!uq0B!#:l5Tp!#:l5Sp!#:l5Rp!#:l5Qp!#:l5Pp!#:l5Op!#:l5Np!#:l5Mp!#:l5L!#:l4K!#J}@Q1@Q3{Q3|!#:r~!#:rX!#5Y$!#AzGp!z1'!#A}~!#A}7!#7FJ!#J~-!|0$1!#J~-1!|n$!|zKhp+01gp+01f!uo$!#G,$!v,/!#GM0p!v,rOOS40!#YM[!u/&+01e!u4%1p!u/~!u/0p+01M!#5E6H!#YY240!#7oRip!w`,!uM$3p+01dp!w`~!w`0!#Y\=e!ub0K!ub%S41!#5p4!#592\p!#595[p!#595Zp!#595Yp!#595Xp!#595Wp!#595Vp!#595U!#594T!#59<S42!#H}~!#H}NL!#H}VQ!#H}AP!#H}$Q!#H}AP!#H}3P!#H}=!sB$S43!#H}243!#H}WQ!#H}0Q!#H}NQ!#H}WP!#H}0P!#H}243!#H}DP!#H}O44!#:J@kp+01jp+01i!ym$!#UK$!#5\%!#3-~!#3-%!#:G?P!#lpNA2x9!uk$A!#:OL!#8A2!|c%!#8D~!#8D5S45!#:R[!wo/!u70!u2~!u2,p+01L!#:U6G!#:U35!#:UR!#?22!uP+!#?5~!#?52!#:X;d!ue0J!#Hh5\p!#:U5[p!#:U5Zp!#:U5Yp!#:U5Xp!#:U5Wp!#:U5Vp!#:U5Up!#:U5T!#:U4S!#Hh>Q1@Q41Q4!#:[~!#:[Y!#5BRp!yi'!#5E~!#5EZ!#Hf-g!z+0M!z+&3_!|S$!s@-N!#;f$6!s>$!|qEnp+01mp+01l!v-,!#m5$!}4/!v:|!#Y@Top!u,,!u$,!x2$!#Fe-!u,|!#Y=S2!vl$!u,&!u$,2p!zH,!u,~01V!#7D6Q!#Y:Q23p+022p+021!u;-5p!yU,!|l2!uJrOOS47!#Y:Dep!#6q$S48!#7S0p!#6t5cp!#6t5bp!#6t5!v0$!#6t2`p!#6t5_p!#6t5^p!#6t5]!#6t4\!#6t:S49!#JI~!#JINT!#JIVY!#JIAX!#JI$Y!#JIAX!#JI3X!#JI=!sB$S4:!#JI3:!#JIWY!#JI0Y!#JINY!#JIWX!#JI0X!#JI3:!#JIDX!#JIP;Q3ZQ47!#:@=X!#lHNB3x10!t&$B!#8&F!#3P-!zt+Q46p!#:$~!#:$%p+01S!#:,T!#</7!#6i/OO1O2p!#<?~!#<?2!#H4P!#<?7!u80!#Sz%<p!#<R~!#<R2bO2Q4<!#:AN!#:<%+020!u?:S!wQ'!#:L~!uK+!#lbFdp!#JA5cp!#:K5bp!#:K5!u}$5!#:666!#:667!#:668!#:64!#:K4\!#:K4[!#JA<Q1@Q48Q49!#:Q~!#:QX!#58$!#@vQ!y[0T!y['!#A-~!#A-,!#72J!#JL/p!ym&!#l4'2!|M$!|YK8p+027p+026!u|:Y!~r%=!}/3!#3W1+01l!#FieOOS4>!#XpZ!u?'+025!uD:!#>i%?!u?Ap+01k!#K1e!#55'?!#7H-4>!#JwR9!wq-!uN9Z!zj&!{=0!uU6!#m#$!{,`!#Xx=lp!#4~$S4@!s>0kp!#5%5jp!#5%5ip!#5%5hp!#5%5!{`$!#5%2fp!#5%5e!#5%4d!#5%8S4A!#HL~!#HLN\!#HLVa!#HLA`!#HL$a!#HLA`!#HL3`!#HL=!sB$S4B!#HL3B!#HLWa!#HL0a!#HLNa!#HLW`!#HL0`!#HL3B!#HLD`!#HLPC!#::@;p+02:!~X%!~N9\!w;%D!#5B$+024!~[<!#Tje!#::?`!#l#NC3x1!$7i$C!#:CL!#7}8!#7kG!}B%!#7ndS4E!#:4[6!wk-!x<9W!x<%F!uBB!#63&!#K'd!#:7'F!#:7/E!#:7R!#>}8!#>kG!u?+!#>na!#:';!&2r3p!v^'4!#9k65!#9k66!#9k67!#9k68!#9k4!#:$4d!#:$4!&32;Q1@Q4@Q4A!#:-~!#:-X!#4mX!#4[Gp!y+'!#4^~!#4^,!#Gr-np!yG&!#Gr'3!{g$!{mE>p+02!{[$<p!~@9!&2?$4Gp!|C2!v07,2s2f!~eC!v,@!#X+S2?!u=-!u89!#=}%Hp!#Ef1!u=7!u8$!#7@B!u=@!#kCT@!u=-!u89a!u8%Ip!z\,!u=<!u8$!#4pB!u=@!#6a'IO!#X%MCp+02Bp+02A!u<:d!u<%Jp!z1,!}%2!#JJ/2f!}$C!uK@OOS4K!#X+C!xa%4O3S4L!s>0!x/$!#6X1!#Sv$!#6X1!#Zh$!#6X2!~m$!#6X2!}]$!#6X2m!#6X4l!#6X6S4M!#IX~!#IXNd!#IXVi!#IXAh!#IX$i!#IXAh!#IX3h!#IX=!sB$S4N!#IX3N!#IXWi!#IX0i!#IXNi!#IXWh!#IX0h!#IX3N!#IXDh!#IXPOQ3ZQ4K!#9~=h!#j~ND3x1!$4`$D!#3MF!~w/!#3M8^O!#V/%!#:#=!}b'!{Q&!#:&Xp+01c!#:/T!#<A8!#</L!u%+!#<2^!#9xP!#<28!#;xL!u%'!#;{_bO2Q4H!#9iN!#9d%+02@!yB:c!yB'!#9a=!#Iy&!u<,!#9dU!uK$!#jlE!xR%4!#9N65!#9N66!#9N67!#9N68!#9N4!#9c4l!#9c4!&;f9Q1@Q4LQ4M!#9i~!#9iX!#4P$!#?pR!#?^Lp!xv'!#?a\!#6;J!#I;,!#Ux$4!#I;-4!{h$!{tK!}d$Gp+02Fp!{t9i!#;T$Pp!|J2!~`2!#4h&!v#%!#Dz$!#4gB!v=6OOS4Q!#Vy[!u?&+02E!uD:!#=r%Rp!u?A!#9@&!uD&!tt$!u?Q!xV$!#4P'R!#6Q-4Q!#6iRIp!wq,!uN9j!#4b&!{-/!uU7!uK,!u2$!#7OB!uU6!#W&<2!z?$5O3S4S!s>09p!#G%5!}w$!#4D1!|[%!#4D1!#6h$!#4D125!#4D324!#4D4S4T!#G#~!#G#Nl!#G#U21!#G#@20O!w`$1!#G#@20!#G#2!s8&!#G#7!sB%S4U!#G#3U!#G#V!u:$!#G#+!s5$!#G#J!sb%!#G#R!ue'A!s5,!#G#1U!#G#C!sj$!#G#MV!#9U@Kp+02Jp!~&$!}x9l!w;%Wp+02Ep+02Dp!~,<!}{,!}b$!#@1=!~,;!#9d>20!#iYNE3x2!$4y$E!#9mL!#7O8!#7=Qp!}B$!#7@ZS4X!#9^[!u0&!wk$!x<9!&RZ$4Yp!uBA!#62&!uG2!uBQ!yT%!#9a&Y!#9a/X!#9aR!#>O8!#>=Q!u?+!#>@W!#9U;9p!#Fp58p!#9R57p!#9R56p!#9R55p!#9R54!#9R43!#Fp6Q1@Q4SQ4T!#9X~!#9XX!#4?X!#4,Qp!xV'!#40~!#Fn/!y{$5!#Fn-5!{9$!{?ENp+02Mp+02Lp!}j9!&@j$4Zp!{m2!v07!uy1f0p!#JEE!v,1!#UzTOp!u=,!u88!#=O&[p!#Db1!u=7!u82!}=$!#4N8!u=;!#V1TPp!u=,!u891!u8%\p!z\,!u=<!u82!ym$!#6e=!u=6!#63'\O!#V@MSp+02Rp+02Q!u<:4!u<%!{1$!z1&!}%2!#IF/!u</!y3$!#6gB!uK1OOS4^!#VCDAp!#6#$S4_!s>0!&-$3p!~C'!#6&2>p!#6&5=!#6&4<!#6&2S4`!#HT~!#HTM24!#HTV9!#HTA8!#HT$9!#HTA8!#HT38!#HT=!sB$S4a!#HT3a!#HTW9!#HT09!#HTN9!#HTW8!#HT08!#HT3a!#HTD8!#HTPbQ3ZQ4^!#9P=8!#hUNF3x2!&jZ$F!~wG!~I/!#9Y8nO!#TU%!#9Q=!}a'!{Q4!#9TNp+023!#9YT!#;k8!#;YV!u%+!#;\T!#9JP!#;\8!#;JV!u%+!#;MTbO2Q4[!#9;N!#96%+02Pp!#9;83!yB'!#93=!#Hu&!u<7!#96Kp!|v$!#hUE!&-'3p!#8x&7!#8x68!#8x4!#954<!#954;!#H94Q1@Q4_Q4`!#9;~!#9;X!#3z$!#>lR!#>ZVp!xH'!#>]R!#5eJ!#H7-!|'$6!#H7-!$v9$!{FKXp+02Wp+0!'YU$!{F69!#:~$cp!{t2!~22!#4:&!v#3!#Cv$!#6A=!v=1OOS4d!#UG[!u?&+02U!uD:!#=D%ep!u?A!#8j&!uD41p!u?Jp+02=!#3z'e!#5{-4d!#6;RYp!wq,!uN9:!#44&!{-/!uU7!uK73p!#;1E!uU+!#UP=!&+q&S4f!s>0!&+t62!&+t62!&+t42!&+t1S4g!#E{~!#E{N<!#E{V!&+gA2!&+g$2!&+gA2!&+g32!&+g=!sB%S4h!#E{3h!#E{W!&+g02!&+gN2!&+gW2!&+g02!&+g34h!#E{D!&+gP4i!#9#@[p+02Zp!}T$!}J9<!w;%jp+02Up+02Tp!}W<!}M75p!#ARE!}W+!#96?!&+wOG3x2!v6%G!#9?L!#6y8!#6g[p!}B$!#6jPS4k!#90[!u0&!wk$!x<97!x<%!s2$!uB>+02J!uG@!uBGp!yT$!#93&l!#93/k!#93R!#=y8!#=g[!u?+!#=jM!#9#;!&'962!&'962!&'962!&'942!&'93Q1@Q4fQ4g!#9&~!#9&X!#3iX!#3W[p!x$'!#3Zu!#Ej-!{f$7!#Ej-7!zc$!ziE^p+02!t'$\p!}<9?!}<%mp!{?2!v07!uy;!#g,$!#Nh=!v,+!#THT_p!u=,!u89!#<y%np!#C^1!u=7!u8<1p!#Q#E+02!&'JT2`p!u=,!u89A!u8%op!z\,!u=<!u8<2p!#MoE+02!&'Z'4oO!#TfMcp+02bp+02a!u<:D!u<%!sT$!z1&!}%2!#HB/!u<95p!#8\E+02IOOS4q!#TiD!&%S&S4r!s>0!&%V62!&%V42!&%V/S4s!#GP~!#GPN!&%FV2!&%FA2!&%F$2!&%FA2!&%F32!&%F=!sB%S4t!#GP3t!#GPW!&%F02!&%FN2!&%FW2!&%F02!&%F34t!#GPD!&%FP4uQ3ZQ4q!#8z=!&%FOH3x2!&mv$H!~IG!}s/!~I9>O!#R{%!#8{=!#[?&!{Q>!#uBE+02!&%TT!#;=9!#;'`!u%+!#;-J!#8tP!#;-8!#:t`!u%+!#:wJbO2Q4n!#8eN!#8`%+02`p!yB9C!yB'!#8]=!#Gq&!u<A!#8`Ap!|v$!#fME!&#I62!&#I62!&#I42!&#I1Q1@Q4rQ4s!#8e~!#8eX!#3L$!#=hR!#=V`p!wr'!#=YH!#57J!#G3-Qp!x+&!#G3'8!zd$!zpKhp+02gp+02!%g',!zp0I!#:P$vp!{F2!}\2!#3d&!v#=!#Br$!#Jr=+02NOOS4w!#Sm[!u?&+02e!uD:!#<n%xp!u?A!#8<&!uD>1p!#d=D!#3L'x!#5M-4w!#5eRip!wq,!uN9J!#3^&!{-/!uU7!uKA3p!#ObD!#Sv=!%}M&S4y!s>0!%}P42!%}P,S4z!#Dw~!#DwN!%}@V2!%}@A2!%}@$2!%}@A2!%}@32!%}@=!sB%S4{!#Dw3{!#DwW!%}@02!%}@N2!%}@W2!%}@02!%}@4{!#DwD!%}@Q|!#8Q@kp+02jp!|~$!|t9L!w;%}p+02ep+02dp!}%<!|wA5p!#D^D!#8`?!%}POI3x!v0&I!#8iL!#6K8!#69ep!}B$!#6<FS4~!#8Z[!u0&!wk$!x<9G!x<$50p!uBA+02Z!uGJ!#cvA!#8]&50!#8]/~!#8]R!#=K8!#=9e!u?+!#=<C!#8Q;!%{I62!%{I42!%{I/Q1@Q4yQ4z!#8T~!#8TX!#3;X!#3%ep!wR'!#3+k!#Df-Xp!wm&!#Df'9!z5$!z;Enp+02mp+02!%ei92O!|f%1p!zi2!v07!uyE!#d}$!#O[<!#RnTop!u=,!u89!#<K$52p!#BZ1!u=7!u8F!v$$!#cQ<!#R}S3!v1$!u=&!u89Q!u8%3p!z\,!u=<!u8F!v$$!#Qd<!#5/'3!#S4M33p+032p+031!u<:T!u<%4p!z1,!}%2!#G>/!u<C5p!#8-;+02YOOS55!#S7D!%yP'S56!s<,!%yS'S57!#FL~!#FLN!%yCV2!%yCA2!%yC$2!%yCA2!%yC32!%yC=!sB%S58!#FL258!#FLW!%yC02!%yCN2!%yCW2!%yC02!%yC358!#FLD!%yCP59Q3ZQ55!#8L=!%yCOJ3x!t0&J!#6CF!}E/!}s9NO!#QI%!#8M=!#Ye&!{QH!#a,?!#8UT!#:g8!#:Uj!u%+!#:X@!#D#P!#:X8!#:Fj!u%+!#:I@bO2Q5!&4LN!#82&+030p!yB9S!yB'!#8/=!#Fm&!u<K!#`D<!#dEF!%w942!%w9,Q1@Q56Q57!#87~!#87X!~v%!#<dR!#<Rjp!wD'!#<U>!#4aJ!#F/-_!wV+!#F0%3s1!'0&$!zDK8p+037p+036p!zD9!%vt$5:!zr3!}02!#38&!v%G!#Ap$!#NS7OOS5;!#R=Z!u?'+035!uD:!#<B%<!u?B!#7h&!uDH1p!#Pl:!~x+<!#4y-5;!#FYR9!wq-!uN9!%vt&!{00!uU7!uKK3p!#N`:!#9K6p!#GZ$!~h%!~]~!~]N!%teV2!%teA2!%te$2!%teA2!%te32!%te=!sB%S5=!#Cn3=!#CnW!%te02!%teN2!%teW2!%te02!%te35=!#CnD!%teO!#7s@;p+03:!|F%!|<9!%tb$5>!#30$+034!|I=!|?K5p!#CR:!#8&?!%tbOK3x!uy&K!#81L!#5k8!#5Yo!}?&!#5]<S5?!#7{[6!wl-!x=9!%tc$5@!uCB+02j!uHU!#ah7!#8#'@!#8#/?!#8#R!#<m8!#<[o!u@,!#<_9!#7t8!%rl'!#?A,!&|E$!uLE!}79!|}p!uL%!#^E$!|~5!#LdQ3<!u+-!yy9]!yy%Ap!zO2!u>7!u9Q1p!#3>5!#^<T=!u>-!u99^!u9%Bp!~r2!u>7!u9Q2p!#Mr5!|1+B!#M+N!}z$?p+03!%pJ9!#:A$S5Cp!yz,!|W2!#35/!u=N5p!#Ms5!#M,:!#@r~!#@rK`!#@rVe!#@rAd!#@r$e!#@rAd!#@r3d!#@r=!%s2$5D!#@r3D!#@rWe!#@r0e!#@rN!sb$S5EO2S5F!#@xQd!#@x0d!#@x3D!#@xDd!#@xl!|7&!~]$!|<9!#E2%G!|7B!~]$!|<Q4p!#YQ5!#@y?d!#@y1!#_Z9L3x27!ut$L!#38F!~b/!uz9[O!#M2%!#9m=!#mL&!}IT!#M<5!#9vT!#;w~!#;w/!u',!#;{6!#9hP!#;{8!#;iu!u',!#;m6bO2Q5A!#9ZN!|D9!|2v!u/,!|65!#9L7p+02;Q31Q1@Q2}Q3!#9]~!#9]Ma!#9]Vf!#9]Ae!#9]$f!#9]Ae!#9]3e!#9]15EO2Q5F!#9<Uf!#9<0f!#9<N!+\m$!#S0Re!#960e!#963E!#96De!#96l!#BL8!#B:u!{p,!#B>4!#9$=e!#d#1!{z$p,3PREg00Ab!|&$!|#=4errv!ur0!|%$fc!{H,O=Q1@g00C[!sr&2stQ33p,1mO4S5H!sD%FCQ!,Vb,5I!s<%LES5J!,J;$Q3Sg00NcS5Kg00P5S5!tQ&1dO7S5M!x8$RQ3Sp,1mg00RPS5N!z#%g00T!tz'O1!y`,S5OO4S5P!t:%VWS5Q!ue'm!u1%3S5R!sD%WmS5S!t+&O2S5T!s=%Y6S5U!s=&!ui$Q1LO4S5V!z+%g00Z=S5W!s}$!w?$loO2S5X!zt'E!s9$g00[HO2Q1!ur$Y!sC&1L!tS%2S5Z!s9%!#38%!,b}-~O1S5[O1S5\O2S5]O2S5^Q!#mh%>g00]>S5_Q1L!sW$6O1S5`O2Q1BO!$5A,,2tp!#=f$g00]^!'3y->Q5_Q!-+8&raO2Q1]!sf,g00^o!x^$!#4U$!u/&Bg00`4!,O>25aO2Q2dQ5a!u9-7O1S5b!|p%!se+Q3C!s4%2dQ2EQ3Cg00bXO2Q2l!s>&!}f&g00dU!t62O3g00ecQ3=!sm$!s$3S5cO2S5dO2S5eO2S5fO2S5gO2S5hO2S5iO2S5jO2S5kO2S5lO2S5m!#8s~!#8sLf!#8sVk!#8sAj!#8s$k!#8sAj!#8s3j!#KR=!sB$S5nO!#KR2n!#KRWk!#9<0k!#9<Nk!#9<Wj!#9<0j!#9<3n!#9<Dj!#9<lEp+03Dp+03Cp!#HP8f!#HP&!#BY-!#Dq1!#F{&!#9KV!#`y2!#9K?j!#9K15HQ5mQ1@Q5IQ5l!|[~!|[Nj!|[Wo!|[Bn!|[%o!|[Bn!|[4n!|[>!sB$S5o!|[4o!|[Xo!|[1o!|[Oo!|[Xn!|[1n!|[4o!|[En!|[mIp+03Hp+03!&+~92!&+~&3Cp+03Bp+03Ap!#CS1!#LJ&!|[V!#Pp3!|[@n!|[3!|R$1@Q5MQ5k!|[~!|[Nn!|[V33!|[A32!|[$33!|[A32!|[3!s8&!|[8!sB%S5p!|[4p!|[W!u:$!|[,!s5$!|[K!sb%!|[S!ue'A!s5,!|[2p!|[D!sj$!|[jMp+03Lp+03!%a+92!%a+&3Gp+03!u'$!#:m-!|o,!|[Z!#V?2!|[?32!|[3!|R$1@Q5PQ5j!|[~!|[M!xA$!|[T7!|[B6!|[%7!|[B6!|[46!|[>!sB$S5q!|[4q!|[X7!|[17!|[O7!|[X6!|[16!|[4q!|[E6!|[mQp+03Pp+03Op!|[8!~\%p!||$+03Jp!#:m1!|o,!|[Z!#W92!|[@6!|[3!|R$1@Q5RQ5i!|[~!|[N6!|[W;!|[B:!|[%;!|[B:!|[4:!|[>!sB$S5!+|[35r!|[X;!|[1;!|[O;!|[X:!|[1:!|[4r!|[E:!|[mUp+03Tp+03Sp!|[96!|['Op+03Np!#:m1!|o,!|[Z!#ND2!|[@:!|[3!|R$1@Q5TQ5h!|[~!|[N:!|[W?!|[B>!|[%?!|[B>!|[4>!|[>!sB$S5s!|[4s!|[X?!|[1?!|[O?!|[X>!|[1>!|[4s!|[E>!|[mYp+03Xp+03!%jI93!%jI&3Sp+03Rp!#:m1!|o,!|[Z!#ND2!|[@>!|[3!|R$1@Q5VQ5!%WY~!%WYL!xA$!|[TC!|[BB!|[%C!|[BB!|[4B!|[>!sB$S5!%I335!%I3W!u:$!|[-C!|[OC!|[XB!|[1B!|[4!%I3D!sj$!|[j!za$\p+0!zz$!|[7!%H%&3Wp+03Vp!#:m1!|o,!|[Z!#DS%!#ND'!|[@B!|[3!|R$1@Q5XQ5f!|[~!|[NB!|[WG!|[BF!|[%G!|[BF!|[4F!|[>!sB$S5u!|[4u!|[XG!|[1G!|[OG!|[XF!|[1F!|[4u!|[EF!|[map+03`p+03_p!|[9B!|['[p+03Zp!#:m1!|o,!|[Z!#ND2!|[@F!|[3!|R$1@Q5YQ5e!|[~!|[NF!|[WK!|[BJ!|[%K!|[BJ!|[4J!|[>!sB$S5v!|[4v!|[XK!|[1K!|[OK!|[XJ!|[1J!|[4v!|[EJ!|[mep+03dp+03cp!|[9F!|['!xc$^p!#:m1!|o,!|[Z!#ND2!|[@J!|[3!|R$1@Q5ZQ5d!|[~!|[NJ!|[WO!|[BN!|[%O!|[BN!|[4N!|[>!+1[$5!,4535!,45W!u:$!|[-O!|[OO!|[XN!|[1N!|[4!,45D!sj$!|[jip+03hp+03!%Qt93!%Qt&3cp+03bp!#:m1!|o,!|[Z!#ND2!|[@N!|[3!|R$1@Q5^Q5c!|[~!|[NN!|[WS!|[BR!|[%S!|[BR!|[4R!|[>!sB$S5x!|[4x!|[XS!|[1S!|[OS!|[XR!|[1R!|[4x!|[ER!|[mmp+03!xr$!%1-93!%1-&3gp+03fp!#:m1!|o,!|[Z!#ND2!|[@R!|[3^Q5cg01S!$>`$O1Q!-tsM!s%DN!s%:!sA>!s%$2j!y^$!s$tS5yQ!$@C'O2Q3PQ!-yf$!-b2%>O1!s-+3Pg01[QS5zQ5z!sP,1!$Bl/3?=S5{!{U%g03@OS5|g03AYS5}f3O1!$Bt-O4!-cI$BfS5~!sh&f3g03D0S60g03E6S61f2f1f0O3S62O1S6!s\%Q!sW+Q2Ef0Q1qO2S64g03FNQ5}g03GS!uL'1O1S65O4S66!{x'!$C,,abO2S67!s@%!s6$f!|u'AQ2Ef3g01`AS68Q1qg03H`S69!~O$:Q6!}b$O2S6:O2Q2f!s]'!#5^$64!sm/0Q5`!sK-!-}X&!/#y$O2O2S6;!}2/i2M3rnd!}#$M!}A&0O2i2N2vs!s4$NO2S6<i2O2av!s7$OQ67fJQ1>Q6<!x-9Q!x%>Q!w|'Q5|Q5}f4!wr6!w<,f4Q!wP'!vt%!v`1!uq04Q!v>,!u[1!uT3!uN%Q67f0!u+Z6!u+A6!u+@6!u+/6!u+L!tqR7!tqA7Q60Q61f3!{\'=O1!u%=7!u%/7Q!zd$Q!z_,=!z_%!u>G!w<%!u;K9!u;A9!u;&5!u;'>!u;?9!u;/9!u;4>!u;G!u,I:!u,A:!u,&6f2!u,%?!u,?:!u,/:!u,4?!u,E!w:%!u&B<!u&A<!u&&8f4!u&%@!u&?<!u&/<!u&4@!u&?!tt@=!ttA=!tt&9f5f1O3S6A!tt'!#7o/1!#7o%BQ65!u;&!u50=!u5/=!u54A!u51!#73-B!s`/1!#730!/5o$1O2S6CQ2df1!#7=,!uu-!ws$!uw<?!uwA@!uw&<f8f4O3S6D!uw84!uw&E!uw:@!u=/@!uw4D!uw=E!#790!uw64O2Q2df4!ut9!uD0A!uD&=f9f5O3S6F!uD85!uD&G!uD:A!tb/A!uD4F!uD=G!s`/5!uD75!uD%5!uD6!#5A%!uD+C!uD&?f;f7O3!uA88!uA&H!uA:D!t_/D!uA41f@f<f8O3!uI=H!sh/8!uI78O2S6IQ2df8!uL7!u%39!u%&J!u%:!y$0E!u%6Af=f9!u%?J!sh/9!u%79!wL%9!t~4!wJ2Q2Ef;!t~$!t{:!v<0H!t{6Df@f<!t{>2Ef<!t/$!so/<!u&7<O2S6KQ2df<!u,5!tg4I!sv/I!tg6EfAf=!tgA=!tg4=!tg7=!vk%=!td2!vi%!td1L!ss/L!td6HfDf@!tdA@!td4@!td7@!td%@!td2f1i2P3_H!#PN$Pi2Q2AA!s2$Qf1f0O2n20110!s#$12!s/&i2R1H!sK$Ri2S3_H!&@U$S!sX=!sS'T3_H!#<D$T!sSEU3_H!'$~$U!sSC!#=?$!sL%i2V1x!sQ112V!s~-W3_H!s3%W!s~7!sS1X2_!ua%X!sRC!s+$O!sL=Q67g03I@p!#p4/Qp+032g03K5S6LQ!/Nf%>g03K\S6M!/QP,1S6NQ!s8&!/4`%1S6OO3S6Pg03L:S6QQ2^Q1>Q1b!#Z`$6M!st%O1Q2^Q2^g03L_!$gm%6Mf1!sI$f0!#Zn$bQ2^!#D7$g03M<!u?%O3i2Y1y!uR$Y!s+$VS6R!/Pt,6Ng01cUS6S!s{$NO2S6T!tr-Q6OQ!sB&OO2O<S6Up+03>O4S6VQ6PQ6LQ!/Qp'+03VO!/T<4>!um&!sE%O1S6WQ6NO3S6XQ!uj?!tw%!s{&6W!tV'WO2!u70Q6TO<p+03EO4S6YQ6Xg03M]S6Z!se&!/K{$6[!|Y%!t[,!s>$O2S6\Q!sR%!w^-]!sS'OO2S6^!sG'!x9+_!sF'!vP$`g01^8S6aQ1]Q5\O2S6b!/L8$Q1]O2S6c!sU&5\O!/M0%Q5]O2!$|8$S6d!s/'e!sN&!s\%fg01^`S6gg01_<S6h!t,%f1O3pB0!~$$Z2Ha!xF$ZS6iQ6fQ6g!t9'!t-+pB1!sF$jQ!to%2eO2S6kQ!td+2e!td+2f!td,l!s/'m!t#&!tO%2e!tO,!tI'n!tI0!sk,!tI'o!tI'kO2S6p!tI-k!tI,l!tI,q!s/'r!tI1k!tI5s!tI1l!tI3t!tI&!/s9-6u!tP,!s>0v!w|'_!tZ,w!s/'x!tZ0!s^+!ta5y!ta0!sr,!ta'zf1Q6Sg01coS6{g01dUS6|!xf'O2S6}Q6ceS6~O1S70Q6wf4Q!s3%1Q6qf7!s3&2Q6lf:!s3&3Q6d!#N[&Gg01e6S74g024oS75g025[S76!/dg$6DS77Q1>Q2OO2S78Q!s?$Q!s:&MQ!%kz$S79!s9'NO2S7:O3O3S7;g026mS7<O2Q2<Q74!~F$2]!s0$g027YS7=!su$=!t<%87S7>!~0$f2Q!sA01ebS7?Q1>f2O2S7@f2Q!sP&O4!s2/O4f1!s4,g01f@S7A!/^$&26S7Bg01gBS7C!s;&1gmS7Dg01hLS7EQ7Eg01hlS7Fg01f^S7GQ!sQ&Q7DQ!sG$Q!sB$iLS7H!tj%j7S7I!vl$tO2S7Jg022ZS7Kg023AS7L!sL%lGS7M!sL$]O2S7NQ11Q5[O1O3S7O!tz$ljS7PO7Q3\Q7EO1Q7B!tJ7Q!ta9Q!t\'kAS7Q!vY$!tb%3O2S7RQ!tJ&XO2O3S7SQ7KQ7JO4Q!t@1!t%>Q!s[&L!s2$NQ19O3S7T!si&O8O8g01mJ!sg,FO2S7Ug01mlS7Vf0f2Q6SQ5zg01n^S7WO2S7XQ1b!s9%o>f0f2O2Q7WO3dg01oj!u#$Bf!v@$YO4S7Zi2[4__ffpB212[i2\8__varmap!s8$\i2]5__wit!s5$]i2^4__!/+u%^i2_4__!-gS%_!{g'Af1Q5]O!#kw$Ef1!vA$S7[!tZ$!s:%2!s:$!#4Z0!}Z'^!s+$_f0p,2abp,2pvfEp+03BO4i2`7__arith!t^$`i2a7__sat39!s7$ai2b!s7&7!s7$bi2c!s7&5!s7$ci2d!s7&3!s7$di2e!s7&2!s7$e!s='f!s=&4!s7$f!se'g!s=&6!s7$g!t5'h!s=&8!s7$h!t]'i5cstr1!s5$ii2j!s5$0!s5$ji2k4cstr!s4$ki2l5ESBJ!sC%li2m4ESB!s4%mf`Q!#>2%YQ6XQ6[Q6\Q6]Q6^Q6_Q6`Q6bQ6eQ6iQ6jQ6pQ6rQ6sQ6tQ6kQ6mQ6nQ6oQ6uQ6xQ6yQ6zQ70Q6wQ71Q6lQ72Q6qQ73Q6dp-0Q1>!#3c&!#3a&Q!#30$1O2Q!~Z&!|Y:g024KS7\!|uT!|\'BO2S7]!{}$R!{o&S7^g02=_S7_!sf7f3O6!}#/^O8Q7UQ7Z!vW$[!s+$\!s+$]!zt'n4__p!{&%n!ug&1@Q2r!uW$6C!zK4nf0Q1Ap+03!'+r/p!#|B&dO!ya%`!xc%!y$%!yE%!s+$d!s+$e!s2-f!sD-g!sV-h!sh-i!s+$j!s+$k!s+$l!s+$m!xxO!xl/!y+/!xx8q!xx$l!xx0!s%,GQ74Q75!#:O0PO2S7`Q7;O3S7aQ!#:88!#9p-!ya&3O2S7b!#9k/!sM+!#:O%4!s]64O2S7cf4!s]-!s2-O4O4!z_B!zCB!#8/$vO2S7d!zC$O!#7w3!s}W!#94$R!t-'!u<$eO3!t0$d!t0K!|c:!{{96O6S7f!udH!05B%2S7g!t_$e!#9w&!#:dJ!uT+gO3g023dS7hQ!#:f/!}IC!#97$i2o4__!-[?%oi2p4__!-9#%p!}c1!s%+Af3!#9b/!yn%i!#qU%f6!sH$!yL%j!#Fk$2E!s7%!#9s6!#9y1!s+$o!s+$p!~f-Q1B!~X$O2!#:@%!~p'!#3#%4outp!#:Q$=!~|%!#8a$!~|~!~|/O8!%:'$g3S7kQ1DQ2[g00h<S7l!#O6%g00ijQ1aO1S7mO3p,1m!#NQ$!%:e%k8S7n!#]M%!s?&g00lAS7o!s9,!#[s'!t3'Q!t-%WO1Q!s|/X!$-n$!sw0XO3Q!sr,X!sp$!$1J~!$1JKU!$1JVZO!$1J@Y!$1J$Z!$1JA!&;7$!$1J-!s8%!$1J8!&%^$7!$~:37!$~:XZO!$1J/Z!#TL$!$1JH!/m}$!$1JR!ue&A!s5,!$1J07!$~:EYO!$1Jj44p+043p+042p!$1J8UO!$1J%np!$1z1+03jp!$;k+!$1JY!$EQ2!$1J?Y!$1J1!};2Y!};2Z!};6[!};0[!~,+!sJ/\!sJ0\!}]~!}]PY!}]W^!}]B]!}]%^!}]B]!}]4]!}]>!%r#$7!%#<37!%#<X^!}]1^!}]O^!}]X]!}]1]!}]4!%#<E]!}]m8p+047p+046p!}]9Y!}]&4!s'$1p+040p+03op!}q2!}]Z!$FS2!}]@]!}]3!|k/^!|k0_O2p,3SAtg00m!|W$!/zp11zp,2sT!0<?&!0AV$9!0-`$05Q2JQ2K!}6&!0T='zO6S7r!sJ%1L!st$!0As+!sh%3S7s!sG%4A!se%1Sg015S!sn'WO2Q!'nF$T!0Br&4S7t!sZ%8C!sZ'!s{%3S7u!xs$!/t%'1WQ1BO3S7vO1S7wg019mQ2!%WV&W!/ov'!#^9%Q2Zg01@>!yW$!0=\+O7!#a?%7xQ1@Q!'+Q$T!~L$g01Blg01DES7y!vR%!vD,O5S7z!sK%E\!v<&!vb0pvO5S7{!sI%Fn!v[/!0=?%4S7|Q!'?N$!s},3S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86!#62~!#62L^!#62Vc!#62Ab!#62$c!#62Ab!#623b!#62=!sB$S87!#62287!#62Wc!#620c!#62Nc!#62Wb!#620b!#62287!#62Db!#62l=p+04<p+04!&'293!+cZ&!#6X&+045!#AK2+04!zGY!$L/5!#62?b!#622rQ8!xd$7sQ85!|[~!|[Nb!|[Wg!|[Bf!|[%g!|[Bf!|[4f!|[>!sB$S8!&_|38!&_|W!u:$!|[-g!|[Og!|[Xf!|[1f!|[4!&_|D!sj$!|[jAp+04@p+04?p!|[9b!|[';p+04:p+049p!#@I1!|o$!|[Z!#K1-!vt$!|[?f!|[3!|R$1@Q7tQ84!|[~!|[N!%fIV3!%fIA3!%fI$3!%fIA3!%fI33!%fI=!sB%S89!|[49!|[X!%fI03!%fIN3!%fIW3!%fI03!%fI389!|[E!%fIl4Ep+04Dp+04!%fI93!%fI&4?p+04>p!#:m1!|o,!|[Z!#Tz2!|[@!%fI2!|R%1@Q7uQ8!&VF~!&VFL3!%fIV3!%fIA3!%fI$3!%fIA3!%fI33!%fI=!sB%S8!,mS38!,mSW3!%fI03!%fIN3!%fIW3!%fI03!%fI38!,mSD3!%fIl4Ip+04Hp+04!%fI93!%fI&4Cp+04Bp!#:m1!|o,!|[Y!#Sx3!|[@!%fI2!|R%1@Q7xQ8!#\V~!#\VM!%fIV4!%fIA4!%fI$4!%fIA42!|[3!s8&!|[8!sB%S8;!|[4;!|[W4!%fI04!%fIN4!%fIW!ue'A!s5,!|[2;!|[D!sj$!|[jMp+04Lp+04!%fI93!%fI&4Gp+04!u'$!#:m-!|o,!|[Z!#ND2!|[?4!%fI2!|R%!#Xw/81!|b~!|bM4!%fPV4!%fPA4!%fP$4!%fPA4!%fP34!%fP=!sB%S8!0xU2Q8<!|bX!%fP04!%fPN4!%fPW4!%fP04!%fP38<!|bE!%fPl4Qp+04Pp+04!%fP9!~c%p!}'$+04Jp!#:t1!|v,!|bZ!#NK2!|b@!%fP2!|Y01@Q7zQ8!&Fp~!&FpL4!%fWV4!%fWA4!%fW$4!%fWA4!%fW34!%fW=!sB%S8!&sC38!&sCW4!%fW04!%fWN4!%fWW4!%fW04!%fW38!&sCD4!%fWl4Up+04Tp+04!%fW94!%fW&4Op+04Np!#:{1!|v,!|bZ!#NR2!|b@!%fW2!|R%1@Q7{Q7~!|[~!|[N!%fWV4!%fWA4!%fW$4!%fWA4!%fW34!%fW=!sB%S8>!|[4>!|[X!%fW04!%fWN4!%fWW4!%fW04>!|[4>!|[E!%fWl4Yp+04Xp+04!%fW94!%fW&4Sp+04Rp!#:t1!|o,!|[Z!#NR2!|[@!%fW2!|R%1@Q7|Q7}!|[~!|[N>!|[W!%fWA4!%fW$4!%fWA4!%fW34!%fW=!sB%S8?!|[4?!|[X!%fW04!%fWN4!%fWW4!%fW04!%fW38?!|[E!%fWl4!za$\p+04!%fW94!%fW&4Wp+04Vp!#:m1!|o,!|[Z!#DZ%!#NR'!|[@!%fW2!|R%1!&Tg+!1C4$qO!&T^$S8!wF%!14b'1SO2S8A!14_,1Sg01J0S8BO2S8C!14Z/1SO2O2S8DO2S8E!wg'CQ5]O2S8F!$#t$KCQ7v!tN$!1>933\!s8$O3S8GO2S8H!~U$w!ta&6vQ1A!$cj+Q20O2S8IO2S8J!uI,2ZQ1_O3S8K!u@2WO2!u=/WQ2ZO2S8L!u81W!u8%M!s9%8L!u2&N!yJ'1000S8O!t#$u!$pg&1O4S8P!tf'!vg%Q!u2'!td$!sD,2Z!zI%!zh$6Q8QO1S8R!vJ%g01PSS8!#H`+!s\'!t\$g01R2S8T!sD6!th'Q8RQ2dQ!sJ8!tX'!t+,!sL'!&iu,000!uw%UO2S8VO2S8WO2S8XO2S8Y!#6{~!#6{L!%lwV4!%lwA4!%lw$4!%lwA4!%lw34!%lw=!sB%S8Z!#6{3Z!#6{W!%lw04!%lwN4!%lwW4!%lw04!%lw38Z!#6{D!%lwl4ap+04`p+04!%lw94!%lw&4[p+04Zp!#A51!#77+!#6{Y!#Tk2!#6{?!%lw28@Q8YQ1@Q8EQ8X!|[~!|[N!%lwV4!%lwA4!%lw$4!%lwA4!%lw34!%lw=!sB%S8[!|[4[!|[X!%lw04!%lwN4!%lwW4!%lw04!%lw38[!|[E!%lwl4ep+04dp+04!%lw94!%lw&4!xc$^p!#A51!|o,!|[Z!#Td2!|[@!%lw2!#?F$8AQ8D!|[~!|[Q!%lwV4!%lwA4!%lw$4!%lwA4!%lw34!%lw=!sB%S8\!|[4\!|[X!%lw04!%lwN4!%lwW4!%lw04!%lw38\!|[E!%lwl4ip+04hp+04!%lw94!%lw&4cp+04bp!#:m1!|o,!|[Z!#Td2!|[@!%lw/!#C}$f0!|[,1@Q8FQ8W!|d~!|dN!%m$V4S!|dB!%m$$4!%m$A4!%m$34!%m$=!sB%S8]!|d4]!|dXS!|d1S!|dOS!|dX!%m$04!%m$38]!|dE!%m$l4mp+04!xr$!%m$94!%m$&4gp+04fp!#:v1!|x,!|dZ!#Tm2!|d@!%m$2!|R%1@Q8HQ8V!|[~!|[NR!|[WW!|[BV!|[%W!|[BV!|[4V!|[>!sB$S8^!|[4^!|[XW!|[1W!|[OW!|[XV!|[1V!|[4^!|[EV!|[l51p+050p+04op!|[9R!|['kp+04jp!#:v1!|o,!|[Z!#NM2!|[@V!|[3!#[S$vQ8G!#Y|&_Q8GQ7v!s5'`!|s~!|sQV!|sW[!|sBZ!|s%[!|sBZ!|s4Z!|s>!sB$S8!,XR38!,XRW!u:$!|s-[!|sO[!|sXZ!|s1Z!|s4!,XRD!sj$!|sj5p+054p+053p!|s9V!|s'op+04np!#;,1!}/,!|sZ!#Ne2!|s@Z!#D68_Q!|[%1@Q8OQ8U!|d~!|dNZ!|dW_!|dB^!|d%_!|dB^!|d4^!|d>!'e{$8b!|d4b!|dX_!|d1_!|dO_!|dX^!|d1^!|d4b!|dE^!|dm9p+058p+057p!|d9!+%p&53p+052!#;62!|x,!|dZ!#Nn2!|d@^!#:Y2!|R$1@g03N@Q7yQ3>!%Yp+p,1SQ8BO5S8cg03OZS8d!sJ'W!sJ,WQ2ZO5S8!&Of~!&OfL!y$$!}BT!$pEA4!$pE$4!$pEA4!$pE34!$pE=!sB%S8f!}B4f!}BX!$pE04!$pEN4!$pEW4!$pE04!$pE4f!}BE!$pEl5=p+05<p+05!$pE94!$pE&57p+056!#;]2!}V,!}BZ!#OL2!}B@!$pE0UQ8c!x^$2Q3!v^%b!1xG&Q39!'Uu'!%fm-S8gQ2bQ32f0O2S8h!{$%!$}\&SQ2Eg03Q5S8if0O1Q7yO2S8jO3!wa$CQ2EQ!s@%g03RKS8kf!-#&$8l!wK%S8mi2q3blk!wC$qQ!~@~!~@P!$r&V4!$r&A4!$r&$4!$r&A4!$r&34!$r&=!sB%S8!'Op38!'OpW4!$r&04!$r&N4!$r&W4!$r&04!$r&4!'OpD4!$r&l5Ap+05@p+05!$r&94!$r&&5;p+05:p!#=91!~T,!~@Z!#Q12!~@@f!#FB732Q8m!~@2!~$+!yF$o!~$5Q8if1!}{+p!}{21O1Q8kf!x}$S8!%{$$!}d~!}dP!$s3V4!$s3A4!$s3$4!$s3A4!$s334!$s3=!sB%S8!'4238!'42W4!$s304!$s3N4!$s3W4!$s304!$s34!'42D4!$s3l5Ep+05Dp+05!$s394!$s3&5?p+05>p!#=[1!}x,!}dZ!#Qz2!}d@j!}d8!}[73O2S8s!}[94!}[+t!}[24!}[%!-8/$8u!w^+!sg25!sg+v!sg25!sg%5!sg%w!~B~!~BS!$trV4!$trA4!$tr$4!$trA4!$tr34!$tr=!sB%S8xO2S8y!~E2!&]sW4!$tu04!$tuN!sb%S8z!~HT!$tx04!$tx4!&]v/S8{!~K9!$t{l5Ip+05Hp+05!$t{94!$t{&5Cp+05Bp!#=f1!~_,!~KY!#Sa3!~K@n!~K<!}B/7!}B+|!}B28!}B%!,~9$8}!}B%1!2VR&8y!x<$34O2S8~g03Sa!%TV$52O1Q7mf!{@$Hf1Q!&44$6PQ6Up+04ZO4!&1]4!s[$!&1]<52O1O1S90!&1]$91!&1]G!s{$90!&1]%9!z;$!&1]54aO4Q91!&0`%+05!&]F$!&1R05!$su&!%tMx!%g&3!%nY:!2cJ$QO1S92O1S93O2S94!sJ092O2S9!s^2QO2S96!s:'`!s/'8Q79O3S97O3S98!}J$3!%oV$!tM294Q7;!sB&S99!sE&!s//!%p/'!s$%S9:Q!%p87!%oo%2!%oc%5O2S9;!%p8-cf3!%od-S9<!%oeC\!%n}c21O2S9=!%n}%g!%wL&9>!slBgQ7h!%oq3!2s,%2S9?O3S9@!st+A!%oxCg02>CS9!%qFU9@!u1$M!uD$yO2S9C!%q;&!%zBE2{O2S9D!%zB09EO7S9F!%q{p7O6S9GQ9F!%t-b!w2%fO2S9Hg01jZS9IQ9=!%t$a!tA@]Q7KQ9H!v>+J!u[;8O6S9K!tT/!t=WR!zK2LQ9AO7S9M!%t,$O8O8S9N!%t4F!s+$o!s+$pi2r4__x!#;?$!2Kr$ni2s4__p!#;_$s!#4?9!#=6$Ef0f4O2!+<'$df1!s8%2O2O2S9OO!$TU&7i!$TI,f1!#=O%f7!$Tt'f2!%t`$!sK,!#=3%!#7n$f6f!,{#&AQ1Bf7O2!&_a+f5f6!tM%6Q2Ef5f7!#=n&!%uQ5!%u]H!2x#$n!s+$sS9P!&%T&!+Jm12}!#@l-5!,r2$9Q!sO2fC!#B-%fBp!,Aa%4]p!#Ib&@O<!wh$`i2t!&0-$5!&1=$ti2u!s7&!&&Z$ui2v!s7&!&0;$vi2w!s7%4!&2:$wi2x!s7&!%w7$x!s='y!s_&!&0:$y!se'z!s=&!&25$z!t5'{!s=&!&25${!t]%!s+$!%w:<2Q3?Q1@Q36Q!2gi&2O!2gi$Q38Q!2g-02!2So%UXS9R!#>h%4O1f3O2f0!si/4!si<5O3!#H:$1Ap,1S!xq/p!2zU0!2yQ$!2m',S9SO2S9T!zd%Uf1g03VcS9VQ2^Q2^!#bt0nQ2^f!2uc0S9WQ1!#c7:f1O3Q8hO3S9!+7^&!#bT$!&XV+!#bO&!#EQ%q!s-&!2vS-Q9V!tR2!sC/!t[1Y!t[=!&JU-3S9ZQ!#dc'!td+8!td%8!td4fBg01W@S9[Q!t149Z!#P$%BO2O3S9\!sz,BO1f7!sz%7!#Dj%B!#Dj$!$i6$9!&Dr$9^O2g03W=S9_!#C=$!uW0!u,-!uu4g03WWS9`!2yU-1O3Q6S!sN1O2O3Q9YeQ9[Q9\Q9^g020IS9a!2zh1U!x8;0O3!u]&CO2O!&';$1f>!t1-p+04`O6!#FT2`!#FT78!#FT@!2v}$9b!#FT%c!#FTH8O1Q9b!#FT&b!#FT:gO4Q9c!#FT+9!#FT6!s;$S9d!#FW~!#FW3!#F`F!s%'93O1S9eO1S9fO1S9gO1S9hO1S9iO2S9jQ!&Ja&:eS9k!s1%;N!so$o!#Bd'lQ95O3S9mQ!&JR$!#FD%n!tP99hO2S9o!#Fw,!s[/p!#Fp&!s/+n!s/4!sJ=!t93gO2S9q!s:1eO2S9r!tM'mQ7a!#Hf,S9s!#Hi3!ty+!so'9rQ!#IC/S9t!u+O!sS+s!#IK2!s$;!#I`B!s<68!#Iv%8O2S9uO4S9vf5!&:u/7O2S9wf8!#J'+S9x!&N:&!#JI,!sS$6O2S9y!&;2G\!#EBZ2!tz$z!#Bs/!#J=L9z!#H9%!#:%${O3S9|!&9L5!#LQs!#GN$|O2S9}!s4'OO2S9~!#L\1!uBN}Q9=O3S:0!u7+S:1!u:C!#LDW|Q7KQ!#L9I!#L-$9z!vtM!tIF@!#JoJ!sr@zQ9I!#P6,!xw$5bO2O3S:2!t0J!v^W:0!v^U}!xC-3!#Ocp:O6S:4Q:3!vncHQ9IQ9~!#M1&:5!tvZ!#O%<;O6S:!&M[-!#N5-!s$'!#N:R!#N2$i2|4__x!#bS$|i2}4__x!+k6$}i2~4__!13`%~!#N\$!#NT?!s%+@Q1Af7!#NV/7Q9S!#Mk&!#N|&7f6O2f2!sL%2!s8%5!sK&!#NZ'9!s_$!#N[-9O2S:7!s5&Ef:!sG&Ef3f5O2S:8!#Nw';Q!'#Q$!{D$!sy,;!#G4$!sx,;!tf&f>!sK,<f:!sK1<O!#Oz-:f<!#Oz-;O2!'#3+f9f:O2S:9Q2df:!u;$!t1%O2S::!#P$C!#P@Z|!s+$}!s+$~!#PR-!#PO'J!#PO1!&&N$!#k~35GO1O2!sR,!sa$Q8kfTO1fIQ8i!s/$BfHfkfKfLp!,P0%4cp!#h/&FOC!z<$`!#N|,u!#O^$!s+$w!s+$x!s2-y!sD-z!sV-!#OfGQ9^e!&Pm$O4O1i302HSpB0130Q36Q9UO1S:;eQ:;!#Nq&2pv!#JF-!#oQ$1XO2S:!xU$S:=f3!#H#2a!#H#79!#H#79d!#Gp$:>!#GpH9O1!sZ$!#Gp$d!#Gp:hO4Q:>!#Gp+:!#Gp6:!#gF|!~?&!&\m3!#A:$@!&hY-S:?!#A6Y9L!#>=GS!#8j,@!#5q':@!#5aH!#4Y/0f1O2S:A!#\4+!&g^$!xx$B!sK&1f!s5$C!#4[$7[!sD%D!}U5f0fJ!yy%B!&\g/!{m~!{m&!#W_&8O2eO1i312HX!{n$1Q36Q:=O1S:EeQ:E!#5=%!3C&'O2S:F!s;$!#5#$!'P<K28!#X$+!s$5!t+-G!#8E&~Q2{!#6#$!#6i%~g03Xe!#7u&g03Z7!tO'R!{0%!sm+!s^1Q5N!s\'Q5NQ1p!sP<g03[HS:H!sU+:HQ1q!sU1!sR-\_S:I!sR,I!sR3!y0'J!s,%K!#ZR232f0Q33!#X;1!sg+!u4&!$=P':L!#U3$S:MO2S:NO2S:O!wh+!#ZX+1TO2!$UI$QQ:FQ9!&|V$L!#:F$df:!sG$!#4c2c!#4c7;!#Ud@;O1O1S:P!#4r%Q!#4rH;O1Q:P!#4r%:P!#4r:jO4Q:Q!#4r+!'DM$!#4r1!s;$!#Ua{Q!#@H;!#Ry7fO2Q7a!#t=&!&dmAb!#Pt+!#5a$f5Q!#P;2!sE0!&dv&9y!#Po/:RO4f8!#Qa4!sR%u!sR/!&e0I!#NvbyO2S:SQ!#tI3!#NkL:SQ9HO3S:T!#M-h!#L'%!tg$U!#JO/!s}a!ul/~O2S:V!&of&MQ2xO1S:WO2S:X!v#&R!#NVg}Q7KQ:V!u7hR!sr$S!srheQ!#t{~!#t{+!&iO'Q:4!#LZ-L!#LVf!#LN$!#LF$!#L>/!#L5B!#r3$4O2S:Y!#L?/5f!$1B%Q1AQ5yf7O2S:Z!sX&9Q!y8%!&|C$:9Q1Af4!'U}$bQ1>f7f!-16%6If>!si$f7f8O2S:\!#J1~!&v&-5M!#J'-p,2lo!'b5-!#J34J!#J34MfLQ1LfKp!/{'%!/UM$7fBp!$3?&IO@!we$!#A8~!#A8,!#jF%Rf0O1Q!#<3$:KQ:N!#<<+;!x1%;!#<<%f0Q:Kg03^4S:!':6$Lf<!sI%<!#<>%!#9l,70!#gq'!yO:!#d>1!s/+6!#dj%!#99Gc!#99'9;f6!#86-!&w'33!#93+6!&vgQ!#HK9K!#3aD!#_b'?Q7eO3S:^!#7uh!#7j$!#6v%jO2S:_!#7us{O2S:`Q!#7b'g!t0g:_Q7KQ:`!#5za!#[D89O6!#6TW:^Q7KQ9D!#6T-!tj/!xTDg01kdS:aQ!#=\%!#;H$SO2S:bO3!s}&S:c!#7Bm!#\N%i324__p!~'$32!}#@@f6Q!'nG$Ef2!#7915!#I:&f7Q:WO!sE$Q:\Q1@f;!#8++6!#U`${O2!#[%$Q2df5Q1Jf6!uc$!$'Qe!#7+$!#Z'%pB1132f0Q:JQ:G!tR%!#6m6!%n<$:dO2f@!#7F5!#7,'!$Fl&Lf@f?p!0Wp&gp+01kf4O>!wH$`i336__sat2pB2133i34!s6%1!s6$4!s<%!#6=0N!#LF%:M!#6=+!'Tp'!#6='32Q:L!#Lg+1!#Lg11!#Lg5!$XA$!sz+A!sz%A!sz,!sq%3!sq24!sq6!$NW+A!$N3%!sI4w!t:/E!t:%E!t:-A!$Dj%!s_4}O2g03^N!w:$p,2!,=b'f9p+02Of5O7g03`6!$O:$8if9!$#R$!/\4'!'Fo$8if!%zu%!,9^,!s;%Q!,:@0A!sU$k!sU-A!$$T%:!t$%!%}v$:e!'{9/!uS%:e!#c3,!tB+!s$'!ux,J!ux%J!ux,!tt+<!tt7=!tt<=!tt4=!tt%!s?$S:f!tt7f!tt2=!tt0!tJ2>!tJ<>!tJ4>!tJ%!|E&g!tJ7g!tJ2>!tJ,!v>,N!v>%N!y8-!t`-@!t`<A!t`4A!t`%!$6W$:h!t`7h!t`2A!t`-!t'/B!t'-9]!sp69]!sp2B!sp'!uP,R!uP%R!{b0!t-%D!u34E!u3%E!u3%i!u37i!tA2E!tA+!so/F!so%!%ba$:j!so7j!so2!sR$!u0/V!u0%V!u00!t,%H!t,%!-{:$!t&5!sK%I!sK%!-|y$!t:1!-|Q%Q!#D+'Y!t:%Y!#YD65B!#YD7Z!#YD@Z!#YD$k!#YD%l!#YDHZO1Q:k!#YD&kO!#YD85IO4Q:l!#YD+[!#YD6[!#YDXg01]GQ8ifU!{\+!yG%!s8$!s5+!s@-!|3%W!sU&!#<%0!#Z:-g01_`Q8ifX!t$'!&t@&Q5`!%nw$:mO1!s9&8ifYO1Q2EQ68Q5`g01`^S:n!s>'!t9%!tJ&!s7,!%md&g01a;!sA/!'[k&`O2S:o!|v,!sg%Z!sL&S:p!sQ%:p!uC0g01ab!sO/Q2d!u'&!#bR$!s4$!sr%[!sr+q!vA%:q!sN$!sr-bI!sO/Q:m!uj&!uU%\!#3u-!sZ,o!sB0!sZ+!tC%]!s>'!s2%!s^'!sx&!sD+!sV+^!s8,f5Q6SQ6{Q!'Y$$!vw&:oe!$@;$!+1j&!s>%f9Q6~O1Q6wf=!s0&lf@!s0&qfC!s0&!#_VN!$32+5!#MFN!#_;58Q9w!#^~$!#M&&!#_}3!#_2';!#_22!#`719v!#M}'7c!sR1!#`/5:RO!'F#e!$-Z&:VO3S:r!#M-+23O2S:s!#M-g]Q7h!#^qM!#KJ8:4!#P?F!#a$j!#P1$!uvj!#O~,25O2S:t!#O~rs!t|$t!srhT!sr$r!sr3!#N>-!#^^~!#^^5AQ2Ef4f5O2!$L/%!+$E&1@f:Q2df2Q:YO!#NN+9!#<g%Ef;!#NN$!#N_$f;!+1L$!#^x$!$IJ$Ef:!$&t%2df7Q1Jf8!#NLJ!#^^f!#NR86!'yb%ft!#NO3Q8kfeO1Q8ife!#Ji'!$m^,1LftfLfXfsp!-ks&[p+02_f\!#^`&i35!$Qp%6pB21!']f%!#^5$!#^G$wi362H0!sD$!']4$0i371q!s7$7i382H!s[$38i392H!#O;$9i3:2H3!s2$:!sa-R!s+$!#_`Q!tc&!#_f=i3;2B5pB013;i3<2B4!s2$<!'xK11!'zr33=2B!#UG$=!sRE>2B2!sR$>!sRE?2B1!sR$?!sR?2!sR$@2!'|r$3@i3A2!'|Q$3A!s^+0!t2736i3B2Hb!s2$B!sRC!td$1!sL7!'{w+36f0O1n21!sD'2!u#$!s'$!sF/!u>+!sF-!#G[+!$Rz'!#G[$g01Yo!'7V&2g01ZQS:uQ7vg01[4!s?+S:vO2Q:vQ5zQ!sE$Q9R!'ER%1G!s+$H!~]'TQ1LO4!s=2!$/q$:<!s?6!|^&!|h'!#X3$2S:w!sR61SQ9TO4Q2<Q2[O1S:x!$Ho&S:yQ5zQ2]!s?$f1Q:x!sd5WQ8LO4Q:xO3S:zn!vf%0020000O3f=O2f1!uR$[Q36!#D0&T!#X+,LO2O2!${U%!sG&!$&9$!sI+!$2G$O1S:{!sL1!uS$!sN-w!sN'|!sN11S!sK,!$Zm$O1S:}Q6gO2S:~O2S;0!#}f4fO4S;1!#KK5>!#KK@>O1O1S;2!#KK$;3!#KKH>O1Q;2!#KK%;2!#KK94mO4S;4Q;3!#KN+?!t>%5!#KQ2!&K}%S;6!$3f~!$3f1!$3QD!$Eg9!$3QH!#dQ%RQ:bO3S;7!#@y3g028US;8!#B6N!tF@;7!#|pT!#zD&O7O6!#>eHS;9!vo'uQ!$54&1Jf0!#<y%!#U@'1Jf1!s:$!$Bk'!$jE$g029\S;:!#=+:S;;f0fOQ1LfF!$5A~!$5A59[Q:{Q;0Q!|[%!z|%;5Q!zV~!zVW!yJ::@O6S;<!#D3';<!x@K=!tY&:BQ!w^'Q:DQ!wj?>f0fO!#5T$G!wl~!wl;|Q:~!wl~!wl-!#Fk?>!$]C<4!#Ql,9!$\5%!%#`7j!#x],:O3S;?!$]m&;@!sS&!s//!$]I1!$]1H!s6&!$\o&9wf9!#R<?!$3M59!$\x%9O2S;A!sZ$3!sT29!sT'u!t,3O!'qYgQO2S;BQ9IQ7]!#sp&;C!#QYY!%%1Q9HO3S;!#v6&O7S;E!#Qjf!$0\&S;F!#Qme9}!#Qb'!$2R'S;G!twaSQ!$5Z-S;H!suC!$ZfV;!$Z9$!$Zf'9EO7S;I!#V}Z6Q;I!#Saa9?!$4Q~!$4Q,9?!#=GG9?Q!%&{-!t`-!#8]99MO6S;JO8O8S;K!#Ufxi3C4__!2Ce$3C!s:$n!#6/BbQ1>f8!#p:-2Ef1f5!$ZT11f4!#?5%!$5W$:[f:!$5M$!#l3&f5!#L=$!$YD+5!#?e%f?!sK,6!$Z626!#@4&!tW$9f;!$Yi-:!#V{$!#Vf&::!#;K4!s+S!#VmS3C!#Vs'2}!#NB$L!#VX2!#~S-MO!$6B3PfO!#K:&BfNp!1+_%!0K9$:p!-wy%4ip+05Fp+05L!$YQ~!$YQ6[Q:}Q6g!#BG~!#BG|!$Va`!#9H'{!$/V'O7O6S;L!~0,L!#C@JM!|d'@Q!$Vh/!$dF'!#CV'1@Q!$Ve&2Ef1!sH5!#Cl6N!#Cl$1SfH!#Ck~!#Ck51h!#>x'!#Vj':yQ:x!#TX$ei3D2W!#XG$D!%iR$w!&eB,!&eT&6S!s1'f0!~Q&!&en2f0O3S;O!s?%Q;O!sK2!%4s$f!#SC&!ss&2!4}_0!%uk&f3!%uc'!&g,0f5Q!&f}+;P!wY&;P!&2?'!#U\-Q1TfF!#5`$F!#Vs=!sI+!#Vs&!#Vp6!sK+!#YX/G!xi%!sY31S!sV,!#V{&!sH2W!sH,8!th'6g!su&2O2i3E3IW2pB113Ei3F3IW1!s3$Fi3G3WBK!s3$Gi3H3EWB!s3$Hi3I4EWBJ!s4$Ii3J3EBW!s3$Jf!%-K,!5&$2bQ2Uf0!2R+'!wy0B!sG+1!sG4!s=$2O!x1:!sF&3O2!x9:!sG&5O2!xA/Q!xA'Q!xA,!%r%Df7!%5p%!sI'!#]=%!%qX&L!$Zn%S;R!%42&!y?3H!wU%H!y?>!sI+!y??!sK+!y?0I!y?<!sV+!y?<!sH+!y?8f!v8B9!v8';RO!sN?:O3Q!%jL2WQ!%j='L!$8g&!vU2L!tk%L!vU>!sI+!vU?!sK+!vU0M!vU<!sV+!vU<!sH+!vU90!v#;<O3Q!%bp2WQ!%ba'LQ!%bN4WQ!%b?'L!$:q$!vD2P!tZ%P!vD>!sI+!vD?!sK+!vD0Q!vD<!sV+!vD<!sH+!vD?!uZ&|!uZ,}!#]4&!sk$S!sk%S!sk&S;SfNQ!%A&7!%@m$!%@M2!$3H'!%@M:fC!%@D4fD!%@;/!wV'!x@6D!~{/!tC+U!tC%U!%@+4:Q9[!t2&C!%AG0;T!t5>C!%=j':O2O3S;U!t?,:O1fT!t?%TQ:e!vD%VO2Q9a!#5f1CO2S;W!s;+!ua'1G!%?A&!%CL&`!+iv$O3i3K1opB013KQ:]Q!%A$2!tf%u!s>%fCfCO3S;XQ;:O2Q9_Q!s1$!%@o$!%?r$O3!ur+!tC6Q;W!tD%e!#8E,f@O6Q;TeQ9[Q;UQ;Vf6!%=qp!%$aB!s%;!$gW6!%>72iO1S;YO1S;ZO1S;[O1S;\O1S;]O2S;^!#\~,:O3S;_!#\C'`!t-9;[O2S;a!s:1YO2S;b!sr'k!s+$lQ9qO3S;c!#]N,;!#\}'!t2%d!t23!t#+!st+!sf,5!sf5e!#^-&`!s/3!u+3\O2!tg,;b!sj-f!sa'!t[=!sj&ZO2!tZ-!uK'97O3O3S;g!sz-h!wbB;]O1S;i!#oM$jO2Q!w>-k!sb<;!%w\$!v6,!%B/,;l!uo:iO2S;m!s['^Q!tv0!%@C&!tC+!s/,!sv'!sJ,!s/>l!sn=!sJ>!vD'!w@+!wR,!x>4!xY,!sS+`!%B5J!s$C!$8#D!s+%?Q1>f@O2f@!$8$,@!s>&;O2S;o!s7%!sC+!%C:8!sY'=O2S;pO4!#eF';A!sB+>O2S;q!#eK8!ss8!x>$r!+WZ0!#eP+!#eF&7!sC-6!uN0:O2S;s!su+?O2!#eiKB!#]iZ!$5U%jO!%=Q&S;t!#_#+!sfCh!#fn&7O2S;u!#S&&8!#_iw!+Wu&2!1\X$;vQ!$t4X;vQ:`O3S;w!#`/4!#V\Q!#dV?v!#iu/O6S;x!t6C!%EPD!to;!t%-\!w9O;t!$bV:BO6S;yO7!$b[X`Q9IQ!y$+!tcR!z6F;v!#hN'!#i:VwQ!%DzR!t?+!yF$!vR:CO6!sG%!{iF!uZE!%Iu'!sr`!ub&!%Isg!{:%!%I]K!y9AUQ!${7l!%#E$s!#pb+!$BRhVQ!$EDN!%K%rDO6!%J~d!#7M%!+hUJ!%KEuEO!%KBB!#oXxpB013Ci3L5__!2jd%3Li3M!s5$!$=q$Mi3N!s5$!$>4$Ni3O!s5$!$?o$Oi3P!s5$!$@R$Pi3Q!s5$!$@m$Qi3R!s5$6!s5$!,:C$!%LO&B0132i3S4__p!sd%S!#K-`AQ1Bf>O2!$H4%@O2S;z!#bo+1Af>!#qJ/>!%sO&!#Se$f?!#q|$!#gh&S;!3f2$!$H\$f8O2!,Ll,Ef;!sd2A!sd1!sa$!#Vx$BfCO2!,Gp'!sS$;fD!#Rh%!$ix%fBO!%NO,B!$|r$!#rD+B!#U`%F!#S%&!t1$!s`%AO2S;|!s`&C!$}1$Ef6f8!tk-DQ2Ef7!%Nd&!$K1$A!t+&EfC!$K1$D!#s4$C!s/$!tZ+Cf?!tZ1C!s~%@fN!sK,D!,Ch$!sK,D!v:&!tq%D!vD,fCO!#tO,BO2f!#^P&Af@!$oN+2Ef@!ul'!#tBC!s+e!#u+Y3L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s\$!$u1/!s+$S!%,='b!%yk28NQ8IQ1_!'R`+p,1W!%uM$L!%,^8!&>I%Z!#vJ/!2D%$;}!#vM0bQ8kfGO1faQ8i!s/$4f=fTf`fsp+01Ef>f!0{m+Hp!0TT&lp!&EZ&>p+05Xp+05^OTpB!#pVnQ;V!%Pu/T2HW!~z$TQ36Q;SO1S;~eQ;~!$En2!#Zv'!#`k<!#[A+!$En&<!#nh/!#`n&!sN+!#`n/U!zK%O1S<!#`q4!sY+!$E|'<2!sK2W!sK,!#`t&S<3!$FI$<4O2S<5O2S<6!%/v1!#xw^;9Q;;f0faQ1LfX!#uIrQ9[Q<0Q<!#\TkQ;=Q;>f0fa!wv%Y!u$x1Q<5!#^Vs!#:ENGQ!#Z\/mQ!$;%+<7!sE&!s/b!#WH+!s/a!t^~!t^R!#Y:~!#Y:4;pf>!#W%,>Q;o!s,$!#Y%:9w!%8i-!#Xw->!$??@!tB/q!tB2!s2,!$?^'uf>Q;rO!$?T6!sm+s!tB3O!#Xi}!#Qt'S<!#O4,!#XaKNQ1!+3i$<9O!#XfJ!$P1nB!#XmZBQ:_O3S<:!#RO+6!u/Z;CO6S<;!sdD!$B?D!s=9!t%/!#V`O<8!#Kt:@O6!#XBZ_Q9IQ!x\+!#XBuB!#XB^<:!#XBTB!#XBEA!#XBo!#SsK!$GlD!$G4D!$F_D!$En[;y!$End!#3U%!,PC3!$Ci2!#SAz!s+$L!s+$M!s+$N!s+$O!s+$Pp!#RN3!#>pV6K!#M]%>!#O`'!#MF$<!#R,/<!$CR'!#Q:+bQ1>f=!#QP5AQ2Ef3f7!#R313!sj,!#R[$!#Ng&AO2!68I$!#Qx&:f!$F0&@Q;z!#Op+@!%wz2@!sw%!#Ox&!tR&!uG%?O!$uN&=!#QC'?!#QC$@!#QC$?f@O2S<<!t/,9!#R@$yO2Q!%z@$@fJ!sD,:!$gW$!tM,:!uF'|!u/&>f@!#Q8-?O2Q<!-%$'f>!#RL$df?Q2E!sR$!vq1!s+z!#Q6w!%G53!#PhS!#Pa%!#PO3fa!#MB&!#PH0!#PDKO!#IOu2Q<4!#KQlMQ;N!#KQ$1SfZ!#KPw3Q6g!$'$~!%y;@bO4S<=!$IjCJ!#BnZ!#7\?R!#rV2<>!#@mZ>!#@mC!#=&85!%UJ=f!#@#t!%i8+9GO7Q9K!#>O3!$WC$!#:?S!#9U0!#du>@Q:AQ9OO2S<?!#8r21!#8r2!s<$2!#903f6!&Z6$!#cA-3O2f8O2f9!#80/1@Q7j!#9O$:8!#6BD!#5X6!#^r88NQ8MQ8KQ8JQ2Z!}X$Wf=fTfsO:!}\r!$N5+O4i3U2XWpB213Ui3V3EN!#]/$Vi3W2E!s2%W!%$i@2Ri3X3LB!sS%X!sSEY4blk!sT%Y!%%FAE!s+$F!s+$G!s+$H!s+$I!s+$Ji3Z2bw!s2$Zf0O1Q8G!$;H%!$JF,@O!+6V,!sE/!s;&!$JB9!sD&!$J@:!sc'!$J>+<@!y:&<@!$J>'g03aRQ!$BP1!%VI+!#`c;!sI+!$BP>!sK+!#``/!#jk%!$BP5!sV+!$BP;!sH+!$BP88f0!$St,!uq+2!&&K%!wwFn10113K!%-8$1210!3oX$!''C$gf@fVfUO!%4t$J!s+$K!$Up0z!$Up%!st$Df0O1i3[1ei3\1nn102!yT$!%/?%13[1113!#3n$!&aq$0Q!&_^':!&]1$ei3]2XK!t:$]i3^2XP!s2$^i3_2XS!s2$_i3`2NB!tB$`i3a2N!&82$a!z{20!%2u12g03b!&xV$Q2!$C<$[f0Q7mO3S<A!x~&3K!#4w$f!yY$!6t0$2df3g01YRS<C!sD/DO2O2S<Eg03cg!$|Y$Q3PQ2[!t,$@!t0'g03eZS<Fp,2HA!%/C$g03g5S<G!6J&2O4O2S<HO3S<I!sh-Q!sc0Q!s^2!67x$O2S<JO3S<!+?M$bQ2[f3!%2C+!uN+0O3S<LQ2EQ<LQ!uF+!s<$MO2S<NO4S<O!#qv$1BQ!s;%P!#6s&!-P6+!u\+!tx%!tE/4Q!sg$!s\1Q;:f0!sY<6!sY1!ur,1Q<H!#Gp%!s6'J!$I8'2[f7!uY,<B!uL$BQ!w_$4!u9,!#s,&!tP$!sm%3!s}24!s}2:!vX64O3S<Q!t2$Q!vX,!s<$R!t?1R!u<35!t,2;!t,65O3S<S!t,$S!t,,!s<$T!t,1T!uD37!t,2>!t,68O3S<U!t,$U!t,,!s<$V!t,1V!u2+!ss$?!ss69O3S<W!ss$W!ss,!s<$X!ss1X!tx+!ss$A!ss6;O3S<Y!ss$Y!ss,;O3!sp&3_!%:M/!s^+<O3S<Z!s^$Z!s^,!-Ap$4S<!z^$!~6+<B!$_++!y#%!tp'!s_'?O3S<\!#?$,i3b3Hx'pB113bi3c3Hiv!s3$ci3d2ivpB013d!wI%Q<[Q7m!#OY'!tr'!u+6=O3S<]!u+$]!tK,=!u+'^O3!#8E+!sE'Q<^!+Hr&!u&1>O3!&8W$\fG!%]y20O4S<_!%9W5HO!%9W?!6b4$<`!%9W$<a!%9WHHO1Q<`!%9W%<`O!%]|97O4S<bQ<a!%9W+!6b{$<!-31&!tV+!1^_%S<d!$n^^f1Q6}!%X'$4!s0&lf7!s0&qf:!s0&!&g>9!'+_,!''y,!&z~%!-'_$7XQ7YO!&tR$!#[1R!#G|%Q!&x%,Z!&x%>WO!'72%!sL-fY!#?f&Xp!0:e%!'Xb$Pp+05V!&w~&!#EB$pB!$sk~2mQ9V!#8g21AQ<L!$bw+<N!#8c-f?!$Y6&[f?!#79+!#<u,!}L$efG!sf%G!|F$eQ<\!sl%f;Q!{I%!yj%<cQ!yDa!$t|A!#RK5!#R;D9M!#N;'9M!#N7N!tC,<?Q!$sQ,7iO!$---!#LB1f0!~},QO3fY!vj,QO3fC!zi&!&1>~!&1>-4O4!%z'%!#K$$!%Mt$cfBf0fAf@O!&\C$R!#CA>!-JW'X!sLCi3e2H!|i$3e!sxH0!%PX1!-Kw/213[!u&%Q36Q<EO1!#Ff$c!s+$dO3O5i3f2Hx!s6$f!sw$VQ1>Q8~!#GL+!'>~-O3f1!x#0VQ3_!sW$x!wh$@Q2rQ1Af0!~b/O2Q!7:H$p+054Q1DQ1FQ1!77d$!78V'!77v4Zf1O4Q!76n&Q!76W$Q2CQ2Dp!'Y@%!'Hc35!%ms$!'Hc,!s8&!#L?'!-8%$!&\+,!#gB$H!sQ&!'Bb$JQ2KO;!,oQ-f3O!,oN/56O3!uh&1!%ZA95!'N/$<fO2f!'Bs&!vt/f6!vq<!'Mq~!'MqI54O!'MqT5!2\cA5!2\c$5!2\cA5!2\c35!2\c=!sB%S<!6HB3<g!'MnV5!2\c05!2\cN!sb%S<hO2S<i!'MqP5!2\i05!2\i3<!6HWA!sj'!'MniSp+05Rp+05!2gX9!{F%p+05Mp+05Lp+05Kp+05Jp!'NU4!'MnV!'Z'2!'Mn>5!2O{/i3g2OTpB113gi3h2MU!s2$hi3i2IZ!s2$ii3j2F!#m$$ji3k2N!#m$$ki3l4noutpB013l!wB&1BQ8xO2Q8{!#4{/3!#4{LQ8z!#4|>4!{n8!3/%35!3/%=!sB%S<j!{n4j!#58'0!#58<!sq0!{Y$!#5H15!#5HD!'+H$<k!#5H9Q<f!#5I9g03h!z/$7Q<!3}+%If4p!+r</Op!+NG&KO:Q1@Q!0K&,Q5KQ!z@%7Q3DO7!|+$RQ3!sz&5NQ5O!-m_%!0JK%!+%o%ab!#4^$!0JD$+057O2Q!0J:$!sH&!0J;%!|['!tG<8!tG58!tG:8!tG78!tG/8!tG3!#8b~!#8bL5!#8bV:!#8bA9!#8b$:!#8bA9!{r4!7;L1Q<hO2Q<i!#8AU:!#8A0:!#8AN!&::&!#8;P9!#8;09!#8;3!2O%D!#<[$!#8;hTp!#8@+!#8;85!#8;&Np!#8@@!#8;Y!'kE2!#8;?9!+2l1!}G8:!}G5;!}G:;!}G7;!}G/;!}G4!s~/<!s~:<!s~7<!s~/<!s~1!~E~!~EN9!~EW>!~EB=!~E%>!~EB=!~E4=!#;9=!&B}$<!6Hi3<l!#D%W>!~f1>!~fC:d!~WT=!~W1=!~W4l!~WE=!~WmXp+05Wp+05Vp!~W99!~W'!#D:%!#Z6&Op!~k2!~WZ!'kQ2!~W@=!~W2!}8+>!}8:?!}87?!}8/?!}82!sf1@!sf7@!sf/@!sf/!}v~!}vN=!}vWB!}vBA!}v%B!}vBA!}v4A!}v29Q!}d39Q!}dXB!}d1B!#=LNB!#=LWA!}s1A!}s39Q!}sEA!}sm\p+05[p!#d|$!}s8=!}s'Vp+05Up!#>%1!~/,!}sZ!+&H-!vt$!}s?A!#=L2!|u,B!|u7C!|u/C!|u0!sM/D!sM/D!sM,!}B~!}BNA!}BWF!}BBE!}B%F!}BBE!}B4E!#<:=!&R~$<m!#<:3m!}TXF!}T1F!}TOF!}TXE!}T1E!#<I3m!}TEE!}Tm`p+05!x=$!2\&9!#3U$p!}u$+05Yp!#<~1!}h,!}TZ!#Yz-!vt$!}T?E!}T3!|n'F!|n/G!|n,g03jK!t0$!#VB8!2\B$<n!#UI%S<o!um&D!z|%!~W$bp+05ap+05!tS$!#5$-!v15!#K72!|_M!2Y4A5!2Y4$5!2Y4A5!2Y435!2Y4=!sB%S<p!|_4!-^7W5!2Y405!2Y4N5!2Y4W5!2Y405!2Y43<!-^7D5!2Y4OfBp+01Zf!$7&%hg03l!{'%Q<n!sC&p+04bfEp+04_O7!/K|$g03n@!sN2!sI%!+]>$O7g0408p!{u'!~~%p!#:Z%!4ey$!z/$!#Q7$fCp+!+HH$!+gn9!+T7E+050g0421!#9^$!xF$!vL,p,4junkp,3OUT!u/&o!|F,!u9'Ap+059!&;~2oO4S<q!$%M5G!$%M@!7eD$<r!$%M%s!$%MHGO1Q<r!$%M&rO!$%M96O4S<tQ<s!$%M+!$&e%!&CK$BQ<`O2S<v!%py~!%pyS!$K-:^Q9LO7S<w!#{?'<w!'GsR2rQ:!'Rf%6CQ:C!#{76!#v#-!}g0!+}@$<xfW!%oh~!%oh4O=p+04gQ!yv%!x?%<uQ!w}y!$-,+!x$m!$Q;84O6!x@$!$$V+L!$$VM!&#C-@f2!xE%:C!$$N9!-vy'Q<x!%{h-Q!x<$!$$J~!$$J3p+04fg043Q!#l3&H!$A|$!$BS0pp,2hd!$A}$!7lz%2HRp,3HAH!#5q$,2PXp,2PNp,2PCp!,$@$4HRELO@OLOMi3m3ST'pB013mi3n3MI!s3%n!$N;Do4AUX!sT%o!sTEp4ERR!sT%p!sTEq4AEF!sT%q!sT?21!31[$3g!s+$h!s+$i!s+$j!s+$k!#7|&!,';$!#8e+dp+01Hf0O;pB2!sf'Gi3r3E!$Hc%ri3s2E!s2%s!u%Et3LB!sS%t!sSEu4blk!sT%u!$Qo@!$,w3!st3Wi3v3IWP!ss$v!sS'1!&W29!sL$!$Mq%!tuC!$,x1!u=6w3S47!ss$w!sSEx2S!$Nz$xi3y2S!$TE$y!s^C!uGG!/Tl3!sL-i3z3IVT!t;$zi3{3_H!%Ac${!wlE|3_H!%BG$|!sSE}3BLK!sS$}!sSC!s+$P!sLHS!sLHT!vdC!s+$U!sLHW!sLHX!w^?!&]_$~2M!$Tf$~i402WMpB0140!uFG3h!sL?!~R%212Qi412ALpB214!/;q$Pi422AB!t8$2!zPD434SP!sT&3!sTE44LOS!|u$44!sTE53ATL!sS$5!voHS!sLH!xWDi463AUX!tG$6!y+~!y+B!tm=72H!vb%7!sR?!yX$483OUI!sS$8i493OP!sl$49!s`C!t:$!$=5$!4Mo$:!s+$;p+02df0f1f2f3f4O:!u1-;!sO-!s[%8p+02`f0f4f5f6f7!sU'!{$G!tL;Y!suZ!tl:R!su>1!tlUK!suZ!tl:D!tlq=!tlq6!tlp1o!tlp1h!tlqh!tlqa!tlqZ!tlqV!tlqO!tlqH!tlqAf0!8IA&!suG2122i4:3OHFpB014:i4;3O!#;K%;i4<3ODJ!s3$<i4=4OCA!#7T$=i4>4OUT!tZ$4>i4?3OP!#:~$?i4@4PV!sj&@i4A3PV!sN%Ai4B3PV!#7]$Bi4C3PV!#7w$Ci4D2!#Bh$4Di4E2F!se%Ei4F2C!sd%Fi4G3RCV!s3$Gi4H2Q4!s2$Hi4I2Q3!s2$Ii4J2Q2!s2$Ji4K2Q1!s2$Ki4L3MSG!s3$!%3G$Hi4M3ES!t7%Mi4N3EB!u9%Ni4O3RQ!uo%Oi4P3SQ'!s3$Pi4Q4EWL!sA%Q!sn$Ii4R4ESB!s:%Ri4S2I!ts%Si4T2R!tB%Ti4U2DT!s2$Ui4V2HO!s2$!sP$3ii4W3EH!si%Wi4X2I!uk%Xi4Y2EN!s2$!/qI$!xg7B!#LO+i4Z2zr!sV$Zi4[4ist!u1%[i4\2s!t0%\!sR$l!sd$7i4]3x3!vE%]i4^3x3!wh%^i4_3x!t9%4_i4`3x!tL%4`!s`$!'rC$K!s+$!s~$2!x;$2!/vA$!um$2!ym$2E!s+$D!s+$Ci4a3x17!so$ai4b3!%c6%4bi4c3!%cR%4ci4d3!%cn%4di4e3!%d2%4ei4f3!%dN%4fi4g3!%dj%4g!t/$!x?$2!/zv$@i4h2!+1t$4hi4i2!+26$4ii4j2!+Y\$4!vW$2?!s+$>!s+$=!s+$<o").
Qed.
  End Narrow.

    (** J6U's header loop exit record at hp (ICall6h's hd') *)
    Definition hdoutR : GzHeader.gz_header :=
      snd (snd (InflateHead.inf_loop_h ivar_16 flush
                  (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))))
                     hp, hd))).

    (** J6U's run of the head-erased twin at hp, its frame narrowed to the exit record (ICall6h.inflate_fl_Rh after F3) *)
    Definition infl_JRhN (ans : option (Prog.blk * (Z -> Z))) : Prop :=
      let r := snd (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)) in
      exists (regs' : bvmap 5 word) (m' : mem) (nout : Z) (sh : inflate_state),
        InflateHmBridge.brel (sh, r) (fst (fst (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush)), r)
        /\ 0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m'
             (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6h.hregs6 hp hb hdoutR)
        /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush)
                                a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                           (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (bv_unsigned ra)) m' (seg_rom psegs))
        /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp)
        /\ getr regs' 1 = Z_to_bv 64 (bv_unsigned ra)
        /\ FlGen6u.rkeep (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' FlGen6u.FL_KEEP
        /\ (nout = zlength (zr_output r) /\ -4 <= zr_consumed r <= zlength inb
            /\ FL_IREP m' (FlGen6u.IP pv S W) (iset_head sh hp)
            /\ izs_cells FL_MSGA m' pv (inp + zr_consumed r) (zlength inb - zr_consumed r) (outp + nout) (out_cap - nout)
                 (zr_strm r) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook
            /\ ExSmallIface.holds Segs6u.s6u_segs m' outp (zr_output r)
            /\ (W = 0 <-> is_window_blk sh = None)
            /\ MemRel.cell Segs6u.s6u_segs m' (pv + 88) 4 (zs_data_type (zr_strm r)))
        /\ InflHdS.hrep6 m' hp hb hdoutR /\ ZiHdKept.hrel hd hdoutR
        (* F2: the machine's exit length is the header run's *)
        /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 flush
             (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))))
                hp, hd))))).

    Lemma hshort_of_hrep6 : forall (M : mem) H hb' g, InflHdS.hrep6 M H hb' g -> ZiHdKept.hshort g.
    Proof.
      intros M H hb' g R6.
      destruct R6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                      & _ & BX & BN & BC).
      unfold ZiHdKept.hshort, ZiHdKept.bshort. unfold InflHdS.obuf6 in BX, BN, BC.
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
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31 /\ -2^31 <= zr_rc rM < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (forall a, outp <= a < outp + out_cap -> ~ ZtHrepU.hfp HA (is_head ist) hd a) ->
      infl_goal_h.
    Proof.
      intros ans IDH CARi HLq HI0 ASK JR MR INB N4 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF.
      pose proof SAt as (ZS & GA & _ & _ & _ & RGT & _ & _ & _ & IVT).
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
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
      { intros r Hr. apply EK. unfold FL_KEEP. cbn [In] in Hr |- *. clear - Hr. tauto. }   (*               speed: tauto over Hr only (was 48.8 s u over the whole context in z26) *)
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's: the twin is the plain run's state on sT
         up to its length (EsJ), which keeps the pair (ZiKeepRq); the hooked row keeps the model's (ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - rewrite EsJ, ZiKeepRq.rqp_set_length.
          pose proof (ZiKeepRq.inflate_p_rqp ivar_16 ans sT (mkZCall inb out_cap z) flush) as K. rewrite EPT in K. exact K.
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      exact (infl_post_Rh hdoutR HRL (hshort_of_hrep6 m' hp hb hdoutR H6) x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
               x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m' nout sJ ist' zr NO FM E1' E2' E10 EK' EN IR EHJ
               IZ HO DT (ZiInflCarU.isk_ranges_of_car sJ CARsJ) (ZiInflCarU.isk_inv_of_car sJ sT S W CARsJ IVT EWBJ EWLJ)
               ESBJ EWBJ EWLJ SQJ' RQJ EBL ESB0 EWB0 MSG Q1 Q2 Q3 Q4 RCV CRZ FB H6 PVI PV0 PVR PVAB OPL OUTR OCAP ODJ OAB OHF).
    Qed.

    (* ---- the D case at hp <> 0: the hook's side ---- *)

    (** the hook's pre at the W run's exit, the W frame narrowed to the exit record (ZiInflWU.infl_W_hookpre) *)
    Lemma infl_W_hookpre_h : forall (hdx : GzHeader.gz_header), ZiHdKept.hrel hd hdx -> ZiHdKept.hshort hdx ->
      forall (m1 : mem) (nout : Z), 0 <= nout <= out_cap ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
        (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
           :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6h.hregs6 hp hb hdx) ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> outp + out_cap <= ab ->
      munch (wl0 nout ++ U2Kit.fm_ivs (ICall6h.hregs6 hp hb hdx)) m m1 /\ wmono psegs m m1 /\ StoreOk.mem_grows m m1
      /\ hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) tp fc lo ab.
    Proof.
      ltac2:(KReplay.run1z (kr_t_ZiInflRHU ()) [] "#&4Sp%1p%2p%3p%4p%5p'2p'3g03g5g044lp,2hdf0O2g0469f1O1g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;g00C@S1<g00@iS1=g00@KS1>f0O2S1?Q1=f0p,7out_capO2O2g003;p,1mf2g004DS1@g004aS1AQ1:Q1;O2S1Bg005AS1CQ!s1%aS1D!sD%g006AS1EQ19g006gS1Fg007DS1GQ19p,2spO2S1Hg007nS1I!ur28LS1J!s4$J!s%$!u~&KO1S1L!uW%!s$%S1MO2O2Q1MO4Q!tV$Q!tQ'Q!tL$p,2pvO2Q!t10!si&S1NO1S1O!sa<4outpO2f1O4g0091g00:>g00;P!s}$p,1Sp,1WO3g00<bS1P!t5'!t~&Qg00=?S1Rp,2sTO1O2S1SO2O1O3O3!s\$>^S1Tp,2hpp,2hbf5!s@'1IVS1UQ!wq$AES1V!t@$g02fCS1WO2S1X!uJ1!s%88!tV%Y!vQ1Z!s/'[O2Q1=!snF!s%%N!sm/!s$1S1\!w0&!yQ$?oS1]Q1>!s:&g02g`S1^p,2LBQ1H!s=$Q1WO4!tM$Xp,2abO2Q1<Q!s]&!w@&S1_Q!u|$Q1V!s;&!ze/S1`Q!u;+\!s\+O2S1aO2S1bQ1^Q!zw$E0!tJ$p,3LBLO3S1c!tU$!sx3!t^%`!t^&f2Q1b!tc$_Q1aQ!|M$g3S1dQ1@Q1A!y?$!{n$eg047HS1ff;!~@$ijS1gQ!xG0?O3O1O3!|`$<O3!ss%k8S1hg00MVS1i!sA1lAS1j!s9&2g048oS1kp,2rcp,1dp,2stQ1cf<p,4errv!zp%g04:FS1lO2S1m!s9%Q1FQ1H!xQ:!|q%!zk&nO1S1oO1S1p!xF/qO2S1rO2S1sp,2tpp,2fcp,2lo!vD%<O2O2O2f0!vD%p,3PREg00Ab!t|1!wF-p,1m!u-&p,2ra!~m$!t'8=!v'%C[S1t!su&!uo%p,1mO4S1u!sG%FCg00GXg00HiS1vg00J7S1wg00K=S1xp,1dO4S1y!xn&2S1z!s_%LES1{Q1wQ1xQ1ig00NcS1|g00P5S1}!tw%1dO7S1~!sW%QES20Q!wt%g00RPS21Q1Cg00ScS22g00T!uR'!xy$V7S23Q2!~R$S24O4S25!sp%VWS26!vB'm!uf%3S27!sD%WmS28!t6&O2S29!s=%Y6S2:!s=&!vF$Q1HO4S2;!ze$=g00Z=S2<!s}$O1!sH$O2S2=!sE%!|T$2log00[HO2Q1HO2S2>!sC'H!{^&S2?!s9%!s6$Q1PQ1Q!yX$J!s%'nO1S2@!y7$2AO1S2BO2S2CO2S2D!tw%\dS2E!#8W$]>S2!zC+6O1S2GO2S2HQ1>O3S2IQ1<Q2EQ1:!xq$!{0'0]^O2O3S2J!sF';Q2FQ!#96&raO2S2KQ1QO2S2L!sr&M!tK%^oS2N!yb$O1!u@$!uV%>g00`4Q1v!x_%!y+&2OO2Q1]Q2O!u`-7O1S2PO2S2QO2O2S2R!sk/aF!sk4SO2S2T!#4p&VQ2Sg00bXO2!v]4K!vU%UO1S2VO2S2WO2S2X!u0%d4!#3\$!so$?Q1]f0!sa$YO1O2O2i201bpB0120g00dU!tU2O3S2Yg00ecQ1yQ!tb%ZO2S2[O2S2\O2S2]O2S2^O2S2_O2S2`O2S2!vi$!xf$cO2S2dO2S2eO2S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2l!ts$!#5c$eQ1ff@O1Q!#5N2D!#5N,AO3!sY$h!{#&!s7+!#5?$AO2Q!#5:6A!#5:'mQ!#43DuQ!tg&zQ2k!tp3D!tp6H!tp-E!tp3E!tp0E!tp:E!tpP!tg+~Q2j!tp3H!tp6L!tp-I!tp3I!tp0I!tp:I!tpP!tg'25Q2i!tp3L!tp6P!tp-M!tp3M!tp0M!tp:M!tpO!tg+27Q2h!tp3P!tp6T!tp-Q!tp3Q!tp0Q!tp:Q!tpP!tg'29Q2g!tp3T!tp6X!tp-U!tp3U!tp0U!tp:U!tpP!tg'2;Q2f!tp3X!tp6\!tp-Y!tp3Y!tp0Y!tp:Y!tpP!tg'2=Q2e!tp3\!tp6`!tp-]!tp3]!tp0]!tp:]!tpP!tg'2>Q2d!tp3`!tp6d!tp-a!tp3a!tp0a!tp:a!tpP!tg'2?Q2c!tp3d!tp6h!tp-e!tp3e!tp0e!tp:e!tpP!tg'2DQ2b!tp3h!tp6l!tp-i!tp3i!tp0i!tp:i!tpP!tg'2IQ2a!tp3l!tp6p!tp-m!tp3m!tp0m!tp:m!tpP!tg'2JQ2`!tp3p!tp6t!tp-q!tp3q!tp0q!tp:q!tpP!tg'2MQ2_!tp3t!tp6x!tp-u!tp3u!tp0u!tp:u!tpP!tg'!#Di+2^!tw3x!tw6|!tw-y!tw3y!tw0y!tw:y!twP!tn22RQ2]!tw3|!tw5p+01A!tz-}!tz3}!tz0}!tz:}!tzP!tj'2TQ2\!ts2!t_%!tv8E!tv,p+01B!ty2!s:/j!s7,!u#8!sA$!u&P!ty'2XQ2[!u&6E!u&9I!u&1F!u&6F!u&3F!u&=F!u&P!ty'2YQ2Z!u&6I!u&9M!u&1J!u&6J!u&3J!u&=J!u&PYQ2Zg01SQ!sr$O1!#\zN!s%DJ!s%:!sA>!s%$2UO1!s$wS2mQ!#TG'O2g04;_p+01Qp+01N!wR$p+01K!ws$g01]GS2nQ1HQ!#S4$o!#Q3$Q1HO!#^,$>!s?&p!s4'HO2S2q!#fv$!s+%S2rg01^8S2sQ1QQ!#R-$t!#_I$!#S?%u!sd'PO2!s?&2QO2!sf'v!s/'w!tM'!s\$xg01^`S2yg01_<S2z!t,%f1O3pB0000i212HapB0121S2{Q2xQ2y!t9'!t-+pB1!sF$|Q!to&BO2S2}Q!td,B!td,C!td,~!s/&30!t#&!tO&B!tO,!tI&31!tI1C!tI232!tI&1IQ18O1S33O2S34!tQ,33!tQ+!#Tw$!sH%5!t\+36!s/'7!t\033!t\58!t\0!sk,!t\'9!v#'VO2S3:!v#-V!v#,W!tI,;!s/'<!v#1V!tI5=!v#1W!tI3>Q2nQ!#YF&3?!sN'KO2Q2x!s4'LO2S3@!yy03A!v`'!#i[,3B!u1,!s>-!vf'S!u8,C!s/'D!u80!s[+!u?5E!u?0!sr,!u?'Fg01_`S3G!uD,Hg019TS3I!#\5%1Q!#[u$3JO1!#\H&KQ1Vg01`AS3KQ1Qg01`^S3L!sk,MO2!uw$O3!u%'Ng01a;S3O!sK,P!un$<Q3@Q1]Q2L!s=$!ud,Qg01abS3R!sX,S!v3$!t_$!#iv'Q!t7$Q1=!sh$>!sh/Tg01bIS3U!sh,VQ3J!u<&3M!uO$!sS'Wg01boS3X!sS,Y!sS,2LQ2K!sS,Z!sd$!s=$1;Q3G!#4%'3[Q!vX+2G!vX&\O1S3]!vn'HQ1VQ3KQ2GQ3L!s_,^O2Q2H!vQ/_Q3O!sF,`!{9'!s4$!#F>$q!vW$!sH%!um,bQ3R!s^,c!sJ$!tY$2S3!#N5$!s7$2!#5s%!#b:$!sf-eQ3U!sf,fQ3\!vP'^!vP0gQ3X!sN,h!sN,2HQ1H!sN,i!s_$!s=%;f5g01cUS3jg01coS3kg01dUS3l!uS'O2Q3aeS3mO1S3n!t~$!#`j%!sD%S3of=Q3jQ3kQ!s\%!yN%Q2ueS3pO1S3q!s\$=Q1>f8!|X$f8!sK&S3rfAQ!sL%sQ3CfE!s3&tQ3;fH!s3&uQ36fK!s3&vQ2~fN!s3&wQ2v!#bS&Cg01e6S3xg024oS3yg025[S3zQ1;g026DS3{!s1$1<HS3|Q3|g01<gS3}O1O1S3~O2S40Q!sV$Q!sQ$Q3|Q!sD$2S41!s9'}O2S42O3S43O3S44g026mS45O2Q23Q3xO1O3g01X9S46!s5$g027YS47Q1;Q!s+$g0287S48Q1;O1f2g01ebS49Q1;f2O2S4:O4f1Q!sF&O4g01f@S4;!s5$g0226S4<g01gBS4=!s;&1gmS4>g01hLS4?Q4?g01hlS4@g01f^S4AQ!sQ&Q4>Q!sG$Q!sB$iLS4B!v3%j7S4C!vg$!#?L$3!v4$4DO2S4Eg022ZS4Fg023AS4G!sY%lGS4H!sY$QO2S4IQ11Q2AO1O3S4J!u/$ljS4KO7g01NRS4LQ4?O1Q4<!t\7Q!ts9Q!tn'kAS4!~C$!tt&3O2S4NQ!tO&OO!wY$OQ4FQ4EO4Q4KO7Q!t@+!t%>Q!s[&G!s2$IQ19O3S4P!si&O8O8g01mJ!sg,@O2S4Qg01mlf0f2Q!|I$[QS4Rg01n^S4SO2Q2EQ!s6$o>f0f2O2Q4SO3dg01oj!t~$>f1O3O4S4Ti224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6!{p'=f1Q2C!#BJ%Vf1!v=$!tT$!s7%2!s7$!#=Z0!#9|&5!s+$6f0p,2abp,2pvftp+01iO4i277__arith!t[$7i287__sat27!s7$8i29!s7&5!s7$9i2:!s7&3!s7$:i2;!s7&1!s7$;i2<!s7%18!s7$<i2=2H0!s2$=i2>2H!sq%>i2?2r!s>%?i2@2q!s2%@i2A2H!sb%Ai2B2H!tZ%Bi2C2H6!s2$C!sh'D2H4!s2$Di2E1r!s1$Ei2F1q!s1$Fi2G2H!tx%Gi2H2H2!s2$Hi2I2H!u#%I!th'J1H!s1$Ji2K!u8&!tH%K!s+$<i2L!s=&9!s7$Li2M!uq&!u0%M!s+$;i2N!s=&!t;%N!s+$:i2O!s=&!u$%O!s+$9i2P!s=&!uQ%P!s+$8i2Q!s=&!v$%Qp+01@Q2oQ2rQ2tQ2wQ2{Q2|Q2}Q30Q31Q32Q3:Q3<Q3=Q3>Q3?Q3AQ3BQ3DQ3EQ3FQ3HQ3NQ3PQ3QQ3SQ3TQ3VQ3WQ3YQ!#<_2[Q3_Q3`Q3bQ3cQ3eQ3fQ3gQ3hQ!#9d0Q3nQ3oQ3qQ3rQ3sQ3CQ3tQ3;Q3uQ2~Q3vQ2vp-0!sV$!#6J$Q!#6C%Q!#5v$1O2S4UQ!#5c%!#3P9g024KS4V!#3lS!#3S&>O2S4W!~t$N!~f&S4Xg02=_S4Y!sf7f3O6!#3v-XO8Q4QQ4T!wS$!xF%!ym%4!}o'R4__p!}}%R!uj&1<Q1?f1!#M;&!ud%Z!}S4Rf0Q1=p+01l!$,#-!s7%+01kO!t9%!zL%!z;%:!z&%!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!sJ-D!s+$E!s+$F!s+$G!s+$!{k%I!sz-J!s+$!{l&!s+$L!s+$!{V&!s+$!{K&!s+$!{@&!s+$P!zqC4Q37Q38Q39!z}~!z}V36!z}$~Q3w!{',!s%,CQ3xQ3y!#?D3~O1S4[O2S4\Q44O3Q!#?/0!{e,!#>}+!{q&3O2S4]f2!#>g+f!sM+!#?A%4!sQ&4O2S4^O4O4!|HB!|+B!#<g$KO2S4_!|+$J!|++`Q!#=t]Q!#=o%N!t1'!u#$aO3!t3$_!#=d3!t0:!~O:!}g96O6!udH!$3&%2S4b!t\$a!#>W&!#?DJ!uQ+bO3g023dS4cQ!#?F/!#32B!#=s$i2S4__x3!s4$Si2T4__x!sH%T!#3L0!s%+=f3!#>F/f3O2f4O2Q1<f6!sE$f4O2!#R:%V!s4%!#>T6!#>Z1!s+$S!s+$T!#4?,Q1>p+01oO2!#>y%!#4I&!s<$!$9f%!#?2$fp+01nO!#:I$!#>y%!~c-!#4[~!#4[o!s+$!#<_%O9!#c@5M!#c@8Q!#c@0N!#c@5!s:$!#c='N!#bW$!t06N!t09R!t01O!t06O!t00O!t-:O!t-9S!t-1P!t-6P!#eR2PO!#eR;P!#eRN!tp2P!tp9T!tp1Q!tp6R!ux0R!ux+!sJ/S!sJ0S!vB8S!tP9W!tP1T!tP6T!vB3T!vB=T!vBP!t4/U!u:0VO2g04=Mp+01Zp+01Yp+01X!u$$!sF$f5f1!s]$!uR$p+01Rp+01Op!wo$!{<$!$<B$!$>{+Q1|Q1}!si$g031h!$7B/Q2SO5S4dO7Q1<Q!$?$$+01WQ21Q24O4!s<$!$>L%!tS$!uB$!v7$!$>E$!vj$2Q!$>;$!sH&!$><%!ug%!w\&!t^7XQ!tG4X!tG:X!tG7X!tG/X!tG3!x{6X!x{9\!x{1Y!x{6Y!x{3Y!x{=!$,bO!v78Z!v75[!v7:[!v77[!v7/[!v77!s~+\!s~:\!s~7\!s~/\!s~1!w56\!w59`!w51]!w56]!w53]!w5=!$0#P!un'^!un:_!un7_!un/_!un5!sf-`!sf7`!sf/`!sf/!vT6`!vT9d!vT1a!vT6a!vT3a!vT=!$1cP!uV,b!uV7c!uV/c!uV3!sM+d!sM/d!sM,!u{6d!u{9h!u{1e!u{6e!u{3e!u{=!$2nP!u='f!u=/g!u=,g020Ig04?>!#6a'O3S4eQ4dQ4e!~H9if0O7i2U1dpB012Uf=p,1dg04@Op,1dO1O6!s_9h!sE$7g01W@S4f!v^3h!v^9l!v^1i!v^6iO3S4g!va1iO2S4h!vd;!$4bFS4!sj$jO2fGQ4fQ4gQ4jfC!s1$hQ4ifBg01W[S4kQ1;Q1rQ!#Sy%!$Sd1+01jO4S4!$Gp$!v67j!v6%S4mQ!#5=-j!~M'S4n!}h2j!{8&S4o!zl0jO2S4p!s9$!x['j!uI$f0!#3<%!$Qt34AlO2S4qf0!~8&=!#`:%!{o&D!s+$!$PA%!#kl%Q1>!|\&!$P_5Q1mO2S4rQ1Q!sP/!$PR-!$Oh$!$OI0Q1I!#M1%Q2WO2S4sQ2YO2S4tO2S4uO2S4vO2S4w!{C%!s$7i2V1z!zR$VQ!w[&l!w[&!wD%!w#%!vl%!vX%!vK8Q1r!vL24qQ1rO2S4x!s7&1r!vB&S4yQ!vE4Q1r!#pE$4z!#s&$4{Q!vL4f0!v@-!uM?!uH'f!yq7i!#49%!}_8!yn'|!tF$!yn'i!yn,}!s?$!yn,i!yn+~!s@$!yn'iO2S50!vI0i!vI,S51!vL,!vA%!v4/!us7!w`$!ut'S52!uw$S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2g04CGp!#]D'!x6%!tp$+01hfGfCp+0!vL%gp+01`O:!}z$|Q5=f0!s1$}Q5<f!s<%~Q5;f6Q4fQ50Q5:f2!s1$1Q59g04E7Q51!uz-!~T$HO4g04ER!v73Q1Hf1!#da~!#daz!#UF%!#da3!#[S$:!#sS-S5>!#[J`!#Wu'!#dY$IQ1ZO1S5?O2S5@!#ZP%b!#[]&5A!#Xs+!#eeVNQ4Fg01kdS5!s7%b!tF'qO2S5CO3S5D!#[e'!sq?5D!th0O7!#YkH!vx&!#Y6$0Q5?O2f1O2S5E!}{$=f1Q1Ff2!t^&FO2Q1=Q5Ff!~f&!#pd4!$bG$lop!#NU$S5!#W>$!#f%~!#f%|1!$dV%!#3]$!#\U$!|n$2O2eO7O3Q4fQ2=Q58fy!}b$xQ57!|o~!|o~!|o8!|ZE!{g/!|eR!$={B4DO1S5H!$<_95IO2!}D%!|/+!{XP5E!#y3'5IO2Q5F!{67Q!z}~!z}~!z}&4xe!zT$yQ56!zT~!zT~!zTZ!#6sD!#6$+!z~I!#7E%NQ!#7:$J!#6k0!#6iPf0!#uY'Ff1Q1q!$$J$!$$2;Q1Hp!#`o$!s{$!zJ~!zJ~4fQ2DQ55fm!zQ${Q54!zQ'n!#Et&!#k&$!#FW$5KQ!$F|'4zO2S5L!#ku-!{/[G!t:+!$;#+r!$;#0!#GP%5MO2!tH$!$8g&Q3O!sc,aQ1<Q5LQ1]Q4z!$:n/Q3R!sM,!$:],4z!uW%!#HP$!sU-U!sU,!$:/&5!$>%-Q3X!sH54zQ1r!sH+5M!s:';!}b~!}b$fEQ3m!#MK$!#}Z$@O2Q1]f@!u{&fIQ3pO1Q3CfM!s0&;fP!s0%2~fS!s0&!#y74!s%5CQ3xg02:9S5NQ!$:D&:eS5O!s1%;N!s-&o!#tq&5P!#yp,!s%=4[O1S5QO1S5RO1S5SO1S5TO1S5U!#9R$VO1S5W!s2%XO2O3!#zu/5WO2S5Y!s:1VO2Q!tg$Q!tS+5TO2S5ZO3S5[!%1p$Q!u?'!tu,5XO1O2!s<&!sg+5Y!tB3UO2S5\Q4!%2|%Q3yQ4!#|;$O2O2S5]!#|q85QO2S5^!s:&4\!s/'0!sp,45O2S5_!sf&!so+!s/?!sS-!#}`'!s$1!#}n8!s+%^f3!#~#/9O2f8!#I8+O4f:!sF06O2S5`!s;2:O2f:!s[/!#~]-!sN-!uS$a!sQ/f2!sG07!so5!#9UC!$0d:8U!#:,U!|p$!#3y$bg01jZS5cQ4W!#9R&6S5d!#BBIC!sp$@O2S5eQ5c!#BS$g0299S5f!x|$b!#~4+2@O1!#Ay$!s8$5HO2S5gO3!#:r,!$#uXX!#<mDcQ5b!$#M5!w4OQ!v4K!#=P$5e!#=P%h!v7+Q!v23pO2O3S5iQ4N!u}O!#?iVWQ4FQ5h!$+#J!srF!#@]4X!$&W$!t%_!zY%mO2Q4F!vD'JQ14O1S5jO2S5k!#Rg'l!t8`5gQ!{[/!$0:f!t|%oO2S5mQ5@O3S5n!vH$e!t3g5k!sr$m!uv+o!suBg02>C!uCb5O2S5pQ!$2W'!#Ma$[O2!#UxG!sU&\!x<%5p!}7+S5q!~J[!$3A8<O6Q5q!$4?\!{UE!zJ,!#>7%r!uyH5r!$4QXN!z\0!$4A$!s$3!#IyF!$4I$!$4A$i2W4__x!s@%Wi2X4__x!sH%Xi2Y4__x7!s4$Yi2Z4__x8!s4$Zi2[4__x9!s4$[i2\5__x1!$_$$\!s+$R!#B:D3\g029\!#Dm$S5s!#E+$f7!#G0'f:O2f8!#F{,1<Q4ZQ1]f1!$XC&!s\'Q1Ff9!#[g%t!sg,;O2f3!sg/=Q1>Q5tO2!#IO'f!$6H1Q1=Q2mf8!$P,$1;f<!#kt%=Q1Vf;!#]4$<O2Q1=f;f<O2S5u!%Ix'f;f:O2!%Ih,f;!tu$1<fC!sK,<f;!sK1!#tI%!#FN+;O2Q5u!tQ+;!#HX,!s+b!$8n<W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$Rf0Q1_f9fGf8!#_K&!$n2+!%Kt3p+02PfFf>f5fLfVfsp!$-e&^p+01bp+02Bp+02Ip+02OO!#Ob$!#PjGi2]3H1!$Na$]i2^2r!$O_$^i2_2q!s2%_i2`3H1!{j%`i2a3H1!{}%ai2b3H1!sM%b!sk'c2H!tD%c!s+$!$:a~!$:aWQ4fQ2JQ53feQ4fQ52Q4wQ3!$WQ%O2Q52!s>$!#s[+4vf]!s8$RQ4ufY!s1$TQ4tfUQ4fQ4sQ2Y!#Z1~!#Z1~!#kM3U!#k8iIO3Q4c!$\X,1!$wW$3S5v!#=K3!syI!#bL'3!#Fl&cQ!ss+!#7[B!sb$]!#j8$1Q!#xV%!s8&1!#xm1!~D/f0Q2SfpO!sy%!#ZN~!#ZN{fM!#Ly$!s$?Q4rg020eS5wQ1l!$Q0-f1!#UQ%6!yC5!#N#$!yH,!#>B\!#gp4J!#gj0!$~X12Q5j!#gt8!#g|+xO2S5y!#?3HyQ!$Ko/7!yc;!#9R'Q5x!yV%5xQ35O2O2f!#6D$7i2d6!$^I$!s6$di2e!s6%!sF%e!s<%!so,1l!zG&l!so&eO2O6!$$}&sO2Q5wQ1r!$V&~!$V&~!$V&0Q!#@Q5!#X:0!#X/-42!#W|'!#WL&!#Yk&5[!#Y^2!#Xs%R!~y%2!#YP&!#\[&<!#SG%=6Q!#TR%!sK$!sl'!#YD&5Z!#Yj0S!#Zo'4\Q40!#Xd-!ws$!#Y'-!#Xw>!$WL%6!s6&5`f6!#Xu/6!#YH+!s?1!st2]!sE/!su,a!$Xj-O!#XF[!#T8K!#Gm%!#T&$iQ5e!#SlM!#Pnbe!#PnP!$ZLa!#mx$_!#PwgnQ!$e=-!vFD!#Q>,!#6X[5J!#5WHJ!#5W1!#M#`!#Lw$!#Lo$Q!~Q5!#Kk'1!#K&+6O2f5!#K&02mf3!#I3'6!#J^&f4!$[-&f4f5!#Is%Vf8!#Jq$!s7%f8f9!#J#,Q1Ff7!#LE%z!#7]%z!#6l%!#Impf0f9f8!#IG3!#rX$f>fmp+01Lp!$Pk&Tp!$QD&\O!#>$$!$[g~!$[g~!$[g1Q1<Q5KQ1]Q1r!#:u/4ie!#4O$i2f4AEF'!sV$fi2g3ST'!yH$gi2h3MI!s3%hf1f0O2n200100001012!s/$0!#S,$Ji2i4AUX!sT%i!sTEj4ERR!sT%j!sTC!s+$f!sL=i2k1a!u7$ki2l2MG!sW$li2m2WM!s2$m!t_En2MU!s2$n!sR?!t2%o2A!wW%oi2p3ID!|}%pi2q3CF!tL%q!t@Er3AN!$qC$r!sSEs3AN!s3%s!sS+1!sS;t3SCH!s3$t!sSEu3FR!vD%u!sSEv3RAE!s3$v!sSEw2TP!s2$w!sREx4SP1!#4k$x!sTEy2AB!s2$y!sREz4SP!sT&z!sTE{4LOS!u+%{!sTE|3ATL!s3$|!sSE}2S!#78$}!sRE~2MI!s2$~!sRD303AUXpB0130!sSE13ERR!sS$1!sSE23AEF!sS$2!sSE33LB!t$%3!sSE42H!w'$34!sR?2!sR$53OU!v'$35i363OP!sl$36!s`E73O!xh%37i384OUT!to%8i393OP!x$$39i3:4PV!sO&:i3;3PV!sN%;i3<3PV!t>%<i3=3PV!tX%=i3>2F!|E$3>i3?2NO!s2$?i3@4nout!s4$@i3A2m!~B$3Ai3B3HS!}M$3Bi3C4HRE!tP%Ci3D3hdx!s3$Do").
Qed.

    (** the header's footprint at a later record (hrel, short buffers) lies in the entry record's ranges *)
    Lemma hfp6_ranges : forall (g' : GzHeader.gz_header) zz, ZiHdKept.hrel hd g' -> ZiHdKept.hshort g' ->
      InflHdS.hfp6 hp hb g' zz -> exists r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) /\ fst r <= zz < fst r + snd r.
    Proof.
      intros g' zz HREL HSH Hz.
      pose proof (ZiHdKept.hrel_short hd g' HREL HSH) as (KX & KN & KC & _).
      unfold InflHdS.hfp6, InflHdS.obuf_in in Hz. destruct Hz as [Hz|[Hz|[Hz|Hz]]].
      - exists (hp, Z.of_N GzHeader.SIZEOF_gz_header). split; [unfold ZtRepU.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. lia.
      - revert Hz KX. destruct (GzHeader.gzh_extra g') as [l'|]; intros Hz KX; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KX. destruct KX as (l & El & EL).
        assert (PX' : HA (ZtRepU.hkey (is_head ist) 1) = Some (InflHdS.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepU.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdS.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepU.head_ranges, ZtRepU.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. unfold ZIface.zlength in Hz. rewrite EL in Hz. lia.
      - revert Hz KN. destruct (GzHeader.gzh_name g') as [l'|]; intros Hz KN; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KN. destruct KN as (l & El & EL).
        assert (PN' : HA (ZtRepU.hkey (is_head ist) 2) = Some (InflHdS.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepU.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdS.hb_n hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; rewrite EL in Hz; lia].
        unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepU.obuf_range. rewrite El, PN'. left. reflexivity.
      - revert Hz KC. destruct (GzHeader.gzh_comment g') as [l'|]; intros Hz KC; [| destruct Hz].
        unfold ZiHdKept.hbuf_kept in KC. destruct KC as (l & El & EL).
        assert (PC' : HA (ZtRepU.hkey (is_head ist) 3) = Some (InflHdS.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepU.obuf_ptr in Q; rewrite El in Q; exact Q).
        exists (InflHdS.hb_c hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; rewrite EL in Hz; lia].
        unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepU.obuf_range. rewrite El, PC'. left. reflexivity.
    Qed.

    #[local] Abbreviation wR0 := (ZiInflWU.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

    (** J6U's call state with the header at the hook's return memory (ZiInflWU.infl_W_twf3 over TWFH): the hook keeps
        every client cell outside hook_X, the header's included *)
    Lemma infl_W_twf3_h : forall (regs' : bvmap 5 word) (sz : Z) (m1 m3 : mem),
      ICall6h.TWFH wR0 regs' (FlGen6u.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
        AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m1 hp hb hd ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> stk psegs m3 lo (bv_unsigned sp - 320) ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      ICall6h.TWFH wR0 regs' (FlGen6u.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
        AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m3 hp hb hd.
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
      (* the header at the W run's exit record: kept buffers, short *)
      pose proof TW as TW'. destruct TW' as (spx & s0x & cxx & rxx & L0x & T). cbv zeta in T.
      destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf & HKf).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf) as HSf.
      apply (ZiInflTwfhU.twfh_local wR0 regs' _ inp outp (iset_head sT 0) _ flush _ _ sz m1 m3 hp hb hd); [| | | exact TW].
      - change (bv_unsigned (PropExec.getr wR0 2)) with (bv_unsigned sp).
        cbn [FlGen6u.ip_p FlGen6u.ip_strm zc_avail_out zc_input].
        intros a Ha. pose proof (bv_unsigned_in_range 64 a) as Ra. change (bv_modulus 64) with (2 ^ 64) in Ra.
        rewrite <- (Z_to_bv_bv_unsigned a). change (Z_to_bv 64 (bv_unsigned a)) with (wa (bv_unsigned a)).
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) (bv_unsigned a)).
        { destruct Ha as [H|[H|[H|[H|H]]]].
          - left. unfold FL_ZWD in H. lia.
          - right; right. exists blkS. split; [apply in_or_app; right; exact INS| unfold FL_ISTATE_N in H; lia].
          - eapply ZiInflWU.rcl_widen; [eapply rclient_range_addr; [exact PVR| lia]| exact LIB| lia].
          - eapply ZiInflWU.rcl_widen; [eapply rclient_range_addr; [exact OUTR| exact H]| exact REF| lia].
          - eapply ZiInflWU.rcl_widen; [eapply rclient_range_addr; [exact INR| cbn [zc_input] in H; unfold ZIface.zlength, Prelim.zlength in *; lia]| exact LIB| lia]. }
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
        assert (CL : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) zz).
        { eapply ZiInflWU.rcl_widen; [eapply rclient_range_addr; [exact RC| exact Hzr]| exact LIB| lia]. }
        assert (NXa : ~ hook_X zz) by (apply NX; lia).
        change (Z_to_bv 64 zz) with (wa zz). exact (proj1 (RP zz Hzz CL NXa)).
    Qed.

    (** the D post's P half at hp (ZiInflDU.infl_D_P): J6U's MEM exit state, the model's head put on it, as srep's twin
        at the head witness hp; no window *)
    Lemma infl_D_P_h : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = is_head sT -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> wmono psegs m3 m4 ->
      FL_IREP m4 (IP pv S W) (iset_head sJ hp) ->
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
      intros m1 m3 m4 ist' zr sJ CARJ EHJ IBJ SQJ RQJ W0 WM1 RP3 WM4 IR4 IZ4 DT4 HO4 OL CR MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI
             OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in SCJ, WCJ, WLJ.
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrU.img_lo \/ AddrU.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWU.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - unfold hook_X, PAEF_BLOCK. first [solve [clear - Hy HO; lia] | lia]. }   (*               speed: narrowed lia, old lia as fallback *)
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWU.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWU.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| lia]).
      assert (SO : S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWU.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWU.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWU.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      { pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        unfold inf_blks. rewrite <- ESBq, <- EWBq, SBJ, WBJ, ESB0, EWB0. apply Permutation_refl. }
      split.
      { unfold srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, W, hp.
        unfold ZiRepU.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [rewrite EHJ; exact GA0|].
        split; [exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarU.isk_ranges_of_car _ CARJ)|].
        split; [unfold ZiRepU.isk_blocks_hz in *; rewrite SBJ, WBJ, LNJ; exact BLK|].
        split.
        { unfold ZiRepU.isk_wr, IS_SIZE, ISLayout.isl_SIZE.
          split; [exact (ZiInflWU.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros HW; exfalso; exact (HW W0)| exact (ZiInflWU.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepU.isk_apart. split; [exact APS|]. intros HW. exfalso. exact (HW W0). }
        exact (ZiInflCarU.isk_inv_of_car _ sT S W CARJ IVT WBJ LNJ). }
      split; [exact CUJ|].
      destruct (ZiInflWU.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** J6U's run of the head-erased twin to the zalloc call at hp, its frame narrowed to the exit record (F3) *)
    Definition infl_JWhN (sz : Z) : Prop :=
      exists (regs' : bvmap 5 word) (m1 : mem) (nout : Z),
        0 <= nout <= out_cap
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Frame.frame_mod m m1
             (((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout)
                 :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT))) ++ ICall6h.hregs6 hp hb hdoutR)
        /\ (W = 0
            /\ OC.msteps psegs (@OP.mkst (OP.mkFP FR fc) wR0 (Z_to_bv 64 U_INFLATE) m (seg_rom psegs))
                               (@OP.mkst (OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs))
            /\ getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook /\ getr regs' 10 = Z_to_bv 64 0 /\ getr regs' 11 = Z_to_bv 64 sz
            /\ getr regs' 12 = Z_to_bv 64 1 /\ getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)
            /\ getr regs' 3 = gp /\ getr regs' 4 = tp
            /\ ICall6h.TWFH wR0 regs' (FlGen6u.IP pv S W) inp outp (iset_head sT 0) (mkZCall inb out_cap z) flush
                 AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook sz m1 hp hb hd).

    (** the header's ranges stay writable through the W run, the hook and the denied run *)
    Lemma hdr_wr_chain : forall (m1 m3 m4 : mem), wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 ->
      wmono psegs m3 m4 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) -> wr_at psegs m4 (fst r) (snd r).
    Proof.
      intros m1 m3 m4 WM1 RP3 WM4 r Hr. destruct (HH2 r Hr) as (RC & WR & RO & _).
      pose proof WR as (W0 & W1 & _).
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      destruct (Z_lt_le_dec (snd r) 0) as [Neg|Nn].
      { split; [exact W0|]. split; [exact W1|]. intros i Hi. lia. }
      apply ZiInflWU.stk_wr; [| exact Nn].
      eapply ZiInflWU.stk_chain; [exact WR| exact RO| exact WM1| exact RP3| exact WM4|].
      intros y Hy. split.
      - eapply ZiInflWU.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ RC Hy)| exact LIB| lia].
      - unfold hook_X, PAEF_BLOCK. lia.
    Qed.

    (** THE D CASE at hp <> 0 (ZiInflDU.infl_D_core over the header layer): the hooked run asks, the schedule denies *)
    Lemma infl_D_core_h : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      zalloc_hook_denied -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      infl_JWhN sz -> ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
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
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      unfold infl_goal_h, zliftD. apply implM_getD'. cbv beta.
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
      (* the W run's exit record: the header kept and short; the window's size *)
      assert (HRK1 : InflHdS.hrep6 m1 hp hb hdoutR /\ ZiHdKept.hrel hd hdoutR).
      { pose proof TW as TW'. destruct TW' as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                       & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf1 & HKf1).
        exact (conj HRf1 HKf1). }
      destruct HRK1 as (HRf1 & HKf1).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf1) as HSf1.
      assert (IB : 0 <= items <= 2 ^ 23).
      { clear - TW. destruct TW as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre_h hdoutR HKf1 HSf1 m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & MG1 & HPRE).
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
      pose proof (infl_W_twf3_h regs' items m1 m3 TW RP3' ST3' PVI PVR OPL OUTR INI INR) as TW3.
      assert (RK : FlGen6u.rkeep regs' RH FlGen6u.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6u.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6h.inflate_fl_deniedh (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) (iset_head sT 0)
                  (mkZCall inb out_cap z) flush (bv_unsigned sp) (bv_unsigned ra) inp outp AddrU.f_fa_zalloc_hook
                  AddrU.f_fa_zfree_hook items hp hb hd TW3 RK G2 G1 eq_refl eq_refl ltac:(lia) ltac:(lia))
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
      match type of E10 with context [Infl6C.cL ?v _ _ _] => set (vD := v) in * end.
      assert (HI : ir_in rx = InflCtx6.cv_NI vD - 4).
      { unfold vD, ICallN6h.cvDh, ICall6h.cvWh. cbn [InflCtx6.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
      assert (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32) by (cbn [zc_avail_out] in Rlo; lia).
      set (sx := iset_length s0x4 L0) in *.
      destruct (ZiInflDU.lv_pre_leave vD sx cx rx HI HO) as (LS & LZ).
      assert (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                    = (InflateArms.SLeave, InflatePHead.whd (mkW s0x4 cx rx) (is_head sT))).
      { rewrite InflateHmBridge.went_W1M.
        replace (InflateInvApi.W1M sT (icall_of_zcall (mkZCall inb out_cap z)))
          with (InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z))) (is_head sT))
          by (rewrite <- InflateIeqHW.W1M_head, InflateIeqH.ih_head_head, InflateIeqH.ih_head_eta; reflexivity).
        rewrite (InflatePHead.inf_loop_head ivar_16 flush), EL2. reflexivity. }
      destruct (InflateIeq16D.SEQ_INFL16D ist sT (mkZCall inb out_cap z) flush wp _ CARi ZC N4' SQ ELp ELt) as ((ZEQ & SQR) & EDT).
      rewrite lv_pre_whd in ZEQ, SQR, EDT. cbn [fst snd] in ZEQ, SQR, EDT.
      assert (BR : InflateHmBridge.brel
                     (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR)
                     (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wp)) Z_MEM_ERROR)).
      { destruct SRL as [-> | (l & -> & _ & Ll)]; [apply InflateHmBridge.brel_refl|].
        rewrite InflateHmBridge.lv_pre_len. cbn [fst snd]. rewrite InflateCarInflate.mode_length.
        apply InflateHmBridge.brel_len. right. split; [apply ZiInflDU.live_length_mem0| exact Ll]. }
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. rewrite InflateHmBridge.lv_pre_len. reflexivity. }
      assert (NHL : InflateIeq.hlen_live MEM = true -> False) by (intros X; vm_compute in X; discriminate X).
      pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => False_ind _ (NHL X)) SQR) as SQJ0. cbn [fst] in SQJ0.
      pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
      destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
      (* the post's twin: J6U's MEM exit with the model's head *)
      set (sJ := iset_head (iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM) (is_head ist)).
      assert (EsJ : sJ = iset_length (iset_mode (iset_head (fst (InflateHmBridge.lv_pre (mkW s0x4 cx rx))) (is_head sT)) MEM) L0).
      { unfold sJ. rewrite <- LS. change (mkW sx cx rx) with (InflateHmBridge.wl (mkW s0x4 cx rx) L0).
        rewrite InflateHmBridge.lv_pre_len. cbn [fst]. rewrite EHD.
        destruct (fst (InflateHmBridge.lv_pre (mkW s0x4 cx rx))); reflexivity. }
      assert (SQJ : InflateIeq.SEQ (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) sJ).
      { rewrite EsJ. apply SEQ_set_length_r; [exact SQJ0|]. intros [X|X]; [rewrite ZiInflDU.live_length_mem0 in X; discriminate X|].
        exfalso. change (InflateIeq.hlen_live MEM = true) in X. vm_compute in X. discriminate X. }
      assert (EZ : zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR
                   = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. change (mkW sx cx rx) with (InflateHmBridge.wl (mkW s0x4 cx rx) L0).
        rewrite InflateHmBridge.lv_pre_len. cbn [snd]. symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT). }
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
      assert (ZS1 : zr_strm (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_strm zr)
        by (unfold zr; rewrite ESN; reflexivity).
      assert (ZO1 : zr_output (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_output zr)
        by (unfold zr; rewrite ESN; reflexivity).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
      (* J6U's exit state: the carrier (car_inflate on the twin's own denied run), the head, the blocks *)
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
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
      { rewrite EsJ. clear RUNt. destruct SRt as [-> | (l & -> & _ & _)].
        - rewrite lv_pre_whd in CW. cbn [fst] in CW.
          apply InflateCarInflate.car_set_length; [exact CW| apply ZiInflDU.live_length_mem0| exact L0R].
        - rewrite InflateHmBridge.lv_pre_len, lv_pre_whd in CW. cbn [fst] in CW. rewrite InflateCarInflate.mode_length in CW.
          pose proof (InflateCarInflate.car_set_length _ L0 CW (ZiInflDU.live_length_mem _ _) L0R) as C2.
          rewrite length_length in C2. exact C2. }
      assert (EHJ : is_head sJ = is_head sT) by (unfold sJ; rewrite InflateIeqH.ih_is_head; exact (eq_sym EHD)).
      assert (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT).
      { pose proof (ZiInflDU.ibw_sL_mem sx (Infl6B.cR cx rx) rx) as I1.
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
      assert (SHI : S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) by (first [clear - RS1 RS2 RS3 RS4 RS5 ES ENS S0 SI S47; lia | lia]).
      assert (DJ4 : forall A0 n, AddrU.img_lo <= A0 -> A0 + n <= AddrU.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. clear - SHI H1 H2 H3. repeat split; lia. }
      assert (OFF4 : forall a, AddrU.img_lo <= a < AddrU.img_hi -> outside W4 a).
      { intros a Ha. unfold W4. cbn [outside]. clear - SHI Ha. repeat split; lia. }
      unfold zi_hook_post.
      exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv.
      exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zr; cbn [zr_rc zret_of_icall]; try unfold Z_MEM_ERROR; lia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd, ZiInflDU.sd_blocks_selfD; reflexivity|].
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
        unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
        split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        exists rest3. split; [exact RL3|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
      split.
      { assert (LOW : AddrU.img_hi <= lo /\ lo <= bv_unsigned sp - 320) by (first [clear - ATL AL LOSP; lia | lia]).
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
      destruct (infl_D_P_h m1 m3 m4 ist' zr sJ CARJ EHJ IBJ SQJ RQJ W0 WM1 RP3' WM4 IR4 IZ4 DT4 HO4
                  NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR (proj1 OCAP)) as (PM & SR4 & CU4 & OC4).
      split; [reflexivity|]. split; [exact PM|]. split; [exact SR4|]. split; [exact CU4|]. split; [exact OC4|].
      split; [exact CR4|]. split; [unfold ZIface.zlength, Prelim.zlength in *; lia|].
      split; [intros _; exact (ZiInflHdXU.du_hrep_of6w m m4 HA (is_head ist) hp hd hdoutR hb HR HAH
                                 (hdr_wr_chain m1 m3 m4 WM1 RP3' WM4) PX PN PC HRf4 HKf4)| exact FB].
    Qed.
    (* ---- THE G CASE at hp <> 0 (       ,           ; ZiInflWU.infl_G_core over the header layer,       's D core as
       the header template) ---- *)

    (* a fact lia must not case-split (g-residue's hd, LEARNINGS-DROP       ): exact still sees through it *)
    Definition hidep (P : Prop) : Prop := P.

    (** the entry header's footprint lies in its ranges (hfp6_ranges at the entry record itself) *)
    Lemma hfp6_entry : forall zz, InflHdS.hfp6 hp hb hd zz ->
      exists r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) /\ fst r <= zz < fst r + snd r.
    Proof.
      intros zz Hz. unfold InflHdS.hfp6, InflHdS.obuf_in in Hz. destruct Hz as [Hz|[Hz|[Hz|Hz]]].
      - exists (hp, Z.of_N GzHeader.SIZEOF_gz_header). split; [unfold ZtRepU.head_ranges; rewrite HAH; left; reflexivity|].
        cbn [fst snd]. change (Z.of_N GzHeader.SIZEOF_gz_header) with 80. lia.
      - revert Hz. destruct (GzHeader.gzh_extra hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PX' : HA (ZtRepU.hkey (is_head ist) 1) = Some (InflHdS.hb_x hb))
          by (pose proof PX as Q; unfold ZtRepU.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdS.hb_x hb, Z.of_nat (length l)).
        split; [unfold ZtRepU.head_ranges, ZtRepU.obuf_range; rewrite HAH, El, PX'; cbn [app]; right; left; reflexivity|].
        cbn [fst snd]. unfold ZIface.zlength in Hz. lia.
      - revert Hz. destruct (GzHeader.gzh_name hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PN' : HA (ZtRepU.hkey (is_head ist) 2) = Some (InflHdS.hb_n hb))
          by (pose proof PN as Q; unfold ZtRepU.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdS.hb_n hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; lia].
        unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. left.
        unfold ZtRepU.obuf_range. rewrite El, PN'. left. reflexivity.
      - revert Hz. destruct (GzHeader.gzh_comment hd) as [l|] eqn:El; intros Hz; [| destruct Hz].
        assert (PC' : HA (ZtRepU.hkey (is_head ist) 3) = Some (InflHdS.hb_c hb))
          by (pose proof PC as Q; unfold ZtRepU.obuf_ptr in Q; rewrite ?El in Q; exact Q).
        exists (InflHdS.hb_c hb, Z.of_nat (length l)).
        split; [| cbn [fst snd]; unfold ZIface.zlength in Hz; lia].
        unfold ZtRepU.head_ranges. rewrite HAH. cbn [app]. right. apply in_or_app. right. apply in_or_app. right.
        unfold ZtRepU.obuf_range. rewrite El, PC'. left. reflexivity.
    Qed.

    (** the G post's P half at hp (ZiInflWU.infl_G_P): J6U's exit state, the model's head put on it, the grant's block
        as the window, the head witness hp *)
    Lemma infl_G_P_h : forall (m1 m3 m4 : mem) (pst3 : PState) (q : bptr) (A items : Z) (ist' : inflate_state)
        (zr : ZRet) (n' : Z) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = is_head sT -> is_self_blk sJ = is_self_blk sT ->
      is_window_blk sJ = Some (Z.to_N (d_alloc_n d)) -> arr_len (is_window sJ) = items ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 -> 0 <= items <= 2 ^ 23 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> wmono psegs m3 m4 ->
      RHEAP pst3 ((q, A, req_fa items 1) :: LB ++ LBL) m3 -> wr_at psegs m3 (A + HOOK_HDR) items ->
      FL_IREP m4 (IP pv S (A + HOOK_HDR)) (iset_head sJ hp) ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook ->
      MemRel.cell Segs6u.s6u_segs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds Segs6u.s6u_segs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 ->
      (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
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
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q, A, req_fa items 1) HP3 (or_introl eq_refl))
        as (RA1 & RA2 & RA3 & RA4 & RA5).
      cbn [blk_addr blk_size fst snd] in RA1, RA2, RA3, RA4, RA5. unfold req_fa in RA1, RA2, RA3, RA4, RA5.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in SCJ, WCJ, WLJ.
      assert (HWA : A + HOOK_HDR <> 0) by (unfold HOOK_HDR; lia).
      assert (BNEW : Z.to_N (d_alloc_n d) <> is_self_blk sT).
      { intros E. pose proof IDS as (IDF & _). pose proof (ZiInflWU.bmap_key _ _ _ _ LBS) as K. rewrite <- E in K.
        apply in_map_iff in K. destruct K as (x0 & Ex0 & Hx0). rewrite Forall_forall in IDF.
        pose proof (IDF x0 Hx0) as L0. cbv beta in L0. rewrite Ex0, Z2N.id in L0 by lia. lia. }
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrU.img_lo \/ AddrU.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWU.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - unfold hook_X, PAEF_BLOCK. first [solve [clear - Hy HO; lia] | lia]. }   (*               speed: narrowed lia, old lia as fallback *)
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWU.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWU.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| lia]).
      assert (SO : S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWU.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWU.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWU.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (WRW : wr_at psegs m4 (A + HOOK_HDR) items) by exact (wr_at_transport psegs m3 m4 _ _ WRW3 WM4).
      assert (FRA : forall R k, rclient_range (LB ++ LBL) (bv_unsigned sp) R k -> 0 <= k ->
                      A + (32 + items * 1) <= R \/ R + k <= A).
      { intros R k HRk Hk. exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk ltac:(flia)). }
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
      { unfold srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, (A + HOOK_HDR), hp.
        replace (d_blocks (sd_alloc_n (sd_blocks d ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d)) n'))
          with ((Z.to_N (d_alloc_n d), (q, req_fa items 1)) :: d_blocks d) by reflexivity.
        change ([(q, A, req_fa items 1)] ++ LBL) with ((q, A, req_fa items 1) :: LBL).
        unfold ZiRepU.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [rewrite EHJ; exact GA0|].
        split; [exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarU.isk_ranges_of_car _ CARJ)|].
        split.
        { unfold ZiRepU.isk_blocks_hz. rewrite SBJ, WBJ, LN. split.
          - exists blkS. cbn [bmap]. rewrite (proj2 (N.eqb_neq _ _) BNEW). split; [exact LBS|].
            unfold HookU.HOOK_HDR, IS_SIZE, ISLayout.isl_SIZE. flia.
          - cbn [ZRepU.ogrant_at_hz]. exists (q, A, req_fa items 1). cbn [bmap]. rewrite N.eqb_refl.
            split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa, HookU.HOOK_HDR. flia. }
        split.
        { unfold ZiRepU.isk_wr, IS_SIZE, ISLayout.isl_SIZE. rewrite LN.
          split; [exact (ZiInflWU.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros _; exact WRW| exact (ZiInflWU.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepU.isk_apart. rewrite LN. split; [exact APS|]. intros _.
          pose proof (FRA pv 112 (ZiInflWU.rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)) as F1.
          pose proof (FRA S 7176 RS ltac:(lia)) as F2.
          unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR. split; lia. }
        apply ZiInflWU.isk_inv_new; [exact CARJ| exact V1| exact V2| exact V3| rewrite WBJ; discriminate| exact HWA| |].
        - rewrite LN. unfold HookU.HOOK_HDR. lia.
        - rewrite LN. unfold HookU.HOOK_HDR. lia. }
      split; [exact CUJ|].
      destruct (ZiInflWU.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** the entry header's buffers are short (hrep's obuf_cells0 bounds them by 2^16) *)
    Lemma hshort_hd : ZiHdKept.hshort hd.
    Proof.
      pose proof HR as (_ & _ & OX & ON & OCm).
      unfold ZiHdKept.hshort, ZiHdKept.bshort. unfold ZtHrepU.obuf_cells0 in OX, ON, OCm.
      split; [| split].
      - destruct (GzHeader.gzh_extra hd); [destruct OX as (p & _ & _ & _ & _ & L & _); lia| exact I].
      - destruct (GzHeader.gzh_name hd); [destruct ON as (p & _ & _ & _ & _ & L & _); lia| exact I].
      - destruct (GzHeader.gzh_comment hd); [destruct OCm as (p & _ & _ & _ & _ & L & _); lia| exact I].
    Qed.

    (** F3 for the resume after the grant: ICall6Bh.inflate_fl_inbh with J6U's header frame narrowed to the call's
        exit record (as infl_JWhN narrows the W run's); a named premise of the case until F3 lands *)
    Definition inbh_narrow_stmt : Prop :=
      forall (fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState) (R0 RW regs : bvmap 5 word) (mem0 : mem)
             (q : FlGen6u.iptrs) (s : inflate_state) (zc : ZCall) (f sp0 ra0 inp0 outp0 zcl fa ff w sz : Z) (b : Prog.blk)
             (hp0 : Z) (hb0 : InflHdS.hbufs) (hd0 : GzHeader.gz_header),
        ICall6h.TWFH R0 RW q inp0 outp0 s zc f fa ff sz mem0 hp0 hb0 hd0 ->
        (forall x, InflHdS.hfp6 hp0 hb0 hd0 x -> ~ (w <= x < w + sz)) ->
        FlGen6u.rkeep RW regs FlGen6u.FL_KEEP -> getr R0 2 = Z_to_bv 64 sp0 -> getr R0 1 = Z_to_bv 64 ra0 ->
        getr regs 10 = Z_to_bv 64 w -> getr regs 2 = Z_to_bv 64 (sp0 - FL_ZWD) ->
        zcl + FlGen6u.FL_FRA <= sp0 -> sp0 <= 2 ^ 47 -> InflRod6.rod6_clear mem0 ->
        ExSmallIface.blk_okz Segs6u.s6u_segs mem0 FlGen6u.FL_IMG_TOP zcl w sz ->
        ExSmallIface.all_apart ((w, sz) :: (sp0 - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (FlGen6u.ip_strm q, 112)
                                :: (outp0, zc_avail_out zc) :: (inp0 - 4, zlength (zc_input zc) + 4)
                                :: FlGen6u.iblocks q (2 ^ is_wbits s)) ->
        InflCallC.postc_stmt ->
        let hdx := snd (snd (InflateHead.inf_loop_h ivar_16 f
                               (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M s (icall_of_zcall zc))) hp0, hd0))) in
        exists (regs' : bvmap 5 word) (mem' : mem) (nout : Z) (g : Z -> Z) (sh : inflate_state),
          let s' := fst (fst (HarnessFacts.inflate_p ivar_16 (Some (b, g)) s zc f)) in
          let r := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (b, g)) s zc f)) in
          InflateHmBridge.brel (sh, r) (s', r)
          /\ (forall o, 0 <= o < sz -> g o = ICall6B.mbyte mem0 (w + o))
          /\ OC.msteps Segs6u.s6u_segs (@OP.mkst fx regs (Z_to_bv 64 FL_A_ZB) mem0 (OP.seg_rom Segs6u.s6u_segs))
                                      (@OP.mkst fx regs' (Z_to_bv 64 ra0) mem' (OP.seg_rom Segs6u.s6u_segs))
          /\ 0 <= nout <= zc_avail_out zc
          /\ Frame.frame_mod mem0 mem'
               (((Z_to_bv 64 (sp0 - FL_IFR), FL_IFR) :: (Z_to_bv 64 (FlGen6u.ip_strm q), 112) :: (Z_to_bv 64 outp0, nout)
                   :: FlGen6u.wz (FlGen6u.iblocks (FlGen6u.IP (FlGen6u.ip_strm q) (FlGen6u.ip_p q) w) sz))
                ++ ICall6h.hregs6 hp0 hb0 hdx)
          /\ getr regs' 10 = Z_to_bv 64 (zr_rc r) /\ getr regs' 2 = Z_to_bv 64 sp0 /\ getr regs' 1 = Z_to_bv 64 ra0
          /\ FlGen6u.rkeep R0 regs' FlGen6u.FL_KEEP
          /\ (nout = zlength (zr_output r) /\ - 4 <= zr_consumed r <= zlength (zc_input zc)
              /\ FL_IREP mem' (FlGen6u.IP (FlGen6u.ip_strm q) (FlGen6u.ip_p q) w) (iset_head sh hp0)
              /\ izs_cells FL_MSGA mem' (FlGen6u.ip_strm q) (inp0 + zr_consumed r) (zlength (zc_input zc) - zr_consumed r)
                   (outp0 + nout) (zc_avail_out zc - nout) (zr_strm r) (FlGen6u.ip_p q) fa ff
              /\ ExSmallIface.holds Segs6u.s6u_segs mem' outp0 (zr_output r)
              /\ MemRel.cell Segs6u.s6u_segs mem' (FlGen6u.ip_strm q + 88) 4 (zs_data_type (zr_strm r)))
          /\ InflHdS.hrep6 mem' hp0 hb0 hdx /\ ZiHdKept.hrel hd0 hdx
          (* F2: the machine's exit length is the header run's *)
          /\ is_length sh = is_length (w_s (fst (snd (InflateHead.inf_loop_h ivar_16 f
               (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M s (icall_of_zcall zc))) hp0, hd0))))).

    (** the ROM side at the hook's return (ZiInflWU.infl_W_rod3 over the header's writes, which are off the image) *)
    Lemma infl_W_rod3_h : forall (m1 m3 : mem) (nout : Z),
      munch (wl0 nout ++ U2Kit.fm_ivs (ICall6h.hregs6 hp hb hdoutR)) m m1 ->
      ZiHdKept.hrel hd hdoutR -> ZiHdKept.hshort hdoutR ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> mem_inv psegs m3 -> ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> 0 <= nout ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> nout <= out_cap ->
      InflRod6.rod6_clear m3.
    Proof.
      intros m1 m3 nout MU HREL' HSH' RP MI3 URO PVI PV0 N0 (OP0 & OUI) NO.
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
      - rewrite wa_unsigned by lia. apply outside_app2.
        + unfold wl0. destruct (Z.eqb_spec W 0) as [W0|W0]; cbn [app outside]; [repeat split; lia|].
          destruct (IWP W0) as (_ & _ & (WP0 & WI) & _). repeat split; lia.
        + apply outside_all. intros iv Hiv Hin.
          destruct (hregs_facts hdoutR HREL' HSH' iv Hiv) as (_ & _ & HO & _). lia.
    Qed.

    (** THE G CASE at hp <> 0: the hooked run asks, the schedule grants (ZiInflWU.infl_G_core over the header layer:
              's narrowed W run, F3 for the resume as inbh_narrow_stmt, the model's header record by M1) *)
    Lemma infl_G_core_h : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      inbh_narrow_stmt -> InflCallC.postc_stmt -> zalloc_hook_granted -> InflateIeqHW.IDISP_HL ivar_16 flush ->
      InflateCarDef.CAR ist -> InflateIeqH.hlenq ist sT -> is_head ist <> 0 ->
      InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false ->
      infl_JWhN sz ->
      (*       's L1 apartness (infl_L1_R's APX) and the pristine RELRO at entry *)
      ExSmallIface.all_apart ((bv_unsigned sp - FlGen6u.FL_FRA, FlGen6u.FL_FRA) :: (pv, 112) :: (outp, out_cap)
                              :: (inp - 4, zlength inb + 4) :: FlGen6u.iblocks (FlGen6u.IP pv S W) (2 ^ is_wbits sT)) ->
      ArmStmtP.prelro_cells0 m ->
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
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
                  t3 t4 t5 t6) FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWU.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      apply evt_done.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 320)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the W run's exit record: the header kept and short; the window's size *)
      pose proof TW as TW'. destruct TW' as (spx & s0x & cx0 & rx0 & L0x & T). cbv zeta in T.
      destruct T as (_ & _ & _ & _ & _ & _ & _ & _ & HX & _ & Esx & W8x & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HRf1 & HKf1).
      pose proof (hshort_of_hrep6 _ _ _ _ HRf1) as HSf1.
      assert (IB : 0 <= items <= 2 ^ 23).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (infl_W_hookpre_h hdoutR HKf1 HSf1 m1 nout NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & MG1 & HPRE).
      (* the hook grants: one raw malloc *)
      apply implMD_bind_cps. apply implMD_bind_cps.
      eapply implMD_liftP.
      { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := items) (size := 1);
          [exact HPRE| lia| lia| unfold HOOK_HDR; lia| exact AEB]. }
      cbv beta. intros r pst3 ms3 HRg. destruct r as [q|]; [| apply evt_done; apply implMD_unr].
      eapply evt_cut; [exact HRg|]. cbv beta.
      intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & errv3 & A
                  & E4 & FRM3 & HP3 & SO3 & HDR3 & (body & BODY) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms4.
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret. cbv beta.
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      (* J6U's resume from the hook's return (F3: inflate_fl_inbh narrowed), the grant's block as the window *)
      set (RH := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9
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
      { intros R k HRk Hk. exact (fresh_apart pst3 (LB ++ LBL) m3 q A (req_fa items 1) (bv_unsigned sp) R k HP3 HRk Hk ltac:(lia)). }
      edestruct (INBN (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) (iset_head sT 0) (mkZCall inb out_cap z) flush
                   (bv_unsigned sp) (bv_unsigned ra) inp outp ATOP AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook (A + HOOK_HDR)
                   items (Z.to_N (d_alloc_n d)) hp hb hd) as (regs4 & m4 & nout4 & g4 & sh & INB).
      14: {
        cbv zeta in INB.
        destruct INB as (BRJ & Eg & MS4 & NO4 & FM4 & E10 & E2' & E1' & RK4 & (EN4 & CR4 & IR4 & IZ4 & HO4 & DT4) & HRf4 & HKf4 & HLF4).
        fold hdoutR in FM4, HRf4, HKf4.
        assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
          by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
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
        pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush
                      CART ZC N4') as CARJ.
        pose proof (InflateIeq16.inflate_p_keephead ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
          as KHJ.
        assert (ASKJ : snd (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), g4)) sT (mkZCall inb out_cap z) flush)
                       = Some items)
          by (rewrite EASK; rewrite (ZiInflWU.inflate_p_ask ivar_16 _ ans); exact ASK).
        pose proof (ZiInflWU.inflate_p_ask_ibw ivar_16 (Z.to_N (d_alloc_n d)) g4 sT (mkZCall inb out_cap z) flush items ASKJ)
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
        pose proof IR4 as ((_ & _ & _ & _ & _ & _ & WLJ) & _ & _). cbn [FlGen6u.ip_w] in WLJ.
        assert (LN : arr_len (is_window sJ) = items).
        { assert (HWA : A + HOOK_HDR <> 0) by (unfold HOOK_HDR; lia).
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
        change (hidep (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4)) in INI.
        destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
        pose proof (@ATOP_hi rc) as AH.
        pose proof BLK0 as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        pose proof IVT as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in SI, S47, ES, ENS.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
          as (RS1 & RS2 & RS3 & RS4 & RS5).
        destruct OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB. cbn [zc_avail_out zc_input] in NO4.
        assert (AA : ATOP <= ab)
          by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
        set (LHo := U2Kit.fm_ivs (ICall6h.hregs6 hp hb hdoutR)).
        set (W4 := [(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout4); (S, S + 7176);
                    (A + HOOK_HDR, A + HOOK_HDR + items)] ++ LHo).
        assert (MU4' : munch W4 m3 m4).
        { revert MU4. unfold U2Kit.fm_ivs at 1. rewrite map_app. fold LHo.
          unfold FlGen6u.wz, FlGen6u.iblocks, FlGen6u.FL_ISTATE_N, FL_IFR.
          cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm].
          replace (A + HOOK_HDR =? 0) with false by (symmetry; apply Z.eqb_neq; unfold HOOK_HDR; lia).
          cbn [map fst snd app]. unfold HOOK_HDR in *. rewrite !unsigned_lit by flia.
          replace (bv_unsigned sp - 464 + 464) with (bv_unsigned sp) by lia. intros MU; exact MU. }
        assert (FO4 : Forall (fun iv : Z * Z => snd iv <= AddrU.img_lo \/ AddrU.img_hi <= fst iv) W4).
        { unfold W4. apply Forall_app. split.
          - unfold HOOK_HDR. repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
          - apply Forall_forall. intros iv Hiv. exact (proj1 (proj2 (proj2 (hregs_facts hdoutR HKf1 HSf1 iv Hiv)))). }
        assert (DJ4 : forall A0 n, AddrU.img_lo <= A0 -> A0 + n <= AddrU.img_hi -> 0 <= n -> disjoint_from W4 A0 n)
          by (intros A0 n H1 H2 H3; exact (disjoint_offimg _ A0 n FO4 H1 H2 H3)).
        assert (OFF4 : forall a, AddrU.img_lo <= a < AddrU.img_hi -> outside W4 a)
          by (intros a Ha; exact (outside_offimg _ a FO4 Ha)).
        (* the off-image disjunctions are now in DJ4 / OFF4: hide them from lia *)
        change (hidep (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv)) in PVI.
        change (hidep (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp)) in OUI.
        change (hidep (A + (32 + items) <= AddrU.img_lo \/ AddrU.img_hi <= A)) in RA5.
        change (hidep (S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S)) in SI.
        change (hidep (blk_addr blkS + blk_size blkS <= AddrU.img_lo \/ AddrU.img_hi <= blk_addr blkS)) in RS5.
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
          - unfold HOOK_HDR.
            constructor; [left; cbn [fst]; lia|].
            constructor; [exact (@ZiInflWU.rcw_of_range rc LB _ (bv_unsigned sp) pv 112 112 PVR INC ltac:(lia) ltac:(lia))|].
            constructor; [exact (@ZiInflWU.rcw_of_range rc (LB ++ LBL) _ (bv_unsigned sp) outp out_cap nout4 OUTR INC2 ltac:(lia)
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
          unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
          split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
          exists rest3. split; [exact RL3|].
          eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
        split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
        split.
        { assert (ST1 : stk psegs m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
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
        { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4. apply Forall_app. split.
          - unfold hidep in PVI, OUI, RA5, SI. unfold RAUXV_CELL, HOOK_HDR.
            repeat (apply Forall_cons; [cbn [fst snd]; flia|]). apply Forall_nil.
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
          - unfold HOOK_HDR. cbn [outside].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(lia)) as FA. unfold req_fa in FA.
            assert (XP : ~ (pv <= a < pv + 112)).
            { intros Hx. apply HXo. left. unfold fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. clear - Hx. lia. }
            assert (XO : ~ (outp <= a < outp + nout4)) by (intros Hx; apply HXo; right; right; left; clear - Hx NO4; lia).
            assert (XS : ~ (S <= a < S + 7176)).
            { intros Hx. apply HXo. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
              split; [rewrite <- ESB0; exact LBS| clear - Hx ES ENS; lia]. }
            assert (XF : bv_unsigned sp <= a \/ a < bv_unsigned sp - 464).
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
        split; [intros _; exact (ZiInflHdXU.du_hrep_of6w m m4 HA (is_head ist) hp hd hdoutR hb HR HAH
                                   (hdr_wr_chain m1 m3 m4 WM1 RP3' WM4) PX PN PC HRf4 HKf4)| exact FB]. }
      - rewrite unsigned_lit in RP3, ST3 by lia.
        exact (infl_W_twf3_h regs' items m1 m3 TW RP3 ST3 PVI PVR OPL OUTR INI INR).
      - (* the grant lies outside the entry header's footprint (a fresh block, apart from every client range) *)
        intros zz Hz Hin. destruct (hfp6_entry zz Hz) as (r & Hr & Hzr). destruct (HH2 r Hr) as (RC & _ & _ & _).
        pose proof (FRA (fst r) (snd r) (ZiInflWU.rcr_widen _ _ _ _ _ RC LIB) ltac:(lia)). unfold HOOK_HDR in Hin. lia.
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
        pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & _).
        destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
        unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in ES, ENS.
        cbn [all_apart]. split; [| exact APX].
        unfold FlGen6u.iblocks, FlGen6u.FL_ISTATE_N. cbn [FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm zc_avail_out zc_input].
        rewrite W0. cbn [Z.eqb app apart_from_all]. unfold ExSmallIface.apart, HOOK_HDR, FlGen6u.FL_FRA.
        split; [left; lia|].
        split; [destruct (FRA pv 112 (ZiInflWU.rcr_widen _ _ _ _ _ PVR LIB) ltac:(lia)); [left| right]; unfold ZSTRM_SIZE' in *; lia|].
        split; [destruct (FRA outp out_cap OUTR ltac:(lia)); [left| right]; lia|].
        split; [destruct (FRA (inp - 4) (zlength inb + 4) (ZiInflWU.rcr_widen _ _ _ _ _ INR LIB) ltac:(unfold zlength in *; lia));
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
