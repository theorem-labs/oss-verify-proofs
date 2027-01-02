(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflArmLib6d.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import InflLoop6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Import Infl6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local (             ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_Infl6B () := KReplay.lz_vm "#%g4I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t-s5icall!s~wregs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vtX4D17b3J6U8InflCtx64LMEM00K!whr2iw01C!s{e:!s{&Inv4RINVC!ujg5cv_NI!sqmO!wr25Logic2eq!x4/!z44Z00C!w<r;ic_next_out!t&s6ir_put!ua83and00C56Stdlib6ZArith6BinInt1Z2le!}4>Z!y?h!tz07is_bits!t`>t!t`@2!s`<3opp!sC=pow!uBwlas!x>t4HEAD!t{wmode!s~s3MEM!|s9or!|Uu8is_wsize!#3%kWNC8!trUPropExec4getrK!#9%C!#:>,!v@-4True01C!se@4BvWfC9!tqT2E1:SymEx2Expr2zw!|%=sub!vmlsp!sqh4cv_S!tclZP!sqh8cv_flush!#7gv!#8fu7ir_left!ush6ic_ret!|;V5Hoare6ret_ok!xBlR0!sqiic_s!#9,=add!yRiIMG6_TO!zHi9INF_FRAME!suh;INF_SCRATCH!v%<6modulo!w<l!}Kj4ic!#30jic_I0!z_lI!z_mP!tdmP!tdmWB!tdl!sqj8ic!#7G[!st57ic_TOT!vOi7cv!ssm8ic_hooks!wGlfa!sqmf!sqh6cv_opq!srh9ic_nofas!#M:8!#Bf$!wai6ic_o_Z!srioffimg!tfnS!srnI!srnP!srnW!~[ld_fZ!#HHX6SymAux3sep!t\oS!ssoI!ssoP!sso!x0oZ!vRoZ!vRoZO!sso!vRoS!u]oS!y1oS!u]oI!thoI!thoP!ssmsp47!ssh9ic_Sbel!#_,W!su56lm_ro!#MrdRod6:rod6_clear!tjh5lm_sc!sq_3IS6;is6_scalarsK!#9<T3J6S8ISLayout7is_ptrs!#eft9iset_head!t$s3w_!#Evlh!#T4h7lm_lens!#=lYMemRel5cell!uQ]D6U6Segs6u8s6u_segsK!#sW:3nat!#tf-!sE7!y%g6ZIface7arr_ge!#\wus!w=%!x2kwork!tsw!s~Z!ts58lm_codes!tts8is!t#\!#7+8winC!#s@7not!#3tu_wind!#9;i5lm_in!w%uc_inp!#eft3w_c!w}lo!tnxr!x`uc_outbuf!x`lz!{bi4izs6!tclf!#?ah7iframe6!#6$koutc!#;4_4cell!#5jkleftc!stlmap_f!uT`6mapped!t`pZ!stpS!stpP!stpW!#34r:!$/L&!#7|t;ic_avail!t&ztota!t&w<!u-+!#8@u<!u/+!t'Y!y159msg6_add!#9@s6ic_msg!s}s8ic_adler!vzwdata_type!$9=9x!$>K=4list00I!#|_T6CatSim6msteps00!$-__mkst!$,x@7Z_to_bv!yV\!#M$+7s6u_rom!v3=bool00C<!zi]6Infl6B3FXG5Leave5needv!{d_7UpdWin66pc6_uw!w6V7CatExec6wbytesI!#OX?0C!$Do;length!$Gc:?!s<26BvBase=!x/$le_!tJ$!vzp3dtv!#=7X9!$4'$Tac6reg_inK!|7A2!sFB1K!yjA2!sFB1!y7g:!y7%_r!#Sjvr_nex!s~xhav!$>6s5ir!#;tu7ir!$DM$!u|wold!$/D;=pow_lt_mono_rI4!sM&9micromega:ZM!s1';!sb%!te$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7<<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!$C472eq!t<8!sr-=!sr0C!xi<4find!uvI3K!zIM2!syD5Psatz06!sOK2!tLN1!{o@3!sD@2!{oF8!yjE!#8R<!$Z8&2!skE7!tZF5!sJF3!#9g^4IS6h:is6_mode_h!srilast!srf;is6!$ND$!tgkbits_h!#cM76eq_in!#7_=mod_pos_b!}p%!{?I4!xv>3Pol!$b0>1Z!{48!xn36!~?I!#6%E4!us<8eqb_spec!#8%;7reflect!$[J=3eqb!#Eh;3or!sC=4neg!sD>andb!tD=ltb!w&,5Lists7ListDef6Forall02I!$14[Ex28sidecond00C!snac_denot!#G/b3mkE!w/=app!#H8cNoVals!smc2F0!uadF0'K!x'i5K!$XKb4e!#8k$!t^i1K!$oA?5Instr;branch_!sX$2!u8j3!snj9!snj=!snj1!snj;!snj<!snj8!snj7!z0T1!{Rj3!sn`6region01!#lQ_<cell_read_at!#9E<mul!$Wa<of_nat!#_-^3rdn!$e\ded!#ExC1!#[CRbytes_le_to_Z!#Ay78!#Ay$_r!v?<9mod_small!uZd6szwra!$_8<4lxo!tW=3lor!#AGD3!#>wB1!#>/_9scs!#>0h=!t^%_of_rev!#Pe73a!}f]!#3034!u#c7pins_ok!#V%<prod00I!t~i0K!t6A1!}%ev!#cFc8vb_go!#B6[!t[-3vf1!t\df!t\`!xY-rg!so$I!#81f!#H0`7flat_ok!#GC<snd!t0`6sok!t/@fst!#6wJ>Riscv!sE+8store_ok!wWc>symex_!su+!#5]4;ZifyClasses;rew_iff_rev!#tL2Peano2le!#aH7!sk/5mkre!#;~34Znat5Nat2Z6inj_le!#sG@;bv_unsigned!t?B7!u+&!sMB9and_morp!#Uj88!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!sK69SatDivModCZ_mod_nonneg!s,&!#;Q;>pow_pos!sNC:pow!sJC6to_na!#:mc8!#39%!#4&c;!{Q&oun!$12_!#t^&ilL!tac4RVal!#Fm_9sym!%BM%1!#6S`sentry00K!slg!tZa!uK-!#82`3run!yMd!uH$!t]%!#9g`regs!#7Y[!w#+_reg!#<vdchanged!sndsr_pi!$R:[!sn%5sr_i!#<Yainv!vyc4s_pc!sh`9mem!#I:^!v-+_log!%Cq=N00!#;c@5bv_eq!#znr4TYPE!s{tLEN_!#~fsCOPY_!$,ko9dtv_execU!#wO9x0!#H5c:!$-3$_sub!$7b75False!$1A3!sC%9!sC$!#nu?8lt!#l$A8BoolSpec00!#[FS5!sXT6!#o8E7!#V\;tra!#4#a6s!$\hw6ir_ret!#Bt'!#V,$4List2In!#?a^!$A$';saved_slot!$]wipc6!u'$!|Bo4re!$70Z!#Z{-zw_mo!$gQf!$bP%8Z_FINISH!sym4Z_OK!zh85proj!%Of<4la!#Edg5se!$8}a!so&9sel_in!$Hia!ss&8sel_ret0!#_ED6!t=f:sel!%6J$4!#]ri6!y9m6wrap32!u]f;!sp%_eqb0!suf6!yQ$f".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
Definition ilL : cfg := ilSx [(addr! (AddrU.f_inflate + 0x26c8)); (addr! (AddrU.f_inflate + 0x27a0))] [].

(* [comment removed for export] *)
Definition lv_pins : list (Z * expr) :=
  [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat);
   (23, EVar 36%nat); (9, EAdd (EVar 37%nat) (EVar 38%nat)); (25, EVar 40%nat); (19, EVar 41%nat);
   (26, EAdd (EVar 43%nat) (EVar 44%nat)); (27, EVar 45%nat)].

Lemma pins_of_leave : forall v s c r R,
  LREG_leave v (mkW s c r) R ->
  getr R 2 = zw (cv_sp v - 256) /\ getr R 8 = zw (cv_S v) /\ getr R 13 = zw (cv_ZP v) /\ getr R 18 = zw (cv_ZP v) /\ getr R 11 = zw (cv_flush v)
  /\ getr R 23 = zw (ir_have r) /\ getr R 9 = zw (cv_P0 v + ir_put r)
  /\ getr R 25 = zw (ir_hold r) /\ getr R 19 = zw (ir_bits r) /\ getr R 26 = zw (cv_I0 v + ir_next r)
  /\ getr R 27 = zw (ir_ret r) /\ getr R 3 = getr (cv_R0 v) 3 /\ getr R 4 = getr (cv_R0 v) 4.
Proof.
  intros v s c r R H. unfold LREG_leave, LVARS, INF_FRAME in H. cbn [w_r] in H.
  destruct H as (G2 & G27 & G13 & G8 & G11 & G3 & G4 & (G24 & G9 & G22 & G18 & G25) & G26).
  repeat split; assumption.
Qed.

(* [comment removed for export] *)
Lemma cell_lo1 : forall mem a v, cell s6u_segs mem a 4 v -> cell s6u_segs mem a 1 v.
Proof.
  intros mem a v H. unfold cell in *.
  rewrite (rdn_firstn s6u_segs mem 4 (zw a) _ 1 H) by lia. rewrite firstn_Z_to_le_bytes by lia. reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Lemma sel_flush4 : forall f, 0 <= f <= 6 -> ((f + -4) mod 2 ^ 64 <? 1) = (f =? 4).
Proof.
  intros f Hf. change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec f 4) as [->|NE]; [reflexivity|].
  apply Z.ltb_ge. lia.
Qed.
Lemma sel_ret0 : forall x, - 2 ^ 31 <= x < 2 ^ 31 -> (x mod 2 ^ 64 <? 1) = (x =? 0).
Proof.
  intros x Hx. change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in Hx.
  destruct (Z.eqb_spec x 0) as [->|NE]; [reflexivity|]. apply Z.ltb_ge. lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* E9p (      ): in - avail_in, a 32-bit difference that is 0 exactly when the integers are equal *)
Lemma wrap32_eqb0 : forall x, - 2 ^ 32 < x < 2 ^ 32 -> (wrap32 x =? 0) = (x =? 0).
Proof.
  intros x Hx. rewrite wrap32_mod. destruct (Z.eqb_spec x 0) as [->|NE]; [reflexivity|].
  apply Z.eqb_neq. destruct (Z_lt_le_dec x 0) as [L|L].
  - replace (x mod 2 ^ 32) with (x + 2 ^ 32) by (apply Z.mod_unique with (-1); lia). lia.
  - rewrite Z.mod_small by lia. exact NE.
Qed.
Lemma sel_inout : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) = ((a - b =? 0) && (c - d =? 0)).
Proof.
  intros a b c d Ha Hb Hc Hd.
  assert (X1 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  assert (X2 : 0 <= Z.lxor c d) by (apply Z.lxor_nonneg; lia).
  assert (X3 : 0 <= Z.lor (Z.lxor a b) (Z.lxor c d)) by (apply Z.lor_nonneg; lia).
  destruct (Z.eqb_spec (a - b) 0) as [E1|E1]; destruct (Z.eqb_spec (c - d) 0) as [E2|E2]; cbn [andb].
  - replace b with a by lia. replace d with c by lia. rewrite !Z.lxor_nilpotent. cbn. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor c d <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
Qed.
Lemma sel01 : forall a b c : bool,
  (Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) <> 0) <-> ((b || a) && c = true).
Proof. intros [|] [|] [|]; cbv; split; intros H; try reflexivity; try discriminate; exfalso; apply H; reflexivity. Qed.
Lemma sel01f : forall a b c : bool,
  ((b || a) && c = false) -> Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) = 0.
Proof. intros [|] [|] [|]; cbv; intros H; try reflexivity; discriminate. Qed.

(* [comment removed for export] *)
Lemma lxor_eqb : forall a k, 0 <= a -> 0 <= k -> (Z.lxor a k <? 1) = (a =? k).
Proof.
  intros a k Ha Hk. assert (X : 0 <= Z.lxor a k) by (apply Z.lxor_nonneg; lia).
  destruct (Z.eqb_spec a k) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor a k <> 0) by (intros E; apply Z.lxor_eq in E; lia). lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Lemma last_nz : forall la, - 2 ^ 31 <= la < 2 ^ 31 -> (0 <? szwrap 32 (la mod 2 ^ 32) mod 2 ^ 64) = negb (la =? 0).
Proof.
  intros la H. rewrite szwrap_mod by lia. rewrite szwrap_small by (cbn; lia).
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in H.
  destruct (Z.eqb_spec la 0) as [->|NE]; cbn [negb]; [reflexivity|]. apply Z.ltb_lt. lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Lemma lor01 : forall b3 b4 : bool, Z.lor (if b3 then 1 else 0) (if b4 then 1 else 0) = (if b3 || b4 then 1 else 0).
Proof. intros [|] [|]; reflexivity. Qed.
Lemma dtv_exec : forall bi la mo, - 2 ^ 31 <= la < 2 ^ 31 -> 0 <= mo ->
  (if 0 <? szwrap 32 (la mod 2 ^ 32) mod 2 ^ 64 then 1 else 0) * 2 ^ 6 + bi + (if Z.lxor mo 16191 <? 1 then 1 else 0) * 2 ^ 7
  + Z.lor (if Z.lxor mo 16199 <? 1 then 1 else 0) (if Z.lxor mo 16194 <? 1 then 1 else 0) * 2 ^ 8
  = bi + (if negb (la =? 0) then 64 else 0) + (if mo =? TYPE then 128 else 0) + (if (mo =? LEN_) || (mo =? COPY_) then 256 else 0).
Proof.
  intros bi la mo Hla Hmo. rewrite last_nz by exact Hla. rewrite !lxor_eqb by lia. unfold TYPE, LEN_, COPY_.
  rewrite lor01. destruct (negb (la =? 0)); destruct (mo =? 16191); destruct ((mo =? 16199) || (mo =? 16194)); lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition cR (c : icall) (r : iregs) : icall :=
  icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r)) (ir_have r).
Definition sR (s : inflate_state) (r : iregs) : inflate_state := iset_bits (iset_hold s (ir_hold r)) (ir_bits r).
Lemma RESTORE_eq : forall s c r, RESTORE (mkW s c r) = mkW (sR s r) (cR c r) r.
Proof. intros. reflexivity. Qed.
Lemma cR_fields : forall c r,
  ic_avail_in (cR c r) = ir_have r /\ ic_next_in (cR c r) = ir_next r /\ ic_next_out (cR c r) = ir_put r /\ ic_avail_out (cR c r) = ir_left r
  /\ ic_input (cR c r) = ic_input c /\ ic_outbuf (cR c r) = ic_outbuf c /\ ic_total_in (cR c r) = ic_total_in c
  /\ ic_total_out (cR c r) = ic_total_out c /\ ic_adler (cR c r) = ic_adler c /\ ic_msg (cR c r) = ic_msg c /\ ic_data_type (cR c r) = ic_data_type c.
Proof. intros c r. destruct c; repeat split; reflexivity. Qed.
Lemma sR_fields : forall s r,
  is_bits (sR s r) = ir_bits r /\ is_hold (sR s r) = ir_hold r /\ is_mode (sR s r) = is_mode s /\ is_last (sR s r) = is_last s
  /\ is_wrap (sR s r) = is_wrap s /\ is_wbits (sR s r) = is_wbits s /\ is_flags (sR s r) = is_flags s /\ is_havedict (sR s r) = is_havedict s
  /\ is_total (sR s r) = is_total s /\ is_check (sR s r) = is_check s /\ is_wsize (sR s r) = is_wsize s /\ is_whave (sR s r) = is_whave s
  /\ is_wnext (sR s r) = is_wnext s /\ is_window (sR s r) = is_window s /\ is_window_blk (sR s r) = is_window_blk s.
Proof. intros s r. destruct s; repeat split; reflexivity. Qed.

Section Leave.
  Variable v : icv.
  Hypothesis C : ictx v.

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).

  (* [comment removed for export] *)
  Definition sT (s : inflate_state) (r : iregs) : inflate_state := iset_total s (wrap64 (is_total s + (ir_out r - ir_left r))).
  Definition cT (c : icall) (r : iregs) : icall :=
    icset_total_out (icset_total_in c (wrap64 (ic_total_in c + wrap32 (NI - IPAD - ir_have r)))) (wrap64 (ic_total_out c + (ir_out r - ir_left r))).
  (* [comment removed for export] *)
  Definition noupd (s : inflate_state) (r : iregs) : bool := (ir_out r - ir_left r =? 0) || (Z.land (is_wrap s) 4 =? 0).   (* E10 (      ): was `is_wrap s =? 1` *)
  (* [comment removed for export] *)
  Definition dtv (s : inflate_state) : Z :=
    is_bits s + (if negb (is_last s =? 0) then 64 else 0) + (if is_mode s =? TYPE then 128 else 0)
    + (if (is_mode s =? LEN_) || (is_mode s =? COPY_) then 256 else 0).
  (* [comment removed for export] *)
  Definition retv (flush : Z) (r : iregs) : Z :=
    if (((wrap32 (NI - IPAD - ir_have r) =? 0) && (ir_out r - ir_left r =? 0)) || (flush =? Z_FINISH)) && (ir_ret r =? Z_OK) then Z_BUF_ERROR else ir_ret r.

  (* [comment removed for export] *)
  Definition MT1 (s : inflate_state) (c : icall) (r : iregs) (M : word -> option byte) : word -> option byte :=
    let in_ := wrap32 (NI - IPAD - ir_have r) in let out := ir_out r - ir_left r in
    wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes (wbytes M
      (zw (cv_ZP v)) (Z_to_le_bytes 8 (cv_I0 v + ir_next r)))
      (zw (cv_ZP v + 8)) (Z_to_le_bytes 4 (ir_have r)))
      (zw (cv_ZP v + 16)) (Z_to_le_bytes 8 (wrap64 (ic_total_in c + in_))))
      (zw (cv_ZP v + 24)) (Z_to_le_bytes 8 (cv_P0 v + ir_put r)))
      (zw (cv_ZP v + 32)) (Z_to_le_bytes 4 (ir_left r)))
      (zw (cv_ZP v + 40)) (Z_to_le_bytes 8 (wrap64 (ic_total_out c + out))))
      (zw (cv_S v + 48)) (Z_to_le_bytes 8 (wrap64 (is_total s + out))))
      (zw (cv_S v + 96)) (Z_to_le_bytes 8 (ir_hold r)))
      (zw (cv_S v + 104)) (Z_to_le_bytes 4 (ir_bits r)).

  Lemma MT1_other : forall s c r M (x : word),
    ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) -> ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) ->
    MT1 s c r M x = M x.
  Proof.
    intros s c r M x N2 N3. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (u64_range x).
    unfold MT1. rewrite !wbytes_inside; [reflexivity | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia
                                     | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia
                                     | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia].
  Qed.
  Lemma MT1_grows : forall s c r M (x : word), M x <> None -> MT1 s c r M x <> None.
  Proof. intros s c r M x Hx. unfold MT1. repeat apply wbytes_grows. exact Hx. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma icset_total_in_facts : forall c m,
    ic_next_in (icset_total_in c m) = ic_next_in c /\ ic_avail_in (icset_total_in c m) = ic_avail_in c
    /\ ic_next_out (icset_total_in c m) = ic_next_out c /\ ic_avail_out (icset_total_in c m) = ic_avail_out c
    /\ ic_input (icset_total_in c m) = ic_input c /\ ic_outbuf (icset_total_in c m) = ic_outbuf c
    /\ ic_total_out (icset_total_in c m) = ic_total_out c /\ ic_adler (icset_total_in c m) = ic_adler c
    /\ ic_msg (icset_total_in c m) = ic_msg c /\ ic_data_type (icset_total_in c m) = ic_data_type c
    /\ ic_total_in (icset_total_in c m) = m.
  Proof. intros c m. destruct c. repeat split; reflexivity. Qed.
  Lemma icset_data_type_facts : forall c m,
    ic_next_in (icset_data_type c m) = ic_next_in c /\ ic_avail_in (icset_data_type c m) = ic_avail_in c
    /\ ic_next_out (icset_data_type c m) = ic_next_out c /\ ic_avail_out (icset_data_type c m) = ic_avail_out c
    /\ ic_input (icset_data_type c m) = ic_input c /\ ic_outbuf (icset_data_type c m) = ic_outbuf c
    /\ ic_total_out (icset_data_type c m) = ic_total_out c /\ ic_adler (icset_data_type c m) = ic_adler c
    /\ ic_msg (icset_data_type c m) = ic_msg c /\ ic_total_in (icset_data_type c m) = ic_total_in c
    /\ ic_data_type (icset_data_type c m) = m.
  Proof. intros c m. destruct c. repeat split; reflexivity. Qed.

  Lemma LMEM_store_total_in : forall s c r M m,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW s (icset_total_in c m) r) (wbytes M (zw (cv_ZP v + 16)) (Z_to_le_bytes 8 m)).
  Proof.
    intros s c r M m HM Hput.
    open_ictx C. open_lmem HM.
    pose proof (icset_total_in_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | cbn; lia |]. unfold offimg, IMG6_TOP in CoZ. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoZ CZP. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other s6u_segs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | cbn; lia | unfold sep in CZS; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZW. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZI. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | cbn; lia |]. unfold sep in CZO. cbn. lia.
    - unfold izs6 in *. rewrite F7, F8, F9, ?F10, F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      apply cell_write_same; [lia | cbn; lia].
    - apply (iframe6_other v C); [exact Mfr | lia | cbn; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | cbn; lia | lia | cbn; lia | unfold sep in CfZ; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  Lemma LMEM_store_dt : forall s c r M m bs,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> length bs = 4%nat ->
    bs = Z_to_le_bytes 4 m ->   (*        (data_type, 10-30) *)
    LMEM v (mkW s (icset_data_type c m) r) (wbytes M (zw (cv_ZP v + 88)) bs).
  Proof.
    intros s c r M m bs HM Hput Hl Ebs.
    open_ictx C. open_lmem HM.
    pose proof (icset_data_type_facts c m) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    constructor; cbn [w_s w_c w_r]; rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?F6.
    - intros x Hx. rewrite wbytes_inside; [exact (Mrod x Hx) | lia | rewrite Hl; cbn; lia |]. unfold offimg, IMG6_TOP in CoZ. unfold ROD6_LO, ROD6_HI in Hx. clear - Hx CoZ CZP Hl. rewrite Hl. cbn. lia.
    - unfold is6_scalars in *. apply (fields_write_other s6u_segs _ _ is6_layout _ is6_SIZE _ _ Msc is6_layout_within); [lia | unfold is6_SIZE; lia | lia | rewrite Hl; cbn; lia |].
      unfold sep in CZS. unfold is6_SIZE. clear - CZS CZP CS Hl. rewrite Hl. cbn. lia.
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mlens); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia | unfold sep in CZS; rewrite Hl; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mwork); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia | unfold sep in CZS; rewrite Hl; cbn; lia].
    - apply (cells_write_other _ _ _ _ _ _ _ _ _ Mcodes); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia | unfold sep in CZS; rewrite Hl; cbn; lia].
    - intros Hwn. apply (cells_write_other _ _ _ _ _ _ _ _ _ (Mwin Hwn)); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia |]. unfold sep in CZW. rewrite Hl. cbn. lia.
    - destruct (Z.eq_dec (cv_NI v) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Minp); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia |]. unfold sep in CZI. rewrite Hl. cbn. lia.
    - destruct (Z.eq_dec (ir_put r) 0) as [E0|E0]; [rewrite E0; apply cells_nil|].
      apply (cells_write_other _ _ _ _ _ _ _ _ _ Mout); [cbn; lia | lia | lia | lia | rewrite Hl; cbn; lia |]. unfold sep in CZO. rewrite Hl. cbn. lia.
    - unfold izs6 in *. rewrite F7, F8, F9, F10, F11.
      destruct Mzs as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      repeat match goal with |- _ /\ _ => split end;
        try (eapply cell_write_other; [eassumption | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia]).
      rewrite Ebs. apply cell_write_same; [lia | cbn; lia].   (*        (data_type, 10-30) *)
    - apply (iframe6_other v C); [exact Mfr | lia | rewrite Hl; cbn; lia | unfold iframe6_ok, INF_FRAME; unfold sep in CfZ; rewrite Hl; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Moutc |- *; apply (cell_write_other _ _ _ _ _ _ _ Moutc); [lia | rewrite ?Hl; cbn; lia | lia | rewrite ?Hl; cbn; lia | unfold sep in CfZ; rewrite ?Hl; cbn; lia].
    - (* [comment removed for export] *) pose proof (ic_sp _ C) as Csp_o; unfold INF_FRAME, INF_SCRATCH, IMG6_TOP in Csp_o, Mleftc |- *; apply (cell_write_other _ _ _ _ _ _ _ Mleftc); [lia | rewrite ?Hl; cbn; lia | lia | rewrite ?Hl; cbn; lia | unfold sep in CfZ; rewrite ?Hl; cbn; lia].
    - apply mapped_wbytes. exact Mmap_f.
    - apply mapped_wbytes. exact Mmap_Z.
    - apply mapped_wbytes. exact Mmap_S.
    - apply mapped_wbytes. exact Mmap_P.
    - intros Hwn. apply mapped_wbytes. exact (Mmap_W Hwn).
  Qed.

  (* [comment removed for export] *)
  Lemma LMEM_MT1 : forall s c r M,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v ->
    LMEM v (mkW (sT (sR s r) r) (cT (cR c r) r) r) (MT1 s c r M).
  Proof.
    intros s c r M HM Hput. pose proof (ic_S _ C) as CS.
    pose proof (LMEM_store_next_in v C s c r M (ir_next r) HM Hput) as H1. rewrite (Z.add_0_r (cv_ZP v)) in H1.
    pose proof (LMEM_store_avail_in v C s _ r _ (ir_have r) H1 Hput) as H2.
    pose proof (LMEM_store_total_in s _ r _ (wrap64 (ic_total_in c + wrap32 (NI - IPAD - ir_have r))) H2 Hput) as H3.
    pose proof (LMEM_store_next_out v C s _ r _ (ir_put r) H3 Hput) as H4.
    pose proof (LMEM_store_avail_out v C s _ r _ (ir_left r) H4 Hput) as H5.
    pose proof (LMEM_store_total_out v C s _ r _ (wrap64 (ic_total_out c + (ir_out r - ir_left r))) H5 Hput) as H6.
    match type of H6 with LMEM _ (mkW _ ?c6 _) ?M6 =>
      replace (cT (cR c r) r) with c6 by (destruct c; reflexivity);
      assert (H7 : LMEM v (mkW (iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) c6 r) (wbytes M6 (zw (cv_S v + 48)) (Z_to_le_bytes 8 (wrap64 (is_total s + (ir_out r - ir_left r))))))
    end.
    { eapply (LMEM_store_scalar v C s _ r _ _ 48 _ H6); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_total_h _ (cv_S v) _ s _ (lm_sc _ _ _ H6)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    match type of H7 with LMEM _ (mkW ?s7 ?c7 _) ?M7 =>
      assert (H8 : LMEM v (mkW (iset_hold s7 (ir_hold r)) c7 r) (wbytes M7 (zw (cv_S v + 96)) (Z_to_le_bytes 8 (ir_hold r))))
    end.
    { eapply (LMEM_store_scalar v C _ _ r _ _ 96 _ H7); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
      apply (is6_upd_hold_h _ (cv_S v) _ _ (ir_hold r) (lm_sc _ _ _ H7)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia]. }
    replace (sT (sR s r) r) with (iset_bits (iset_hold (iset_total s (wrap64 (is_total s + (ir_out r - ir_left r)))) (ir_hold r)) (ir_bits r)) by (destruct s; reflexivity).
    unfold MT1.
    eapply (LMEM_store_scalar v C _ _ r _ _ 104 _ H8); [lia | cbn; lia | exact Hput | | reflexivity | reflexivity | reflexivity | reflexivity].
    apply (is6_upd_bits_h _ (cv_S v) _ _ (ir_bits r) (lm_sc _ _ _ H8)); [clear - CS; lia | clear - CS; unfold is6_SIZE; lia].
  Qed.

  Lemma sT_fields : forall s r,
    is_bits (sT s r) = is_bits s /\ is_hold (sT s r) = is_hold s /\ is_mode (sT s r) = is_mode s /\ is_last (sT s r) = is_last s
    /\ is_wrap (sT s r) = is_wrap s /\ is_wbits (sT s r) = is_wbits s /\ is_flags (sT s r) = is_flags s /\ is_check (sT s r) = is_check s
    /\ is_wsize (sT s r) = is_wsize s /\ is_window (sT s r) = is_window s /\ is_window_blk (sT s r) = is_window_blk s.
  Proof. intros s r. destruct s; repeat split; reflexivity. Qed.
  Lemma cT_fields : forall c r,
    ic_next_out (cT c r) = ic_next_out c /\ ic_input (cT c r) = ic_input c /\ ic_msg (cT c r) = ic_msg c
    /\ ic_next_in (cT c r) = ic_next_in c /\ ic_avail_in (cT c r) = ic_avail_in c /\ ic_avail_out (cT c r) = ic_avail_out c
    /\ ic_outbuf (cT c r) = ic_outbuf c.
  Proof. intros c r. destruct c; repeat split; reflexivity. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_T1 : forall s c r R M,
    LMEM v (mkW s c r) M -> LREG_leave v (mkW s c r) R -> RINV NI NO r -> CINV NI NO c ->
    ir_in r = NI -> (is_wrap s = 5 \/ is_wrap s = 1 \/ is_wrap s = 0 \/ is_wrap s = 2 \/ is_wrap s = 3 \/ is_wrap s = 6 \/ is_wrap s = 7) ->
    (is_wrap s = 5 -> is_flags s = 0 \/ ir_out r = ir_left r) ->
    0 <= is_total s < 2 ^ 64 -> 0 <= is_check s < 2 ^ 64 -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 -> - 2 ^ 31 <= is_flags s < 2 ^ 31 ->
    let out := ir_out r - ir_left r in
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom)
                      (mkst R1 (Z_to_bv 64 (if noupd s r then (addr! (AddrU.f_inflate + 0x26c8))
                                           else if is_flags s =? 0 then A6U_ADLER32 else A6U_CRC32)) (MT1 s c r M) s6u_rom)   (* E12: crc32 if flags <> 0 *)
      /\ LMEM v (mkW (sT (sR s r) r) (cT (cR c r) r) r) (MT1 s c r M)
      /\ (forall rg : reg, reg_in rg [1; 10; 11; 12; 13; 14; 15; 16; 20]%bv = false -> getr R1 rg = getr R rg)
      /\ getr R1 20 = zw out /\ getr R1 2 = zw (cv_sp v - 256)
      /\ getr R1 27 = zw (ir_ret r) /\ getr R1 23 = zw (ir_have r) /\ getr R1 9 = zw (cv_P0 v + ir_put r) /\ getr R1 8 = zw (cv_S v)
      /\ getr R1 18 = zw (cv_ZP v) /\ getr R1 19 = zw (ir_bits r) /\ getr R1 3 = getr (cv_R0 v) 3 /\ getr R1 4 = getr (cv_R0 v) 4
      /\ (noupd s r = true -> getr R1 13 = zw (cv_ZP v) /\ getr R1 11 = zw (cv_flush v))
      /\ (noupd s r = false -> getr R1 10 = zw (is_check s) /\ getr R1 11 = zw (cv_P0 v + (ir_put r - out)) /\ getr R1 12 = zw out
                     /\ getr R1 1 = zw (if is_flags s =? 0 then (addr! (AddrU.f_inflate + 0x26b8)) else (addr! (AddrU.f_inflate + 0x26a0)))).
  Proof.
    intros s c r R M HM HR RI CI Hin Hw Hf Htot Hck Hret Hflr. cbv zeta.
    pose proof (pins_of_leave _ _ _ _ _ HR) as (P2 & P27 & P13 & P8 & P11 & P24 & P9 & P22 & P18 & P25 & P26 & P3 & P4).
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_frame Mfr. open_zs Mzs. open_rinv RI. open_cinv CI. unfold mapped in *.
    pose proof (is6_total_h _ _ _ _ Msc) as C40. pose proof (is6_wrap_h _ _ _ _ Msc) as C16.
    pose proof (is6_flags_h _ _ _ _ Msc) as C24. pose proof (is6_check_h _ _ _ _ Msc) as C32.
    assert (Hput : 0 <= ir_put r <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
    assert (Hout : 0 <= ir_out r - ir_left r <= ir_put r /\ ir_out r - ir_left r < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
    assert (HinB : - IPAD <= NI - IPAD - ir_have r < 2 ^ 31) by (clear - Rnx0 Rhv0 Rnh CI0; lia).
    assert (P26' : getr R 27 = zw (ir_ret r mod 2 ^ 64)) by (rewrite zw_mod; exact P26).
    assert (Hrm : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (LMEM_MT1 s c r M HM0 Hput) as HM9.
    Local Ltac t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4 :=
      let Q19 := fresh "Q19" in
      split; [fr_weak Hfr1|];
      split; [symex_reg HR1 (20%bv : reg) as Q19; rewrite Q19; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia; first [reflexivity | f_equal; lia]|];
      split; [rewrite (Hfr1 (2%bv : reg) eq_refl); assumption|];
      split; [rewrite (Hfr1 (27%bv : reg) eq_refl); exact P26|];
      split; [rewrite (Hfr1 (23%bv : reg) eq_refl); exact P24|];
      split; [rewrite (Hfr1 (9%bv : reg) eq_refl); exact P9|];
      split; [rewrite (Hfr1 (8%bv : reg) eq_refl); exact P27|];
      split; [rewrite (Hfr1 (18%bv : reg) eq_refl); exact P8|];
      split; [rewrite (Hfr1 (19%bv : reg) eq_refl); exact P18|];
      split; [rewrite (Hfr1 (3%bv : reg) eq_refl); exact P3|];
      split; [rewrite (Hfr1 (4%bv : reg) eq_refl); exact P4|].
    destruct Hw as [Hw|[Hw|[Hw|[Hw|[Hw|[Hw|Hw]]]]]]; rewrite Hw in C16; pose proof (cell_lo1 _ _ _ C16) as C16b.
    2:{ (* [comment removed for export] *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      arm_symexP lv_pins ilL 40%nat [true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 1)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X. }
    (* E10 (      ): raw, wrap 0: the wrap 1 walk (no check update) *)
    2:{ (* [comment removed for export] *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      arm_symexP lv_pins ilL 40%nat [true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 0)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w0" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X. }
    (* E12 (      ): gzip wrap 2: the wrap 1 walk *)
    2:{ (* [comment removed for export] *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      arm_symexP lv_pins ilL 40%nat [true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 2)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w2" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X. }
    (* E12 (      ): auto-detect wrap 3: the wrap 1 walk *)
    2:{ (* [comment removed for export] *)
      replace (noupd s r) with true by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
      arm_symexP lv_pins ilL 40%nat [true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 3)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1w3" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X. }
    (* E12 (      ): wrap 6 *)
    2:{
    replace (noupd s r) with (ir_out r - ir_left r =? 0) by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
    destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0].
    - (* [comment removed for export] *)
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      arm_symexP lv_pins ilL 40%nat [false; true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 6)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1a6" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X.
    - (* [comment removed for export] *)
      (* E12 (      ): flags = 0 (auto-detect found zlib): adler32; flags <> 0 (gzip): crc32 *)
      destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
      2:{ rewrite (proj2 (Z.eqb_neq _ _) Hfn).
      assert (Hfm : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      assert (Hfm0 : is_flags s mod 2 ^ 32 <> 0) by (clear - Hfn Hflr; intros X; apply Hfn;
        destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn]; [exfalso; rewrite <- (Z.mod_unique (is_flags s) (2 ^ 32) (-1) (is_flags s + 2 ^ 32)) in X by lia; lia | rewrite Z.mod_small in X by lia; exact X]).
      assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
      { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros X. apply Hfn.
        destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn]; [exfalso; rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in X by (clear - Hflr Neg; lia); clear - X Hflr; lia | rewrite Z.mod_small in X by (clear - Hflr Nn; lia); exact X]. }
      arm_symexP lv_pins ilL 50%nat [false; false; false; false]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 6);
         RVal (EVar 51%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 32)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; is_flags s mod 2 ^ 32] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try (rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia);
                rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); clear - Hout Hput CP0; ub_ptr_side).
      all: try exact Hfz.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1c6" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      symex_reg HR1 (1%bv : reg) as Q; exact Q.
      }
      rewrite Hf0 in C24. rewrite Hf0.
      arm_symexP lv_pins ilL 50%nat [false; false; true; false]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 6);
         RVal (ELit 0); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try (rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia);
                rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); clear - Hout Hput CP0; ub_ptr_side).
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1b6" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      symex_reg HR1 (1%bv : reg) as Q; exact Q.
    }
    (* E12 (      ): wrap 7 *)
    2:{
    replace (noupd s r) with (ir_out r - ir_left r =? 0) by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
    destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0].
    - (* [comment removed for export] *)
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      arm_symexP lv_pins ilL 40%nat [false; true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 7)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1a7" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X.
    - (* [comment removed for export] *)
      (* E12 (      ): flags = 0 (auto-detect found zlib): adler32; flags <> 0 (gzip): crc32 *)
      destruct (Z.eq_dec (is_flags s) 0) as [Hf0|Hfn].
      2:{ rewrite (proj2 (Z.eqb_neq _ _) Hfn).
      assert (Hfm : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      assert (Hfm0 : is_flags s mod 2 ^ 32 <> 0) by (clear - Hfn Hflr; intros X; apply Hfn;
        destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn]; [exfalso; rewrite <- (Z.mod_unique (is_flags s) (2 ^ 32) (-1) (is_flags s + 2 ^ 32)) in X by lia; lia | rewrite Z.mod_small in X by lia; exact X]).
      assert (Hfz : szwrap 32 (is_flags s mod 2 ^ 32) mod 2 ^ 64 <> 0).
      { rewrite szwrap32_of_mod32 by (clear - Hflr; lia). intros X. apply Hfn.
        destruct (Z_lt_le_dec (is_flags s) 0) as [Neg|Nn]; [exfalso; rewrite <- (Z.mod_unique (is_flags s) (2 ^ 64) (-1) (is_flags s + 2 ^ 64)) in X by (clear - Hflr Neg; lia); clear - X Hflr; lia | rewrite Z.mod_small in X by (clear - Hflr Nn; lia); exact X]. }
      arm_symexP lv_pins ilL 50%nat [false; false; false; false]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 7);
         RVal (EVar 51%nat); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64); (51%nat, 2 ^ 32)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s; is_flags s mod 2 ^ 32] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try (rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia);
                rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); clear - Hout Hput CP0; ub_ptr_side).
      all: try exact Hfz.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1c7" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      symex_reg HR1 (1%bv : reg) as Q; exact Q.
      }
      rewrite Hf0 in C24. rewrite Hf0.
      arm_symexP lv_pins ilL 50%nat [false; false; true; false]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 7);
         RVal (ELit 0); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try (rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia);
                rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); clear - Hout Hput CP0; ub_ptr_side).
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1b7" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      symex_reg HR1 (1%bv : reg) as Q; exact Q.
    }
    replace (noupd s r) with (ir_out r - ir_left r =? 0) by (unfold noupd; rewrite Hw; destruct (ir_out r - ir_left r =? 0); reflexivity).
    destruct (Z.eqb_spec (ir_out r - ir_left r) 0) as [E0|E0].
    - (* [comment removed for export] *)
      assert (Eol : ir_out r = ir_left r) by (clear - E0; lia).
      arm_symexP lv_pins ilL 40%nat [false; true]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 5)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1a" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros _; split; [rewrite (Hfr1 (13%bv : reg) eq_refl); exact P13 | rewrite (Hfr1 (11%bv : reg) eq_refl); exact P11]|].
      intros X; discriminate X.
    - (* [comment removed for export] *)
      destruct (Hf Hw) as [Hf0|Hf0]; [| exfalso; clear - E0 Hf0; lia].
      rewrite Hf0 in C24.
      rewrite Hf0.
      arm_symexP lv_pins ilL 50%nat [false; false; true; false]
        [RVal (EVar 39%nat); RVal (EVar 42%nat); RVal (EVar 46%nat); RVal (EVar 47%nat); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (ELit 5);
         RVal (ELit 0); RVal (EVar 50%nat)]
        (@nil (Z * expr)) [(45%nat, 2 ^ 64); (46%nat, 2 ^ 31); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64); (50%nat, 2 ^ 64)] v r
        [ir_ret r mod 2 ^ 64; NI - IPAD; ic_total_in c; ic_total_out c; is_total s; is_check s] NoVals F0
        (mkst R (Z_to_bv 64 pc6_leave) M s6u_rom) R1 HR1 Hfr1 Hms1.
      all: try arm_side.
      all: try (rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia);
                rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); clear - Hout Hput CP0; ub_ptr_side).
      all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT1b" G end.
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite ?szwrap32_small in Hms1 by (clear - HinB Hout; lia).
      rewrite <- ?(wrap32_mod (NI - IPAD - ir_have r)) in Hms1.
      rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) in Hms1 by (clear - Hout; lia).
      rewrite <- ?(le8_wrap64 (ic_total_in c + _)), <- ?(le8_wrap64 (ic_total_out c + _)), <- ?(le8_wrap64 (is_total s + _)) in Hms1.
      exists R1. split; [unfold MT1; by_run Hms1|]. split; [exact HM9|].
      t1_regs HR1 Hfr1 P26 P24 P9 P27 P8 P18 P3 P4.
      split; [intros X; discriminate X|].
      intros _. split; [symex_reg HR1 (10%bv : reg) as Q; exact Q|].
      split; [symex_reg HR1 (11%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); f_equal; lia|].
      split; [symex_reg HR1 (12%bv : reg) as Q; rewrite Q; rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); rewrite ?szwrap32_small by (clear - Hout; lia); rewrite ?(Z.mod_small (ir_out r - ir_left r) (2 ^ 32)) by (clear - Hout; lia); first [reflexivity | f_equal; lia]|].
      symex_reg HR1 (1%bv : reg) as Q; exact Q.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_T2 : forall s c r R M A,
    LMEM v (mkW s c r) M -> 0 <= ir_put r <= cv_NO v -> 0 <= A < 2 ^ 64 ->
    getr R 2 = zw (cv_sp v - 256) -> getr R 8 = zw (cv_S v) -> getr R 18 = zw (cv_ZP v) -> getr R 10 = zw A ->
    let M' := wbytes (wbytes M (zw (cv_S v + 40)) (Z_to_le_bytes 8 A)) (zw (cv_ZP v + 96)) (Z_to_le_bytes 8 A) in
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x26b8))) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x26c8))) M' s6u_rom)
      /\ LMEM v (mkW (iset_check s A) (icset_adler c A) r) M'
      /\ getr R1 13 = zw (cv_ZP v) /\ getr R1 11 = zw (cv_flush v)
      /\ (forall rg : reg, reg_in rg [11; 13]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros s c r R M A HM Hput HA G2 G27 G8 G10. cbv zeta.
    open_ictx C. pose proof HM as HM0. open_lmem HM. open_frame Mfr. unfold mapped in *.
    symex s6u_segs ilL 12%nat (@nil bool) [RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (8, EVar 33%nat); (18, EVar 34%nat); (10, EVar 36%nat)]
      [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 2 ^ 63); (35%nat, 7); (36%nat, 2 ^ 64)] NoRegions
      [cv_sp v - 256; cv_S v; cv_ZP v; cv_flush v; A] NoVals F0 F0'
      (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x26b8))) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTT2" G end.
    exists R1. split; [by_run Hms1|].
    split.
    { apply (LMEM_store_adler v C (iset_check s A) c r _ A); [| exact Hput].
      apply (LMEM_store_scalar v C s c r _ M 40 _ HM0); [lia | cbn; lia | exact Hput | | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity | destruct s; reflexivity].
      apply (is6_upd_check_h M (cv_S v) _ s A Msc); [clear - CS; lia | unfold is6_SIZE; clear - CS; lia]. }
    split; [symex_reg HR1 (13%bv : reg) as Q13; exact Q13|]. split; [symex_reg HR1 (11%bv : reg) as Q11; exact Q11|].
    fr_weak Hfr1.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Definition needv (s : inflate_state) (r : iregs) : bool :=
    negb (is_wsize s =? 0) || (negb (ir_out r - ir_left r =? 0) && (is_mode s <? BAD) && ((is_mode s <? CHECK) || negb (cv_flush v =? Z_FINISH))).

  Lemma needv_leave_need : forall s c r,
    ic_avail_out c = ir_left r -> leave_need (cv_flush v) s c r = needv s r.
  Proof.
    intros s c r Hao. unfold leave_need, needv. rewrite Hao.
    replace (ir_out r =? ir_left r) with (ir_out r - ir_left r =? 0); [reflexivity|].
    destruct (Z.eqb_spec (ir_out r) (ir_left r)); destruct (Z.eqb_spec (ir_out r - ir_left r) 0); try reflexivity; lia.
  Qed.

  Definition t3_pins : list (Z * expr) :=
    [(2, EVar 32%nat); (8, EVar 33%nat); (13, EVar 34%nat); (18, EVar 34%nat); (11, EVar 35%nat);
     (20, ESub (EVar 42%nat) (EVar 39%nat))].
  Definition t3_vb : list (nat * Z) := [(45%nat, 64); (46%nat, 16211); (47%nat, 2 ^ 32); (48%nat, 8388609)].

  (* [comment removed for export] *)
  Lemma dtv_execU : forall bi la mo, - 2 ^ 31 <= la < 2 ^ 31 -> 0 <= mo ->
    bi + (if 0 <? szwrap 32 (la mod 2 ^ 32) mod 2 ^ 64 then 1 else 0) * 2 ^ 6 + (if Z.lxor mo 16191 <? 1 then 1 else 0) * 2 ^ 7
    + Z.lor (if Z.lxor mo 16199 <? 1 then 1 else 0) (if Z.lxor mo 16194 <? 1 then 1 else 0) * 2 ^ 8
    = bi + (if negb (la =? 0) then 64 else 0) + (if mo =? TYPE then 128 else 0) + (if (mo =? LEN_) || (mo =? COPY_) then 256 else 0).
  Proof.
    intros bi la mo Hla Hmo. rewrite <- (dtv_exec bi la mo Hla Hmo). lia.
  Qed.

  Lemma lv_T3 : forall s c r R M,
    LMEM v (mkW s c r) M -> RINV NI NO r -> ic_next_out c = ir_put r ->
    0 <= is_bits s < 64 -> - 2 ^ 31 <= is_last s < 2 ^ 31 -> HEAD <= is_mode s <= MEM -> (is_wsize s = 0 \/ is_wsize s = cv_WN v) ->
    getr R 2 = zw (cv_sp v - 256) -> getr R 8 = zw (cv_S v) -> getr R 13 = zw (cv_ZP v) -> getr R 18 = zw (cv_ZP v) -> getr R 11 = zw (cv_flush v) ->
    getr R 20 = zw (ir_out r - ir_left r) ->
    exists R1 bs,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x26c8))) M s6u_rom)
                     (mkst R1 (Z_to_bv 64 (if needv s r then pc6_uw else (addr! (AddrU.f_inflate + 0x27a0)))) (wbytes M (zw (cv_ZP v + 88)) bs) s6u_rom)
      /\ length bs = 4%nat /\ bs = Z_to_le_bytes 4 (dtv s)
      /\ getr R1 2 = zw (cv_sp v - 256)
      /\ (forall rg : reg, reg_in rg [1; 10; 11; 12; 14; 15; 16]%bv = false -> getr R1 rg = getr R rg)
      /\ (needv s r = true -> getr R1 10 = zw (cv_ZP v) /\ getr R1 11 = zw (cv_P0 v + ir_put r) /\ getr R1 12 = zw (ir_out r - ir_left r)
                           /\ getr R1 1 = zw pc6_uw_ret)
      /\ (needv s r = false -> getr R1 11 = zw (cv_flush v)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_Infl6B ()) [] "#>_?p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g001Pg002hg004@g004lS10g005JS11g005oS12g006TS13O1O1S14O1S15g0079S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007\S1?Q!sv&8!sd%@O1pB1!tv%8>p,1vg009JS1Af4f3f2O3f0O3g00:_S1Bg00<2S1Cp,1vO1g00==S1D!s4%f3!sN$>HS1Eg00>bS1Fg00?@S1Gf5!sT$@\S1Hf4O1!sP$B3S1Ig00BNS1Jg00BjS1Kg00CHS1Lf7O1O2g00D`S1MQ!s7%g00E<S1NQ!uW%OO2O2Q1IQ!se$EZg00F7S1PQ1N!v?/Q!s6$1!s%-!s?&RO1S1SO1S1TO1S1UO2S1VO1S1Wg00FTS1Xf8O1O2Q1MQ!s2%Q1V!tB0Glg00IAS1Yf9!sP%JQ!s2%g00JYO2!u9$KmS1ZQ1EQ!v/$LGS1[f:O1Q1KO3!s=%Q!s8%g00M`S1\!vo%O3O2!sE$=g00NkS1]f8g00OlS1^Q15Q1Qg00POS1_g00PkS1`!s<%O2dO3!tG$QNS1ag00RRS1bg00RoS1c!t'%!vB'2!vj&dO1S1eO1S1fO2S1gO1S1h!tm&=Q1]f9Q!tD&N!yR$S1iQ1_Q!tB&i!tB&Q!t=$T:S1j!u:&1S1k!sm/:!sm-1!tM$!wV,lO1S1mO1S1n!t&-n!t&0UDS1o!t&,p!t&/;!t&-!t#%7!sL%qO1S1r!sz-r!sz+!sg0<!tk1!}<$sO1S1t!sb-t!sb$S1u!ta'VOS1v!ta,w!sx/=!ta12!s{&xO1S1yO1S1z!t$-z!t$&{!t$$Q!wy$W]S1|f>!y2$Y4S1}f>O1O2!|Q&ZLp,!tJ$C!x^$[XQ1]g00\X!xS'!tK+3O1!t8-!s7%!t=&~O2!t,$]c!ss,!{H+^nS20Q20g00_Kg00`YS2!}O%ahS2!{r$!yh&!s[&M!s7+Q1PQ!}3,TO1S23O1S24O2S25!{B&Fg00c9S26Q!zX09O1S27O2S28!|5$S29O2S2:!tH$cY!tw2MQ1KQ!y,+2S2;!s=&20!s=+!wI-!s%%RO1S2<O1S2=O1S2>O1S2?O1S2@O2Q!tn,Q26!sj-iO2S2A!ta&BO2S2CO2S2Dg00dd!td8j!td,E!td-j!td7!{w%2Q2?!ya$2FO1!s$'S2GO2S2H!th3!sn'!vK%I!th&JO2S2KO2S2Lg00en!th6g00g9S2M!tm,N!tm,!s='Q!#89&!v1&S2O!y0%!u-$7O1S2P!sJ-S2Q!t'$!s7&Q1VO2S2RO2O2S2SO2S2Tg00hD!t]9iOS2U!sq,V!t]-!s=&Q!#9b&!t]+W!t]'K!sB-S2X!s{$D!tU-O2S2YO2S2ZO2S2[g00jZ!tU2J!tU%keS2\!sq,]!tU-!s=&Q!#7H'!tU'^Q1Z!sN$!#7s$!sN+!wS$_!wu'!s=1`!tE&!y@+!s{,1J!sj-!|S/sO1S2aO1S2bO2S2c!#:''!sh$!u,,!y7,!tC+!y7%d!tK$O2S2eO2!s$%S2fg00m0!v+6Q!#5-'2S2g!s:$!s7&!t_$lO1S2hO2S2!{}$jg00n>!vs9oKS2k!tl,MQ!s4'!uV'OO2S2l!t^%mg010X!so2!sr+11fS2n!sr0!s4&Q!sg%!sU231S2o!sU0o!sU5!sR&4<S2p!sR0p!sR0!#=g$15H!tk,g016WS2qg0173!s=08?S2r!#3B+2@!s<$9K!uO-2r!}x-G!sF$:W!uo/!y0%!|o-sQ2r!}U7!#CK&1;c!sf5!|$-t!sf$!|^5!sf+<o!tn1!{[6g01>;!ua0?HS2uQ1b!s%$!#7n&2!t?$vQ2!xC$w!|P$1!s4&x!v604g01@I!tF/uQ2wQ2x!v<04g01AV!sL/s!sO,!v154!uI+B!v1/2t!s[-!u~4!s[,D0!t^7!v+54g01E=!sR1!uR-!u84FJ!sR=!u;6g01GW!sX>!u85g01Hd!sX>!u88J1p!vv3!u/-!v|@K!~Q/!v|%!sa0!w&>LK!tv2!s^/!tv8MX!sX1!tg4!v0:Nep!yN4!sa5!tA5!ty+P2p!yZ4!t83!sg@Q?!sg-1J!#A\82a!#>&$yO2S2z!|i$RL!s^12HQ2w!s@$S[p,1vQ1Afbfaf`O3f^f]!ud$Tgf^O1g01V7!sI'cfbfaO3S2{f_f^!sL$WBf_!w9+g01XN!y?-!~K+S2|g01YXg01[2S2}Q2{!sT$\FS2~!sK'!sv$]Q!t;'dfcfbO3S30f`f_!sC$^^S31g01_aS32f`!#A:?xO1S33!#A2'2Q1Qg01`mS34Q34g01aLS35!vH$36!#C^3yO1S37O1S38!sg%g01akS39Q1Fg01c=Q2}Q30!t%%O7g01dU!u/'efdfcO3S3:!vp$4Q31Q32fa!#C9B!s+%lO1S3;!#C:+!u4+Q!tu6qO1S3<O1S3=!sP%Q!tp'eb!tp$:!tp-g:!tp'ffefdO3S3>!x?$!tp'b!tpE!vp-!th'2PQ!vq$Q36O1S3?O1S3@!sd-1!s/1sO1S3A!sl1!u++hH!u+$>!u+-ia!u+'gfffeO3!y,$4g01jmS3BQ2_O1S3C!u9&d!|M-!#Kw%34Q35!|]-!t;+kFQ2}Q1AfhfgffO3S3D!tF'!}#+l`!tL$3D!xB$4!t4,M!t4;C!t42mkg01oDS3EQ!t-,g02!#@&$Q1AfifhfgO3S3F!w]$!t3'e!~z-!t33Hg021dS3GQ3F!v_/238Q3E!s;&!t7&4R!t7'jfifhO3S3H!vh$4g025]S3Ip,1vff!s_$H!#Oz$26g!s['kfjfiO3!vA$4g0282!sU$gO2g029?!sM'lfkfjO3S3J!uD$4g02:LS3KQ32fhQ20Q2v!y&,!xn'S3LO2!yT'!s%%@O1S3MO1S3NO1S3OO1S3PQ1|Q3GQ3J!s]$5g02;N!tG'mflfkO3S3Q!uT$4Q!tB%i!tB&2@O2Q3PQ1}!sh$Q!sh+<\!sh'nfmflO3!u^$4g02=jS3Rfj!#=C$!v+$>n!sR'ofnfmO3!uc$4Q3Rfk!#?j/3g02@<!sS'pfofnO3!to$!sS$l!#=_/3g02AJ!sS'qfpfoO3!tZ$!sS$m!#9|53g02B!yO+rfqfpO3!ta$4Q3CQ3Rfo!#9653!{5%f8Q!xZ&ofrO3Q1I!vJ&p!#RA0KO2S3SQ3P!#O'-g02CfS3Tfs!yo$5!sd<iO2S3UQ3@g02EAS3V!sX$!sV<27O2S3WQ3Pg02F]S3X!sVA!yZ%3;O1S3YO1S3ZO2S3[!t|'!vP+G!twDNQ1:O1S3\O2S3]!u#%H9S3^!tOD37O1O2S3_!u+%IVS3`!u+H!u#$a!sc%b!sc%K3S3cg02LBS3d!sk$!smA2>!se%e!{;$!#Un&!sX=OO2S3f!v=$n!sSDNQ3=O1S3gO2S3h!s[$o!s[G8!tb%i!sX$p!sXF12Q!u~$!s]$j!v$%MYS3k!ve&!s]73LO2S3l!wo%O2S3m!sS%!#Mi&!s$1g02POS3nQ1>Q1>Q3ng02PiS3oQ1@O1S3pQ3pQ1Ig02QIS3qQ32g02RLS3rp,2fxftg02SMS3sQ1<!#:k01!#:q,!#=R-1Q3<!#5'$t!s,%uO1!s$3S3vO2S3wfsg02T3S3xO5Q!tA'1Q!t<$g02U>S3y!#7w$U^S3zfwfuO2S3{g02W1S3|!#<M3!#hg,3uO1S3}!tI5~n010!s#$20000!vB$X<S40fsQ1aQ3lO1S41f0O3Q3xO5!#3$$1Eg02Y>S42g02Y]S43Q1@f0O2Q3@O3S44!sK%Q3pf0g02Z=S45!wi%[:S46fw!}<$!sq&!#cV%!#b1'QQ1_O3S47O2Q1hO3S48!sO$6Q15O1S49!t$$yg02\KS4:!t0$]RS4;Q49!#bu3O3S4<Q!sB3xO1S4=!sE&>!sE1t!s=&?!s\33;O1S4@!sE&A!sE32<!t?&!t<4S!s?727!s:$g02^2S4BQ49O1O3!s$%S4C!s/'D!wW$^RS4EO3S4F!vN,3f1O2S4GQ1]fvf!vn$!#7x$i202rgpB1120!wN'yQ!y=$_2S4H!w>22Q4>O!#h}$S4I!sA3?O2S4JQ1a!#6G0Hf!#Hk$1!ss5AO2S4K!#h4$Q1|f!sV$}!sV/!sS-<O!#i`$2_RS4LO1O3S4M!}b%!uC%!u4+Q4E!sb+4JQ1wO3S4N!sK%!~A/i212bspB0121O2i222R1!s4$2O2f0!#3J%rQ!#:i3Q3Tfu!#8k2sQ3UQ3@Q3Vf!#4k1sQ3WQ3PQ3X!s@6!#9o6v!t&6]!t&$^!sh6_!t&$`!s@6b!s@$cQ3d!sC$!sE3!#8P;sQ!#8?<sQ!#7~<sQ!#7h<sQ3j!t]$k!tw&!s=+l!uP$m!s=%!#706!#^[$!sV%t!w+,w!t/1t!w+,!s@5!w+7w!w+3t!w+,!sh5!w+'!s@5!w+-w!w+3t!w+>t!w+>t!w+>t!w+>t!w+,w!w+-t!w+,w!w+;Q!#;1,Q!#:|&Q3qQ32!#9W'xQ3wfwQ!#9k6Q3yQ1FQ3zf{fyO2S4OQ3|Q!#9%4Q40fwQ!#8t3!#8U/Q45Q3@Q46f{!#8K+!#8$$49Q!#5/'!#4~$z!#4~-!#4x24OQ!#4s&!#4^-!#4T7z!#4T4!#4J-z!#4J$!sL,!#4'74O!#4'$!#3u6!#3o&!#3i3v!{;,y!x>1w!{;,z!s@4!{;7z!{;3w!{;,!sh5!{;'!s@5!{;-z!{;3w!{;>w!{;>w!{;>w!{;>w!{;,z!{;-w!{;,z!{;<!sk+x!vh,{!t,1x!vh9{!vh3x!vh,!sh5!vh'!s@5!vh-{!vh3x!vh>x!vh>x!vh>x!vh>x!vh,{!vh-x!vh,{!vh9!~{G|Q3wf{!~{Ap+01@f}O2S4P!~~={!~~K!su$!#3%D~!#3%?P!#3%L~!#3%@~!#3%$~!#3%AP!#3%Uz!z},}!xB1{!z}9~!z}3{!z},~!sh4!z}'!s@5!z}-~!z}3{!z}>{!z}>{!z}>{!z}>{!z},~!z}-{!z},~!z}:!si+|!vL8!y^,5!sQ0!vO&!sE'!sC1!vR&!sC9!vU,!sF'!sH3!vX<|!vX>|!vX>|!vX>|!vX+!t},!s@+!v[&!s@+!v\4!~[Ep+01AQ3w!sj$!~aEDp+01BO2S4Q!~d<!sq%!~gND!~gDp+01C!~j@Q!~jL!sr$!~m@!sH&Q1}!sR1!~s9Q!~sV~!{3<B!{32!w^&!{6-C!y70!sF&!{9-!sF8!{<1C!{<2!sK&!{?;!sE&!{B;!sE&!{E;!sE&!{H;!sE&!{K-C!{K,!sC&!{N-C!{N8!ss/A!vL0D!t;4A!vL0!sF8!vL1D!vL6A!vLAA!vLAA!vLAA!vLAA!vL0D!vL1A!vL0D!vL5!~rJE!~r&D!~rE!|`$FO2S4R!~r@D!~rOH!~rHG!~r@R!~rPG!~rDG!~r+G!~rBR!~rUp+01C!zy0F!xh4D!zy0G!sF7!zy1G!zy6D!zyAD!zyAD!zyAD!zyAD!zy0G!zy1D!zy0G!zy6!sq/E!v&0H!t94E!v&3H!v&6E!v&AE!v&AE!v&AE!v&AE!v&0H!v&1E!v&0H!v&3!}{JI!}{&H!}{ELp+01JO2S4S!}{@H!}{OL!}{HK!}{@S!}{PK!}{DK!}{+K!}{BS!}{YG!zW0J!xf4H!zW3K!zW6H!zWAH!zWAH!zWAH!zWAH!zW0K!zW1H!zW0K!zW4!so/I!u`3L!u`6I!u`AI!u`AI!u`AI!u`AI!u`0L!u`1I!u`0L!u`1!}7JM!}7&L!}7EPp+01NO2S4T!}7@L!}7OP!}7HO!}7@T!}7PO!}7DO!}7+O!}7BT!}7YK!z53N!z56L!z5AL!z5AL!z5AL!z5AL!z50O!z51L!z50O!z52!sm/M!u9AM!u9AM!u9AM!u9AM!u90P!u91M!u90P!u9/!|FJQ!|F&P!|FETp+01RO2S4U!|F@P!|FOT!|FHS!|F@U!|FPS!|FDS!|F+S!|FBU!|FYO!yfAP!yfAP!yfAP!yfAP!yf0S!yf1P!yf0S!yf0!sk/Q!tpAQ!tpAQ!tpAQ!tp0T!tp1Q!tp0T!tp,!{VJU!{V&T!{VEXp+01VO2S4V!{V@T!{VOX!{VHW!{V@V!{VPW!{VDW!{V+W!{VBV!{VYS!yEAT!yEAT!yEAT!yE0W!yE1T!yE0W!yE-!si/U!tOAU!tOAU!tO0X!tO1U!tO0X!tO'!zlJY!zl&X!zlE\p+01ZO2S4W!zl@X!zlO\!zlH[!zl@W!zlP[!zlD[!zl+[!zlBW!zlYW!x|AX!x|AX!x|0[!x|1X!x|0[!x|+!sg/Y!t-AY!t-0\!t-1Y!t-0!sC$!z&L]!z&&\!z&E`p+01^O2S4X!z&@\!z&O`!z&H_!z&@X!z&P_!z&D_!z&+_!z&BX!z&Y[!x[A\!x[0_!x[1\!x[0_!x[&!se/]!se0`!se1]!se0!sC&!y@Ha!y@&`!y@Edp+01bO2S4Y!y@@`!y@Od!y@Hc!y@@Y!y@Pc!y@Dc!y@+c!y@BY!y@Y_!x:0b!x:1`!x:0cO1O5!sZ%1B!$wJ,!$QW%!sI%!uA%!$ot$2`aS4Z!vy+!s@/b9S4[!s@1!$sw$0Q!sX+Q!sH0!$g^&!t/,!vc&!t&1!vL&!s}5!sS+!sH1D!s}0!%#6$2cQS4\!sU+!tH1!t6%!si'!wm&!ss&J!s5,!$p$,!tl,b!sF/!tT/!u?2!vF,dgS4]!sC-MQ!s5+Q!%4,-!sT%f?S4^!sT1!s5'!$gL%!ss-!s$9!}bJf!}b&e!}bEip+01gO2S4_!}b@e!}bOi!}bHh!}b@_!}bPh!}bDh!xD+!sR$S4`!}e>_!}eP!{A%!|$%f!{V1!|3%g!|U:g!|U+g!|UBg!|U7g!|U:g!ua+g!|U;Q!|P%g!|P@g!|P+g!|P1g!|PB!tO4!u:2!v<+]!s>-M!s5,!|K3!|7&g!|F1g!|F2g!|F>!wW2h!wW:h!wW+h!wWBh!wW7h!wW:!z:2!wW>h!wW@h!wW+h!wW1h!wW94`!t|4!wA1h!wA1h!wA<h!wA1h!wA2h!wA;!#4_Ij!#4_%i!#4_Dmp+01kO2S4a!#4_?i!#4_NmO!#4_Fl!#4_?a!#4_OlO!#4_Bl!yK+!sR$S4b!#4_=a!#4_V!{O$j!{q:k!{q+k!{qBk!{q7k!{q:k!uL+k!{qBk!{q@k!{q+k!{q1k!#4JA!tO4!u:2!|/1k!|/1k!|/<k!|/1k!|/2k!|/<!w@5l!w@+l!w@Bl!w@7l!w@:!yf2!w@>l!w@@l!w@+l!w@1l!#439b!t|4!w&1l!w&1l!w&<l!w&1l!w&2l!w&9!#41In!#41%m!#41C21p+01oO2S4c!#41?m!#41M21O!#41E20!#41?c!#41N20O!#41A20!yI'!sR%S4d!#41=c!#41P!{Z1n!{Z+n!{ZBo!{Z7o!{Z:o!{Z+o!{ZBo!{Z@o!{Z+o!{Z1o!#3tA!tO4!u:2!{p1o!{p1o!{p<o!{p1o!{p2o!{p:!vi1!xC%!vi2!s;-!vi0!xz3!vi=!sP%!vi;!sD%|!sn-J!z'/!#3E5d!t|4!vS0!s>'M!s5,!vS9!sO-!s5'!vS/!{u&!vQ3!#3CG22!#3C$21!#3CD5p+023O2S4e!#3C>21!#3CN5O!#3CF4!#3C?e!#3CO4O!#3CB4!yG+!sR$S4f!#3C=e!#@NU!tW%2!{'73!{':3!tb+3!{'B3!{'@3!{'+3!{'13!~nA!tO5H!t}1!{A13!{A13!{A<3!{A13!{A23!{A8!vR24!vR:!x62!vR>4!vR@4!vR+4!vR14!~W:f!z%/!v<64!v<14!v<<4!v<14!v<24!v<5!~UJ6!~U&5!~UE9p+027O2S4g!~U@5!~UO9O!~UG8!~U@g!~UP8O!~UC8!yE+!%,R$4h!~U>g!~UW!t'$6!zl:7!tM+7!zlB7!zl@7!zl+7!zl17!~@B!tO4H!s2-!{&47!{&17!{&<7!{&17!{&27!{&6!v;5!wb2!v;>8!v;@8!v;+8!v;18!~%:h!yU/!u}68!u}18!u}<8!u}18!u}28!u}3!~#J:!~#&9!~#E=p+02;O2S4i!~#@9!~#O=O!~#G<!~#@i!~#P<O!~#C<!yC+!sR$S4j!~#>i!#IsX!tZ%:!t8+:!zUB;!zU@;!zU+;!zU1;!}jB;!tO+!s_&H!s2-!zk4;!zk1;!zk<;!zk1;!zk2;!zk4!ud2<!ud@<!ud+<!ud1<!};:j!xi/!uN6<!uN1<!uN<<!uN1<!uN2<!uN1!}9J>!}9&=!}9EAp+02?O2S4k!}9@=!}9OAO!}9G@!}9@k!}9P!$p#$!}9?@!zV+!sR$S4l!}9>k!}9V!y~%>!y~@?!y~+?!y~1?!|dB?!u4+?!|d-?!z<:?!z<1?!z<<?!z<1?!z<2?!z<2!uD2@!uD+@!uD1@!|D:l!wt/!u-6@!u-1@!u-<@!u-1@!u-2@!u-/!|BJB!|B&A!|BEEp+02CO2S4m!|B@A!|BOE!|BHD!|B@m!|BPD!|BDD!z4+!sR$S4n!|B>m!|BQ!y^-B!y^+B!y^1B!{|B!$th'2C!{|-C!yt:C!yt1C!yt<C!yt1C!yt2C!yt0!{A&n!vs/!tK6D!tK1D!tK<D!tK1D!tK2D!tK,!{?JF!{?&E!{?EIp+02GO2S4o!{?@E!{?OI!{?HH!{?@o!{?PH!{?DH!yO+!sR,!{<9o!#MlS!t2'F!t2+F!z[-F!y6:G!y61G!y6<G!y61G!y62G!y6-!t45H!t41H!t4<H!t41H!t42H!t4'!zBJJ!zB&I!zBEMp+02KO2S4p!zB@I!zBOM!zBHL!zB@p!zBPL!zBDL!y6+L!zBBp!#6XV!xa'J!xa1J!xa<K!xa1K!xa2K!xa'g02gW!s>,!u=$OQ1_Q2qQ4Bg02h>S4qO1Q3oQ4qO1g02hjS4rQ1F!s3$iHS4s!s3+fS4tg02jJS4u!s;'k5S4vg02kTS4wQ4wg02l4S4xg02lTS4y!$9q$m?S4zQ1F!%X'&O2S4{g02mbS4|Q!sA&QO2S4}O4g02nIS4~O7g02niQ!t;&Q4xO2S50g02oKf0f2g030=S51!w>$HO2S52!wL%g030Wf0f2O2!xv$dg031C!t2$Kf1O3O4S53i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1M!%Z8+QO2f0i267__arith!sI$6i277liafas!sZ%7!w/+Q!w&/Q!v}&Q!vx&Q4t!uY,vQ!vd$Q4xQ!vZ$!v:'KO2S54g031bS55!s<'OO2S56O4Q4~O7Q50Q53!uE%!u9%!u0'!yO$!sS%7f0!t{%!tp%O5!z+,!y3%!ym%!yc/!}F$Q2l!{P'p-0!tK$!s%$4;Q4qg032IS58g0335S5!%qo$33^S5:Q1FQ3@O2S5;Q!s?$Q!s:&6O2S5<!s4'5O2S5=O3S5>O3S5?g034GS5@O2!v\'O3S5A!ze,353S5B!t7%5QS5CQ1Ff2O2S5Df1Q!s5%3O2S5EO4!w/'g035oS5F!w48!s=:!wb?g036SS5G!v%$!&M-%2S5HQ4|Q!w\+S5Ig0376S5JQ4w!x\C!ss&1!ss+KQ4|g037XS5L!w6$}Q1<O3S5M!t-&O8Q!t$'!u99g038;S5N!uUTQ54Q55!ta'!vk$O!uK+P!saBO!u{$K!ts'7!tsBQ!tn9g038_S5Q!sB7f5O6S5RQ5I!t+/!u]9!t}J!vr'S5SO7S5TO8O8O8!|f;i284__x!%`/$8i294__x!#8'$9i2:4__x3!s4$:i2;4__p!sP%;!|N01Mf!}+%S5UQ1Mf3!|w$S5V!#9L&!#8F%f!x|$W!sV$f3!#8a%f5!sY%!#8r1!{_%XQ5V!}i+!s+1128!s+$9!s+$:!s+$;!$55+!~T$N!#9X$!~f-!s8%!s2+!#9q%NO1f1f2f3O7!#5\&<1H!s1$<!#:T2L!#:T0LO!&>>&g039Cp+02!&IO+Q2|p+02OQ!&/t&p+01[O6!$O,'2KQ2!&'b-iO2S5YQ3@Q1Y!s`$O1O5g03:O!t:$!t#3P!t#0\!t#/L!t#04@O2S5Z!t#$X!s`$!t#&;[p+02M!t#3Q!t#0]!t#/!&Ki03gO2S5[!t#$!sq$Q!t#&<h!vw$!t#3R!t#0^!t#/N!v%1!&-e-mO1S5\O1O1S5]O1S5^O2S5_!tD$L!s}$!tD&>4S5`!zQ$G!s=&Q1F!t1,P!%Ca4f0O2O5i2=1z!{@$=p+01@!#B2%Q!tu$2L!tu/O!%DM6!sT'O2O5p!xq%!yL%W!w6&T!yL'!s5+!&K@%!|W&!#<M2!#8K$!|>$a!#<R'!#3}O!#=$G!%t]7!s8$23O1S5b!%tS%5c!s/%!s3%dO2Q55Q!#6H,eQ!#5693O6S5f!#53-P!#4;<!#43$!#3g0!ve$5df0O2S5gf1O2Q5W!~c4!~W'!|C$V!yU,!&4S11Q!uH%S5h!uB'iO1S5j!s2%kO2!si,!xg%!tn%6!#?e&!sC$UO1!~L$>P!x<&V!#F8'3\O2S5l!#Ajf54Q4|Q!#;w+0Q1:!#?$$m!#AbCMQ1KQ5lO2S5n!#Ab13!#4~+26!u6-!sT%o!zc%5o!s6$O2!u?%p-0!s%+Q!#Ai,Q58!#AF0?O2S5pQ!#As&?7S5q!s1&`!s-%@A!#>T'r!s\'!&5T$O2S5sO3Q!#Ax$tO3Q!#Ap$!t72<!s/'s!sP&uO3S5v!sS$S5w!sV-t!s:&x!s:'!s/+w!s|4q!s+$rQ5<O3Q!tK-!#C=&!s$,!}X,B!sZ$Df!xF+O4S5y!}cZ!|M:4O6S5z!s[<Rg03@_S5{!~vl5Hg03ACS5|Q54!y~+!tk96O6S5}O7!tm<!#C5X4|Q5H!tI'!t{BQ55!|102a!wt$!#C7+!u097O6S5!sH$!#C]G{!u>VOQ!va0!sSG!uk'S60!#D<j!#85+!&/B-!s%De!#8<+!#5~%6!s522!s,%3O2!u'+4O7S65!#EC>!#8-,9!#84$i2>4__p!#EG$>i2?4__p!#EG$?i2@4__p4!s4$@!#4251If2Q1If3!&_G-f!&_%%66f4!#]$+M!#ET%Q1Jf1Q!&^Z$f!%-g,ZQ66!sf'f2!&ll$!#E_&2O2S67Q1Mf2Q!ug$2!#E`?;!s+$>!s+$?!s+$@f0Q2eQ2`Q2^Q2]!&`M,[p+02Y!#9b$Ap+02NO8!#EW&A;!#T5%_de!#T|$A!#7a+!s`%W!#?;'!s5'!to&!#7]1Q!#Hx+!#7`4pQ5vO3S68!#5I1S69!#5B6!s1&CQ1Ff4O2S6:f3!#5W,6;!#Qa+!#QEYAjS6<!{}'HO3S6=!~E$!#NF&S6>!#NGX!#3SG!#@b'6?!}kE!#Pg'!v$$@!#P7K!#QhF!#5Y'!ubY5}!s@<~!#9{Q8O6S6A!u'A6@!#@<3T!y\%B!v4+!v81!#9&o55Q6=!vO'6>!#6oB6=Q4|Q!ti/8!#S,@!#4h3:i2B4__x!#4L$B!#F2%B0!~X$012?!}391JQ1bf0f1O2S6Cf!#RO'f2!s9%DQ1Jf1f4!}{$5XQ1If7Q1If8Q1If9Q1Mf6!&pG$6E!#4i$S6F!#5:&!~w%bf4f5O2S6GO2Q1JQ6Gf6!~q%MQ6G!#K;&!#SW6!#S]<B!#5/4f0Q2XQ2WQ2V!#v/'!#Lu%X!#h5'!s0$|!s0&fAfEfQp+02CO;!#Ei,A!u62!sX&V!sl+VO!v9$H!uF&H!t5&!s=$!uN&H!uN'+02H!#is%!#k$$VQ!&{x+!t$&!%:Z'2!%:Z'g03BMS6I!#6G%ZO!&ME$g03BoS6J!#8h$!sC13g03CRS6K!sZ2O2Q!s:+[!s:&Q3yQ!sl2\!sl&!#o5I!%0x%2!%0x$S6L!#o88g03CoS6Mg03DLS6Nf3O1g03DjS6OQ6OQ6N!tk$!v$'^!v$+^!w&%P!u9%1g03EHS6Q!#L_%`!#Mg%1Q12Q5iO1S6R!#>>$S!ug%MQ!sR4!&G{05hO1S6T!s[%U!#?'&VO2!ta'v!#U|&PO2S6WO1S6X!{F%YO2S6Z!#qP?!%3;&S6[!#qSG!%3>%S6\Q!#qV@!%3A5S6]!s}'yQ6Z!#qYO!%3DC2!%3D'!sR%S6^!#q\/S6_!#q_/6Z!#q_M1!z?0]!z?&S6`Q6I!tP,\!tP+\!tP%a!{%%!z~+!s7%3Q6K!s1&!{Y'!sh']!sh+]!#@-$!{h3!y}%!{aK!%3A%2!%3A$S6b!#ws9!{H'f3O1!zM,dO1Q6SO2S6c!zg2!s@$!z@$XO2S6dO2S6!$Z3@!%3x&S6f!y}H!%3{%S6g!y}B!%3~5S6h!y}-!$Z<P!%4%C2!%4%'2!%4%4S6i!yz1e!yzV6^!ys&jg03EeS6kg03FFS6lg03GNS6m!#_4%^g03HTS6np+02_g03IXS6oQ!#E~$1FQ1g!s/'!#cQ'!s5%o!s51v!s504!{I$`!s6+!v?+!sT&H!sE1!v%%!s6,!#fX$!s6-]!sV2|!t,2M!tL1Z!sU2Lp+02b!s6,Y!s61!#Y~'b!#Y~&6p!sQ'[!sQ+BQ1F!#W10!s$9g03J5S6q!s0$K<S6rg03L?S6sO4S6tO3S6ug03MCS6vg03NKS6w!&f&0!s%bPO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BQ4@Q3@Q!uOP!sa%CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO4S7RQ4;Q6lQ6vQ7BQ5^!t`&!sR%SO4S7T!sH%g03OSS7UQ4Eg03P[S7Vg03QMS7WQ7Sg03RUS7Xg03S]S7Yg03TeS7ZQ1KO1g03UmQ1Og03W5Q3\Q7Q!}P%Q2h!~'$7[Q7[O4S7\!t\01i!t\'!u'$]O4S7^!sH&!tW$Q7VQ7WQ7[Q7XQ!tC$X=S7_Q7]Q7Z!#>K&!s%'!#gD/7`O1O2!sL'!'B\$7aO2!s5$RO1S7bO2S7cO2S7dQ7dO4S7e!tI7dQ!uk$YEQ7YQ!tI92Q6TO1S7f!tL,!%2E$!t?$!s]3!#g,&!sU/h!sU+O2!#q5$7!s'$jQ7jO4S7k!vU03g!ym,!xX%lO1S7mO4S7n!u:-Hg03ZMS7oQ7mQ!wq&O4S7p!x_+[?S7qg03\GS7r!wO$!z}$sQ3L!#oa0SO1S7t!t}'uO3S7vQ!sY&!zk$w!sY0!&~c$O1S7xO3S7yO2S7z!u:-sQ2@Q3P!se$!{9${O4S7|!sH03L!sH'!{L$}O4S7~!uT/Q7oQ7}Q!sb$80Q4BQ6lO1O3S8!s'$2O3S83O3S84O3S85O3S86O3S87O3S88O3S89O3S8:O3S8;g03]MS8<!#8_&Q!#tU-bO1Q6pfAQ51!#6$31PQ1Qg03^WS8=Q1ig03_4S8>!&ss$8?!{f$8@!{v$8!#?J/1EQ1?Q3pO1S8Ag03_TS8B!tN&_!#<B$g03`TS8CQ!#:8$`Q!#:3ja!#:3@a!#:31a!#:31a!#:31a!#:31a!#:3@a!#:31c!#:31c!#:34c!#:3&8D!sQ'[!sQ+!#:3JQ6qO3Q6rQ6sO4S8EQ7BO2S8FQ4@O2O1Q3@O4g03aXQ3pf0O2S8GO!'Qu%g03b:S8Hf0O1Q8CQ8E!#5;$3!#?e+eQ!#?6+Q6tQ7RO4eQ6k!{9$uQ7TQ8:Q!yx/!#y0,!y`$!s0'f?g03c7S8IQ!#=N/1F!#Gb&!vT'f0O!#c,$=!#rJ%1!#wj5a!#rHI!#f}$O!#r5A!#W&$S8J!t]+f0!tU%1!s>$Kf0!tn&dO1O1!#Si/26!uD-8@O2g03cUS8L!s=0!uAH!#\uQ!$-3H!$3/'8M!$//k!#u}&S8NO7S8O!#Z|BS8P!vx$!#fv&!zE$QQ1Mf0!$-[$8R!#ZM$!$-@%!#uy%S8S!#Y3-S8T!wN/p+02\O2!wS/O3O6!#4?48AQ!#422Q8FQ5^!|-+Q!{z,Q!{u1S!{uBT!{u1\Q89!#6O&0!xo/=!#Ma&Q!#xm$g03d8S8UQ3\Q6p!$;F%!#=`%3O1Q1K!#M@0!#{K%2hO2S8!'M-$8WO!'JO&8C!t[$[O2S8XQ8XO3!tw4\!tw1^Q88!}n0!$/@,!}M$!s0'fBQ!}i&Y!}i5Y!}i;8JQ!|C%Y!|C=Y!|C/Q8L!s80!|>we!#hDF!#r5$5k!#q4+8Y!|F-!{RGZ!{R&5gQ1Jf0!ss$S8[O2Q!{63\!vA/p+02Z!{6^1iO2S8]!{9D]!{9B^!y@1eQ87!{9,8W!{2/g03e@S8^!x%-7`!{+,!{6E7bO2S8_!{6%`!{63dO2S8aQ8a!{66e!tt1kQ86!tt-`Q8=g03e^S8b!}0,!tw1g!twI!sd:h!sdHO!$;%&!wc%c!#J`%!u\0jO2S8dQ8d!u\6k!u\1nQ85!}l0!$8+,!}P$!s0'f@!}l'!sB,!}l+!#?J&!}l=[p!}l<!sv+!}l+!s8-!}l_65!|sPe!|s&!#9=&63O2S8f!|s6g!uH/f<!|p^3g!#9$Em!|mBn!xA1pQ84f4!y$1mO2!s1'!#LO%2!y26p!so1zQ8!$3G&5d!zh,O2!$6|+bO1!#50$!#|q'!#G/'!#Fa'O2S8h!sB$!#Fs'!$eL0E!|r&!#Ft$bO!%DN%!t:'!$oU,!sP'!#^y'!#^W-!$z'/!$CJ$Z!z4'2!s8'!t#$e!s8-!sq%f!s8/!sy$g!u/%iQ!$8[-!%SH+JQ20!tX$NQ!$&}@!'f9-!s$/S8jQ1f!~G&2Q5]!s;%kO2S8l!'ji,S8mQ2:O2S8n!#@|'!#>E%!%M;'!s5+!$G~&2fQ2jQ2m!sX,!#KG$!%H@%M!s5,!$ZL9o!tI%o!$Fy+!%EO1!sH'p!sd63!%B]030O!'_H3!#Kx'33!#Kx'qO2S8rQ1MQ8q!s9&s!sY/!}$$3!%80'!s5+!$%}&2DQ2LQ2TQ2[Q!'\r%gQ8kO2!wn$f!s1$S8t!'Cr/4S8u!#3i+!#3l6!$82D!$37Tg03f;S8vQ1FQ!$%t$!$%z'!$1z%fO2S8wO3S8x!s9&!u4%yO3S8zQ!sa%8wQ8yO3O3!$#i0!#?y?!s`%5H!s|&2@O2S8{!si%8z!#|Q'S8|!#IO+!$5hU!to&!u3'7uO2O3S8}!t5$!tQ13LO2S8~!$7o'!u6P7xO2S90!u6&!tC'8~O3S91!#BM&92!$Vs$!#~lD!wB$FQ1Z!~?&1bQ1bf0!}_%!wH$93Q8tO2!$3e%Q20f!'fN$S94Q9!zF$S95!sg/f1!x<%96!u|$S97Q20f2!um$!sj+2!u?$Q20Q96!v/%98O2S99!#~<,!#~&'f!'Be-!#3-%f2O3S9:!#<J/!tS,g!tI&;Q3l!tB'!sj,!vb%<!sP&!tL%=O2S9>O2S9?eQ9?ei2C3CfZ!vD$Ci2D3CP0!s3$Di2E3CI!s3%Ei2F2CS!s2$Fi2G3CZP!s3$GS9@i2H4Hws'!s7$Hi2I5Blast!s5$Ii2J7Rhold6!$'&$Ji2K5!s7$!s5$Ki2L5Rbit!'8x$Li2M5CTOT!tE%Mi2N6Cflush!s6$Ni2O3CW!$'n$Oi2P5H!sa+Pi2Q3Csp!s3$Qi2R3Hmo!s3$Ri2S4Rlf!sz%Si2T4Rpt!s4%Ti2U4Rhv!s4%Ui2V4Rnx!s4%Vi2W3Rpl!s3$Wi2X3Rn!tV%Xi2Y4Rou!uZ%Yi2Z5Hmode!s5$Zp+02XfMfafUfifef]fYf<p+02Op+0!sE%Jp!$v4&HfEfDfCf;f:p+02Np!$o1&Lp+02Kp+02@OH!xa,!#>&%sO2S9A!xl$!s<-wO2S9B!z@0Q9B!zA,A!sA&!#?Q5z!#>`0|Q82!#Dl-!yY%!{v%CQ3P!#qc,!s0+p+01d!#Dz&!sE,!#Dz'!#?#&!#Dz<!sH$b!#Dz7!sv,PQ1QQ8=Q1iQ8>Q3!&T-$2S9D!#E:%!sP+9D!$</;!$<+2;!$<+$9E!$<+29F!$<+2!s+$!$;p%f3!s<05E!$<3/9G!s5/O4f1Q5D!$<F`!#5|&KQ5OO3Q5|!$:X&qO2S9!$EP'9I!$9eCP!$:{f!$=b'9J!$:~ZR!$;@W!tk@9H!$8e/S9K!$:S$S9L!tt,TO8S9M!$8}R!s+$!$8oC!#FK%f1f0O2S9Nf2O3Q5W!$8X%6!$8]-Mf5!$8X$9O!#OV&!#^7&4O2S9PQ1Mf4!#BC%S9Q!$8AQ!$8;Jb!}~+bO1fWf[f_p+02MO:!#LoY!#LN$sO2S9RQ2!#h+%P!#Lz>{!#LzA|!#4O0~Q81!#4O-9=Q3P!#~Q,!s0+p+01e!#4D&|!#4D4|!#4DC|!#4D<!sv+!#4+'|!#4+E!#428!$Wc'!$YE$NO2S9SO3!$IW,=O3S9T!$YI99SQ9E!$X@5!#4n7!#4t05!s65CQ1Ff5O2S9UO4S9VO4!sL+!s+%6:f5!#5B-W!s51X!#5E$!s}02Q5EO4S9YO4S9Z!#5]_!$Jx+GQ1FQ2=O2S9[O3S9\!$T_/S9]!#5>`!#6\$RO2S9^!t$2_!t$`!#7o'9[!#7o$!#7d,`!#7Be9[!su+a!suC!#7d\!$KJ;6A!$KdQ9O6S9bQ!#7R+c!#7R/!s$,!#7SQBi2[4__x!sF%[!#7gH!#7m,1bf0!$W%$KO3S9d!s=%f3!s6&e!#8<+3f6O2f5O3S9f!#7i%7O2S9!+5k$K!|\%hQ1If:Q1If;Q1If<Q1Mf8!$Fu%!#81$i!#8P+6O2S9j!$JM$!#8P$!#8M=!$ItH[!#8eA!#8R&!#8o,!#^M&!#8y-!#5i&f2f6!#8}->!#8}X9R!#Eo$!#8rB}!#8rA~!#8r/!$%J+!#70'!xI&!#UbT!$Q>B!~y1k!|^Z6?Q5zO7S9l!sg+60!$_qP!{/-!v_$6C!zh&mQ1IQ6Df3O2S9n!{,&2f3O3S9o!yV@!$qL&|!y23O2!yG/!y&-OO5!#;q/!#c8/}!#c8+{!#c3680O4eg03f^S9p!x9%O2O6!s$9g03g?S9q!sg/!$/I%RQ8;O3O4S9reQ9rg03hFS9s!sx$!t?'_Q8EO3!sX&80!sa'!$05'!$0`&!$13'!$2Z&Q!$3/+!$3b&!$5U+!$7%'!$7T&!$8q&Q7R!$0u+!s$/S9tO3S9u!s4'vO3S9wf0O4Q!uR+_Q8EQ9wO4S9xeQ9xg03iTS9y!v|$!$S/&aQ47O2S9zQ!+TI$I!sD2!'j'%i!'j[$9{O2S9|Q1kO3S9}!sU<n!sU&~O2S:0!'hq$:1!sU<r!sU%:2O2S:3!sU&4!sU54?O2S:5!'gj$:6!sv<z!sv&7O2S:8!$G%/!#F7/!$G%$S:9Q2qO2S::O2S:;O2S:<O2S:=!$VX$XQ9yQ9}Q:=p+02WQ9yQ:1Q:<p+02V!s4$4Q:;p+02U!s4$6Q::p+02T!s4$9Q2qf:Q1_O4!s$,!u0,9zQ1aQ!$3w'a!$3wkbO!$3w?!sE,!}H,!se&^!s62]!sV2|!t,2!$3w6!sU-!$&1&!s6'Y!s61!$3w'dO!#f}$!sN'!#9='!$3tKS:>!$3w0:?Q7s!$M&29|!w8&:?Q7B!sD3:0!sD-wO2O1S:@!sG03Q!s725!sX,6wQ7DO1S:A!s~48!sL+g03i!$<7&2S:!tQ'2qO!$My,S:CeQ:Ceg03k7S:DQ:?!y6%4;g03l?S:E!#ge$l_S:FO2S:Gg03mgS:HQ1FQ:FQ1QQ7sO4Q4;Q:GQ!s=,iQ7B!s=6nQ7w!s=6r!s=9tQ:A!s=6zQ:!t&$BQ:G!wx1S:IO3S:JeQ:JQ9y!#@B'Q1gO2S:KQ1MQ1g!#pSD!s%~2Q!$u5$!#qT1:LO1S:MO1!s$_S:NO1S:OO2S:PO2S:Q!ux$!u{+!&}u&2S:R!v%$!~O'!sY%SO2S:T!sY1o!sY,U!sY$o!sY0VO2S:!+Wq$IQ2g!sH$!#3-&7bO2S:XO2S:Y!s{04!#}U&O2S:ZQ1M!s8,Q1NQ!v%%[O2S:\O2S:]!sc0!#3n&O2S:^Q1M!#4#+!t`%_O2S:`!u;1!$W_+S:a!tr$!#wv'!t6%!tx$c!s[1!#x7+S:d!s[$}!s[1eO2S:f!uP1^!s[-g!#t{+!uP&12Q:N!wo%hO2S:iO2S:j!sh1]!sh-k!#v9+!sh$!uW$lO2S:m!tz1|!s[-n!tz$|!tz1oO2S:p!vg1!+_#+:q!vg$M!vg0rO2S:s!tk1Z!t6-t!tk$Z!t61uO2S:v!tk1Lp!#{I&S:wQ!#y5'e!uH+xO2S:y!s[1Y!s[-z!s[$!s8'!$Nc%!%5m%:{O2S:|O2S:}!uU1!#8@&e!#8@%S:~O2S;0Q1MQ:~!z#$MO1S;1O2S;2O2S;3!tQ1!#}Q+S;4Q!${O'e!#xP%S;5O2S;6!#=l$;7O2S;8O2S;9O2S;:O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@O2S;AO2S;BO2S;CO2S;DO2S;EO2Q9yQ:KQ:P!#J=/!$8Rk!#vEF!s+$!#xU%jO2Q8wO3Q8y!#xG%!$Dy+fO7S;F!#J3'!#UVE8x!sc&!%<VHS;G!%<Y/8lf0!#uc$S;H!wn&96!#tc5;S;If0Q2:!#t`'p+02T!%;x&!#Iw&!#^H+!w&p5f!$yaXO!${,223O1O3S;J!w9+zO7O7S;K!w;I8x!%0v+!~4$;L!wFP!#W8$S;M!#W2,If!#H1$Mf0Q25O2f!#?0$;NQ1MQ96!t6$!wV5!#U1$S;Of0Q29Q8m!w_24!#TQ/4!{k$TQ;E!s/$RQ:S!{t~!{t;!%8=%!%';';P!{Y&Q!#SO+!%D_IS;R!{/-M!$Ix&;S!{2%T!%De7S;Uf0Q!%Np,p+02R!{&~!{&f!#aw%!$,/&2GO2O3Q4|Q!{&5V!#3?I!{|$!zw+S;W!zzQX!zz7Q20f0!tl$!{&0Y!$N:$!|9%Z!{+=[f0Q2JQ2E!wa2!{+7WQ;D!s/$UQ:V!#l3%;RQ!xJ%C!#B/'p+02S!xJ~!xJo8{O3S;\!xE0S;]!xH+^!xH+!wsS_!ws>!+z|&S;`!wv'aQ!wl?bf0Q2BQ2;!w'2!wl7YQ;CQ9yQ2gQ:X!#3rx5!#3E$!#3BUc!#3B+8Q!%Pt;S;df0Q2i!#HP'p+02N!yi:!yfs!}yC!$Pf'2h!$Pf'!v&-!~`F!$6?%b!se,!v\Je!yg0Jf0!$n}%!~J%7b!#>}8ff0Q2g!vj?!yP&]Q;B!s/$ZQ:\fh!#v]>!%@C4!s+5Ef4!#t`,;g!s51hf4!#v&74Q6:O4S;i!sU/O4S;j!#uF34Q5DO4S;kO4S;l!x`C!#sVhG!s+$\O2S;m!$+R29O2S;n!#3L'o!#sle;!$`+';p!#sJZ}!#sdW!tk@;n!$+00;q!%?]1!{lL:[!$Z;+;rO8O8S;s!#t5V!#6|-!s+$!#t#9!%KG&Q20f4f1O2f3O3Q!#s>$!%>B-!$+^+Mf4!#Oz$;t!|m%S;u!s/'v!#rwK!#rq3QQ2OQ2N!#Q/%eO!+is,!#N]$!'-7'2eO1f9fffnp+02Q!%=m0!}r&`Q;A!s/$^Q:_!#=22Z!#VY'p+02P!#=2@1!$%y=;Q68!$%93!~h2!}T'!s6'9Xf2!s1'V!$6~/;wO4O4!}n~!}n-K!%v,,mO1S;xO2S;y!}v01!,Gx$2S;!$H]&!}xgy!{E+{!suC!#~fu!#A=H;z!#FY1S;|Q6AO7S;}!u|-;WO8S;~!#~hZ!s+$!#~`0!#~W<f!#~P%<!&R$+f2f5O2f4O3Q9jQ9P!%H{%!#B7&4f7O2S<1!#G-$:!}s'5!#G'$<!#}rD!}s=!#}l/f0Q2Y!#}c+e!#}c4g!#}c'e!,%D,f9fZf^fb!}:%<!}{6cQ;@!s/$aQ:bf`!#<oO;kf1Q;jO!$@M`!{p&lO2S<3!#|c0<4!}>gOQ!}''!|s+S<5!t$C!|IE!#;C~!#;C2z!#;C0<6!#;C1!#:f$!#:c~!#:c-1f4!#:c%!#:+ZS<7!$,z4!{=C!{4%!{2%!#:/6fQ;?!s/$dQ:ef\!#D{U!#Cm,!s<-6:!#DG-!#E&/<8O4f1Q9Y!#9Kf!$HqD!#7T\!zSY!$6y'<9!z%0S<:!z+~1FQ!#7%01!#7%%5XQ6FQ!#AJ&!#6OQ!$FvE!#6H5!zX+!z;$b!z;=jQ;>!s/$gQ:i!#AD&cQ;df0!#o1+!sx$!$e-,eO!$j4$!sD+fI!#Q%~!#Q%,5S!#GaWh!#POR<;!#PO/Mf0!$gD'Mf1!sw$!#PO5<<!&1e+!v9'!vE0H!#P\7mQ;=!s/$kQ:l!wJ6!w:'!&>F$!s5+fJ!w;~!w;/!%/i/8M!vaK=!va/8RO2Q5U!vS7>f!&5:0!vS&!u];!vS&pQ;<!s/$nQ:o!vS&!}>+!$KW;pO3Q5u!#HgB!#6Z63!s65EO4O4S<?!#Hy/<@!#T+33!#T+$<AO4S<B!#6oC!$I^C!#79E!$GO,PO8S<C!#5LP!vh,1!$Di+2!$Di&<DQ<0Q9PQ5X!#4{F!$^M'e!#4[0|!xO'5f9f^O6!{28!#N+H!$Pv$MO2S<E!#N7?!$NkD!wEh`!#;Xd!$JT,!#A\+!#JhgB!$JJ?9dQ9eQ9f!#JT,!$I\'Mf7!$[%$<F!#UI+5!#UI$<G!#JTj!#;15!#J]H!yh1!#;='=!#3D5sQ;;!s/$qQ:r!#U[2S!$%M'p+02Q!#U[C!&1;+!$eC'<H!#UBA!$VH,!s63D!$<x%!#7VYz!#R?`!#LF%SO2S<I!#RJ2<J!t'X!#g+%PO2S<KQ55Q<I!sx+LQ5R!#J42W!$JEOB!#R~4!&&f$!#m]&f1O2S<M!,gs%IQ1JQ2P!#]g%!{,%!#mh5!&%r/f0Q2RQ2N!#\g+!y815!yy6vQ;:!s/$tQ:ufl!#IMI!#et~!#et-OQ;m!#Pl%!#e^'<N!wI,!#b8iQ!#MG$!#`P'!$/t'!#`P6!#`m&f9fffjp!#`P;yQ;9!s/$wQ:x!#Af4!$31$!'eN&!s5,p+02_!~'7Q<=Q!#?l,!sW+!scB!t\&}Q;8!s/$zQ:|f?!#Bd|Y!#FyW{!#FySO!#C>/[!#Fr'{!#Fr8P!vW%!%6<'!vW&Y!vW-]!vW7;3Q;7!s/$0Q;2!x55!$73'gO!$73%<Q!$HU$<Qf@!#Fy~!#Fy-N!w;W;1O2S<R!w>RS!#K935!#K9,;1!wE9T!zv+<Q!v:8!w4&6Q2q!s/$4Q;5!|C6!}=+63O2!s5,f?!w0~!w0/64!w0-64!vSKU!zk0f!vL'63!vL9V!~D,[!zk-!ud;O4!$R}1!s$9!$>B-g03nGS<W!$S=%b!$S=k!%^H,!$S=6!%^w,}!s61!$D}+!s6&]!sV2|!t,2!$S=6!sU-!$Bh'!s6&Y!s61:~!s?'!#8;'!%_|Y<XQ7@O2S<Y!xE$Q<YQ:!%=`+!$BR&<WQ<XQ7AO2S<Z!sO&Z!sO>CO2S<!#5+$Q<[!sO>DO2S<\!sO&\!$#l$!sO8EO2S<]!sO&]!#wO$!sO8FO2S<^!sO&^!tI>GO2S<_!sO&_!sx>HO2S<`!sO&`!sO>IO2S<a!sO&a!#X`$!sO8JO2S<b!sO&b!%Aq-!sO2KO2S<c!sO&c!tI>LO2S<d!sO&d!ul>MO2S<e!sO&e!sx>NO2S<!~J%Q<f!tr>OO2S<g!sO&g!#;S$!sO8PO2S<h!sO&hQ;1!sO;lO2S<i!sO&i!%Bu'!$Xp/!s$9S<jeQ<jeg03oKS<kQ<XQ4;Q:EQ42Q1!y1$lQ:H!s4%Q7@Q:OO4S<mQ4;Q!s@0A!s@&n!s@4C!s@&o!s@4DQ7bO4S<p!s@4EQ:[O4S<q!s@4F!st&r!s@4G!sZ&s!s@4H!s@&t!s@4IQ:hO4S<u!s@4JQ1!t6$v!s@4K!st&w!s@4L!tj&x!s@4M!sZ&y!s@4N!t6&z!s@4OQ:{O4S<{!s@4PQ;1O4S<|!s@4lQ63O4S<}Q4BQ<lO1S<~!#57DS=0O2S=1eQ=1Q9yQ1!%f]+Q6rQ35f!sF$!z;$MQ=2Q1f!yR$=3i2\1xpB112\!sY$!s_2!&\a$!sd%4!sd&4Q1NQ61O1S=5!sl%6!sg%S=7!sj76!se%8!se&8!{m&S=9!s]':!$Qo$=;O!u{$!#?+$!#>D2!#R%%!#>I+!#P@U!%6T%!#vQ'=<!sVD4|Q8w!#BQ&!&b%=!uh'1KO2S==Q1!-+d$!w-$!&b90Q=3eQ=3!%@Z$\Q9yQ=7Q=;!upd!uCI!#Dy$!x$$!uKG!u@+!xZ%!u@36eQ=6!u@/:!#d_&!u@~!u@&!#G0+!u8I!z5%!u839eQ=9!u8'!#Bt&S=>!{02g040TS=?!#B^%d!#B^k!#@p+!#B^7!#AG,}!s61!#pR+!s6&]!sV2|!t,2!#B^6!sU-!#R='!s6&Y!s61<Q!s?'!#S`+!#B^X=@!#4?$3S=A!~r&A!|7&!#478=?Q=@!#4:,3S=B!s_&B!zV&!s_@6!sZ%C!sZ&C!xx&!sZ&!#<S&S=DeQ=Deg041YS=E!xX&c!xXld!xXAd!xX2d!xX2d!xX2d!xX2d!xXAd!xX2f!xX2!s6,!#S$'f!#S$&=!uu+[!sQ+!xjZGQ!#;8135Q1fO4!s=4!,~%%=5!sB66Q;1O4Q!#;`&S=HO2S=IeQ=IQ9yg042bS=J!$~T%cQ=@Q:Hg043jS=KQ3yQ7r!&8&%!$q4';x!$nu%=LO3S=MQ4EO4S=NO4S=OQ1IQ!su3Q!sp&y!sP&PO4S=Q!sP?v!sP&RO4S=S!szBHO4S=TO4S=U!#;b%VO2S=W!$ej$!{D%5YO2S=XQ!%W:%!zO'=L!%z_%S=Y!#S]a!$\L,!#<EE!$Yf11iO2!&my+!#S~H=Z!tz&;T!u[&20f!''u$!#T#7=[f!$]+3!$e0s!$[dJ!uv2=LO2!$hu%M!u|P!#co$S=\!u',;YQ!%^p&!xM+!v,5!s+$>S=]f!$[Y6!$c_4!#5~'!%Jn$=@!&3t$=^!%uw$=_O!%X1&=^!tF,O2eg0450S=`Q=@Q=MO2eQ3yp-0g0465S=a!{-&=NO3S=bg046RS=c!{R-g047VS=d!sO0eO4Q!sy&eO2!%w`,101eQ=OeQ9yQ=QQ=W!{i,3!{M$fQ1JQ9<!{[&g!{[~!{[>8~O3S=h!#E0'i!{YKj!{Y83LO2S=kO2S=l!{_7mf!$`A3U!{_1S=n!{bf^!{bR!%gw&!';e+=o!{]Qp!{]-a!{]+!%_H$!xO$q!{`=rf!$_M6UO4S=s!{cEwO2S=t!wA&u!{c,t!tL,O2S=ve!zf&7y!{a+Q!{\,PO3S=wQ!{W0Q!{R,!sE$x!{R,x!{R6Q!{R%SQ=V!{R,9=O2S=!s4$9;!v%&z!{Rc!$v0O!%m,'!{AK{!x6'!$uw'8!#7m8|f!$uw3V!#7ms!$tWJ}!#7Z]}!z{-N!wq$7!#7SA~f!$t46V!#7SFsO2S>0!zn%>!%pd'Q>0!%i+%!#7S$!zk'v!zk7RO3S>2!zk<!sE$3!zk+>3!zk6S!zk%U!#lw%1IQ=fQ=gO2S>!u+'3L!%p8$>5Q!'Sy%483S>6!tC+4!&'N%4HO3S>7O2!#l~x;P!s@<]Q5fO!&vvE=iQ=o!{hL>8!#m^'Q;S!s+$`f!#a;'=lQ=q!{w8>9!#4w$!#8,=Q9yQ>5Q>!'V6g8~!~>$0!{Z&!#SU;>5!#SE0S>:g0493S>;!x:+!+p=$!#9s~!#9s8=hQ<KO3S><!}v]>=!#9s4Q=kQ2P!#BSB>>Q!#9Y0!uu%g04:Bg04:mS>?!#LC'3@!}c%!&9_&2PO2S>@g04;GS>A!#LU%>?Q8>Q1Jg04;l!sb+!sZ'!&;e$!&:S+3@Q2P!&;{&!sv$BO<!y+a4{Q55Q<K!y+D@!y+'!#4d%7S>CQ1=!~\'lg04<NS>DQ1<f0O2S>E!#T9$>EQ20Q3lQ8?O2S>FO2O2S>Gp+01if1g04=8!sj+Q!se%1O2S>HO2S>I!sh$HQ>FO2S>J!|a%!s<+!s~%2P!#U2%>Kg04=_Q>IQ>J!sL31F!%zX%\Q2PO1S>LO2S>MO2g04>HS>NQ>IO1Q>A!w8$FQ1M!sY/!s4$!wv$NQ1M!%nQ$O1i2]1y!sH$]!sN&>HQ>H!wg&>HO2Q>FQ>Mg04>f!s~'!s%-20!t20!s18!sJ$Q1F!s{%g04?L!s7%g04?oQ9NO4O2i2^1m!sW$^i2_1n!s1$_!}\$l!t\&3lO2Q8?Q>Lg04@S!z=&!s%%8>!zC$!tN842!sg&8>f0O!&oE&\!zI&>BO<OBO<O6f0O4S>OQ!wK$A8S>P!-ox1>QQ2]!#:}&!s7$R!s4'dO!$a,/S>SQ>P!-iU,!sT$!#G`&!-{L,!sh,8!sh3Ug04AiS>VQ1QQ24O2S>W!#f,&QO2S>X!sa'!#ih%1KQ25!sl3Y!tB'!sY$Z!~J%BQS>[!s}%f1O3pB0000i2`2Ha!v:$`S>\Q!sS$!t1'!s~/!sF$]Q!tg%3\O2S>^Q!t\+3\O2Q5n!tT1_!st&!tD%3\!tD,!t>'`!t>05lO2S>a!tA1b!tA&2yO2S>c!tA,2y!uw,z!uw3d!tI02y!tI5e!ua1z!ua3f!tF&4]!&:X+!tJ+!s;%1O!~O$g!wf'!$UD+32O1O!%f/1!t`0!sL%3O1!tg3!td0!sx/!'MF$>!$SK0`!v;'bO2S>i!v;-b!v;,c!v;3j!v;1b!v;5k!v;1c!v;3lQ!'RU&36O!%U?%!u%&!s;'O2Q>a!sg'!&=k&8!sS&S>m!v;3!u>$1UO2S>n!u>,1U!u>+1!'a:1S>o!u>01U!u>5p!vm1V!u>3q!tF'OO2S>rQ>XQ57!vV'l!t>3s!t>1O!t>5t!vV1l!t>3u!vV$j!~~0vQ:R!~p-I!tD3w!sZ$!&8#'iO2S>xQ:U!uK'i!wB+2A!sb3!#vk$!#@m5!'QXZ!#=%?=hQ!&?WL!'ms$><!#p5'S>z!#F^B!$9CB!tLS;\!tL-{!$CBH!#9t&IQ!#UT$!#LQ&|!&>9$Mf1Q20Q>|!#=u,!%MG$Jf1!$Ue$Mf2Q94!#ak79f0!#?1%FO2S>~!xf+fD!#H/&i2a7__sat9!'ht$ai2b!s7&!'JT$bi2c!s7&9!s7$ci2d8!s7$10!#AA$di2e!s8'!&$d$ei2f!s8'!&Ql$fi2g!s8'!tI%gi2h!s8'!v7%hi2i!s8'!$IE$ii2j!s8'!#EB$ji2k!s8'!u$%ki2l!s8'!u%%li2m!s8'!u&%mi2n!s8&1!u&%ni2o!s8'!u&%oi2p!s8'!u&%pi2q!s8'!u&%qi2r!s8'!u&%ri2s!s8'!u&%si2t3Hx!t5%tO2i2u2Hx!x\$u!#>s$O8!$:P&=vQ1IQ!#P9&Q!#P4,1aQ=uO1g04C5Q1bQ7x!%u'%S?0!#PK%!#RP%!#R,/7yO4!#RX4TO3S?1!#RX;!sE$2!#RX'?2!#RX5Ue!$<u,g04CUS?3!su/!$0V$!sx$O2S?4Q=NQ4;Q?4Q=P!s/'R!s/'TQ4BQ?4O1O3S?5O3S?6O3O3S?7O4S?8eQ?8g04D^S?9p,2fxQ32g04EjS?:!'&x&lO1S?;O1S?<Q4;Q3yQ4E!s/=H!s/-BQ3y!tH%=!#qo&S?>Q4;Q1?Q:F!w;$G1S??Q7QO1S?@!sA-Q??Q7SO1S?A!s<3]O1S?B!s<3mO1S?C!s<3{O1S?D!s<3}O1S?EQ4B!s<'O1S?F!#sg-S?GQ:IQ=0Q?7p+02eQ!#tZ%!#wQ]!#uc,!#wQ6!#v:,}!s61!#wQ$!s6-]!sV2|!t,2!#wQ6!sU-Lp+02hO!#wQ0!s6,!#wQ'hO!%lz5!sN$!#wNJS?HQ6q!#wO$Q3v!'>K%dQ3xg04H6S?IQ7ZQ3~O1S?JQ4;Q:FQ6w!#QJ$!s4,!'h1%1S?K!s<&7s!sE-?O1S?L!s7-@O1S?M!s7-MO1S?N!s7-NO1S?O!s7-OO1S?P!t+'B!s@,6xO1S?Q!s@']!s/&:A!s8'{!s/'w!s/'}!s/'i!s/'c!sv,71!uQ+!sX+6wQ73!s=+:!tL-7!v#076!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!xh%:!xhJR!s,%S!sJ=Q4;g04I?S?Tg04JEQ!'/u$3@Q7jO4Q4BQ?!'W,$?UQ?;Q!#}G$!$>c'!$>R'!$>A'!$>0'!$=w'!$=f'!$=U'!$=D'!$=3'!$<z'!$<i'!$<X'!$<G'!$<6'!$;}'!$;l'<}!s/&!$#c-:hO!$#c;!sB86!s=9?!s=9@!s=9M!s=9N!s=9O!s=9P!s=86x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!w6972!s=93!s=94!s=9!xV97!x:977!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9!zB&!$CxF!s$cS?VQ4;Q=KQ=M!s/&7y!s/'v!s8-BQ=K!~x%WO3S?X!sc%YQ4!#AR&=KO2S?ZQ!$-~$!se%7yO!#3[$ZO1S?[O3S?\Q?W!s[&!s%&FQ1FO2S?]Q42O2S?^Q:!s6$_Q:HQ!s4$!s/$]Q42Q:H!sV%!'<e$O4!&:e$7}!vc%!sYD2@!sY+{!sYHBQ3gO4!#o;$7m!sYJ1i!sY+]!sYJ5^!sY+S!sYJ4@!sY+Q!w+&_!#8u+S?`!s,%aO9S?bQ9wQ51Q:Eg04KKS?cQ3o!&5t$2S?d!t/$!s9+Q!sU$O4S?eO2Q1EQ?dg04LTS?fQ32Q?:Q?<Q4HQ?>Q?Gg04MUS?gQ3v!#CD%43Q1FQ?HO2Q?7O5Q!&7,&8Q?eO3dQ5!#bL$=Q1aQ3vO1S?hO2S?i!/iY$f1f0OL!'X9+1Ig04NaS?j!$<v%f!$<vk!$@b+!#DK7!$A9,}!s61!#DK$!s6-]!sV2|!t,2!#DK6!sU-Lp+02i!s6,Y!s61!#DK'i!#[Y&?k!sQ'[!sQ+!$<vX?lg04OfS?mQ?bO1S?nf0!'Y/%!/#[%Q!/#V$4PjS?og04R2Q:Ig04S:O2S?pQ?nO2O2Q4EO3S?q!&1k%1]!'kg%?r!&9Y%h!s5%sO!'ZT%i2v1rpB112v!xR%T=S?t!#N3%eQ?lQ?bO4!']t4!,_S%2!,_S$S?u!']t'!&4-&!uI$UAS?v!uI&wO2O1g04VCS?xQ?l!se$g04WJS?y!sJ&z!+Ve'!#W0$i2w1RpB012w!+XQ-1IQ!zG+g!zGlh!zGAh!zG2h!zG2h!zG2h!zG2h!zGAh!zG2j!zG2j!zG5j!zG+{!sQ'[!sQ+!zGZ|Q!z:0!ya+!yX+i!'a'3v!wV$!yK'fQ?|!yK:g!yK&f!+]30!yH+|Q!y;%Q?xQ?!#O@$Q!y%4!x|%!'e[Ii!t@&h!ze&}!'e[4~O2S?~!'dY%h!'dY&@0!'dYG!,N<$3S@1Q!'dY@k!}-$@!'d\2@!&<P&!#VH%HO3S@!t<$!'d_F!,Sf$!'d_>!,UN'!sR-!'d_'@5!#i@%!tN,EO3S@6!'db'S@7O!$cb,!wA$!+^B1!}C1i!}Clj!}CAj!}C2j!}C2j!}C2j!}C2j!}CAj!}C2l!}C2l!}C5l!#V16l!}@OS@8!}C1@9!}C=@!}:?hQ@9!}:/!{^-!|{'@9!|{-@9!s\%!|{4!xK0j!xKlk!xKAk!xK2k!xK2k!xK2k!xK2k!xKAk!xK2m!xK2m!xK5m!#6h&@:!sQ'[!sQ+!#6hX@;Q?nf1!xK5!#3:'l!#3:$<!xW>iQ@;!#6k9!,h+%2!,h+$S@=!#5Q,!xq&;!xq/;!sS%!xq2!#6fIm!t;&l!t;&>!t;-!#6['l!#6['?!#6[F!#z`$O3S@@!#6[Ao!vG%A!#6[2BQ1IQ!#6MLo!#6MC!,X#'!sR-!#6M+C!#6M%!#63@S@Df0!|c,l!|clm!|cAm!|c2m!|c2m!|c2m!|c2m!|cAm!|c2o!|c2o!|c5o!|c+E!sQ'[!sQ+!|cZFQ?nf3!|c51]f6!y<%GQ!y?2!|`1l!w^&m!w^ln!w^An!w^2n!w^2n!w^2n!w^2n!w^An!w^130!w^1!s6-!$%%'0!#:h5!sN%!#:hLH!w^2I!#4T-!~}-4!#4:&I!#4:-I!wP%!#4:2!xB57!xB%J!~g%3!%CJ$@K!xN>m!xN&n!xNlo!xNAo!xN2o!xN2o!xN2o!xN2o!xNAo!xN21!xN21!xN51!}-+L!sQ'[!sQ+!}-ZM!#9|9!,mw%2!,mw$S@N!xh+!&\d&@M!xh/M!sS%!xh0!#9zH31!t9%3!#I0$S@O!#9z530!#9z'P!#9zG4!#9z&Q!#9z@3!/R3$@R!#9z2S!#9zO!$5J$!#9z>3!,_3'!sR-!#9z+T!#9zIUf0!|Z39!u8%V!uG&2!#ON@30!|W%31!|Wk32!|W@!sE-!uu%2!|W1!s6/]!sV2|!t,2!|W6!sU/L!xh&!s6'Y!s61!|W+4!|W+W!sQ'[!sQ+!#6&LX!|Z2Y!#6&/!{,,!&eX&@Y!|@/!#7l$!|@2!wo/1!wo&2!wol3!woA3!wo23!wo23!wo23!wo23!woA3!wo25!wo25!wo55!wo+Z!sQ'[!sQ+!#5HY[!#5H83!,o|%3!,o|$S@\!x-+9!x-'[!x-/!#6y$!x-/!#5FI5!t7&4!t7&]!#5F64!#5F'^!#5FG8!#5F&_!#5FA!#<h%`!#5F2a!#5FP7!#5FC!,b9'!sR-!#5F+b!#5FIcf0!{x,3!{x&4!{xl5!{xA5!{x25!{x25!{x25!{x25!{xA5!{x27!{x27!{x57!{x+d!sQ'[!sQ+!{xZe!#4f/!zM,<Q!&xp,35!w;l6!w;A6!w;26!w;26!w;26!w;26!w;A6!w;28!w;2!s6,>m!s?'[!s?+!w%Zf!#3@-fp!{&$!#3@/!#3'2!,qc%3!,qc$S@g!w\+!#rW$~O1S@h!#33%5Q41!~l&!'fQ$!'|U&39!'|U6Q!'|P$!yj+9!yj+iO!'|bD!'|W$!s|0!'rc&!sp$!'uBJ!'u7$Q8=Q!'t<6!sq%!'t<Z!sd%!'t<K!'t1&!wV+S@j!$Z<'!{}&!wG2!{}+6!{}l7!{}A7!{}27!{}27!{}27!{}27!{}A7!{}29!{}2!s6,@i!s?'[!s?+!{}ZkQ?J!{}+kp!{1$?U!{}>7!{}&6!{}&l!w\+>Q!{u+6!{u<:!{uG:!{u+m!{ub:!{um:!{u`:!{ua!#=B$ef0O1Q@jg04XMS@nQ16!s8$16f1O!'5z'6f2O1f1!#it$EQ1FQ>Df3f2O2!s/%!#@5%o!#o%+!sI%!'h^$!s/$0!tI$!ss%3O1!sA$!tR&S@pQ@o!sB&4O1!0k\$!sB%g04Xk!$%8%3f0n20!uO'1!uP$000i2x2b!#?D$xi2y2b!,=t$!$h/$_S@qQ!uM4@ppB112!%NZ$y!s+$_S@rf0Q1!0dP$<Q3~!'7]$@sQ@h!$g2&~O!'xe&>DQ1<Q@s!uU$!s1$hO2O3d!$lS%<S@t!#O3&!su,Q1`!#u<&dO3Q@hO3S@uQ8IQ1=Q@hQ1=!|'59!|'&8!|'&v!|'+@f0!|&&8!|&<<!|&G<!|&+w!|&b<!|&m<!|&`<!|&VS@x!|,-i2z1b!yY$zf1Q@sf0O6!wd58!wd&7!wd&y!wd+?Q@s!we&7!we<;!weG;!we+z!web;!wem;!we`;!#4i`Q!,AU$@x!}K$!wZ3!-&$%3!-&$$S@{!wZ+A!wZ,9!wZ+f0O2S@|!#5n,012=f0!|Y7!u@&!+mD$!|J+!+nm$Q1O!u37!sY&K!zW,g04YOS@}!uk&dO1S@~!sa>M!sd3ZdSA0!+if%!s=-\9SA1!y3%f!su6SA2g04]OSA3!uH-!u<-!sq'fWfVO5!{T+!#3x-!v^,!#3y,A!wa$SA!#RY$O3g04^fSA5!#S=F<!wr&;!wr%A6!#S=6;!,c:M3!,v{$3!#S7A>f1O2SA7!#S70!#S4P>!#S4C>O!#S4&>!#S43!#S1EfAQA5!v[>;!v[&:!v[&8!v[+B!v[,:!v[O>!v[,!#bh'B!'NR$A9!0;L$A:!vs31]fD!vm%;!v|&=!#c43!vy-!s[+C!08@,A<!sA3?O2SA=!w@9=!w@5!s[%AO2SA>!wJ0=!wJ+!s\-!sY-!08I$Q!08D%A?!wO%SA@!wg'!&VK$=QA=!'OP$AA!#@D%AB!x%5!#858=!#3A7=!#3AQ=O1Q@}O2Q!#34J=O1Q!#3/0!s8$!#3&=O2SACQ9y!~Y'!#69-!yh+9Q41QACO3SAD!yl-1EQ42Q43Q1@QACO!0Bb%AE!z&+QAC!z'0!wV$SAFO3SAG!x80A!z1&H!z1&I!z16C!z1%!#ss&!%-{$A!#ss00SAL!z76B!z7/M!sA3!z7$N!z79<!z78B!z7&O!z70!-9s'!s\/!sY-!z72P!~u/SAQ!z7-N!z7&R!sC'SO2SATO2SAUO2SAVO2SAWO2Q@qQ!#FC1v!#FC$AXQ?!#FC'vO!#FC0AX!#FC'?!#FC1AY!u%'!su,!#FC&v!#FC$?!wh$ZQ5`!tz$XQ!#FC6<f!#7o%3!$>i-C!#OD+;!#AY;?!|J8?!|JR?!|JS?!|J4?!|JD!#?%0zQ@tQ@u!v7&@s!v78=QA!#<o$!#7i%[!v;+D!#IT'<!v:<@!v:8@!v:R@!v:S@!v:4@!v:BSA\!#>b$]!v@1AYQAZ!#Ln%?!#Ln8>!yQ%!-<B1E!#?p+=!v=<A!v=8A!v=RA!v=SA!v=4A!#6uE^O3SA_!v=0f3QAX!#K>,!y4/Q@sQ!vl+f0i2{4Hms!$z7${!}t%Q@hf0!&Si%<Q?!s3/9yQAEQAWQ51Q42!,ru$A`!s=$GQAVQ51Q3pQAF!%d@$AIQAU!wl&!#6l$:Q!0Ru$=!~}%f0Q1h!u+'SAap+031QAHf9Q47Q!,xe%:Q47Q!0Q1$4>Q4CO3SAb!#<\&cO6!t8$LQAT!#88$f;f1g04_@SAdf1QAbQ4DQ52f0O5O2i2|2Hr!t>$|i2}2r!#`f$}SAe!sm$QQASQ@4Q5`!tI$EQ3y!${&$f0g04`KSAfQ2qn0112z!wM'i2~1!%tY$~SAgQ1_Q4Hf0O6SAhQAfg04`hSAiQA@f0O!$~,$<i303HndpB0130Q@6!vB0;Q4?!vB2w!vB,j!$&n$ANf:Q4?!vB-?Q!v4,kO6!t&%!&9s2!xU-!x[&i314__rcpB213!#XO${i324Hinv!sj$!#Y9$2n211!z;$1012!zD&!sT$<i334Hfr!sb$33!sTE43H!0R1$34!sSC!s+$!tO+0!sL-12\!sL$212~i354Hsok!u9$5i363Hfb!s3$6i373Hv!s3%7i385Hpins!s5$8i394Hsc!sk$39i3:3Hs!u}%:!#wb>!,7%CQ4HO1Q!,6p$dO2SAl!,6V9!,6G5!,6'-!,5Z-Al!,5Z$!,4L1Al!,4LLei3;2O!vw$3;f0O1Q3BQ6jO1g04aGSAm!#3z$2b!,9&%g04aiSA!'[4$!s@0Q1JQ6S!s;,O2Q!,9N'!sJ'O3!s:,c!s^'3yQ!sv/d!sv7!+WC$!$EFHe!$3]%d!#;K%o!w`<f3!,;D/h!,;D/ApO2SAq!,;D?d!#|p&Ar!#M#F2!/24$3SAsQ!#P_?2g!#EV$t!#EV2u!xk-q!,;GOg!#PmB2g!#E8&!sR-!#|{'Av!yy1q!,;GP!'_/-!xK$6I!#oG+2P!,B&-!s=/3SAwQ6WO2Q6WQ!,Ae$A!$Z}?!$Zc6!#<@'!xV'l!xV&SAx!,AR%O2SAy!xX:!$[45!$Zp-!$ZD-Ay!wY%!$Y31Ay!vKPAwQ!},+j!zQ'!|0/!s;+1JQ6V!s;,!}$/!sJ'!}$/k!s^'!}$2l!sv7l!}$C!$O-/!w11f3Q4EO2SAz!vr;!$OK4!$O/-!$N[$!v[&z!vr&C!vr1z!z?Ym!~B+k!+%2/!$N1&k!$D%kl!#wQ?!$[|-}!s61!$D%$l!#wQ0!sV/|!t,2!$D%6l!#wQ0!$Ia-Y!s61!$N1'n!#g?&A!$gX0n!#wc\A|O3SA}Q!,>6'!++&+!++<'!++N'!++`'!++r'!+,+'!+,>'qQ!,88$7wQ3ZQ7xO3SA~O2SB!+-+'!+,{'!,7D-E!,7D-B1!s@/g04bMSB!,=3'2Q!,Tv%B3O1SB!$xn$SB5!st1VQ:AQ7Z!%\r$B6O4SB7!sH-Hg04c?SB8!,=4,2Q!,U;'B9O1SB:!t%&;!s_&6v!uM&3PQ7WQ6wQ7FO1!s-$GO1O2SB<O4SB=!$wT'3SB>O3SB?O3SB@O3SBAO3SBBO3SBCO3SBDO3SBEO3SBFO3SBGO3SBHO3SBIO3SBJO3SBKO3SBL!+Ir+j!,9a/nO1QA{fMQ!,9a1n!+t5%!,9<6!+:1-kQ!+L0'@F!&$@$BM!,56-!+:<8@F!,4}>jQA|!,4}$SBN!}~&A}Q7TQBK!u?0!,5$,nO1!s0,fKQ!,4{-!sB$!&zE'!s9$o!+L0>Lp!$\n%!,3U9n!+wJ-!s8-!sn'PQ!,/u+30!%mG$hO!+usQ!vx'BM!,/uD@F!,/u>!vm%T!vm$O!vm-\QBJQ!,/x1n!#sg=A{!#sUKSBPO!+|z,A|!,/h$BQQBQ!+:a/!tj%\!tj$R!tj-^QBI!xY0!,/k,!x=$!s0'fN!,/k/!xY1Y!xYDY!xY=Y!xY4Y!xY5ZQ!,,@+!xY'f!xY^1iO2SBS!x\D]!x\B^!vp$T!vp-eQBH!x\,BP!#x@7!uT$!#x@PSBU!xY3dO2SBVQBV!xY6e!tg$W!tg-kQBG!tg-U!#y9:!tj%!,,1[n!#y9W!uO1jO2SBXQBX!uO6k!uO$Y!uO-nQBF!{&0!,,%,!zf$!s0'fL!,,%/!{&1[!{&D[!{&=[!{&4[!{&5eQ!,'O+30O1fH!{#^!,'OC@F!,'O>!vj%n!vj$Z!vj-pQBEf@!wT1!,'R%A|!,'R9!sr%p!sr$[!sr,B0QBD!u;$!&t?,!+~O%J!yC-!,'U$SB!&KO$J!$jW,!$j1'!sY&!$j@'!+I`+SB]O2SB^!u$&!,'['nO1!$g?+O!,'[-SB!1c\'0!$as,!$am'O!,'^-SB`!%d2%!$<f$!/K2$B!%hN&!$>I$!%ku$Bb!%dg&!$Y>&O2SBc!s;'!$\:+SBd!s;'Yp!%iJ&SBeQ!,&O33!1wj+!s5'!&e6%SBf!,&R:3!/$w%M!s5,!s[+g!sR-^p!$'v$!sR&!s5'!%m2/!sE$SB!,[3$Bi!sd3!-}C03<!,&U'SBj!sR,!$/V'?!#G=&Bk!s]%Bk!s6$O2SBl!uq-!vs$!-u%'!s5+!&f^%SBm!,&X/!,&-c!,#`b!,#J7ZO2SBn!,#J+!+~QS!+}k'!+}V'ZO2O2Q!+}98Q!+|y79;Q3[O2Q9>O2SBoeQBo!#dw$C!s+$D!s+$E!s+$F!s+$GSB!+zG$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!+|d$Q!s+$!%8X$!+}'$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!}f$dfYfmfafufqfifef!}N$!}v$fp+02Vp+02Up+02TfQfPfOfGfFp!+zU&Yp+02Xp+02Wp+02L!+z71A|!&8D$Bq!,#}$Br!s?-wO2SBs!v|'!sZ%Bs!+z:'Bq!+z:%SBt!#6?4B0!+Zx+A}Q7|QBC!#:$-!+z2-l!#3k'l!#@M$0!+z2/l!#:'/!#5Y&f!+z2@nO!+z2;l!+ll-!s8-!&3g-!&6e&!|G%!'Be0<E!+lP,uO3SB!'H8I!'H22!s+&D!'H#-!+yw3<@O4SBv!}aBg04d1SBw!}[U!+k_%!'ig&!/9,%Bx!'tz+!&iT&O6SBy!'7;B!%sM\B!+;F&!sSABxQ55!+kB+O7SBz!tcD!+|&+!+y8fSB{!';#6!z^%b!$Io$Q1KO3QAf!$%6%B|!#7l$!-^~$Q1J!$Ji$O2SB}Q67Q!+y\44!+h2,Q!+y=`SB~!'E=/!$}M'!'E=+!|B'f>f[fgp+02Y!+y@R!#T61sO2SC0!+y@D@F!+y@>!#Aw$|O4eSC1!#3U,~QBB!#3U/!+yC,l!#AV'!#3U%1!+yC/!#3U0|!#3UC|!#3U<|!#3U3|!#3UE!#3X49SQ5>O!+xt2Bu!+xiV4Q;iO4SC2f4Q;hO4f1Q;kO4SC3!#>+B!#3D99]O6SC!'lZC!'C6D!~yW9[Q!-Cc/C5!#3QF!+w@+C6O7SC!'w]C!+vpD!'e9,!+u4-!#3MQ!'Di5SC8!y:9!#3V'0!#39$!#3V/C9Q<!-kf%f5!&$r$Jf2!-?f$SC:Q9j!+$H,1If:Q!-?_&Q1IQ9h!'R0$2!+tQH!#3g6!'mL6C;!'R+4!#3m0!#OF&!|d,f>fB!#3y+<!#3yXC!&+@%C<!#3qC}!#3qA~O4eSC=!#Nj,1QB!'>M0!#GqW!|k;kO6!z[D!+sb+!sl:60O6!zLP;SC>!uD,9m!yo+Q9nQ9o!s5+!xw@;SC?f!+so,n!#Q50C@!xq/!x^-[!+sr13B!#S[0}!#S[+!#8g$1!#E331!wl$A!wl-5QB@!wl3!wo7!#6&/!s6'<?!#Br'<A!#B`0O4SC!'cRC!#4AB!'%]'6SO2SCC!#@w&!xgB!#CU\BxQ;yO3SCD!#CH2CE!#7Mv;y!#CH/SCFQ5RO7SCG!&SxH!+A<-B3O2SC!#Cf'!#C4WSCI!#6M0Mf0!$'w%!#6T&3!'fg'!#6T,J!#6Q%3f4O2SC!,+1$CL!s9$!tg$!#B_LSCMf0QC@!|'/!{u,!#f'&f:!{w$7!{w01J!{f']O2SCN!s4&B4O2!#N#55!{r$!#jt,B7QB?!,al-A|Q:A!|c+B6!#];6B7!sm$P!sm-;QB>!|aF!|,oVO2SCQ!|,J!{1E!z=X9O2SCR!z=`!z:6VO2QCJQ!yb+9!ybO!y_G2!y_%SCS!yb3!yW,:O2SCT!yZ6;!#T[/!#xM+!#H1-!-|+:!%r[$CUQCUfJ!#H8%CUQ!#@P'!sX5mO1O2f!-'O5!#<H@!#\Z@!'fW'HO3SCVQ5|QCV!y`+!x-ESCW!ww'!u,$<MQ<MO3!wY/SCXf!#dG&n!+7-,!#hz0Q26QCU!#J1'!s1$!|U6!|^,!+AI3!#VN,!'r_7PO2SCY!#W43!'xL';O3Q5>!$%b%!#JaB!-gB,!s+-6:f6!#W;,6!#<#16!,D^%6O2SCZO4SC[O4SC\!sO+!sU39UO4SC]!#<J2!#3@B!~AE!#K=[CF!#VfF!+9J+C^O7SC!'hcgH!+:Q5C!'vJC!+:Q[;PQ!+BS/!'F#\!|_,!sS@CVQ!/:/-O7SCa!#MI+!#MKY[i3<4__x!$J=$<!#=~&b!|c9!#=}'5!,CQ'!#=},cQ9e!#>$%6f7O2SCdQ1Jf7!-s`$!~_'1f6O!,t,%f8O2SC!sZ%M!,Ca%!s3&20f5f8!+_f&Cff;!#M|&!#lR%0!t2'!'TO%Cg!#N6J!#N<B[pB1!v%$!#?V$hf0Q2Y!#8u8!#N@5!#4u3!#NI%c!#NK&!'yG0!#[FRwO2SCi!#l]$Cj!#NVBB<!#NV@B=O4eQ!,>\$A}O2SCk!,>_:!s$'!,<6+!sh$!,<}'BLO3O4SCleQClQ!,>]1kQ@FO3SCm!sV&B=!s/'!$5X&!$6B'!$6m'!$7R+!,?+3B0Q!,=y&O3O3SCn!s/'o!,>%0kQ@FQCoO4SCpeQCpQ!,=|1m!$gE$Cq!,=|7mQ9{O2SCr!,=n$Cs!sG6~O2SCt!$g$$Cu!sG5:2O2SCv!sG&w!sG54?O2SCx!$eo$Cy!sh6!tp$z!$H~/!zE0!$H~$SC{!'?%$C|O2SC!x;$~O2SD0!,=D$dQ9yQCsQD0p+02c!s4$uQC~p+02b!s4$wQC!sy$a!s4$yQC!t9$`!s4${Q2qfF!,=D;CqQ!%`>'!,9P4Cr!sD-!,9P3Ct!sD-!,9P$D!sG1vQ!s72x!sX,!,9H4Cz!sD-!,9;9D2eQD2eQ:D!%b3%mQ:IO3SD3eSD4QD3Q9yQ!,4:$!,3e$!,38$!,2t7!,}}$D!/S;$!s8'!+-T$D6O2SD7!sa$!,2?6!sa&8Q1M!#~W,!sa%9O2SD:!s[1}!s[-;!s[$}!s[1<O2SD!&ww$IQ!-$&2:hO2SD>O2SD?!u>1]!s~-@!#}_'!$$4$OO2SDAO2SDB!t[1|!s[-C!t[$|!t[1DO2SDE!us$!,1K6!sa&FQ!,1K'!sa,GO2SDH!t>1Lp!$%0'DI!$$1+1!ts+JO2SDK!s[1Y!s[-LQ!$J%&!s[$:{O2SDMO2SDN!s[0@LO2SDOQ1MQ@L!'w4$DPO2SD!,::1!$&i,DR!#~w+1!#~w%SDSO2SDT!}L%DUO2SDVO2SDWO2SDXO2SDYO2SDZO2SD!ul$\O2SD]O2SD^O2SD_O2SD`O2SDaO2SDbO2SDc!,0|3Q;GQ!,,P6`O3!#Kx0!sS%MQ!,%G9`!,%G9Dc!s/$!,%G+!+4X+!'H_0^!t?9XQ!+zZ9^!+zZ9Db!s/$!+zZD!+&l8;_Q!+w,9_!+w,9DaQ!+w,0!'zx'!+u01Z!t?9eQ!+qq6!sS2!t<%D7QD`!s/$5QD6ft!#o31!#BS8!+qzH!#Jv0!s2+SDd!#J\;6:!sR1!,h9,!sQ3C[!#Ku,C]f2!t0/eO4O4SDf!#K=~!#K=D6AO7SDg!#IfC!+rMC!+qx[9b!s@;!,f&9:O6SDh!s[R;O6SDiQ!+r%3!+qL%DjO!+C3c!#I~&!s+$!+C9&B012@SDk!zlBCc!#pQ%Cdf8O2SDl!#Eo%20f6f3!,fX$Q9gQ!,f4$If=Q1If>Q!+C[-6!#8U%m!#I&-SDn!#IEd!s+$!/?3/SDof!+8r,!#k=&!#9N$!#k=+Dp!s>/}!s0'!$<S$!s:$!+9I/!%h\$!#8^&fAfEf^frfzp+02]O@!#465`QD_!s/$!+rwD\!#466!wW9!#{X4!+rwT!#3o1!,tM,f5Q9VO4SDq!,u'1!si'5!+~c$Dr!#37-!#WH~!#WH-!#VTD!#UR,!+p<nSDs!|,:!#SE&4!#yr5Dt!#yr-6O2SDu!#SQ$!/:]$!#yr$!+pV/6!#R~%!+pS%!+pIlSDvf!+pL'!{]6!#RW13!#RM-!{R%j!zg%!+pL5D:QD^!s/$8QD9!+Eq3!vU6!+hFA5!+X/$Dw!zp+!zN-Dr!zo/!z9i!+ppD!#:D<5!#kHE!+pv}!,yE<!#:[<DhQ!+pI&SDx!#9f1!|Dm!#9]0y!y#?!|9+Duf7O2Q9f!#9G%;!#9L,!#9G'!#9=0!|'e!#940z!$&{-!#8t9!|=6!$N2$!#8j+!+K9%\O?!|@6=QD]!s/$;QD<!,7W=!-;k,!$@%CQ!$>sD!$=XD!-7o,!x}'!$=X_D!$=X6B|QB}Q!/u0$!$<~+Mf3!$<y-!s6$:[!#r]N!x</SD|!$<z3!x%2}!ww,^!wq%9!wq6?QD\Q9yQ8oQD>!#Jm1!$Q-'!t#$!$Ql,1O!%79$!sD+fU!#K17<;Q!+lS2!sb%!s`-T!#K>7BQD[!s/$@QDA!te6!tU'!+lS,!st$!'`,7!+Qh'>g!sQ=!tG&EQDZ!s/$CQD!#qf6!-D/5!$I,=!+i6D!$;X}C5Q5R!#7d,!+iM$!$%|UD}!uy0<D!$2F+!#>@'4f!/_9%Q9hQ9P!#4dQ;SD~f0QDp!#43-!#4&+|!#4&0j!/^d&!xS/!#6{8!+b8,!$@HD!wRg!$>c,!+|,lSE!#9R9!$=V$C:Q!,>8&!#8pK!#3T0E1!$<a3!#8W;!wS1!#3`$!+\f6sQDY!s/$!+g[D]!#J?<!x?>!#It8C2!,I7;5EO4SE2!,Hn%!#B:h!#Ap=}!#ApD!#SP:!,'5;!+gy<<LQ6A!+gA5!z@k3!z@:!$-K$!$Q%$!#I_%2f3!#I_%!#b\%2Pf3O2f8!#;B/OO2SE4!zua5f!+h9&!#@X:!+hP2!#;T&]!$QN1!#8L$HQDX!s/$FQDGfx!#^,R!#\A~!#\A+!#[zD!+hi,!#YU~2@SE6!v<B!#YU$DlQ9fQ!#X_yE!+jS/!#XG:[!y%4!#XG,Z!#9W0rfv!#XG;DKQDW!s/$IQDJ!#@%4!#lT$3O!+jn-33!#5>$k!#@+?!#mN-!$w}%!sc>!t\&NQDV!s/$LQDMfK!sy'OQ!+h82!sy'Y!sy-i!sy8QQDU!s/$OQDP!uW28sQ8qfL!u>9SQ<Tf0Q8r!sJ6!t&&TQ!'w5$DRQDS!v[6!wY+!+e-+33O1fK!t@9UQ!+c&2!u]'!s`;!+c&UQ<WQ@M!+_C$E!+OU%E8!+Z89@M!+_C$E9!sO&9!sO>CO2SE:!sO&:!sO>DO2SE;!sO&;!+_C9@M!+_C$E<!sO&<!+[[9@M!+_C$E=!sO&=!tI>GO2SE>!sO&>!sx>HO2SE?!sO&?!sO>IO2SE@!sO&@Q!+_C8@M!+_C$E!+Gr%EA!+]O9@M!+_C$E!+Gb%EB!tI>LO2SE!+GW%EC!ul>MO2SED!sO&D!sx>NO2SE!'s>%EE!tr>OO2SEF!sO&F!+_C9@M!+_C$EG!sO&G!+_C9@M!+_C$EH!sO&H!+_COEIeQEIeQ<kQ@MQ=0O2SEJeSEKQEJQ!+P33Q!+P-&30!&=4k1O!%Da>!sE-!#7i,!se%^!s62]!sV2|!t,2!&=46!sU-!#7U'!s6&Y!s618q!s?'!#8|+BQ1!%DOUEL!+P-&EM!w{&M!+P-BEL!+P-/EN!s_&N!+P-BEL!+P-&E!0Wt%EO!+P-9EPeQEPeQ!+P%'o!xSl0!xSA0!xS20!xS20!xS20!xS20!xSA0!xS22!xS2!&^G,!%%w&2O!&la52!xb^QQ=HO2SEReSESQERQ9y!+M6+oQELQ=NO4SETQ!+MO-!s?$!+MO'A~!+My$EUO4SEV!sP5=RO4SEW!s?6TO4SEX!$'X$EYO2SEZ!$&o$=XQ!+M]&Q=ZQ!+K76!$&o8=\Q!+HW9`!+8&BEL!%G=$E[!+Lh%Q!$~K$E[!+HT/Q=`!u2$!+HO+Q=b!'d?+!uO%!+G|%!s1%!'d13ETeSE\Q9yQEVQEZQ!+H#+[O2SE]Q!+Gt~!+Gt>!%-/,!#H_G;SE^!tr&!+Gn1ZO2!%,}5;SE_!$,O4aO3SE`!x;7pQ!+E29aO4SEa!sY/SEb!xA9wO2SEc!%'f0Ec!+FX,Ed!xD,A~!+=E5EUO3SEe!xR3d!sE0f!x`+Ef!x`6Ve!x]$WQEY!{F$yQ!+Dt&Q={Q!+Bh6b!{F9}Q!+@J9b!{FGsO2SEg!/&#0Eg!+@G3EL!+@G/!+@9-!ur$!+@'&!s1%!ud5W!ud%X!#Gt%!+?x$!'nZ4o!+?h0EhO!,2X&>8Q!+<{6a!v22!+<{$EhQ>:Q!+;R'o!+;R%!vO&jQ=mQ!yu1SE!,X'&>=Q>>Q!y`1Q!+6D$>Gp+025f1Q>OQ>KQ>QQ>SQ>TQ>UQ>WQ>YQ>\Q>]Q>^Q>_Q>`Q>bQ>cQ>dQ>eQ!+''1!%;-$!+''1=O!%:?&!+&-0!&6i$!#k?/!+'$5?!+'$M?!sx2!sR$iQ>jQ>kQ!+%i-B!#9V&!sj&!s;'!+%i7D!sS&SEj!t|3nQ>oQ>pQ>qQ>rQ>sQ>tQ>uQ>vQ>wQ>xQ>y!#T<2!$o$8!#^f8E2O4f2QC2O4!0QT-!#5jB>!#q5C!%2wb7tO2SEk!-uQ'!$nP,!#_PY!$~tEEk!$a5'!#``->{!#_B^SEl!wh3>}QDt!#3Z$!0<r$f6!#In$CK!%1?$20f3!%//$2O2SEm!#^yRSEn!$vf,3HO!-kW0!s;,}!s0'!+#m/fXfu!#k?/!~3%b!s+$c!s+$d!s+$e!s+$!0yJ$g!s+$!0xj$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!0Kv$q!s+$r!s+$!+EZ$t!$U0%!'}33!#70-Ec!$}\$EoO2QEdO2SEp!#5u:1aQEoO1Q!'}?:oQEL!'}?/!'}1-!sC$!'|{&!s1%!#7P4X!'|{&SEq!t|$!'|y'!se$!'|S%!'|n&EUQ!'|M%ErO4SEseQEsQ!'|H+!']D&!'|3L!sJ7?=O3SEtO3SE!$VT-EvQ4!'{+,!'|:0!'|20!'|&0!'{z0!'{r0E!s40?QB<O1Q?FO3SEw!#G^-SEx!'_W%Erp+031Q@X!'xG430Q3xQ!'xB$1!-aY-!3_d-!0f&&!3_W$!s$5SEyO1SEzQ!'tG'!'x|,!t#0!s|+!s+$!3^{5E{O1SE|!sb'!'yJ&!'yB'!'y:'!'y2'!'y&'!'xz4!'xr+!'w}&B<!s/&:BQ!'u]>SE}Q!'u8$!'iu4A~Q!'iT$Q4;Q!'iF1A~O4Q?[O3!'i;%!'e{AwQ3Z!'h?&B<O4SE~Q?aO3O9SF0QCoQ51Q!'eT3!s@$O4SF1O!'eT%Q!'eO1EvQExQ!'eJ4@XO2SF2QEr!'eM/F1!'eM%!'e:<Q?jQ@[Q?mQF0O1SF3f!'a<6Q?oQ?pQF!#Y-$4EO3SF!${5$!'ZE+34f1O2SF5O3SF6!#6d,!'1{01Q@[QF0O4SF7!%y&&!'%#+!'P:'[Q?v!ta&8O2O1SF9!'%2/y!sC&:O3SF!&C9$!'ZM0O!'`K833!#Tak!'1U,!#Ta6!'2+,}!s61!#Ta$!s6-]!sV2|!t,2!#Ta6!sU-Lp!&yS0Y!s61!#A\'!+Dt&SF<!sQ'[!sQ+!#TdXF=Q!yI0!y+55!&k>%F>!y%<2QF=!y%$!&B743!#4{%2!&1+$F?!y@4F=Q!y8%Q?xQF=!sv&:O3!y&6!&$G?]!&+R<4H!&$H$F@!&$H8SFAQ!'/T5!'/8-!'-d$!|`%F@!#K'$FBQ!',d'!s@,!|k$C!'^O+FDO!#bn,!u?$!'^O9@f!wS=@`O3SFE!wJ<4!sd$!}M$F!v05!}M+f!w3&SFG!'#7-!}=%H!w90!tc'kQF3!'Vs,!tc+!&]}'8!#3>$IO3SFJ!to<5!sp$!to$K!to'!&{`+!'V_'k!to+L!&x%-!to%M!to-!xz@!&b++1QFA!&b+,f0O3SFN!&7=F!&SX%3SFOQ!&7=?3;!uw%PO!&7=0FQQ1IQFBQ!&72H!%cg$O!&72=3!1eV'!sR-!&72'F!&Th%Q!z/D!#6J'8!#6Jk9!#6J@9!#6J19!#6J19!#6J19!#6J19!#6J@9!#6J1;!#6J1!s6,@z!s?'[!s?+!#68YSQF3!'V6,!{~+@GQFPO3SFT!{r<8!wF&9!wFl:!wFA:!wF2:!wF2:!wF2:!wF2:!wFA:!wF2<!wF2!s6,@w!s?'[!s?+!wFZU!#3T%V!~S5!'Uy&FU!#3T'WQ?xQFU!wD%!#3T$X!#3T-!x33JQAKO3SFY!x3<9!x3&:!x3l;!x3A;!x32;!x32;!x32;!x32;!x3A;!x32=!x32!s6,!#?w'=!#?w'!'GK0=!xE^!#E3&\!&gE4!'UV&F[!xE+]!xE$!#41$!xE&!#=^&!&J8J3=!#@2%!&^]%F_!#936<!#93'`!#93G!3fT%SFa!#93A?!&o,4SFb!#90P?!#90C!1mz'!sR-!#90+c!#90J!|10VQA7O3SFd!|1<<!|1&=!|1l>!|1A>!|12>!|12>!|12>!|12>!|1A>!|12@!|12@!|15@!|1+!+R4'[!sQ+!|1Zf!#H;-!zm-!'UD&F!#Cl+g!|-$f!wS%!|-%h!|-,!wr/=!wr&>!wrl?!wrA?!wr2?!wr2?!wr2?!wr2?!wrA?!wr2A!wr2A!wr5A!wr+!'?N0A!wr^j!#M/9!1}]%!&hA%SFk!x4+!'UJ&Fj!#M/-j!sS%!#M/,!#54I!3iL%3!3iL$SFl!#546!3hv&SFm!#54G!3hy%SFn!#54A!3h|5SFo!#54P!3htC3!1s2'3!3ht4SFp!#G>K!{r'!$1z&@!{rlA!{rAA!{r2A!{r2A!{r2A!{r2A!{rAA!{r2C!{r2C!{r5C!{r+!$240C!{r^r!#4f/!zG,!'UD0A!w;lB!w;AB!w;2B!w;2B!w;2B!w;2B!w;AB!w;2D!w;2!s6,Ej!s?'[!s?+!w%Zs!#3:-sp!{&$!#3:/!~}3!2%Q%3!2%Q$SFt!w\+=Q1aQEyO1SFu!#3,%A!&u\;EO!'>bEE!yj+v!'>baE!'>blE!'>b_E!'CIVFw!#6;$x!w\&SFy!'UJ1!wM3!|'+B!|'lC!|'AC!|'2C!|'2C!|'2C!|'2C!|'AC!|'2E!|'2!s6,Fv!s?'[!s?+!|'ZzQEz!|'+zp!{7$?UO3SF{!|-<C!|-&B!|-&|!w_+>Q!{~+B!{~<F!{~GF!{~&!{{bF!{{mF!{{`F!'G_YSF}!wN&!#=H$!'UM$Fy!'394Ey!'39$F~QFu!&On%EyO!'390F~!'39'FuO!'39/G!'UU$=!su/!'39%Ey!'39$FuO3SG!&-G$=QFuQ!'+f6!3xm%3!'9Y$SG!sC+!'RV,D!y3<H!y3GH!y3iH!y3mH!y3`H!#60VG3O!'4g2SG4f1QF~!'RQ8D!w_&C!w_&!'1K+?QF!'>b&C!w`<G!w`GG!#:m&G6!wcbG!wcmG!wc`G!}p[G7!#6@&!'RT$G3Q!'RT6!29f%3!29f$SG!'J'+A!w],EQ41Q@|O3SG9!xa/!'RM5H!'6;7H!t}$O!'6;KH!'6;RH!'6;3H!'9RBG:Q!'R1'!tn$!tx,!sg'fcfbO5SG;!{7+!#3V-!v>,!#3W,G:!wD%<!wD'!'R/HH!wM&G!wM&=!#Oz6G!#Oz&G>!#OzG!&YB%SG?!#OzAJ!#Oz5G@!#OzPJ!#OzCJO!#Oz&!sR&SGA!#O}-GB!#O}E!'R;BG!vg&F!vg&C!vg+B!vg,F!vg+D!vgHJ!vg'EQ1IQ!'R%4!'Qx'I!vg7F!vg,!'Qf-!'Q\:I!vg5!'QR1I!vg+!sR&SGGO3Q!'Q;'GH!vg'CQ!'Q,&!vp5!#6f8I!}v8I!}vRI!}vSI!}v4I!'A3DGIQ!'Q&'!#4g0A!#4g-GIO3SGJ!xX-!'Q&-GIO!'Q&%GK!xn+QGI!xo0!w-$SGLO3SGM!x7$I!xr4!'Pa&!2GB5SGN!xr-!'PI,!'P?:!2Ff%SGOO3SGP!sW-!'P;0!$A$/!sX%QO3SGRQAPO2SGSO2SGTO2SG!-vM%SGV!y+$!'Oz&GWO2SGXO2SGYO2SGZO2SG[O2!'H1%!'N\?H!'H1$!#4a&!$39+C!#HV+G!#=g;K!z#8K!z#RK!z#SK!z#4K!'N_ESG!'KH1G0QG1!v=&F~!v=8I!'Nb%!$'J$SG^!v>+!'Nb+H!v=<L!v=8L!v=RL!v=SL!v=4L!v=H!'KH0SG`!'NbFJ!yW%!2K,$SGa!v?+E!#<I+I!v@<M!v@8M!v@RM!v@SM!v@4M!v@Hb!v@0!'Nb2!y4/QF~Q!vo+!,fD%!'NZ&Fu!'NZ=GKQG[Q!'NO$GMQGZ!'NO%GLO2SGcQ!'NR$GY!'K6/F!%vT$GdQ!'N?$=!'N?8D!#6p$eO2SGf!'N4$GNQGX!'N4+QAdf1Q4D!'N/+SGg!#9c%|!s+$}SGh!s_$VQGWQFB!t_$MQGTg04dUSGiQ!']|&!04q$4=!#Ok&5Q4=!#Ok$49eSGjO2SGk!#Y}/G!#Y}kH!#Y}@H!#Y}1H!#Y}1H!#Y}1H!#Y}1H!#Y}@H!#Y}1J!#Y}1!s6,!#Ld'JO!$lf5J!#Z4\Glg04e3SGmQE}Q!w3%n!|`%pf>QGjO1SGo!,+g&pO2SGpO!'bT&Gk!%|+$Gqf0i3=3Q!,Q~$3=!xg$PQGSQ!xV/u!x?%rO2SGs!x?&GlQ!tI&!s=$t!tI$GOf>QGrO1SG!#V]$=QGOO2!tF,sQGOO3f0i3>3Q!,S1$3>!tC$RQAPQ!ys5@!ys-@!ys-vO2SGw!tZ4!s=$x!tZ%Qf>QGvO1SGy!tZ'Q!tZ/wQGQO3!|u&GGQ!'T{,GA!#9:'!s`&GO2QA>f0O6i3?3Q!,U&$3?!u$0~!ti%zO2SG{!ti4!s=$|!wh%aQE{O1SG}f>QGzO1SG~!t7'}O2SH0!tt,{QG}O3SH1f0i3@2Q!vR%@!%+r$p!'WC$FC!'X[%F@Q!'X[+Q2qQAf!'XV0!uK$~SH2Q1_Q4Ef0O6QAfQAiQAAf0O2SH!$\P$<p!'WAIp!'W9,p!'W1Gp!'W%Gp!'Vzm!tr$5!s+$6!s+$7!s+$8!s+$9!s+$:i3A2K!'T#$A!+2k$!'HL,!'#d$!&ej+!'Avj!0HH'!'A]3!&0x'!&12+!'@`-EQB8Q!'@A&H4!$Qq'3SH5O3SH6O3SH7O3SH8O3SH9O3SH:O3SH;O3SH<O3SH=O3SH>O3SH?O3SH@O3SHAO3SHBQ!'=^1HAQ!':%1H@Q!'8O1H?Q!'4o1H>Q!'3@1H=Q!'1%1H<Q!',O1H;Q!'+m-7zQH:QB\QB^QB_QB`QBaQBbQBcQBdQ!'%e$!'%<-BgQBiQBjQBlQBmQ9@!y7$!&zg~!&zg~!&zg1!&zQ$Bs!$rY&!&z'6!0uB-!&z'$H9Q!&mf1H8Q!&a,1H7Q!&\Q1H6Q!&So1H5Q!&S:-!z3,!${,/1!$lx7!&S?aCQ!&j9/!%R>C!&S4kCRQ!0+&-!%_tY!$kK/JQ6Vf0!&S%+MQB9f!&YeOQ!&RV2MQCTQCN!x{5H4O4eQ!&>~B!&>|:HBO3O4SHCeQHC!&>|%!&>l'H4!#4E2!&>c-9vO3SHD!#@E$SHE!&>@5HEO4SHFeQHFQ!&8,$!%8$$!%-A'!%--6=PO4SHGQEZO2Q!%&\$!s4$Q9y!-;A$QEiQEbO4QEp!${K'!-DY-w!$~?2x!%'k+!-D=5HGeQ!$jr7?7O4SHHeQHH!$jYs!s/,!,h%&!vf'I!s1,JQ!,f:0!$iCB!,bW9!,bJ4!$g~b!,ar3B:!$g~?!$g{+?YQ!,Qa$?aO9SHKQHE!$fl7!s@$O4SHLO!$fl9!v<%!$fl-F!,M03HL!$faMHKO1SHM!$fa>HMO2!$fa&HNQ!$fGBHK!+_e+!$fD:!tD%O!#|h&!$fA,!s@%P!$`:7!$f>4F=Q!u20HNQ!$b3B!tm-!$aq8!te,!$aq&!t]:!$aq[E!$aq$H!4~#9SHR!$aqNH!4}7$SHS!$aq2H!4|/$SHT!$aq+HUO!#iQ;!$aq3!vz4!$acA!xi/!$a`7!xa-!$a]%!vz4!tL'kQHM!$aZ,HNQ!$a@B!tL/!$a=7!tL-!$a:%!tL2!$a7KHRQ!$a$5!$`d-!$`8$HSQ!$_&'!w@D?jQFSQHM!$[H,HNQ!$[:?FU!ul0!$WU7!{6-!$WR%!ul3!t:,!$WA>F!~91!$SJ7!t:-!$SG%!t:0!v~?!$S&/HRQ!$Rs5!$RW-!$R-$HSQ!$Px'!v~D!uZ&!$Pj>F!{&0!$Lv8!uZ-!$Ls%!uZ1!$Lp0Fj!sx0!$Hb7!sx-!$Hb%!sx-!vR@l!vR2!$H94!$Gu-!$GL$HSQ!$F>'!zRE!$F>+Fr!u@0!$BJ4Fs!u@/!$>h%!u@0!s`%!$:#-@hQ!$:R+HV!$:RDFz!+e<&!$6`2!$6F/@hQ!$2X7HV!+:<%!+\j'G4!+X52!$+H/@sQ!$$W>!#rT/@sQ!$$,4G:Q!#}U:@sQ!#}=G!#|{/HRQ!#|l5!#|P-!#|#$HSQ!#zn'!xU?!#zn7!#zT/HRQ!#zE5!#z%-!#yX$HSQ!#xG'HT!#xG>!#v6;HRQ!#u~/!#uh$!#uH-!#tw$HSQ!#sW'HW!t<$!#sW&HXO2SHYO2SHZO2SH[O2SH\!#sW=!#s>/@hQ!#px2!+@\1!#mp=!#mW/@sQ!#k9N@s!#k9;!+:m?GKQH\!#k9+H[Q!#k-'H!tr'!#jy/Q!+9j&GNQHYQ!+9/$HWQHXQHS!#_R%HQQ!+8X-!#_,%GH!+8P+p!#`+$HT!#l9/G!+8I$Ajp+03:QANQ!+7qNp!#_V~!#_V~!#_V3B2K!+8p$Bf0O1n2002!#c/$0102!t$$!s'$i3C2b!#hl$C!t,$zQ!+,HYAx!+7_&O2SH]!+,7dH]!+,77H]!+7WOD2F!#fF$D!+7W&AwO!#ZP&!#U#'fQ?|O3SH^!#b\k!'};=!#b\4!25k%VQ:AQB6O4SH_QB>O3SH`O3SHaO3SHbO3SHcO3SHdO3SHeO3SHfO3SHgO3SHhO3SHiO3SHjO3SHkO3SHl!'&T+f!'{0/jO1Q?{fI!'{02jO!'{0HgQ!&qX'!%ag$h!++wk!,s+,!#t#5!,s[-}!s614^!s62]!sV2|!t,2!++w6!sU-Lp!,]w0Y!s61!vR+k!$Ae&H!,-[/!sQ%!#t&XHn!%^e$Ho!'~|DHn!'~|>fQ?|!24{/H^Q7TQHk!y00!'~y,jO1!s0,fG!'~y/!sB$!&O9'!v>'f!'~y?2lO!'~y;jO!'~y2jO!'~y:!'SH&dO!'qEQ!zi'Ho!'~yDHn!'~y>!vj%T!vj1\QHj!'~v2j!$H4=?!'~vMHpO!'vr,?!'~v%HqQHq!';}/!tg%\!tg1^QHi!xS0!'~s,!x7$!s0'!'6%'!sB-!xS+Y!xSDY!xS=Y!xS4Y!xS5!'~s-!xS'b!xS^1iO2SHr!xVD]!xVB^!vm1eQHh!xV,Hp!'~p8j!'~pTHs!xS3dO2SHtQHt!xS6e!td1kQHg!td-s!'~m;j!'~m_j!'~ma?!'~m%HuQHu!uL6k!uL1nQHf!zy0!'~j,!z]$!s0'fH!'~j/!zy1!#7'&f!2+m@!zy9!sv+!'~j0!zy1!'~j-2lO1fD!zv^!'~jCHn!'~j>!vg%n!vg1pQHef<!wN1!'~g%?!'~g:!so%p!so0B0QHd!u5$!'~d,!2$E%J!y:-!2';5iO1!#<h+O!'~a,!s?$!&h;+H!+j7+!'~^'jO!'~^&!t:&!2';;!,}31!'~[,!%g5&Z!xZ'!%eO&!t#%!+$F+!'$/&!+#q$D;!s;'Yp!'~g&!'~:5!1~v+!s5'!&+,&!'~7:!43>%M!s5,!&+_-!sO%^p!,Na&Q!&SF'!41#1!sE%SHw!sa7!4-c038!2%`5@z!sH%@z!$_k&!uP,[p!'~u-!s5+!&,4&!'yt~!'yt>`fUfif]fqfmfefafDp!#}Y&bp+02Rp+02Qp+02PfMfLfKfCfBp!#~L0p+02Sp+02H!'yt1?!'yt%Hx!1u,-?!'yq%Hy!%u10Hy!'yq'Hx!1u,6!|R$!'yn-H^Q7|QHc!#5+-!'yn-h!z~+hO1p+01l!'yn/hO!'yn3i!'ynCjO!'yn;h!'yn3h!'m?,QB{Q!'q^6jO!'q^3jO1f:fWfc!w&$!'q^R!#Jd,Hn!wG&z!'q^DHn!'q^>!#4n$|!wB1~QHb!wB0!'q[,h!#4P'!wB&m!'q[/!wB1|!wBD|!wB=|!wB4|!wB4C8Q!'i36!wB1!#9g&!t<,f:f>!wN,<!#9|Yz!%jU$H{!wFD}!wFB~!#9601QHa!uW'>Q!'f'0j!#8W1|!ui/!uV-W!'f'=?!'f'+?!'f'7!}H%1!td15QH!0bg%QCIQCMf0QH|!td/!tV,!#Et&f6!tX$!'^d6?!'^d$!s1&!'^a3!tP%5!tP0H_QB>f0!uA3!'^a&?!'^a&!uA5H_!uA1!'Xv5f!'Xv;!4yw$H}QH}fF!{S&H}!{L,!sX5iO!'Xv6CWQ!'W-,j!'W-?H}!{\+!s1$!si'bQ!'JL0!w>2!{Y6!t;4!{b&_!{d'=!#44_wO2SH~!#8?$!{lB!'JI=!x\%!'JI,H^!1b#<!$2F2!sc$!#[^%RQHlO3O4SI0eQI0!'JD2gQHnO!1a{&!'JA'H_Q!'IV$SI1!$2:0gQHnQI1O4SI2eQI!/^r$E!#dk'2i!$Q~$I3!'IT7i!'IT$I4!'IT$I5!sG6~O2SI6!$L,$I7!sG5:2O2SI8!sG&9!sG54?O2SI:!'IT$I;!sh6!tp$<Q!'IT-!yM0O!'IT$I=!&:T$I>O2SI!s|$@O2SIA!'IT$`Q9yQI5QIAp+02_!s4$7QI@p!1}j$yQI9QI?p+02]!s4$;QI>p+0!/r+$!t&$fB!'IT;I3!#~0&9!'IT5I4!sD-!'IT3I6!sD-!'IT$IB!sG08Q!s72:!sX,!'IT4I<!sD-!'IT9ICeQIC!'IT$9!w,&IO3SIDeQI!1:x$!'IQHkO1O2SIEQ!'IQ'k!'Ey&IFO2SIGQ!'IQ:!sa&HQ!'IQ'!sa,IO2SIJ!s[1!#If+SI!1[;$}!s[1LO2SIM!ts1^!s[-N!#GJ'!s[%hO2SIOO2SIP!s[1]!s[-Q!#I3'!#K<$!sV$RO2SIS!tm1|!s[-TQ!'Ic'!tm,UO2SIVQ!'Ic:!sa&WQ!'Ic'!sa,XO2SI!wE1!#\i$m!s[%Z!#KZ'!+Ma$!ts$!s`$\!s[1Y!s[-]Q1!+lf-:!~I$^O2SI_!s[0@:O2SI`Q1MQ@:!'Ic$IaO2SIb!t&1!#Mw+SIc!#Ji'!+mj$3O2SIdO2SIe!}[&fO2SIgO2SI!wM$iO2SIjO2SIkO2SIlO2SImO2SInO2SIoO2SIpO2SI!sb$rO2SIsO2SIt!'IcK!'8`7!'Ic=\!'Ic9ItQ!'IcH!'G19!'Ic;Z!'Ic9IsQ!'IcH[!t?9!'Ic;[!'Ic9IrQ!'IcH!&|$8!'Ic9!&|&7IGQIq!s/$EQIFfp!si&DkQ!'?Y0B]!|\&m!#8F'mO!0QG&!s:$!0Qd0o!#VH'mO1f=fAfZfn!&ex$Y!'?A9IpQ!'?AHX!ul8DsQ!'8_2!t{2!#@j1o!#@`-!tp%f!t,%!'8_5IJQIo!s/$HQII!'/E&QDyQ!'0k0!vF:!tI6!#6o$!v<,b!tL'!'0k5IMQIn!s/$KQILfd!tL'{Q!',%5!t?2}!t5,!ws$X!',%6IPQIm!s/$NQIO!z32!#7Z'!t#$!0u;,!55[$2!sD,f!0a@7!',%6!sb%!s`-P!z\8SQIl!s/$QQIR!te6!tU'!',%,!st$!1T}7!&k{1!u:-SIu!sc=!tY&VQIk!s/$TQIU!wG'}QD~f0!xd$!xZ,!xQ,|!xQ1f!'%:6QE0Q!&}a5!yM<!sz1!x@%!&}a8IjQ!&}aHY!vL8E3Q!&wR,!{?;!&wR3!y}&Y!&wR6IYQIi!s/$WQIX!'VY&QE6Q!&rn0!#3t:[!tE4!#3t,Z!w31nfrp!#3t:I\QIh!s/$ZQI[!yn5!#=_$!'b9&!s5,p+02g!yqF!sW+!scB!t\&_QIg!s/$]QI^fG!sy'!&rn4!sy'Y!sy-e!sy8bQIf!s/$`QIa!uW5@E!$q1$@E!0|_2!tK'!&rv%!#?g%E!sR8!t:&eQ!&R0$IcQId!vk6!wi+!0Y-,oO1fG!tH9!&r~4!um'!s`;!&r~Z;!&r~$Iv!#eO$Iv!&ms:;!&r~$Iw!sO&w!sO>CO2SIx!sO&x!sO>DO2SI!/W|%Iy!&r~:;!&r~$I!#ge%Iz!&o>:;!&r~$I{!sO&{!tI>GO2SI|!sO&|!sx>HO2SI}!sO&}!sO>IO2SI~!sO&~!&r~:;!&r~$J0!sO%J0!&q2:;!&r~$J!#j1%J1!tI>LO2SJ2!sO&2!ul>MO2SJ3!sO&3!sx>NO2SJ!/_W%J4!tr>OO2SJ5!sO&5!&r~:;!&r~$J6!sO&6!&r~:;!&r~$J7!sO&7!&r~OJ8eQJ8!&r~$;!&r~$J9eQJ9!&r{8@F!&oA&J!&zl%J:!&oAB@F!&oA/J!&z|%J;!&oAB@F!&oA&J!&{/%J<!&oA9J=eQJ=eQ=EQA|!&kP$J>eQJ>Q!&kM-kQ@F!&kM$J?Q!$dE-!s?$EUO4SJ@!s?5=RO4SJA!s?6TO4SJB!#M1$JCO2SJD!&k<K!#LH8!&k<<\!&bt<B!,J8%!+z,$!&k%2@F!&k%;!u<%!&k%%!s1%!$f<3J?eQ9yQJ@QJDQ9yQ!&js,QE^Q!&hU6]O3SJE!uT7!&hU;]O4SJF!uW;Cj!uW+Ci!&h?,JG!uZ,!&h?-!&h1-!xJ%f!uZ+!&g{6J@!uZ%AQJCQ!&g{H!'rs8!&g{<^!x,=C<!uT,!0%14@F!&gh;!uQ$!&gh&!s1%!uQ5!$HD$!zd$Q!&gh=k!&gh0JHO!&ghA!'Bi2!&gh$JH!&gh/k!&gh5!y08!&ge$!xp1!&ge/1!&geg!#|b$!&ge1!7v3%!&ge3:O!#3r&!$sT'!&ge5;!&geAB!/kU3!&gV6>O!&gV5>!t|%!&gV&FeO!&gDSQElQ!&aD0DO!&aD5!4ou'!s0$!&aD0Tfq!&aD~!&aDjCi!#um$JIO2QJG!#;p$!{N71aQJIO!&aA<!|d$!&aA:!sC$!&aA&!s1%!}%5B!/_>-!$uJ+!#48$rO4SJJeQJJ!$uJX!&`X+SJKQ!&_302mQ@!/XT6lQ3xQF0QI1!&ZX:I1O4SJ!$rj;!t8%!&ZX5HO!&ZU3J!$rrIM!&OU=!-nO@@M!%|y-!-jA,!$lm'M!%y?,!-jA&!&S\9!$rH4EQ!&UlB1!%Qm3!tq1n!sj$!&/`62o!wY&n!tY$!u04EQ!u0-EQ!sP%!&UfVO!$Tp<!,XJ&!34o$VO2Q4HO2SJM!$Tz:!-lh4!-lL-!-kx$!|u%JM!$Tz%T!$Tz/JMQ!4lVO!y:+Y!y:>R!wG=30!sa$!y:-O!y:5Y!y:/!v-$0!w05!tW'[!&U]<F5!tW5!&aS61QF9Q!&`{/Q!$w|Y!x/+8!x/1N!x/;!$x0LJN!x/&!$x,0JN!x/P?jQ@e!&P/<!-d31!vP%!&ZV54QFGQ!&Z6/!ss4JQFI!ss6!&YZ55QFLQ!&Y:,Q!$w#J!wC;<!wC1!7;7:!$wcG!w+&!7:M%!$wn'!s=,!wCN!&E|1!#4`$:f1O2SJP!vJ6!&PP58QFWQ!&P0,!sN$!&KY59QF]Q!&K9'Q!$vqJ!vp;@!vp1!7#C:!$wUG!vY&!6~P%!$w`'!s=,!{5O!#3]&;!%SG%<!%SGk!&Pe,!%SG6!&Q<,}!s61!$C{$!s6-]!sV2|!t,2!%SG6!sU-Lp!&Dd0Y!s61B!/T$/!s?%!$^4W!&I39<QFgQ!&Hk'!sF'!$za+=!%dU+!-,c@!$Z0:F!-e9bA!%{+lA!%{+_AO!-e9`JR!${A2!w,/!$~h'!&33,!$~h%!-aW??!%;1%!$x~$SJS!sz+!&30,>!x%<BO!&$AEB!&+{hB!x8mB!x8`BO!-aTkJR!%k,%!&1g4!%%u,!&1M+@!wP<D!wP>Ej!wAbD!wAmD!wA`D!wAc!-\c%!&18:@!{u&!,wz$SJT!wJ+!&18,?!wK<C!#4x>q!wKbC!wKmC!wK`C!wKaQ!#>w'D!#>w%SJUQ3y!t8$!%DH$HQ6Mf0Q4HO2O3f0!%km%!&{Z%H!uQ$!s9,E!s9&!%`:2212z!sw/QJU!sx&!-:[&H!tD$!#A4<!%0Y,!#A4/f2!-/p>3!75B&SJV!#A$31!&&Y5!75E%SJW!#AD+!&-B7!75H5SJX!#Am'f!57o$!se$!#Y[$!se%!&-L9!75JC3!75J'!sR'SJY!&-L-JZ!#B}-f2!#B|L!}?%!%5D%FwQ!%5D'!%6a,B!}$,B!&6[&!}~/=!0B-$!}6/E!%v-7E!zW$O2O!%v-IE!%v-RE!%v-3E!&6XBJ[!&6X+!tn$!tx,!sg'f`f_!-ac,!%:H,!&9m,!&R;,J[!y\%\!z3'!%8>>!{@6|O2SJ]Q!zs6!zW/!z--!}D&3SJ^Q!xy1!'-:%3SJ_!%J6+J`!y$=fB!%8q6!-R--J]!&A6,f!-_\J!zv%!{H-!-]0$!7t#&!|x31]fEf1O2!%y-&!|~5!uy$^!sv0D!-XB+!s>3?O2SJa!}59F!}55!s[%AO2SJb!}?0F!}?+!s\&SJcO3!s\0!-XB/!w%'!wX$J!,k4$=QJa!$Nu$Jd!}W;!#:t8F!|d8F!|dRF!|dSF!|d4F!&5FDJeQ!%>6'!#3R/!yV+BQ41QJe!yW0!&5C-JeO!&5C%Jf!ym+QJe!yn0!wM$SJgO3SJhQ!&;7@E!#7\6i!y_,!&;7FE!xe'jO3SJk!sW-!&;=0E!y?+!sX+lO3SJmQA!zJ$nO2SJo!y1'SJpQJ_!%A}'SJqO2SJrO2SJsO2SJtO2SJu!&5@HE!&-g$!7JQ1DQFu!%EX+!#8D%!&2wEF!&2w%!&HA%J!#X2+Ef0!%CG+!sw&!&0VEG!tm%F!tm1F!#6G+F!#C[;J!{e8J!{eRJ!{eSJ!{e4JO!-^eQ!%D=2!ve/QF~!vf,!&0PNJfQJu!%D=%JhQJt!&0P%Jg!-Wy%:QJs!%C:/!#6o%!%DO$:QA9f:Q47QGeO2!%DV$JiQJr!|K%f<f1Q!&/z2!sJ$pQJqQJ^!t1$<QJo!%~{+C!&'G$J!&$_&!#[3$D!#[3kE!#[3@E!#[31E!#[31E!#[31E!#[31E!#[3@E!#[31G!#[31!s6,G6!s?'[!s?+!%:AXJxQ!&/5+?QGjO1Q!&/#,JwQ1p!yL'!&-u$JkQJn!wY0rO2SJy!wY&JxQ!&-c%Jjf?QGrO!0xX$=QJj!&,+,JyQJj!t#+>!t#$mQA?!t#0vO2SJz!t#-!&-0$Jlf?QGv!t#,l!t#/zQJl!&-,'Jc!st$E!&-,$JYO!&-,0JcO2QJb!{]'3!tM1zO2SJ{!tM-!&,l$G}f?QGzO1Q!&,V,J!&,V$!uF&!&,M0J_!#KM+!&,$-SJ|!%L|%Jd!%L|2!$@42!}l%!#ec/E!#ec-!}p,!~>/p!%Lt~!%Lt~!%Lt1Q!%L9`E!#=Z$}!%L9dJ}Q!%L96J}!%L9Mp!%L3'n10212z12v!%O2$12~1112_!v7$z!s+$}!uq?!-['=Q4HQApO2SJ~!ul:!-Z[5!-Z?-!-Yk-J~!ul%!-X]1J~!%O#OE2B!&2W$E!&2W'!-^#&!2EP$!%O11bQ=GO3SK0!&2g~!&2g3!%O$$B2Q!-Ls&K1!&2U,K2O3SK3O3SK4O3SK5O3SK6O3SK7O3SK8O3SK9O3SK:O3SK;O3SK<O3SK=!$x^+b!%O$/fO1Q=FfE!%O$2fO!%O$Hc!#Dt%=^!%K%D=@!%K%>bQ=G!%K%/K0Q7TQK<!u10!%K%,fO1!s0,fC!%K%/!sB$!%K%0g!%K%Ch!%K%<fO!%K%2fO!%K%;!%+n$2`O!%=\Q!vj-!%K%C=@!%K%>!vj%T!vj1\QK;!%K%2f!#a}==F!%K%LK>O!%C-,=G!%K%$K?QK?!%>T/!tg%\!tg1^QK:!xS0!%K%,f!#WN&!xS$F!%K%/!xS1Y!xSDY!xS=Y!xS4Y!xS5!%K%/!xS&^!xSX=_!xKD]!xKB^!vb1eQK!4Y@,K>!%Jv8f!%JvTK@!xH3dO2SKAQKA!xH6e!td1kQK8!td-@!%Jv;f!%Jv_f!%Jva=G!%Jv$KBQKB!uL6k!uL1nQK7!zn0!%Jv,!zR$!s0'fD!%Jv/!zn1!s9$g!%JvCh!%Jv<!zn0!s8-!sn'!%Jv/hO1f@!#4@]!%JvC=@!%Jv>!vg%n!vg1pQK6f8!wN1!%Jv%=G!%Jv9!so%p!so1zQK!1xo&!$bs'!4Ld+!y:+!%Jv5!2PM/O!%Jv,!2Q'-!yD-!%Js'fO!$fx&!t7&!%Js;!-r@1!%Js:!7%A+K!%cI+O!%Js0!%L-$IK!s;'!uP$!%K0$!%Js4!4Ko'!s5+!%JsB2!sX'!s5+!%Js93!sO+!s5'Q>h!sO7!6]I034!%Ja6!23$%@d!%Ja9!-LG+!s5'!$\o&!&In~!&In>\fQfefYfmfifaf]f@p!%J/&^p!4@O0fIfHfGf?f>p!%Jz0p!4AB&D!%Ja1=G!%F@$KC!%Ja-=G!%9H$KD!+=g0KD!%Ja'KC!%Ja6!|=%z!|=1|QK4!#4o-!%Ja-d!zl+!4e:$1h!%Ja/dO!%Ja3e!%JaCf!%Ja<d!%Ja3d!%JaEfO!$yB3fO1f6fS!3}\$Q!%JaR!#5?&>!-=6E=@!%JV>!w7%|!w71~QK3!w70!%JV,d!#40'!w7&i!%JV/!w71|!w7D|!w7=|!w74|!w74!%JV9!w71!#9G&!t<,f6f:!wC,<!wCV>1!w;D}!w;B~!w;0B1QK!$\P&!%JK3!uF/O2SKE!u^/!uK-S!%JK==G!%JK'=G!%JK6!td$!%JK-K0Q!#O4+!ti%!&SV~CC!&SV~!&SV>H!&SVvS!&SV13!&SVPf0QKE!xm/!x_,!#IG&f2!xa$!%NT1M!xP&B4!x[,]!#6e6K1!%Hv+K0!%Hv>!%Go+!s_$!%Hr'K=O3O4SKFeQKF!%Hr2cQ=@!%Hr'K1QHDO3SKG!%Hg0cQ=@QKGO4SKHeQKHQ!%Hg1e!%Hg$KI!%Hg7e!%Hg$KJ!%Hg$KK!sG6~O2SKL!%HF$KM!sG5:2O2SKN!sG&O!sG54?O2SKP!#xp$KQ!sh6!tp$R!#su-!wx1!#zl$SKS!$p#$KTO2SKUO2SKVO2SKW!%Hg$\Q9yQKKQKWp+02[!s4$MQKVp+02Z!s4$OQKUp+02Y!s4$QQKTp!4&;&!t&$f>!%Hg;KI!#lq-2e!#lq%?!0M<1KX!%I,5KJ!sb&KX!%I,5KL!sD-!%I,$KY!sG0NQ!s72P!sX,!%I,4!vg%!sD&!%I,9KZeQKZeQ:DQKX!wK&IO3SK[eQK!vX$!%I,I!4mo$K\Q!%I,'g!%EC&K]O2SK^Q!%I,:!sa&_Q!%I,'!sa,`O2SK!$VC$IQ8iQ!%Hs'!sI,bO2SK!3w<0!%7,$!s~&d!#E\'!s[%hO2SKeO2SK!3w<1]!s[-g!#G3'!#I<$OO2SK!s`$i!u81|!s[-jQ!%Hs'!tm,kO2SKlQ!%Hs:!sa&mQ!%Hs'!sa,nO2SKo!t>1Lp!#J>&SKp!#IZ'!%os$!ts$!{~$r!s[1Y!s[-sQ!%Hs'i!%Hs&KtO2SKu!s[0?!u/$vQ1MQ?k!%Hs$KwO2SKx!t&1!#Kw+SKy!#H{'!t&$63O2SKzO2SK!,u~%K|O2SK}O2SK~O2SL0O2SL1O2SL2O2SL3O2SL4O2SL5O2SL6O2SL7O2SL8O2SL9O2SL:O2SL;!%HsK!%B:8!%Hs<X!%Hs9L!2y2$!%HsD!%FA9!%Hs;V!%Hs9L!2sP$!%HsDW!t?9!%Hs;W!%Hs9L9Q!%HsH!%?r8!%Hs9!%?b7K^QL8!s/$\QK]!,W4&!%Hs4Hv!|\&i!#8R'iO1!&6#,!%;}1k!#TH'iO1f9f=fVfj!%;}$U!%Hs9L7Q!%HsH!2:Y7!%Hs7!t{1!#Gb1k!%Hs-!tp%b!t,%!%Hs5KaQL6!s/$_QK`!%GM+!%Hs2!vF:!tI6!%ec'!tJ&!3MH%T!%Hs6KcQL5Q9yQ8iQK!3MH'!%Hs:!t?1}!t5,V!t/%!%Hs5KfQL!s/%dQKe!z32!#7Z'!t#$!%Hs,!7e1$2!sD,fM!wa8!%Hs6!#YN$!s`,!,2>7KiQL3!s/$gQKh!te6!tU'!%Hs-iO1f!3jc7!%Hs7!tV&!s`;!tV&lQL2!s/$jQKk!wD'!%Hp%Hv!xW/!xN,|!xN1b!%HpN!yJ;!sz1!x=%!%Hp8L1Q!%HpH!,Sq8!%Hp0!{<;!%Hp3!yz&U!%Hp6KoQL0!s/$mQKn!%Uf'!%Hp3!#3q:[!tE4!#3q,Z!w31j!3az$!#3q7KrQK~!s/$pQKq!yk5!#=\$!%aF&!s5,p+02c!ynF!sW+!scB!t\&uQK}!s/$sQKtfC!sy'!%Hp5!sy&Y!sy-a!sy8xQK|!s/$vQKw!uW5Hm!%,[$Hm!1g3+!uF1!%Hp/Hm!sR8!t:&{Q!%38$KyQKz!vk6!wi+!%Hp,kO1fC!tH9!%Hp5!um&!s`;!%HpY?l!%Hp$L!%>s%L<!%Ce9?l!%Hp$L!,:|%L=!sO>CO2SL!,:|%L>!sO>DO2SL!,:|%L?!%Hp9?l!%Hp$L!,:|%L@!%E09?l!%Hp$L!,:|%LA!tI>GO2SL!,:|%LB!sx>HO2SL!,:|%LC!sO>IO2SL!,:|%LD!%Hp9?l!%Hp$L!,:|%L!,:|:?l!%Hp$L!,:|%LF!tI>LO2SL!,:|%LG!ul>MO2SL!,:|%LH!sx>NO2SLI!sO&I!tr>OO2SLJ!sO&J!%Hp9?l!%Hp$LK!sO&K!%Hp9?l!%Hp$LL!sO&L!%HpOLMeQLMeQ<kQ?l!%Hp$LNeQLN!%Hp8Hn!%Hp&L!,7v%LO!%HpBHn!%Hp/LP!s_&P!%HpBHn!%Hp&LQ!sZ&Q!%Hp9LReQLReQ=EQ?!%Hp%LSeQLSQ!%Hp-gQHn!%Hp$L!'-70!s?%PO4SLU!s?6RO4SLV!s?6TO4SLW!#M-$LXO2SLY!%HpK!#LE8!%Hp<X!%Ci<HrO!&9M'o!%Hp3Hn!%Hp;!u<%!%Hp%!s1%!%9f3LTeQ9yQLUQL!,/9$f!%Hp+=jQ!2S16!%`K1SLZ!sV'!%Hp;YO4SL[!uW;20QH~!%<o$L\!ub,~!2PH/L]!ue'!'2m:!ue%x!ue,!'2m5LU!ue%VQLXQ!%H{H!%r38!%H{<Z!x8>{!uT,z!%H{3Hn!%H{;!uQ$!%H{&!s1%!uQ5!,4K$!zo$Q!%H{=g!%H{0L^O!%H{A!%f'2!%H{$L^!%H{/g!%H{%!x{+!%Hc$!xc1!%Hc-1m!%Hcg!#zd$!%Hc15O!#z5&!%Hc06O!#3e&!#ha'!%Hc57!%HcAHwO!%HcE:!%Hc6!/Hb$!%Hc'@wO!%Hce!7>U0!s;/}!s0'!%Hc0Pfm!%Hc~!%Hc^L]!zs;1aQL\!%HH=g!~y&!%HH7!sC$!%HH&!s1%!|N5W!%HH8!sb%7O4SL_eQL_!%HHYt!$S'&SL`!'>812iQ@8!%HH5h!'>8~!'>8H4!'>8WLaQKG!%JL7!s@$O4SLbO!%JL9!v<%!%JL58!1dJ4Lb!%JLH;Q?mQLaO1SLcf!'>@=LcO2!'>@&L!5&&$!%D]$!1ILCLa!%D]+!'%<+!%D]';Q?v!tO&eO!%De&!1I:&y!s@&f!%K%IA|Q!u=0!tx/!#q^$m!%K%A!sj%a!%K%6k!z:&j!$cj0!u@'A|Q!u8,A|!sP%!u0:Q@Df!%H^-I!u,=!1CkA@I!w#0>!w#5I!te-!1?w&!te4!tW'MQLc!%H^,!tW+4G!%PKE!tW/!%PK+!'<l'M!tW/!%PK%!tW2Q@U!%Fe$ELQLc!%Fe,!tW+@G!%KhE!tW/!%Kh+!&>u'Y!tW/Y!s\%!tW3!tE3J!%KV7!tE+1Q@[!tE0!%Kf+!1>^'[!tE/[!s\%!tE0Q@c!%E>$!tE,!%E>&6!zuA!'BZ$!tN/!%Id+!16l'f!tN/!'BZ%!tN11!'B-2!sx/!%Ii+!12^'k!sx/!'B-%!sx-Q!%J%J?~!%IEH@4!%I:+!1``C!u@+7QFS!u@0!tI,!':V'U!u@-!'AZ&!u@0!s`%!%Hq+=!0O#+9!$o@;=!%3u>Z!%3ua=!%3ul=!%3u_=!%AoaLg!1$&2!w,/!wg&[!0|H,!'E/&!%Ao4!0a>,!0|-,:!wg<>O!%AUE>!%AUh>!wvm>!wv`>!%AUlLg!'B&2!%AU+!%KK+!%AU+!0T~@!|9<e!wAb@!wAm@!wA`@!wAVSLh!$yo4!'F-1!0mS,!0v{,!0\H@!w4;Bk!w4b?!w4m?!w4`?O!0vifLhQ!%;D+!%O9+A!0Y}1!0vE6A\!%9;+@O!%9;&!s0$!x}'f[fZ!%9;-!|D-!0X6/!%8{>!%G+,!0sA,?!%7-N!+oH$3!#<_+!%@n7B!%6n8!0s>L!9Y7$!%@a>BO!#TK&!sR,!0s>b!%S;,!0r|,>!v>OB!v>,!%3P=A!v>?!%3MFA!v>5!%3G1A!v>+!sR,!+G['L!0Sb&!0qV7A^Q!%6y+!{//?~Q!0_e'!tG&!0o5+^!%6l&Lj!v;+QA^!v<0!tY$SLkO3SLlQ!+E1@!7w&5SLm!vE-!+E1E!7vz5!+E'1!#[&/!vE'!0m~0LnQASO2SLoO2SLpO2SLqO2SLr!%6NH@!%4_$!%Q?$!vk+!0lF,!%Q<@!#4\%!%4_,CO1!%4_OC!%4_RC!%4_3CO!0lFuA!%8i%!+~Y%Ls!v;+D!%XuI!v:5D!v:RD!v:SD!v:4D!+AHFLt!v=1!%;/EB!yN%!7xC1EQ@sQ!%J8'!#={%!%8l1!vh/Q@sQ!tK+!'V'NLjQLr!%8l%LlQLq!%8l%Lk!0ig'Lp!%8l/>!%8l-5!'V=-LmQLo!'V=%!|\$Q@4QAh!%0+%Li!'V&3!0gM1?!'V&-2!'V&~!'V&~!'V&b!%,A[E!%,A$Lu!%,AdLu!%,A7Lu!%,AOF2B!'XB$Ff!'XB>!um$!'X<E!0huEEO!0hu-Lv!0hudLv!v$%!0hu1Lv!v$PG2O!v$%G!%37f!7+\:Q6M!0ks+YO2SLw!uw;!7&64!7%r-!7%I-Lw!uw&!7$80Lw!uwPH2W!%3<$!$cQ$3BQ6`!'[=4Z!$VF%[!'Wfk\O!%D9>!sE-!$;,$!s6,!$AN$!s6-]!sV2|!t,2!'Wf6!sU-Lp+!70n$!s6&Y!s61!%38'^!'Wf&Lx!sQ'[!sQ+!%DKXLyO3SLz!%6~c!0\z'!6oi-L{!'^X$L|O3SL}O3SL~O3SM0O3SM1O3SM2O3SM!$lf,Z!%68/^O1QLxf=!%682^O!%68H[Q!',F'!yR%\!yRl]!yRA]!yR2]!yR2]!yR2]!yR2]!yRA]!yR2_!yR2_!yR5_O!+S;4!sN%!yOYM4!'^7$M5!%:4DM4!%:4>ZQLy!%:4/LzQ7TQM2!y,0!%:4,^O1!s0,f;!%:4/!sB$!%:40_!%:4C`!%:4<^O!%:42^O!%:4;`!$3J&!%+rQ!zf'M5!%:4DM4!%:4>!vj%T!vj1\QM1!%:42^!#Zs=Lx!%:4LM6O!%2D,Ly!%:4$M7QM7!%,j/!tg%\!tg1^QM0!xS0!%:4,^!#XG&!xS$>!%:4/!xS1Y!xSDY!xS=Y!xS4Y!xS5!%:4/!xS&V!xS^1i!xSF]!xSB^!vj1eQL~!xS,M6!%:<8^!%:<TM8!xP3dO2SM9QM9!xP6e!td1kQL}!td-8!%:<;^!%:<_^!%:<aLy!%:<$M:QM:!uL6k!uL1nQL|!zv0!%:<,!zZ$!s0'f<!%:</!zv1!#7$&!%:<A`!%:<<!zv0!s8-!sn'!%:</`O1f8!zs^!%:<CM4!%:<>!vg%n!vg0L{!'G{4Ly!%:?'Ly!%:?-!$~v/!st$L{!st0!'H$6Z!'H$;!7F/$M;QM;f:!wl&M;!we,!sX5]O!'H$D^!'H$?M;!%,-'!s1$!si%!-pb-p!-pe7!#@@$!/,`-!/wp'9S!/wp2<EO3Q9T!#=J%!/x`6<EQ5?O!6=ZO6:f7!/G@,!/Fn,!/Go79U!sU07!-EK17!/xX%7O2O4!sF-!sL3CZ!0QR2!-EnD!0;::_O6SM<!-}9Z!/uT\D!%'h%SM=Q9bO7QDh!-~h[!t>F9^!t>+>QDi!/#{\!/TM8<O6SM?QC^!%/RE!/z;~!s@<|!u0;=O6O7SM@!v0F!0bT89_!-J^A^!5Bc,8O2SMA!%1S&7SMB!tD+!/zu0!-}Bbi3I4__x7!s4$!%B~$!-}P5i3J4__p!sx$3J!#3wG<0!/N{+MCQ1!$X^,1bf7!7a^$f8O2f9O2Q1IQ9Pf;!s0$f=Q1Jf9!~<$!%IJ+f5f9!sW$!/{d&:!s]%1M!6?j%!s3&20f6!sB$25O2fA!sj%!;c:%f9!/Pd$!s3&f:!$3O&!$Qv&f8f9O2SM!$^+%MD!#FE%!#mW'!s+M!/$0G3I!s8$!/$65!sD$J!$uG$1!%Lx&^O!$m;&^!#@2$M!#=2+!$eX%MQ6PQ1!19j&P!#9M+O2!sa,!su/!$nE'!7s-0`!#:U'!#:1-f2f7f8fKfSfWp!6aR&UOD!#>SX!#>2%wO2!'YzDM4!'Yz>ZQLy!'Yz/Lz!%8&6!%7&+!sW$!%7z'M3O3O4SMEeQME!%7z2[QM4!'Yn4L{Q9tO3O3SMF!%8,0[QM4QMFO4SMGeQMGQ!%8,1]!%8,$MH!%8,7]!%8,$MI!%8,$MJ!sG6~O2SMK!%7d$ML!sG5:2O2SMM!sG&N!sG54?O2SMO!%8,$MP!sh6!tp$QQ1aQ6PO1O3SMR!$^~$MSO2SMTO2SMUO2SMV!%7o$TQ9yQMJQMVp+02S!s4$LQMUp+02R!s4$NQMTp+02Q!s4$PQMSp+02P!s4$RQ2qf6!%7o;MHQ!%7o-]!#Y{k^O!#Y{?!sE,!|>,!se&^!s62]!sV2|!t,2!#Y{6!sU-!#UT&!s6'Y!s61!#Y{'`!#Y{6!sN$!#Y{YW!%;B5M!%;~&MW!%;B5MK!sD-!%;B$MX!sG0MQ!s72O!sX,!%;B4!y|%!sD&!%;B9MYeQMYeQ:DQMW!xq%:IO3SMZeQMZQ!%;BL!7i^$M[Q!%;B'_!%7j&M\O2SM]Q!%;B:!sa&^Q!%;B'!sa,_O2SM!s[2}!s[-!63j$}!s[1bO2SM!%;T6!s[&!%;T,_!%;T&MeO2SM!%;T6!s[&!%;T,_O!%9_%M!s`$!%;T6!s[&!%;T,!tm,kO2SM!%;T<!sa&!%;T,!sa,nO2SM!%;T6!70[$M!%;T,a!ts+qO2SM!%;T6!s[&!%;T,a!%;T&MtO2SM!%;T0!|:+a!#ic&MvO2SMwQ1MQMv!%;f$MxO2SM!63i1[!t<-z!#<J+a!%;f&M!tA$|!#5^%}O2SM~O2SN0O2SN1O2SN2O2SN3O2SN4O2SN5O2SN6O2SN7O2SN8O2SN9O2SN:O2SN;O2SN<!%;fK!5c67!%;f=P!%;f9N!5B8$!%;fD!%038!%;f<N!%;f9N!%=#$!%;fDO!t?9!%;f;O!%;f9N:Q!%;fH!5H27!%;f:!5F$7M]QN9!s/$[QM\!%8F&!#GC>!/Zp5!0},'>O3SN=O3SN>!6x/2N?!#Sc>;!/s}1!#SK%V!/lK0f1QDwO4SN@!#RbB!#RF[M>Q5~O7SNA!#NzC!0#O|!/l4Y!/~q3!v;;!#NI+;rO8SNBO8O8SNCO!/lYu!ya?66!#Mx+NDQ1IQ67f6O2SNEQ!#ML'6!/^h%!0#;&!6fS-!0#;+!#M6&6!#M6-6f7O3!/m89SNF!#LdV!#LX6f!0#F-!#6s&c!#6s&NG!#9U%aO!%8%-!#Ks0cO!%8O&aO1f5f;fb!/mG$Mp!'c_::`QN!58%$!%E$D!/KG7!#Rc1!#Rf8!0#G4N>!0#GBDd!/\L+\f6Q!02_$!}i|!~$;=Q6AO7!#\a$!~k\!#]B]Di!#[lG!#[J[M?Q!#ZkF!~L/W!#Yml!~N<B013Ji3K4__p!$9T$K!z$H!~_%!#@[+bf6!0Uo$f7!#Y]$Q1IQ5X!#Y+%f<Q1Jf8!8<[%CeQ1If?Q1IQCff@!~q17!~q/7f8O!}L$HQ1Mf7Q:O!#XjQ!/Yn[!sD$J!s+$Kf!%O,&8hQNGQ1M!%bb+a!#X''!#CO$NI!5R3$NJQ1JQNI!#I1%!sC&K!s\7!#Xa;c!#XW-5f:f;fN!'hA$L!#3m$C!#>_5`QN7!s/$^QM_!5lo3!x:6!#>$3!0'@,9Xf5Q!5~nH!#i=9<4!/-{x!#gc$<!1F^'!0'O~!0'O-!0&P,!uD;!#ed8<4!uGA!5xF$!#j+'!/i]-!0'`}!y/@DQ!#=o-2!6}^&Q!#<ylSNLf!%P{,NG!{|J!|c+f5f;fV!{{0!#<j5McQN6!s/$aQMbfX!{{V!{v&W!0;`19U!#G01!#F}0!5ujF!#<7D!#F[D!5v4}!#F[Y!5v4&!tD+NBO8SNM!{,~!{,:!#lz$5Xf6!#lK-3f2O2f6O3Q9PQ9iQNH!03_~@!{L3!{BG!{r,!{L&^!{LBfQN5!s/$dQM!%^s;!t#$!%^s,aO!$Tu$!sD+fE!#Q\7!%^s6!sb$!s`-!%TA7MiQN!s/%gQM!%^s;!#Z6&!s5,fF!tV9!%^s5!tV&!s`;!tV&lQN3!s/$jQMk!~a2!yH0!93K+!#RZ55E!1D'%!6%F/!1D,$!#GZ~!#GZ6!#|MF!4CP&!/Ce%~!#H+^6A!sdE!1CkD!#F`,5P!#:wa!~j1!x<8!#F#4!8\0%!/E[-5Xf8!0Hc%!#E^&5!#E^-5f6!#E^$NQ9h!#3#]!~y0f0QNGQNJQNK!#;>-!~q6|!~g,:f;!+/2&<!|,5!#5_-!v#3!#P&'N=!1Y>F;gf4Q!61R%!{C~!#Zb$!0+{_C6!#9^-M!yelB!#M7+!vv?!#XY'!0+@$f7!1JD$!:hW&!5uL/!1J>'NNQ!5u;_!#}X?!#9`&!#Ku%!#9c>!yp-;fNp!#9W+>!#6@4:sQN!#gd$!%l5DM!#Wi?!v[,!5u2K3Q9Y!#W>~!zE$R!zE]!68k;!04B?!8|U&!#Ic+!04BX!#5^B!zb+!8xD$f!78c$!04=%4O!04=24!#Tu$!zh$!043M!#542!%qd$NG!%p12c!%qZ-5f;!yG%!%xV5MoQN1!s/$mQMn!0MA3!#I/@!#hEf!#HID!03S,!#ehxQ!#M:$!#c8&NG!#bX+!#b~@Z!~9/!+GZ%!#b~<MrQN0!s/$pQM!%t5;cO!%t5/c!~K%[!#C0E!sW+!scB!t\&uQM~!s/$sQMtf;!sy'!%t55!sy&Y!sy-Y!sy8yQM}!s/$wQM!5x858D!$$x$8Df<!uF9!%t5/8D!sR8!t:&|Q!%^J$MzQM{!t:2NG!wl,f;!t99!%s~5!u^&!s`;!%s~Y!$-`$^!$-`k!$_o,!$-`6!$`F,}!s61!$#_+!s6&]!sV2|!t,2!$-`6!sU-!#~+'!s6&Y!s61M!-hq/!s?%B!~<$!$-QRNO!%w`$N!%n?%NP!%rU9NO!%w`$N!%n4%NQ!sO>CO2SNR!sO&R!sO>DO2SNS!sO&S!%w`9NO!%w`$NT!sO&T!%sx9NO!%w`$N!4mu%NU!tI>GO2SNV!sO&V!sx>HO2SNW!sO&W!sO>IO2SNX!sO&X!%w`9NO!%w`$N!5r$%NY!%ul9NO!%w`$N!5r$%NZ!tI>LO2SN!5r$%N[!ul>MO2SN!5r$%N\!sx>NO2SN!5r$%N]!tr>OO2SN!5r$%N^!%w`9NO!%w`$N!5r$%N_!%w`9NO!%w`$N`!sO&`!%w`ONaeQNaeQ<kQNO!%w`$NbeQNb!%w`88E!%w`&N!5qu%Nc!%w`B8E!%w`/N!&f'%Nd!%w`B8E!%w`&N!5r8%Ne!%w`9NfeQNf!01m$t!%w`$NgeQNgQ!%w`-_Q8E!%w`$NhQ!%w--!s?$EUO4SNi!s?5=TO4SNj!$0g$Nk!%wBK!$/y8!%wB<P!%r0<8!yo$!&f_$F!%wB38E!%wB;!u7%!%wB%!s1%!%h`3NheQ9yQNiQNkQ!+A4HQO3SNl!uT7!%wB;QO4SNm!uW;!$H=$8E!&hr$Nn!,4U0Nn!+AG,No!um,!+AG:!x?%f!um+!+AG6Ni!um%jQ!%tw@_!%tw0NpO!%twA!+`z2!%tw$Np!%tw/_!+>t5!vp8!%u7$!vX1!%u7/e!%u7f!,?7%>XQIuQ!%u$3!1E?%!%u$A2o!%u$A8pO!%u$E2O!%u$5!&s^$!%u$+WO!%u$S!#J]/!0#$>9G!$a71!/~s~!/~sEMA!/~]~!/~]%!#av$!$Zr'!#R{0!/~]Y!&eW0>}Q9e!0jK+!$YI$5O2Q!/~;M;f!0Rx,:!&=-/!s5$!%yw0LfR!&e`/!+C\~!+C\]Nn!&,k$NqO2QNo!#=z$!#4661aQNq!%z:=_Q8E!%z:;!sC$!%z:&!s1%!#5i4j!%z:+!%z8+!s`$!/}r55O3O3SNrO4SNseQN!/}r5HIQ4!/|tY!/|@+SNt!%wI%Nrp+02aQ:>!%ze5`!%ze%!/{R9!/zw~!/zw+!sA27mQ!4qo$!s$=SNu!/{5?WO3O3Q?[!/zt+E~Q?`O3O9SNvQMF!%{G7!s@$O4SNwO!-:Y:IQNt!%{G5:>O2QN!+Fm0Nw!%{GG<XQ?mQNvO1SNx!%{G>NxO2!%{G&N!$\m&!%yM'd!%yMAaQ<XQNv!%yM6b!xz&a!%J00!%wf&<XQ?v!to&!++i'<!$NM$Q?y!s@&{O!%wv0!}r$!%{g5=GQ!u]0!u@5e!u@Bb!sj$!u@8c!u@&b!u@9=GQ!u8,=G!sP%!u0:!%G;KJ]!%FfHJ^!%F[+!'oO>!+Fg0KX!vM=!3%#1!vD1d!sa$!vD,!u&-!v,'KX!v,-!&n>$d!v,5!tW&?lQNx!%}/,!tW+4GQ!4cK+!tW6e!sa$!tW,!4c#,!%}/&?l!tW-!4bm%!tW3Q!'TyJJ]!'TGHJ^!'T<+!wVD?jQHnQNx!%~O,!uw+@G!4UYE!uw/!t|,!,>F,!uw,!4UY&!uw3!tE3J!&-yE!tE-!&-y,!%~O';!tE/!&-q%!tE0!w<?!3$a/J]!3$5HJ^!3$&+!w<D!ue0!&#o%2n!~}BlQ@I!un0!tu,!&#o'I!un/!&,h%!un1!&,13!sx/!&,1+!&#o'M!sx/!&,1%!sx-!vf@O!vf2!+S\FJ^!+SQ+!z|E!u@'oQEL!u@0!tI,!,DS'Y!u@/Yp+030!u@1!s`%!&,5+!+B`,1!%_<;5!%>Y=@!&#ob5!%rNl5!%rN_5!&#oaN|!&#o2!w,/!wg&[!+B`,!-Q''!&#o3!-O~,!+BF,2!wg<6!wg>F<!wgb6!wgm6!wg`6!&#`lN|!+B7;!&4j,!&#`+4!wA<8!wA>>!4%$b8!wAm8!wA`8!&#`VN}O!+B:M4!+B:%!sW%!wJ+!+B7,3!wK<7!#4O>d!wKb7!wKm7!wK`7!&#wgN}Q!&#w'!&<D,!+9',5!&#w:!{a6!tt&!%p{,8!t]$O2O!%p{I8!%p{R8!%p{38!+<=BN~!&&$+!tn$!tx,!sg'fSfR!3vz-!~d-!v8,!~e-N~!vy/!&&==!4$$,1!+3m+7!%~}N!0:w$3!#?,+!&&=1!+a71!+9|,!&&4F!+{W$!&&4>:O!%{U&!sR&SO0!&&74!+=W?!&&76!48},!+7#,6!v8O:!v8,!&&7=9!+=?>!&&7F9!vA5!&&719!vA+!sR&SO!&&:-!vA'q!vA5!#5$89!|j89!|jR9!|jS9!|j49!+<CD!#r}$!#3X5!xB+5Q41Q!|>/!ve%!&+U'!t,$3@O3S!sB+3pQO2!xZ0!vw$SO4O3S!;zS$!&+U7!+mO10SO6!xZ-!&+LE!;9\%SO7O3SO8!sW-!&+R08!x`+!sX+9O3SO:!/JW$O;O2SO<!xi'SO=QJ_!-U{+O>O2SO?O2SO@O2SOAO2SOB!&+jH8!%~B$7!#;o0!/JQ,!44e@!ym5;!ymR;!ymS;!ym4;!&+jS!+>UE9!&+j%!4<`%O!-\2+Df0Q!4/M'!sw&!&&LE:!w0%!;7@1EQF~Q!3|p'!#@g%!&&L1!tJ/!sU$!tK'!+<:NO3QOB!&&L%O5QOA!&&L%O4!&&L'O@!&%J/6!&&L,2mQAHQ!/EA&O6QO?Q!/Dl$O=QO>!+;s&MQO<!+4p%!/D?17!+;ik8O!$5K>!sE-!|_+!se'^!s62]!sV2|!t,2!+;i6!sU-!{k$!0Hh,Y!s61@!4Va0!s?$!$5KXODQGmQNuQGj!{3$1Q1pQGo!+;m$Gq!+;b-O8QO;!wH'!/CH&!sf,r!sf&O7Q!/C>'O7!/C>0O7!+;\0O:!/C7+!/Bg'!sy,v!sy'9Q!/B]'O9!/B]0O9!+;V'O!/E}$E!+;V$O!%^-&!+;V&O1!/B]'!tP$!+;V&!/BE'!tG,z!tG&G}QG~!+;P$H1!+;E:!+;/$!/A&~!/A&~!/A&bQ!&'X]E!&'X&OE!&'XdOE!&'X7OE!&'XOL2W!&-Q$L!&-Qf!#7I+2!<EG%2!<EGD2\p+02ZO2SOF!+ew>2!<EGN2!<EGG2!<EG?OF!+eoN2!<EGC2!<EG'2!<EGAOF!x3PM4G19'!z^$Mi3N4Hout!s4$N!wy$!:i$$I!s+$Ri3O3Hla!sE$Oi3P3Z!$%q$3Pi3Q3C8!{S%Qi3R3C6!~`%Ri3S3C!/N|%Si3T2C!sL%T!xzJN!xz&M!xzEQp+02OO2SOG!xz@M!xzOQ!xzHP!xz@G!xzPP!xzDP!xz+P!xzBG!+EeO2!'~51!#5J'0!#5p8i3U5Routp!~d$U!sUC!s+$Y!#6G6!s{1V3Rin!sy$V!sSC!s+$W!sLHS!sLHT!sLHX!sLHU!sLH!uZ@2!v/$W3Z88!v/$Wi3X3Z9!%3z$X!wfEY3Z8!&;|$!w>FZ3Z7!x}$3Z!sSE[3Z!9Gl$3[!sSE\3Z5!u&%\!sSE]3Z4!ud%]!sSE^3Z4!uW%^!sSE_3Z3!uW%_!waG3P!syE`3Z1!uP%`!sSEa2Z!uO%a!sREb2Z!uN%b!y6Ec6Mmap_WpB213ci3d!s6%P!s6$di3e!s6%S!s6$ei3f!s6%Z!s6$fi3g!s6%f!s6$gi3h6Mleft!41n$hi3i5Mou!s5&ii3j3Mfr!s3$ji3k3Mz!42Z$ki3l4M!#95&li3m4Minp!s4$mi3n4Mwin!s4$ni3o6Mcode!s`%oi3p5Mwor!43t$pi3q5Mle!43Z%qi3r3M!43L%ri3s4Mrod!s4$si3t3CS!449$ti3u5Csp4!#BX$ui3v3CP!v3%vi3w3CI!s3%wi3x3CI!v=%xi3y3CS!s@%yi3z3CS!s@%zi3{3CSI!s3${i3|3CZ!sM%|i3}3CZO!s3$}i3~3CZ!sM%~i403CZ!w0$40i413Cf!sZ$41i423Cf!t%$42i433Cf!sZ$43i443Cf!sZ%!#F|$Ci453Co!s`%5i463Co!s`%6i473Co!s`%7i483Co!s`%8i493Co!xC$49i4:7Cno!;62&4:i4;6Chook!vs$4!'\_$M!s+$!#>$$!uD$2!%m;$!,`F$!,`1$G!s+$Qi4<4Cre!st%<i4=3G19pB014=i4>3G11!s3$>i4?2G!{L$4?i4@3G13!s3$@i4A3G27!s3$Ai4B2G!}A$4Bi4C3Hws!s3$!3X2$Zi4D5H!9Tf&4!3XA$Pi4E3Hno!s9$Ei4F2RI!s2$Fi4G2HM!s2$Gi4H1!s1%!+:'$w!s+$vi4I1c!s=$Ii4J1!t;%Jo").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_ret : forall s c r R M,
    LMEM v (mkW s c r) M -> RINV NI NO r -> - 2 ^ 31 <= ir_ret r < 2 ^ 31 ->
    getr R 2 = zw (cv_sp v - 256) -> getr R 11 = zw (cv_flush v) ->
    getr R 23 = zw (ir_have r) -> getr R 27 = zw (ir_ret r) ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x27a0))) M s6u_rom) (mkst R1 (Z_to_bv 64 pc6_ret) M s6u_rom)
      /\ getr R1 10 = zw (retv (cv_flush v) r) /\ getr R1 2 = zw (cv_sp v - 256)
      /\ (forall rg : reg, reg_in rg [10; 11; 12; 13; 27]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    ltac2:(KReplay.run1z (kr_t_Infl6B ()) [] "#-pcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g001Pg002hg004@g004lS10g005JS11g005oS12g006TS13O1O1S14O1S15g0079S16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007\S1?Q!sv&8!sd%@O1pB1!tv%8>p,1vg009JS1Af4f3f2O3f0O3g00:_S1Bg00<2S1Cp,1vO1g00==S1D!s4%f3!sN$B3S1Eg00BNS1Fg00EZS1Gg00F7S1Hg00E<S1I!u6/JQ1IQ11!s%-!s?&KO1S1LO1S1MO1O2S1NO1S1Og04f7S1Pf4O1O2g00D`S1QQ!s7%Q1NO2!s<$>HS1R!un%NkS1Sf4g00OlS1TQ15Q1Jg00POS1Ug00PkS1V!s<%O2dO3!sf$QNS1Wg00RRS1Xg00RoS1Y!u`%Q!u7&2Q!w/%ZO1S1[O1S1\O2S1]O1S1^O3Q!tN$Q1Sf5Q!tD&!u_%!xL$_O1S1`Q1UQ!tJ&`!tJ&Q!tE$VOS1a!t=%O1S1b!su/6!su1!sp$cO1S1d!su-d!su/2b9S1ef7O1O1!sp/7!sp11!uJ$!wH,fO1S1gO1S1hO1S1i!t,-i!t,$S1j!t0$Q1Pf!yg$!xq$ZLp,1vp,1C!vh$[XQ1Sg00\XS1k!v`'!tE+3O1!s}-!s7%!u1&!yx$]c!ss,Q1EQ!yk$^nS1lQ1lg00_Kg00`YS1m!t;$ahS1nO2Q!wr'!s[&Q!s7+Q1HQ!z2,MO1S1o!yu%pO2Q1Rg00>bS1qg00c9S1rQ!xd0!|q$s!t8$BjS1tO3S1uO2S1v!s:$cY!t{2QQ1tg00UDS1w!t_3lQ!s:'!yg-!s%%K!vj$1S1xO1S1yO1S1zO2Q!tq&Q1qQ1r!sd1!~_${O2Q1t!vY$2g00dd!t\9T:S1|!t\6|!t\71!s/'y!t`%}!ti%!s3%~O2S20!tf3!sn+s!t^1en!t^9g9S21!t^'S2!ta-!s='Q!#3y&!u{&S23!xz%!tz$7O1S24!sJ-S25!sg$!s7&!~s$S26O2!tW&hD!tW9iOS27!sk,8!tW-!s=&Q!#5D&!tW+9!tW't!sB-S2:!s_$D!tO-!tL+jZ!tL2F!tL%keS2;!w]5!s:'g00M`S2<!tN0g00Km!sR$!wD$!sD'!w<$S2=!s=';!s=-!t&&!ul&Q!sw/F!sg-!|4%d!u+%!sU-!tp-!x_'!t,,!x_/!uf+m0!uf6Q!#54'2S2>!s:$!s7&!xA$fO1S2?O2S2@!sj$n>!vR9oKS2A!t`,QQ!s4'!~E-;O1S2BO2S2C!t`%10X!st2!sw+11fS2D!sw0!x2'!sd%!sU231S2E!sU0E!sU5!sR&4<S2F!sR0F!sR0!tk&5H!tk,g016WS2Gg0173!s=08?S2H!~a-z!s<$9K!uO-2H!}A-~!sF$:W!uo/!x?$!|D/IQ2H!}&7!#>`&1;c!sf5!{[-J!sf$!|95!sf+<o!tn1!yP+!zD,g01>;!ua0?HS2KQ1X!s%$!#73'mO2S2LQ1nO2S2MQ1lQ1m!s4&N!v604g01@I!tF/KQ2MQ2N!v<04g01AV!sL/I!sO,!v154!uI+B!v1/2J!s[-!u~4!s[,D0!t^7!v+54g01E=!sR1!uR-!u84FJ!sR=!u;6g01GW!sX>!u85g01Hd!sX>!u88J1p!vv3!u/-!v|@K!~V/!v|%!sa0!w&>LK!tv2!s^/!tv8MX!sX1!tg4!v0:Nep!yN4!sa5!tA5!ty+P2p!yZ4!t83!sg@Q?!sg-1F!#@{9cO1O1!#3l%RL!sX120Q2M!s@$S[p,1vQ1Af\f[fZO3fXfW!u^$TgfXO1g01V7!sI']f\f[O3S2OfYfX!sL$WBfY!w3+g01X!}E-!#94+g01YXg01[2S2PQ2O!sQ$\!#5u'!sp$]Q!t5'^f]f\O3S2QfZfY!sC$^^S2Rg01_aS2SfZ!#@OB4O1S2TO1S2UO1O1S2V!v'%S2WQ1Jg01`mS2XQ2Xg01aLS2Y!sL%Z!#By32Q2T!sB%[O1S2\O1S2]O1!u6$akS2^Q1qg01c=Q2PQ2Q!w9&7g01dU!uE'_f^f]O3S2_!w$$4Q2RQ2Sf[!u;C!s+%fO1S2`O1S2a!#Bj+!uB%bQ1JQ!u'811Q1!#Iu$1S2cO1S2d!s4%Q!u$'eb!u$$_!u$-g:!u$'`f_f^O3S2e!x_$!u$'\!u$E!w6%!tu1fQ24Q!w4$Q2ZO1S2gO1S2h!sg-1!s/1_O1S2i!so1!u/+hH!u/$e!u/-ia!u/'af`f_O3!yV$4g01jmS2jQ2=O1S2k!u<&^!#@P,!#KX%2XQ2Y!|z-!t;+kFQ2PQ1Afbfaf`O3S2l!tF'!}D+l`!tL$2l!xU$4!t4,1!t4:!#3'+!t4&mkg01oDS2mQ!t-,g02!#@G$Q1AfcfbfaO3S2n!w`$!t3'_!#3?,!t31g00@\S2og021dS2pQ2n!vd/238Q2m!s;&!t<&4R!t<'dfcfbO3S2q!vm$4g025]p,1vf`!s\$q!#O`$26g!sX'efdfcO3!vC$4g0282S2r!sX$aO2g029?!sP'ffefdO3S2s!uI$4g02:LS2tQ2SfbQ1lQ2L!y/,!xs'S2uO2!yY'!s%%hO1S2vO1S2wO1S2xO1S2yg00W]S2zQ2pQ2s!sb$5g02;N!tL'gfffeO3S2{!uY$4Q!tG%c!tG'zO2Q!sm$Y4S2|!sm${!sm+<\!sm'hfgffO3!uk$4g02=jS2}fd!#=o$!v9$>n!sR'ifhfgO3!um$4Q2}fe!#@>/3g02@<!sS'jfifhO3!tt$!sS$f!#>3/3g02AJ!sS'kfjfiO3!tZ$!sS$g!#:P53g02B!y^+lfkfjO3!ta$4Q2kQ2}fi!#9b53!{D%f7Q!x5&i!#F[%q!yU$4gNg03l?S2~!s9%O2g03mgS30!s6%f1f0O4g04geO3S31!w-&mQ1lQ1]f1O2S3!w0%4<NS33Q1<Q1SQ!#V/&g02SMS34Q15f!#GQ%S35O5!td%i201opB1120i211r!s1$1Q1E!t4&j!t4%!#4O38O1S36!#3W&S37O2S38Q2y!#Kd+5!sl9ZO!u$$9Q2yQ2W!sL;!t:+L!t2,:O2S3;!t2$G!#6<31Q!#:6&O1S3<!s~Dg!s|'=!t^%>!v`$3@AS3?!#6@01!#6R,oO1S3@!ta'!ti,A!t>C2`O1S3BO1S3C!tu%S3D!uA$!#7_-1!to-!s;-2c!t4%EO1S3F!tL3O1S3G!tN:2\!t9%H!t9'1!t&1!s+$!uG7I!sw;dO1S3JO2S3K!sz$X!#7%,4O2S3L!v%;x!tY%M!s]$!#;B=!s%/h!uc5O2S3N!t2:!vz$2S3O!ti'!#Rw-4!sB%P!uP;[!sF%Q!tn62]!sB%R!uR;:O1S3SO2S3T!{>$b!to;B!so%U!sL$f!sL8sO2S3V!tT3!|p%WO5!sU3{O2S3X!vs=1Q!}^,O2S3YO5!#Vb+!s$3g02POS3ZQ1>!s%$Eg02QIS3[Q2Sg02RLS3\p,2fxfmQ34Q1<!z~1!x/4!zl7O1S3]O2S3^flg02T3S3_O5Q!t#'0!t#%g04i6O2S3`flQ3_O5O!#]N$!#eV&0!#d7+2TO1S3aQ1UO3S3bO2S3cQ1Wg04jCS3d!xt+fnO2!#fC$!sn7J!sf&eO2Q1^O3S3fQ16Q15O1S3gQ1Rg02U>S3hg02\KS3if0g02]RS3jQ3gQ3bQ!s/%!su&`!su&k!s=1I!~h$!sB&l!sB31g!sB+m!sB1i!s=&ng02^2S3oQ3gO1S3pO3!s$'S3q!x/$^RS3rO3S3s!u\,2!#8u$tQ1Sfof1O2!#:4&i222rgpB112!xq&i232R1pB0123O2f!#9{%Q!#9n'oQ32Q2yQ!#9:+!#95$!#902mQ!#8^<mQ!#8N6mQ!#8+$!#7d0mQ3>!s<$A!s<2D!s<$G!s<2H!s<$I!s<2K!s<$L!s<2M!s<$N!s<2O!s<$P!s<2!~u$!~_1mQ!~L7mQ!~<7mQ!~1%!}x-mQ!}m%!}HA!si,n!vo>n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo5n!voFQ!#52,Q3[Q2S!#4#'qQ3^fpQ!#4;2`!s:&!#3>-3cQ1WQ!#3a-r!#3a+3f!~n$!}4'!}'%s!}'/!|}/!|w-!u<%p!xU>q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU5q!xUG!sg+r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ5r!vQD!{~>uQ3^ft!{~6t!{~Fv!{~Bw!{~Lt!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x75u!x7E!se+v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v95v!v9B!{H>yQ3^fx!{H6x!{HFz!{HB{!{HLx!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww5y!wwC!sc+z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy5z!uy@!zp>}Q3^f|!zp6|!zpF~!zpAp+01@!zsL|!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb5}!wbA!sa+~!ua8~!ua8~!ua8~!ua8~!ua8~!ua8~!ua8~!ua8~!ua5~!ua>!zC=p+01BQ3^p+01A!zI5!s=,!zL@p+01C!zOED!zOK!tE&!wY5!t}&!w\5!s?&!w_5!s?&!wb5!s?&!we5!s?&!wh5!s?&!wk5!s?&!wn5!s?&!wq2!s<&!wt=!se/C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud8C!ud<!zXAF!zX&E!zX9E!zXIG!zXEH!zXOE!wY;F!wY;F!wY;F!wY;F!wY;F!wY;F!wY;F!wY8F!wY=!sc/G!uI;G!uI;G!uI;G!uI;G!uI;G!uI;G!uI8G!uI:!yzAJ!yz&I!yz9I!yzIK!yzEL!yzOI!w>;J!w>;J!w>;J!w>;J!w>;J!w>;J!w>8J!w>;!sa/K!u-;K!u-;K!u-;K!u-;K!u-;K!u-8K!u-8!yDAN!yD&M!yD9M!yDIO!yDEP!yDOM!v{;N!v{;N!v{;N!v{;N!v{;N!v{8N!v{9!s_/O!tk;O!tk;O!tk;O!tk;O!tk8O!tk6!xfAR!xf&Q!xf9Q!xfIS!xfET!xfOQ!v`;R!v`;R!v`;R!v`;R!v`8R!v`7!s]/S!tP;S!tP;S!tP;S!tP8S!tP4!x0AV!x0&U!x09U!x0IW!x0EX!x0OU!vE;V!vE;V!vE;V!vE8V!vE5!s[/W!t5;W!t5;W!t58W!t52!wRAZ!wR&Y!wR9Y!wRI[!wRE\!wROY!v&;Z!v&;Z!v&8Z!v&3!sY/[!sr;[!sr8[!sr0!vtA^!vt&]!vt9]!vtI_!vtE`!vtO]!ug;^!ug8^!ug1!sW/_!sW8_!sW-!v>Ab!v>&a!v>9a!v>Ic!v>Ed!v>Oa!uL8b!uL-!sL%1B!$_w,D!t^,e!u$&!$Xt$2`aS3up+01fO!$^E&!$[v$e!s;1!$\k$lQ!sS+!sH1!$PY&!t&,Q2o!s}62|!s}9!sS+!sH1D!s}0R!$Aq$cQS3v!tT+!tH1!t6$!si+Q2z!ss-F!s5,!$X{,!tl,X!sF-!tT/!u?3!v[,dgS3w!sC-QQ!s5+Q2B!t&/tg02f?S3x!sT1!s5'!$PG%!ss-!s$9!zoAg!zo&f!zo9f!zoIh!zoEi!zoF!x^%!yE%h!yr7i!yr:i!yr+i!yrBi!yr7i!yr:i!xD+i!yr;Q!ym%i!ym@i!ym+i!ym1i!ymB!tO3!u:3!u='!xs%i!yh1i!yh5!yT&i!yc1i!yc2i!yc>!wW2j!wW:j!wW+j!wWBj!wW7j!wW:j!v-+j!wWBj!wW@j!wW+j!wW1j!wWB!tO3!u:3!wW1j!wW1j!wW<j!wW1j!wW2j!wW;!~:Ak!~:&j!~:9j!~:Il!~:Em!~:L!y&%l!yL:m!yL+m!yLBm!yL7m!yL:m!w{+m!yLBm!yL@m!yL+m!yL1m!yLB!tO3!u:3!yL1m!yL1m!yL<m!yL1m!yL2m!yL<!w@5n!w@+n!w@Bn!w@7n!w@:n!uo+n!w@Bn!w@@n!w@+n!w@1n!w@B!tO3!u:3!w@1n!w@1n!w@<n!w@1n!w@2n!w@9!}dAo!}d&n!}d9n!}dH20!}dD21!}dG!y5020!y5'20!y5A21!y56!s;-!y5021!wd'!sH'!y5;!sP$!y5<!sn%z!sn-F!s5,!y5?!tO4!u:3!y50!s>'Q!s5,!y59!sO-!s5'!y5/!sE%!y56!vi22!vi72!vi:2!u@+2!viB2!vi@2!vi+2!vi12!viB!tO3!u:3!vi12!vi12!vi<2!vi12!vi22!vi7!|v@23!|v%22!|v8!s=&!|vD4!|vE5!#;\K!vJ%4!x^75!x^:5!w5+5!x^B5!x^@5!x^+5!x^15!x^B!tO3!te+!x^85!x^15!x^<5!x^15!x^25!x^8!vR26!vR:6!u%+6!vRB6!vR@6!vR+6!vR16!vRB!tO3!te+!vR86!vR16!vR<6!vR16!vR26!vR5!|0A7!|0&6!|096!|0I8!|0E9!|0M!vT$8!xG:9!vv+9!xGB9!xG@9!xG+9!xG19!xGB!tO3!te+!xG89!xG19!xG<9!xG19!xG29!xG6!v;5:!tj+:!v;B:!v;@:!v;+:!v;1:!v;B!tO3!te+!v;8:!v;1:!v;<:!v;1:!v;2:!v;3!{ZA;!{Z&:!{Z9:!{ZI<!{ZE=!#B\N!vI%<!v_+<!x0B=!x0@=!x0+=!x01=!x0B=!tO+=!x0-=!x0:=!x01=!x0<=!x01=!x02=!x04!ud2>!ud@>!ud+>!ud1>!udB>!ud+>!ud->!ud:>!ud1>!ud<>!ud1>!ud2>!ud1!zlA?!zl&>!zl9>!zlI@!zlEA!zlL!wY%@!wY@A!wY+A!wY1A!wYBA!wY+A!wY-A!wY:A!wY1A!wY<A!wY1A!wY2A!wY2!uD2B!uD+B!uD1B!uDBB!uD+B!uD-B!uD:B!uD1B!uD<B!uD1B!uD2B!uD/!yuAC!yu&B!yu9B!yuID!yuEE!yuG!w9-D!w9+D!w91D!w9BE!w9+E!w9-E!w9:E!w91E!w9<E!w91E!w92E!w90!ta2F!ta+F!ta-F!ta:F!ta1F!ta<F!ta1F!ta2F!ta,!xrAG!xr&F!xr9F!xrIH!xrEI!#D3I!vV'H!vV+H!vV-H!vV:I!vV1I!vV<I!vV1I!vV2I!vV-!t45J!t41J!t4<J!t41J!t42J!t4'!wbAK!wb&J!wb9J!wbIL!wbEM!}VL!v%+L!v%1L!v%<M!v%1M!v%2M!v%'g02gW!s>,N!sw$Q1UQ2GQ3og02h>S3yO1g02PiS3zQ!s3&hjS3{Q1q!s3$iHS3|!s3+fS3}g02jJS3~!s;'k5S40g02kTS41Q41g02l4S42g02lTS43!#y>$m?S44Q1qQ1!%cM&g02mbS45Q!s>&JO2S46O4g02nIS47O7g02niQ!t8&Q42O2S48g02oKf0f2g030=S49Q3hg02_2S4:O2S4;Q1R!s9$30Wf0f2O2Q4:O3dg031C!t7$tf1O3O4S4<i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1Q!u5'!t}$f0i277__arith!sI$7i287liafas!sZ%8!w6+!v|$Q!w+&Q!w#&Q!vz&Q3}!u^,0Q!vf$Q42Q!v\$!v?'tO2S4=g031bS4>!s<&2BO2S4?O4Q47O7Q48Q4<!uE%!u9%!u0'!yV$2BO2f0!tx%!tm%O5!z0,!y7%!yq%!yg/O!#34$CO!%WR%p-!%#Y&1qQ3jQ3yg032IS4@g0335S4A!xa$33^S4B!tr$hO2S4CQ!s?$Q!s:&ZO2S4D!s4'YO2S4EO3O3g034GS4FO2S4!vV+O3S4H!v['g0353S4I!t4%5QS4JQ1qf!y5$Kf1Q!s5%3O2S4LO4!w%'g035oS4M!w-9!s=9!w\?g036SS4N!u~$!%qh%2S4OQ45Q!wV+S4Pg0376S4QQ41!xVD!ss%1!ss+RQ45g037XS4S!sG$6Q1<O3S4T!t-&O8Q!t$'!u99g038;S4U!uUTQ4=Q4>!ta'!vk$V!uK+W!saBV!u{$R!ts'7!tsBQ!tn9g038_S4X!sB7f5O6S4YQ4P!t+/!u]9!t}J!vr'S4ZO7S4[O8O8O8!|`;i294__x!%0U$9i2:4__x!#8+$:i2;4__x3!s4$;i2<4__p!sP%<!|K01Qf!}%+f3!|q$S4\!|t%!#8D'f!xy$]!sS$f3!#8_%f5!sY&!#8p0!{\%^Q4\O2S4_!#9u'!s+/129!s+$:!s+$;!s+$<!$+r+!~Q$P!#9Y$!~c-!s8%!s2+!#9r%PO1f1f2f3O7!#5V&=1H!s1$=!#:U2N!#:U0NO!%fZ&g03c7S4`Q1=Q1WQ1P!#3{&1!s8$R!s+$S!s;$Q3nO2f0O3i2>1b!vp$>p+02F!s_$r!sb,!t%%1S4ag04kUS4b!s~/O6!s}0NQ1jO2Q4aO3g03>P!sQ&P!sm$!#7gg=!yx0!#7L<!%m]$C!#7L33!vk,!u\+!tm%O2S4c!vv%4c!vo,DjS4dg03CoS4eQ!s1%RS4fQ1XQ3L!#tA%Q!wX%tO2Q!s@%!#DV$Q!#DV'!sG,!sI&!#A;%g04l]O2S4g!s>&P!sT&g04n0S4h!#Bh$hQ49Q3hf0O2!#='$Q4dQ!t]$Q!tX2R!tX9R!tX+R!tX0!tE0RO1Q!t@%f0O3Q3h!t:BT!t:9T!t:+!sG,O2S4i!t=2T!t=2!#EE>U!#EE%T!#EE8T!#EEHV!#EEDW!#EEBi2?2ER!s@$?f1!v@BS!v@9S!v@+S!wT=S!v=+S4jQ4:O3g04o?Q2j!#X=$g04oZS4kg03e^S4l!wv$qg03EHS4m!{D$l!ut+Q3?!%z`$4n!#?h%!#Dm+S4o!#Bk+ti2@1an0112@00020000S4p!t'%Q4mQ4lg03e@S4q!xw34q!xo9!t:1r!t:-!t5$>!t5'!{O%!t4%!}R+T!}R&!si/s!t}0A1c!sn$A!sn-1tO3S4tO1S4u!wi1mQ4lQ!u2/U!u21U!u2+U!u25vQ4oO2!tn0U!#3B'w!sP/x!#GS%!#9x&!tQ/r!sl&s!sJ&!x@+Q4k!tl$!w4+v!vJFx!sJ3!u~3!&69+508Q4o!tO$sO3Q4`!tc$!#4;+!%QL$4y!~X4vf0O2Q4xO2S4z!uN&012>!si-!ws+!#H'${!sj5Q4y!~H$2S4|!sj6i!sX2f0!sW$!t',U!t'&O2S4}!sg-f0Q4rg051A!zO0!zJ7!#9x$p-0!s%%Q1q!#:+3!#Fq$!x2$~!#:1'!#BKOQ!#BF93O6S50!s[R4O6S5!#Bn;!#LZE!xA$52Q4>Q!#EM+53Q4YO!#E#0!#FADg03AjS54!#Cp%52O3S55!sz+6!#Ci<!#Ca$!#C=$i2B4__p!#6N$Bi2C4__p!x9%CS57!wc01Ef1Q1Ef!#Bu&24!yV$58!#CD$O2!#=`&Xf!z{&59O2S5:!#C%3<!s+$B!s+$CS5;f0Q26Q23Q2!$2h+p+02HO5!#B]&D;!#Q5%_de!#Q|$D!#@P%!yM7!yCEW!#H++W!vICS5<!uv$FQ1t!ui%=Q4]!uL/S5>f0!{T&VO1fYO2!#@v,D!{P+Q!#Pk,Q4@!#PH&D!#PQ0!%l'$O2Q4EO3S5?O3S5@Q4FO2!#PF,5A!ue,I!sc$!s+/Kf2!#CQ&O4!s20!#Ci'!#PQ+!|`R!#ORF8O2S5B!{N0Q51!#MHD!#NyE5B!#EE'!x0-!{UH:!#Kr3EQ1Ff1f0O2f!{#+f2O2S5CQ5C!#K$?<S5D!#J}$!#52$V!#h@/!#5=%V!#5Q'VO1fAfM!{8'!{%05<Q!yW$!sZ+fM!yW1O8S5EO6Q4sg052N!#8/-!{j^!xMUg053ZS5F!wT$!#Ti'0Q1M!zR%GO!#520!#QWF5G!#4c'HO7S5I!xF+5I!xDC!x2+Q1O!#H]$Qf0!&=Q$5JO!#PN'Of!#Na$f!&<D&!xA/f0!vm&V!#3{$Q!wA22S5KO6Q4og054=!#=5+!w@u!#U#F!#^^'?O2!vV+LO7S5M!vV,M!vVJ5=Q1Ff0!ss$S5N!vO%4]!{z$!t0%!vH4!#I6,E!vG5OO6O4Q4ug03EeS5Pg03FFS5Qg03GNS5R!$a_$2Sg03HTS5!s3$Tg03IXS5T!vj$j!ti$]!s/'t!s/4!#Gi'!s5%!#Dd&!sW<!#Dm'!sH=z!sHC3L!s/&4wQ3o!#6<$3!s$?g03J5S5U!s0$K<S5Vg03L?S5WO4S5XO3S5Yg03MCS5Zg03NKS5[!%zx0!s%_yO1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tQ3JQ2yQ!uGM5!%}:$1S5uO1S5v!s4'w!s/'x!s/'!uO$zO4S5{Q3jQ5QQ5ZQ5tQ1z!t@&5wO1S5|O4S5}!sH02u!sH'xO1S5~O4S60!sH%g03OSS61Q3rg03ZMS62g055Kg03YES63g03S]S64g03UmQ2Bg03QM!sq$uO1S65g03TeS66Q4!$Nd%Q66!#KC'1S67O2Q64Q!so$X=S68Q5z!se$vO1S69O2Q68Q5~Q5|O2S6:O2Q67!sm%4!vc&!un$6;O1S6<!sC$S6=O2S6>!t8$tO1O4S6?Q3oQ5QO1O3S6@O3S6AO3S6Bg03]MS6C!}1'!%0r'Q3LfyQ4`!{G&1q!#Le%3L!#\w$E1zpB012E!#5@G!#4g?55g03ACS6DQ!#Ey'!#4OE!$4c$Xf0!#D|$6EQ6EO3!#4:+!$,,&1!#45-Q1r!uE$HQ1Jg03^WQ1{g03_4!{~$O2O2S6F!#`'$US6GQ3LQ6F!#KQ-Q!#7yn!#K%<!#Jf<53Q5H!#J-1!sQ;6!w?C!#`//!#jw$!#J4D!#J+$!#Ip958Q5J!#Ig&EQ5:Q1QQ59!#`2%!#Ib:f0!#IV5IO4!#98/3O6O8Q3ZQ3zQ1@O1S6HQ6H!#\5&?Q6HO1S6Ig03_TS6J!{9&TQ1WQ1lg03`TS6KQ!#9M$UQ!#9H^V!#9HCV!#9HCV!#9HF!#Wa'V!#YQ&!#9WGQ5UO3Q5VQ5WO4S6LQ5tO2S6MQ3JO2O1Q2yO4g03aXQ6Hf0O2S6NO3!#]@&3b:S6Of0O1Q6KQ6LQ5zO2O3O2i2F2bs!xl$FO2eQ!#=G+Q5XQ5{O4eS6PQ5PQ5QQ5YQ5}Q6AQ!#3b,!%}p%zO2S6QQ2y!#<l,!s0+p+01_!#3~%!sE,!~N+!#G&+0!#VR%ES6R!#42d4VQ6D!#Ep,!#OX@6S!t`+f0!tX%1!s>$T!#Hu'W!#4$2S6UQ1r!uJ-6FO2S6VQ6G!s;0!#XF51!#ym/!#P$,CQ5@O3!#Ob1!#O_=!#OB%f4Q4KO4f4!#O_/!sU@JQ1qf4O2S6!yh$X!sb04!sV5!sl%L!sM/O4S6Y!s,%Z!#PjwV!#wa+2aO2S6[!#K-G6[!s^-`O2S6\!#5g'S6]!#QJ^g03f;S6^Q!#RY+cO2S6_Q4VO3Q6DQ!t:+S6`!#x~CW!#R~e6_!t?+a!#z?X!#^=:6O6S6b!s[R7O6S6c!s[R8O6S6d!xDB\!#PL06e!#;z$S6f!um,[O8O8S6g!#{;@!#Uy3;i2G4__x4!s4$G!#;\/B012C!}t9!#VM$0f3O2Q1Ff3f!#?V%h!#@Z&l!s:%f2O3S6iQ5C!#Vp%5O2S6jQ1Ef8Q1Ef9Q1Ef:Q1Qf5!&g,,Q1EQ6j!s<%!#<[1000S6k!#{]KG!#=0-!s+$Cf0Q2:Q29Q28!#:]%WO1!$;Q%W!#X$,!#5S+fBfJfNfRp+02HO<!#=_8!#=W-6IQ!#=J2Q6MQ1z!#:P'Q!#:D+Q!#:?0|!#:?$!#:9&S6l!#:<3}O4S6me!#:<+60Q6@!#:<42uO2S6nQ2y!#m{-z!#:<,`!#:<&z!#:<4z!#:<5o!#:<%6SQ!#8n$z!#8n9pQ1r!s|-!#8n$qQ6G!s;0!#8nN!#ag$vO2Q5?!#8v'!sJ8wO2!s71gO2S6rQ!$3d$!#9X1!#9Z?6X!#9U>!#8q+!#8Z&s!#bF|3BO2S6t!#jn06u!#9=F!#7>,vO7S6w!#6y_!#8P$6_Q6t!#8E3x!#7{ft!su+y!su+!#5,T!#4}V3!#_?$Ff0f1O2S6zO2!#4}-4!#4}&{Q6jQ!#43m|!#43>z!#43q2u!#43E~!#432|!#43260O4S6}!#43-!#TF'f0!#yQ+6K!sT$>O2!s1'!#Tw%!vh$~O1!t#4?O4eg03f^!s~%O2S70O6!s$%g03g?S71!sW/!#XK%{Q6BO3O4S72eQ72g03hFS73!sB$!t/'TQ6LO3S74!s[&6?!s/'!#Xp%Q!#YC+{!#Vd+O3O3S75O3S76f0O4Q!tO+TQ6LQ76O4S77eQ77g03iTS78!us$!$3c&VQ3eO2S79Q!'-v$E!sD3kO2S7:Q1bO3S7;!sG5!&DN%dQ1UO3O2S7<!x=$e!#6z'O3S7=!t#6nO2S7>!$5p/W!#~v&7?!s^%@Q2GO2S7AO2S7BO2p+02QQ78Q7;Q7Bp+02P!s4$=Q7Ap+02O!s4$@Q2Gf7Q1UO4!s$%!tL,79Q1WQ!#QT'V!#QT_W!#QTCW!#QTCW!#QTF7?!#QEV7CQ5t!$1S+!uw&:!uw&7CQ65!sD4<!sD-9!sD4>!sD-!$j1&2G!#AO&S7DeQ7Deg03k7Q7C!xV&jQ2~!#Hq$l_S7EO2S7FQ!&\J$7EQ1JQ5tO!{Z$!s=0`Q65!s=6dQ69!s=6iQ6<O4Q3oQ7F!vC,S7GO3S7HeS7IQ7HQ7!'+D$!#{d$]O2S7JQ1QQ1]!'+>$7KO2S7L!sJ$EQ2>!sB$!#m}'IQ1KO1S7MO2S7NO2S7O!sP&!sw&!y%$XO1O2S7P!sb$!s8'!#op$7QO2S7R!s[0!y<%!s[&SQ1Q!s8,!s[&TO2S7U!s[1z!s[-V!s[$z!s[1WO2S7X!s[03LO2S7YQ1QQ3L!sM&ZO2S7[!u<1!}A'X!}A+\O2S7]Q1QQ7\!s9&^O2S7_!}R&`O2S7aO2S7bO2S7cO2S7dO2S7e!}C$JQ7K!#|g/!#ux~!#ux'!#>H&!#Ox$!$U0'2!s%@!'56,!s$/S7fO2!sk'!v+$gO3!s{03=!sN%hO2O3!#|\10O7S7i!$,$MQ!$+{'7gO3S7j!#S'&!#ajH!#aa&!x?$lQ1lQ7f!u,$Q7hO2S7kf0O!&T<$7l!$+X-!uP%m!#aq6f0Q1v!&z7'p+02OO3!#=z-!#f6~!#f69!#zpE!#{`/o!#9G$n!w^+1O7O7S7o!w`I7jQ45Q!se+!#f>_!#{d%p!$${$O2S7p!|l$m!s:$!#f8=1uQ1FQ7k!'@p,S7q!w_2!#fI04S7r!}=$OQ7dQ78Q2>Q7N!}Fy4W!{T$!$1HM!vE%S7s!zt,5=f1O2!$1N1!u~%S7tf0Q2@!#{D/I!zH:!zEs5L!$7}K!z;%!}{$7M!#~]'!}uRf1Q!#~H$Qf1!sm$!}M82>!v'?O4S7u!xl$RQ7c!s/$PQ7Qf[!#R9;!#Qj16r!#c~6S7v!#QM7!#Q%&3!$4l+3!#bt-f!sUBL!sU1S7w!s71!x'C!#8^E!#b[%UO2S7x!#aR'!s<&TO2S7y!#OG&7z!#P>e7x!su+{!#a;ZY!s@;!#a:<6c!#4|Ay!#`B07|!#u>15H!#R1W!#R'C!#Qf&2!#9{%3Q4^!$[u%Ef6Q1Ef7!$\#$!#@/$}!#E/&~Q7}!#R0K!$?}080f0Q25!#uM%!%K}$ZO!''?,!#C,$ZO1fYfap+02LO9!|T1!|H$UQ7b!s/$SQ7TfO!|Q<!|':!{Z4KO4!{E/S81!#ZZ33Q7w!{_G!#iHD!#hQ\!z<Y!#g''82!yj0S83!ymcQ!x?%!#WF'o!x?+!#dI0ZO1fMfUp+02K!x?8XQ7a!s/$VQ7W!$Ca2!$Bu@!wl02!x:%!$C/|6u!$BRG!#]$,!$B$RQ!$A90!vl/O2S84!vq,!sH,fEfQ!$A<0S85!{|2!#vUE?!#vU<!#c8[6bQ6v!vOFx!|E|!#px<6d!|y<!#q:89O6S86!|`+!#7I3!#bVfi2H4__p!#pu$H!x,<1Ef4Q6zO2Q6{!#p@%4O2S87!#p@54!#7i$88!#pC%88!#7f7!#bvO!s+$H!~\/!%2_'!zY0!$I,'Z!#c='Z!#c=4!{&%!#3%'<!#3%5[Q7`!s/$YQ7Z!#mt%57Q!$RH<L!$J66!vk0!$4A~!$4AC4Y!$4A4!#>g?!$4#$!#>g'!#LeOB!#>C4!$4-,f3!$4,,QQ59!yF$!#Lk:!xn%!#=_-!w<>!x'&_Q2G!s/$]Q7^!x'&7sQ7tf0Q1Q!#X8+Z!#X8&8!$5S$Q89f9!#Jt~!#Jt,4Z!#4U-Z!#JBT1Qf0!#y|%!$wU%C!#Tp:FQ1tQ89!uW8O4!#d\%S8:!#dc&!#de%!#[`%g03nGS8;!#dg%W!#dg_X!#dgCX!#dgCX!#dgG\!#dgV8<Q5sO2S8=!z[%8=Q1p!#~9&!#^i'8;Q8<Q5uO2S8>!sO&>!#OX$!sO8vO2S8?!sO&?!$#7%!sO7wO2S8@!sO&@!sO>xO2S8A!sO&A!sO>yO2S8!%/a%8B!sO=6;O2S8C!sO&C!yo'!#fa+!s$%S8DeQ8Deg03oKQ8<Q3jQ2~g02Y>S8EQ1qO2S8FQ30Q!s4$Q5sQ1p!#f4$!s=0uQ7MO4S8G!s@4vQ1N!sW6w!s=9x!s=9y!s=86;Q2C!#gR$8FO1S8H!xy1S8IO2S8JeQ8JQ78!yn$!vD'5VQ2Yf0O2S8K!vC&KQ1\!v2%Li2I1x!|~$I!sY$!s_2!$aE$!sd%M!sd&M!#bt?[!#bh38NO1S8O!t?%P!t:%S8Q!t=7Z!t8%R!t8&R!#d-E!s%48NO1!s$?S8SO1S8TO1S8U!tc%V!tc'W!#gE$8XO2!tj$U!%$5F!#6$9!#SpE4=!#R'&8Y!sVE5Q7g!#:r&!%$~=!#j4'tO2S8ZQ!'im%!x_$!%%90Q8LeQ8LepB012IQ78Q8QQ8X!upd!uCI!#\[$!y-$!uKG!u@+!y`%!u@3PeQ8P!u@/W!$C:%!u@~!u@2U!u@TU!u@7VeQ8V!u@'!#x]&!|;2g040TS8[!#:w%Y!#:w_Z!#:wCZ!#:wCZ!#:wF89!#:wW\!#4n$3S8]!~v&]!{5&!#4f88[Q8\!#4i,3S8^!s_&^!yT&!s_@Z!sZ%_!sZ&_!wn&!sZ&!#9N&S8`eQ8`eg041Y!wN&X!wN`Y!wNDY!wNDYO!$O^NYO!$O^[Q!#:@12YQ1\!s=6!'ah%8O!sB6ZQ8UO4Q!#:k'2S8aeS8bQ8aQ78g042b!$+D%XQ8\Q30g043jS8c!%Jj$\GQ!$a$$3:O3S8dQ3rO4S8eO4S8f!#Gn%!xG%3KO2Q1FQ3;!%+p%!#G@_!#uoP!#fB$7j!#3+%3JO2O3!#j}V!#uP+lQ7m!so%!#uNGQ!#uNr!#t-J!uq3:!#y`'T!#tA_7p!v$$!u}%:!%Lv0B!#t18!#sx1Q!#sx2!#;},lQ6KQ8\!$W|$8g!w/&!t@&8g!t@,O2eg0450S8hQ8\Q8dO2eQ3hp-0g0465Q!zf$Q8eO3g046R!{1-g047V!sF-S8iO4Q!sm&iO2n010!s#$20101eQ8feQ1UO4g04CU!{y0jQ2~!so%O2S8jQ8eQ3oQ8jO1O3S8kO4S8leS8mQ8lg04D^S8np,2fxQ2Sg04EjS8oQ5!#]z$hQ3r!x{$h!sc%pQ3jQ1?Q7EO1g04G1S8qQ5z!#3g%!s>%Q8qQ5|!s95~O1Q3o!s9'!#3_&S8rQ7GQ8IQ8kp+02Z!#4>&!#6#Q[!#6#C[!#6#C[!#6#O[!#6#OS8sQ5U!#6$$Q3]!%?W%YQ3_g04H6S8t!$km&!#F8-!'bh11Q3E!#F?:uO1S8vQ3jQ7EQ5[Q!#8E&!s4&!%'J%1S8w!s<'t!sE-gO1S8x!s7-hO1S8y!s7-vO1S8z!s7-wO1S8{!s7-xO1S8|!s7-yO1S8}!s7,5\O1S8~!s7&66Q3?!'zs$90O1S9!t}'6=!s/':!sb'~!sk-aO1S92!s7-bO1S93!s7-cO1S94!s7-dO1S95!s7-eO1S96!s7-fO1S97!s7-gO1S98!s7-hO1S99!s7-iO1S9!tp'6!s@/kO1S9;!s7-lO1S9<!s7-mO1S9!u]'9!wn-5o!w|/5p!s40q!s40r!|^%!|[$!y{'9>!zB?!s$?S9?Q3og04I?S9@O1Q2XQ6;O1S9AQ!#QF2s!#NAV!s%P8T!{M9!s$KS9B!#nf$!u0$!#TF8IQ8SO1S9C!#TN7!s=8x!s=9y!s=86;!vE&!tZ$1S9D!#AX7!s=8!#AX%!sB8Z!s=9g!s=9h!s=9v!s=9w!s=9x!s=9y!s=85\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9!wM95!wM95i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=%!#\x2!s$cS9E!t9$cQ8dQ3oQ8cO1O3S9FQ3o!#@z%8cO2O1S9G!sF'Q!#A=$!s%%7EQ1qO2S9HQ8EO2S9IQ7!s-$JQ30Q!s4$!s/$HQ8!s/$!sV$!%',$O4!$T3$5~!uf%!sYD1z!sY+|!sYJ3J!sY+zO4Q3oQ9J!#AV'9KO9S9LQ76Q49Q2~g04KKS9MQ3z!$RW$2S9N!s~$!s9+Q9!$RM%9OO2Q1RQ9Ng04LTS9PQ2SQ!#Ce$4:Q8pQ8rg04MUQ3]!#Bd$g02Y]Q1qQ8sO2Q8kO5S9QQ!$Sj&8Q9OO3dQ4;Q49!%a=%3]O1S9RO2S9S!+^m$f1f0OL!%Yh-g04NaS9T!#Rq%[!#Rq_\!#CpC\!#CpC\!#CpO\!#Rq\S9Ug04OfS9VQ9LO1S9Wf0!%[j%gQ!%QG$!'to$4PjS9Xg04R2Q7Gg04S:O2S9YQ9WO2O2Q3rO3S9Z!$Q8%!%\@']!%\@$S9[!#L[,1!w:%T=S9\!#J9%ZQ9UQ9LO4!%^<4[!#Ec%ZQ3_O5S9]!%^?,!$RE$!u;$UAS9^!u;&_O2O1g04VCS9`Q9U!se$g04WJS9a!sJ&bO3!%^v%!#Xk$i2J1RpB012J!%~=1!y/+\!y/`]!y/D]!y/D]!y/P]!y/_cQ!xz0!xI5^!xI'd!xI2Q!xD+[Q9c!xD:\!xD&[!xD&e!xD5cQ!x7%Q9`Q9c!sv&!w}3!wx%!%dn@!#L=&\!%dn8\!%dnH^!%dnD_!%dnBS9ff0!ym3^!ym`_!ymD_!ymD_!ymP_!ym_g!ymC!'+g%S9h!ym<]Q9g!ym:!'-^%2!'-G$S9i!ym5g!ym/g!sv&!ym3!wg0_!wg``!wgD`!wgD`!wgP`!wg_jQ9Wf1!wg51S!$|{$!wm&a!wm'k!wm<^Q9j!wm:_!wm&^!wm&l!wm+1!wm'j!wm/j!sv&!wm1!~TAa!t2&`!~T9`!~TIb!~TEc!~TEmf0!ye,a!ye`b!yeDb!yeDb!yePb!ye_nQ9Wf3!ye86!ye-!'4}%S9o!ye<a!v]&b!v]`c!v]Dc!v]Dc!v]Pc!v]_p!|O:!'9^%2!'9G$S9q!{F+4!|O'p!|O/p!sS%!|O3!w[57!w[-e!w['r!w[<b!w[&c!w[`d!w[Dd!w[Dd!w[Pd!w[_s!w[:c!w[&b!w[&t!w[+5!w['s!w[/s!sS%!w[0!#5&@e!t0&d!#5&8d!#5&Hf!#5&Dgf1O2S9u!#5,@vf0!yV39!yV$9uO3S9w!yM<e!yM&f!yM`g!yMDg!yMDg!yMPg!yM_x!yM:f!xC&e!yM&y!xF+8!yM'x!yM/!xx&!yM1!v|/f!v|&g!v|`h!v|Dh!v|Dh!v|Ph!v|_z!v|:!'@o%2!'@X$S9{!v|+!%#I&9z!v|/!u-$f!v|/!}IAi!t-&h!}I9h!}IIj!}IEk!#?MD|f0!xt,h!xt&i!xt`j!xtDj!xtDj!xtPj!xt_}!xt:j!wl&i!xt&~!wo+!%&$&!vK%j!vK`k!vKDk!vKDk!vKPk!vK^:0!{^-:0!v=%!{^0!vd3!'?7%2!'>x$S:1!vd+=Q1WQ8uO1S:2!sH,O3S:3f0!$8#%!su%!s[3!wA+k!wA`l!wADl!wADl!wAPl!wA_4Q8v!wA+4!vP&oQ9@!~d$!wF;l!wF&k!#3r0>Q!w;%!s=%!#3%&ef0O1S:5Q:3g04XMS:6Q16f0O1Q16f1O1!#4A&6f2O1f1!#TD$!%hb$3f3f2O2!s/%!#D3$:!+pK%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!tU&S:8Q:7!sB&4O1!,EH$!sB%g04Xk!#eh%3f0n20!$+t&12!s-%0i2K2b!#59$Ki2L2b!&L/$Li2M1n!s1$MS:9Q!uR4:8pB112K!s+$L!s+$MS::f0Q1<Q1TQ1<Q8u!+X:$:;Q:2Q49Q1qQ8uO!%BM&!+iW$:;!uZ$!s1$2O2O3d!$0V%=S:<!#A,&!su,Q1V!s2%O2dO3Q:!vX$=Q!&Jt$:2Q1=!xD5n!xD&m!|d&>!xG+@f0!s?,!%Lo%>f1Q:;f0O6S:?!ss5m!ss&l!y91?Q:;!s=,O3S:@g04^fS:A!#:z=!'?y%2!'?y82!'?yH30O2O1S:B!#:}?3!'?|AS:Cf@Q78!#3L&!vC-!t\&!vD'S:D!t_,1Sf@Q3bO2!#<b5o!#<b$S:E!sV3eO2S:F!+`+$:G!t~01SfB!#M9+30!u+5S:HO2S:IO2S:JQ:9Q!z413]!z4&KQ9R!z4&3]!z43K!z4+9R!z42L!z40!su$!z4&3]!z4%9RO3S:Mg03>4S:N!z9$K!z9730!yw%o!xN1B!#3V%o!z60Q:<Q:=Q!sv&;!sv81Q:K!s~$!{1&O!sz+C!t8$!s?&!sy,LQ:M!|+&9R!sy82!s_%1!tq1D!{6%!s=&!|%+3Q:Kf0O6!y<'!tN-!sW&!tO'f0i2N4Hms!%V2$N!v|%Q:2f0O6!s3&9R!s3,S:PQ78Q:EQ:Ig04dUS:Q!yG+!%GB$3a!wQ'5Q3a!wQ%3geS:RO2S:S!#;3/n!#;3_o!#;3Co!#;3Co!#;3Oo!$eS&:T!#;6WUg04e3S:VQ9?Q:R!~8$1Q1WQ90O1S:Wf<Q:RO1S:X!#wa%:WO2S:Y!&Xq':SQ:W!&HF$!sD$!wB$RQ1=!#fW$!#3y11!~9%!y+%S:Z!&H:,!&Po+30O1O2S:[!$V6$:\!&Gk%!t-&W!&JC&!&QU%f0!&Q=-31O!$z`%31O!&Q=-!&HE-!sK$!s?&90!s:,!$@{,00!uw$]O!&IH1:!t[8f0!snB^!|i,Y!&S_+:\!u100!u1+0!u1=0!u1+S:_fLO6Q4fg056SQ:[!sA&S:`g057dQ:!%3pCGQ!%3y5?O3S:aQ4FO2S:bQ!%^MCL!$}GZ!%38K17O2S:cQ4O!%38%!%tn+!%3&c4O!srm:c!srJ!%+]p!&%^J!$tZ@!&?u4:!#<v$dO2Q45!%G>%55!wL$S:e!ua'!s|@:eQ45Q:d!$\}'!$|dY!%51M1!&_b%5CQ!$|I$!%5/&Ef8Q!%5&&Q1!,S]$G!&i=&SO2S:fO1Q1XQ1Xf4Q24O2f5O2S:gO2Q1QQ:gQ:fO!%n-1!s+2!%5fC!%5c332!%5Z&!s0%!$w>%fqfufyp+02dO:!$P//2S:h!#6}+WQ:BO3eQ1SfAQ3bO2S:if0O6i2O1Q!sX$OQ78Q:GQ:H!#7K%!#W]$n!#B,%j!#7X/!#4V'S:kp+02iQ:Ff8Q3e!&f&$Q3iQ3eQ3q!vc%O6!#Bb$f:f1g04_@S:lf1Q3qQ3qQ4;f0O5O2i2P2Hr!s|$Pi2Q2r!#Q-$Q!$u|&!#=~-i2R4__rc!s4$!$'|$Ni2S4Hinv!s4$S!&K+$n211100001012!#6j%!sF$=i2T4Hfr!#KT$T!sTEU3H!+{3%U!sSC!s+$3!sL'0!sL-12I000i2V1e!u0$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpins!s5$Zi2[4Hsc!$e\$[i2\3Hs!v&%\i2]2BR!s2$]!tW$?Q!&\F%jQ3rO3g0593!&^G'!#:L&!&^4-z!sN$!xL%!sF'!&]h-|!sF6!&]V-}!sF-f0Q4rQ!&Mb%Q!&IO%Q!&F6&t!&/A,!&?H'!%dj&!%d|'61Q4:Q62Q!&<o/:m!$8E'3S:nO3S:oO3S:pQ!&0@1:o!%u&-!&05Q6RQ6UQ!&,jM!%684:a!&,gB!%?8,!%?j9LO4S:q!%?m-!%H@P!&';D!&&%D!%>`,4[O8S:r!#7DvE!%pH$!$]T$!#7J$O2Q4]Q7~Q!&z#&S:s!#6LV!%}E4!%};7Np+02H!%?p1!%p&$6leQ!%{y2:n!yu0!%{nP6oQ6pQ!%zqM!yu%:bQ4HO!%yj>!yC$!%F92!#BP-S:t!yKD!%x1C!%@X,!x|~2f0O2Q6zO2S:uQ4^Q!xmb|p!%uu>!xm?|eQ!%t[/!#42+f0Q6~!%t32:mO4eQ!%s~+Q!%sy9:pO3O4S:veQ:vQ!%st$!%sd':mQ75O3S:w!%s;5:wO4S:xeQ:xQ!%jY'7LQ7eQ!%\=/!%V[F!%?'3!%M9;!#4G&5!s<'Kf5!#4<-!#4|?5!&;A%5O2O4!si,L!si25!t::6W!sO1!#5TF!#FcV6_Q4>Q!&;7+6c!#HzD!%W0D!%V[[!%Ed<86!%E~Q:O6Q!%VF;!%E{Ti2^4__x5!s4$^!~56B!%F%@!&%m+!#Gm%Q6i!#H]%!%E{&Ef;Q!%Evb^!~s5!s+$H!#H6-84!~i&ZO!%QT,!%W2@E!%W4+=!#3:/!%W4P!||1!&CVD!#=hD!%Vkf!&=q,!%L5n!uv96h!xi,!%Kp-!%Kao!#>G4!%KB:|p!%KB4;!xP6!%WE0!%Sa3!uV,!%WQ,!#<kO83!#<Gs:uQ1Ef4Q!%``,Qf2!%Op$:y!w5&:y!#<Ud!%O5:!vm%8!vm2!%FR/!%@J%Q!%=x%!%&A$8mQ8lQ!$x_+Q!$xZ-4:Q!$xZ+:zQ!$wa3!$u:;Q8tQ!$tK9!$t>4!$t6'!$t-'!$s~'!$sv'!$sn'!$sf'!$s^+!$pw&!$sN=!$sF'!$s>'!$s6'!$s-'!$r~'!$rv'!$rn'!$rf'!$r^4!$rV'!$rN'!$rF'6<Q!$qV]:{!#{F&Q9AQ9EQ9FQ!$cu,9KO9S:|Q:wQ49Q!$aH3!s@$O4S:}!$aH&Q!$aC1!x>%!$`{/:}!$`{%!$`h<Q9TQ9UQ9VQ:|O1S:~!$]t7Q9XQ9YQ:~O!$]`';0Q!$]I3Q!$]D0:|!$-#'!$]&7Q9^!tD%;1!$3c'!$\x$Q9a!s@&2!$Wt7O!$\n39cQ!u20;0Q!$YmB!tm/!$YS7!te-!$YS%!t]:Q!$W[09g!tZ5!$TZA!tZ/!$T@7!tZ-!$T@%!tZ4!tL'jQ:~!$QV,;0Q!$Q9B!tL/!$Pw7!tL-!$Pw%!tL2Q!$O#&9nQ:~!$L=,;0Q!$Kx?9p!tL0!$Ht7!tL-!$Ht%!tL3!t:,!$HW>9s!t:0!$ES7!t:-!$ES%!t:0Q!$CX&;0Q!$CD?9x!t:0!$@@7!t:-!$@@%!t:1!$@@09z!sx0!$=<7!sx-!$=<%!sx-Q!$;D29}!sx0!$8@4:0!sx-!$5V&!sx/:5Q:3!#{}&?Q:@Q!$&L$!$$Y&:DQ:JQ!#yO,Q!#yJ$!#xz':UQ:VQ:{!#v0/:TO1S;3Q!#v%';3O2!#u~-;3!#u~'!&Ak,!#rT$!'P]$;4Q!#uj'!#uM-!sU/1!sU-5Q!#tO33r!s],;5Q!#t#,!'QZ&30O1O1Q!#sC%:`Q!#gu,;4!#gu%!#gk$pB!#gf6:jQ!#gC?!,cU0!,cG'!,c4'3mQ!,bU+S;!-Cb%!#gr-Q:lf1Q;6!#gm-!u<$P!s+$!#ga7!s+$!#gY%!s+$S!#fNGT!sLH!#gBc!tl$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#fa%!'F]%1!%<'$f0!&XW%?!s+$>i2_3Hrm!s3$_i2`4G26'!s4$`!$FY@O!#AY%N!$'B0!$2]&N!|6'!$FY@PO!$FYCQ!$FYBei2a7Rhold6!x;%ai2b5!s7$!sI$bi2c5Rbit!&p\$c!w#+0!wM9i2d5Routp!s5$d!sUEe4!sU$B012e!x+7!sT1f3Ri!$:;$f!sSEg3Rpl!s3$g!sSEh4Rl!$B/%h!sTEi4Rpt!s4%i!sTEj3Rnh!s3$j!sSEk4Rhv!s4%k!sTEl4Rnx!s4%l!sT?!#r:$m6Fdist!'_?$mi2n5Flen!s5%n!|pCi2o6Fcode!xy%o!sVEp5Fwork!s5$p!sUEq5Fnex!xz%q!sUEr4Ffl!#Xm$r!sTEs5Fsan!%XY$s!sUEt3F!z#&t!sSEu4Fba!|>%u!sTEv5Fjta!w;%v!sUEw7Fm1622!%z:$w!sWEx6Fnlen!wl%x!sVEy!xs$!sU%y!sUEz6Fflus!{6%z!sVE{3Fs!#y1${!sS?!z_%|6Mmap_!#7H$|i2}!s6%P!s6$}i2~!s6%S!s6$~i30!s6%ZpB2130i31!s6%f!s6$1i326Mleftc!s6$2i335Mou!s5&3i343Mfr!s3$4i353Mzs!s3$5i364Mout!s4$6i374Minp!s4$7i384Mwin!s4$8i396M!{{&2139i3:5M!{[%213:i3;5M!v|%213;i3<3M!#yG$3<i3=4Mrod!s4$=i3>3CSb!s3$>i3?5Csp47!s5$?i3@3CP!v3$3@i3A3CI!s3%Ai3B3CI!v=$3Bi3C3CS!s@%Ci3D3CS!s@%Di3E3CSI!s3$Ei3F3CZ!sM%Fi3G3CZO!s3$Gi3H3CZ!sM%Hi3I3CZ!w0$3Ii3J3Cf!sZ%Ji3K3Cf!t%%Ki3L3Cf!sZ%Li3M3Cf!sZ%Mi3N3Cf!wa%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R3Co!sg%Ri3S3Co!sg%Si3T7Cno!'|g&3Ti3U6Chook!vz%Ui3V5CTOT!yb$3Vi3W6C!zg&213Wi3X3CWB!s3$Xi3Y3CP!sP%Yi3Z3CI!s3%Zi3[2C!tN%[i3\3CZ!tu%\i3]3Cs!xr%]i3^4Cre!tX%^i3_3G!#[y$3_i3`3G!}c%3`i3a3G11!s3$ai3b2G2!s2$bi3c4H!sg$013ci3d2RI!s2$di3e2HM!s2$ei3f1!s1%f!|O$J!s+$!$%c$Ai3g1!}k$3go").
Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Lemma lv_R0 : forall R M,
    iframe6 v M ->
    getr R 2 = zw (cv_sp v - 256) -> getr R 10 = zw 0 ->
    exists R1,
      msteps s6u_segs (mkst R (Z_to_bv 64 pc6_uw_ret) M s6u_rom) (mkst R1 (Z_to_bv 64 (addr! (AddrU.f_inflate + 0x27a0))) M s6u_rom)
      /\ getr R1 11 = zw (cv_flush v) /\ getr R1 12 = zw 16209
      /\ (forall rg : reg, reg_in rg [11; 12]%bv = false -> getr R1 rg = getr R rg).
  Proof.
    intros R M HF G2 G10.
    open_ictx C. pose proof HF as Mfr. open_frame Mfr.
    symex s6u_segs ilL 8%nat [true] [RVal (ELit 16209); RVal (EVar 35%nat)]
      [(2, EVar 32%nat); (10, ELit 0)]
      [(32%nat, 2 ^ 63); (35%nat, 7)] NoRegions
      [cv_sp v - 256; 0; 0; cv_flush v] NoVals F0 F0'
      (mkst R (Z_to_bv 64 pc6_uw_ret) M s6u_rom) R1 HR1 Hfr1 Hms1.
    all: try arm_side.
    all: match goal with |- exists _, _ => idtac | |- ?G => idtac "LEFTR0" G end.
    exists R1. split; [by_run Hms1|].
    split; [symex_reg HR1 (11%bv : reg) as Q11; exact Q11|]. split; [symex_reg HR1 (12%bv : reg) as Q12; exact Q12|].
    fr_weak Hfr1.
  Qed.

  (* [comment removed for export] *)
(* [comment removed for export] *)
End Leave.
End FXG.
