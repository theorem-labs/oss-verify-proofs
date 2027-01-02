(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvLoop.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Callee6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflRod6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflNeed6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflArmLib6d.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import UpdWin6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflLoop6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Callee6i.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Infl6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3, text-local (             ) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Infl6B () := KReplay.lz_vm "#%uhI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<InflateState=i!s3%_state00!t4y5icall!t+}regs00C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!vz^4D17b3J6U8InflCtx64LMEM00K!wtx2iw01C!t%k:!t%&Inv4RINVC!u|m5cv_NI!swsO!x825Logic2eq!xR/!zR4Z00C!wTx;ic_next_out!t0y6ir_put!um83and00C56Stdlib6ZArith6BinInt1Z2le!}^>Z!y]n!u$07is_bits!tf>t!tf@2!s`<3opp!sC=pow!uH}las!xPz4HEAD!u/}mode!t+y3MEM!}E9or!}#{8is_wsize!#3_qWNC8!t~[PropExec4getrK!#:'C!#;@,!vR-4True01C!se@4BvWfC9!twZ2E1:SymEx2Expr2zw!|Y=sub!w#rsp!swn4cv_S!torZP!swn8cv_flush!#8c|!#9h{7ir_left!v,n6ic_ret!|q\5Hoare6ret_ok!xfrR0!swoic_s!#:A=add!y|oIMG6_TO!zxo9INF_FRAME!s{n;INF_SCRATCH!v;<6modulo!wTr!~5p4ic!#3~pic_I0!{7rI!{7sP!tpsP!tpsWB!tpr!swp8ic!#8[a!sz57ic_TOT!vgo7cv!sys8ic_hooks!werfa!swsf!swn6cv_opq!sxn9ic_nofas!#On8!#Dj$!x#o6ic_o_Z!sxooffimg!trtS!sxtI!sxtP!sxtW!#3Qqd_fZ!#Jv^6SymAux3sep!thuS!syuI!syuP!syu!xTuZ!vjuZ!vjuZO!syu!vjuS!uouS!y[uS!uouI!ttuI!ttuP!syssp47!syn9ic_Sbel!#c;]!s{56lm_ro!#PrjRod6:rod6_clear!tvn5lm_sc!swe3IS6;is6_scalarsK!#:bZ3J6S8ISLayout7is_ptrs!#j@z9iset_head!t-y3w_!#H@rh!#W^n7lm_lens!#?X_MemRel5cell!uccD6U6Segs6u8s6u_segsK!#y#:3nat!#z6-!sE7!yMm6ZIface7arr_ge!#a#{s!wU%!xPqwork!u#}!t+`!u#58lm_codes!u$y8is!t,b!#8:8winC!#xh7not!#4j{_wind!#:Uo5lm_in!wA{c_inp!#jLz3w_c!xCro!tz~r!y+{c_outbuf!y+rz!|@o4izs6!torf!#AMn7iframe6!#70qoutc!#<Ze4cell!#6rqleftc!szrmap_f!uff6mapped!tlvZ!szvS!szvP!szvW!#40x:!$6H&!#9>z;ic_avail!t0~c_tota!t0}<!u:+!#9Z{<!u;+!t1_!yU59msg6_add!#:`y6ic_msg!t'y8ic_adler!w:}data_type!$@o9x!$FC=4list00I!$&}Z6CatSim6msteps00!$5aemkst!$4z@7Z_to_bv!yzb!#Ob+7s6u_rom!vE=bool00C<!{;c6Infl6B3FXG5Leave5needv!|<e7UpdWin66pc6_uw!wN\7CatExec6wbytesI!#RL?0C!$M3;length!$P#:?!s<26BvBase=!xG$le_!tJ$!w4v3dtv!#>]^9!$;K$Tac6reg_inK!|gA2!sFB1K!z0A2!sFB1!yOm:!yO%_r!#Vj|r_nex!t+~hav!$F-y5ir!#=0{7ir!$Lc$!v6}old!$6:;=pow_lt_mono_rI4!sM&9micromega:ZM!s1';!sb%!tk$00K!sR56VarMap1t01I!sD?!sb75Tauto8GFormula04!sh6=Ring!t]+7!sQ'0C!su;5eKind!#7~<uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x;@CZ!sT$Checker_sound!$J~72eq!t<8!sr-=!sr0C!xi<4find!uvI3K!zIM2!syD5Psatz06!sOK2!tLN1!{o@3!sD@2!{oF8!yjE!#8v<!$c+&2!skE7!tZF5!sJF3!#:3d4IS6h:is6_mode_h!sxolast!sxl;is6!$VT$!tsqbits_h!#f_76eq_in!#7w=mod_pos_b!~0%!{WI4!y6>3Pol!$k<>1Z!{L8!y-36!~WI!#6AE4!us<8eqb_spec!#8A;7reflect!$d+=3eqb!#FX;3or!sC=4neg!sD>andb!tD=ltb!w&,5Lists7ListDef6Forall02I!$6haEx28sidecond00C!stgc_denot!#G}h3mkE!wA=app!#I4iNoVals!ssi2F0!usjF0'K!xOo5K!$a#h4e!#9[$!tjo1K!$y'?5Instr;branch_!sX$2!uDp3!stp9!stp=!stp1!stp;!stp<!stp8!stp7!z`T1!|0p3!stf6region01!#o{e<cell_read_at!#:e<mul!$`7<of_nat!#a\d3rdn!$o4jed!#GdC1!#]_Rbytes_le_to_Z!#CM78!#CM$_r!vK<9mod_small!u`j6szwra!$h2<4lxo!t]=3lor!#ByD3!#@QB1!#?[e9scs!#?\n=!tj%_of_rev!#Rc73a!~>c!#3f34!u3i7pins_ok!#X3<prod00I!u2o0K!t<A1!}Skv!#f-i8vb_go!#Cza!tg-3vf1!thjf!thf!x}-rg!su$I!#93l!#JFf7flat_ok!#IS<snd!t6f6sok!t5@fst!#7sJ>Riscv!sE+8store_ok!woi>symex_!s{+!#6Y4;ZifyClasses;rew_iff_rev!#x62Peano2le!#d67!sk/5mkre!#=434Znat5Nat2Z6inj_le!#v}@;bv_unsigned!t?B7!u+&!sMB9and_morp!#X@88!un%fl!smB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!vjEapp!sK69SatDivModCZ_mod_nonneg!s,&!#<M;>pow_pos!sNC:pow!sJC6to_na!#;ci8!#3W%!#4Ni;!{]&oun!$5ve!#x0&ilL!tmi4RVal!#HGe9sym!%NY%1!#71fsentry00K!srm!tfg!u]-!#8tf3run!y}j!uZ$!ti%!#:]fregs!#8Ia!wE+_reg!#>+jchanged!stjsr_pi!$YTa!st%5sr_i!#=gginv!w?i4s_pc!snf9mem!#KDd!vF+_log!%PO=N00!#<}@5bv_eq!#~|x4TYPE!t%zLEN_!$'4yCOPY_!$2]u9dtv_execU!#{o9x0!#J3i:!$2}$_sub!$=+75False!$6?3!sC%9!sC$!#s'?8lt!#p6A8BoolSpec00!#^FS5!sXT6!#sFE7!#Y>;tra!#4cg6s!$dZ}6ir_ret!#D`'!#Xm$4List2In!#AAd!$Fn';saved_slot!$eoopc6!u7$!|fu4re!$<F`!#]{-zw_mo!$p,l!$jf%8Z_FINISH!t#s4Z_OK!{@85proj!%]$<4la!#Ghm5se!$>Mg!su&9sel_in!$O/g!sy&8sel_ret0!#bcD6!tCl:sel!%Ax$4!#a2o6!y]s6wrap32!uol;!sv%_eqb0!s{l6!y{$f".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     (             ;          step 1): no cleanup pass in lia *)
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Lemma last_nz : forall la, - 2 ^ 31 <= la < 2 ^ 31 -> (0 <? szwrap 32 (la mod 2 ^ 32) mod 2 ^ 64) = negb (la =? 0).
Proof.
  intros la H. rewrite szwrap_mod by lia. rewrite szwrap_small by (cbn; lia).
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 31) with 2147483648 in H.
  destruct (Z.eqb_spec la 0) as [->|NE]; cbn [negb]; [reflexivity|]. apply Z.ltb_lt. lia.
Qed.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
    ltac2:(KReplay.run1z (kr_t_Infl6B ()) [] "#>_3p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip%Jp%Kp%Lp%Mp%Np%Op'2p'3p'4g0000g001Vg0034g004Rg005>S10g005\S11g006AS12g006fS13O1O1S14O1S15g007KS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007nS1?Q!sv&8!sd%@O1pB1!tv%8Pp,1vg009bS1Af4f3f2O3f0O3g00;=S1Bg00<VS1Cp,1vO1g00=gS1D!s4%f3!sN$?8S1Eg00?RS1Fg00@0S1Gf5!sT$ARS1Hf4O1!sP$BoS1Ig00CJS1Jg00CfS1Kg00DDS1Lf7O1O2g00EbS1MQ!s7%g00F>S1NQ!uW%OO2O2Q1IQ!se$F\g00G9S1PQ1N!v?/Q!s6$1!s%-!s?&RO1S1SO1S1TO1S1UO2S1VO1S1Wg00GVS1Xf8O1O2Q1MQ!s2%Q1V!tB0I4g00JOS1Yf9!sP%JQ!s2%g00KmO2!u9$MGS1ZQ1EQ!v/$MaS1[f:O1Q1KO3!s=%Q!s8%g00O@S1\!vo%O3O2!sE$=g00PQS1]f8g00QXS1^Q15Q1Qg00R;S1_g00RWS1`!s<%O2dO3!tG$S:S1ag00TDS1bg00TaS1c!t'%!vB'2!vj&dO1S1eO1S1fO2S1gO1S1h!tm&=Q1]f9Q!tD&N!yR$S1iQ1_Q!tB&i!tB&Q!t=$V2S1j!u:&1S1k!sm/:!sm-1!tM$!wV,lO1S1mO1S1n!t&-n!t&0WBS1o!t&,p!t&/;!t&-!t#%7!sL%qO1S1r!sz-r!sz+!sg0<!tk1!}<$sO1S1t!sb-t!sb$S1u!ta'XSS1v!ta,w!sx/=!ta12!s{&xO1S1yO1S1z!t$-z!t$&{!t$$Q!wy$YgS1|f>!y2$[DS1}f>O1O2!|Q&\bp,!tJ$C!x^$^4Q1]g00_:!xS'!tK+3O1!t8-!s7%!t=&~O2!t,$`K!ss,!{H+a\S20Q20g00b9g00cMS2!}O%dbS2!{r$!yh&!s[&M!s7+Q1PQ!}3,TO1S23O1S24O2S25!{B&Fg00f9S26Q!zX09O1S27O2S28!|5$S29O2S2:!tH$fY!tw2MQ1KQ!y,+2S2;!s=&20!s=+!wI-!s%%RO1S2<O1S2=O1S2>O1S2?O1S2@O2Q!tn,Q26!sj-iO2S2A!ta&BO2S2CO2S2Dg00gj!td8j!td,E!td-j!td7!{w%2Q2?!ya$2FO1!s$'S2GO2S2H!th3!sn'!vK%I!th&JO2S2KO2S2Lg00i:!th6g00jKS2M!tm,N!tm,!s='Q!#89&!v1&S2O!y0%!u-$7O1S2P!sJ-S2Q!t'$!s7&Q1VO2S2RO2O2S2SO2S2Tg00k\!t]9lmS2U!sq,V!t]-!s=&Q!#9b&!t]+W!t]'K!sB-S2X!s{$D!tU-O2S2YO2S2ZO2S2[g00n>!tU2J!tU%oOS2\!sq,]!tU-!s=&Q!#7H'!tU'^Q1Z!sN$!#7s$!sN+!wS$_!wu'!s=1`!tE&!y@+!s{,1J!sj-!|S/sO1S2aO1S2bO2S2c!#:''!sh$!u,,!y7,!tC+!y7%d!tK$O2S2eO2!s$%S2fg010`!v+6Q!#5-'2S2g!s:$!s7&!t_$lO1S2hO2S2!{}$jg0124!vs813GS2k!tl,MQ!s4'!uV'OO2S2l!t^%mg014Z!so2!sr,5nS2n!sr0!s4&Q!sg%!sU27?S2o!sU0o!sU5!sR&8PS2p!sR0p!sR0!#=g$19!#6u/1;7S2qg01;S!s=0<eS2r!#3B+2@!s<$>7!uO-2r!}x-G!sF$?I!uo/!y0%!|o-sQ2r!}U7!#CK&1@[!sf5!|$-t!sf$!|^5!sf+Am!tn1!{[6g01C?!ua0DRS2uQ1b!s%$!#7n&2!t?$vQ2!xC$w!|P$1!s4&x!v604g01E!#7{-2uQ2wQ2x!v<04g01Fl!sL/s!sO,!v154!uI+H!t{-Q2t!s[-!u~4!s[,IR!t^7!v+54g01Je!sR1!uR-!u84L8!sR=!u;6g01MK!sX>!u85g01N^!sX>!u88P1p!vv3!u/-!v|@QDp!v|3!sa0!w&>RW!tv2!s^/!tv8Sj!sX1!tg4!v0:U=p!yN4!sa5!tA5!ty+VPp!yZ4!t83!sg@Wc!sg-1J!#A\82a!#>&$yO2S2z!|i$Y6!s^12HQ2w!s@$Z!y-$Q1Afbfaf`O3f^f]!ud$[]f^O1g01]3!sI'cfbfaO3S2{f_f^!sL$^Df_!w9+g01_V!y?-!~K+S2|g01`fg01bFS2}Q2{!sT$c`S2~!sK'!sv$e1!t;'dfcfbO3S30f`f_!sC$fDS31g01gMS32f`!#A:?xO1S33!#A2'2Q1Qg01h_S34Q34g01i>S35!vH$36!#C^3yO1S37O1S38!sg%g01i]S39Q1Fg01k5Q2}Q30!t%%O7g01lS!u/'efdfcO3S3:!vp$4Q31Q32fa!#C9B!s+%lO1S3;!#C:+!u4+Q!tu6qO1S3<O1S3=!sP%Q!tp'mf!tp$:!tp-oD!tp'ffefdO3S3>!x?$!tp'b!tpE!vp-!th'2PQ!vq$Q36O1S3?O1S3@!sd-1!s/1sO1S3A!sl1!u+'20X!u+$>!u+,227!u+'gfffeO3!y,$4g023IS3BQ2_O1S3C!u9&d!|M-!#Kw%34Q35!|]-!t;+3bQ2}Q1AfhfgffO3S3D!tF'!}#'25B!tL$3D!xB$4!t4,M!t4;C!t426Sg0282S3EQ!t-,g029L!uN'ifhfgO3S3F!w]$!t3'e!~z-!t33Hg02:^S3GQ3F!v_0<8Q3E!s;&!t7&=X!t7'jfifhO3S3H!vh$4g02>iS3Ip,1vff!s_$H!#Oz$2@9!s['kfjfiO3!vA$4g02AJ!sU$gO2g02B]!sM'lfkfjO3S3J!uD$4g02D0S3KQ32fhQ20Q2v!y&,!xn'S3LO2!yT'!s%%@O1S3MO1S3NO1S3OO1S3PQ1|Q3GQ3J!s]$5g02E8!tG'mflfkO3S3Q!uT$4Q!tB%i!tB&2@O2Q3PQ1}!sh$Q!sh+F!wF+nfmflO3!u^$4g02G`S3Rfj!#=C$!v+$Hj!sR'ofnfmO3!uc$4Q3Rfk!#?j/3g02J>!sS'pfofnO3!to$!sS$l!#=_/3g02KR!sS'qfpfoO3!tZ$!sS$m!#9|53g02Lf!sY'rfqfpO3!ta$4Q3CQ3Rfo!#9653!{5%f8Q!xZ&ofrO3Q1I!vJ&p!#RA0KO2S3SQ3P!#O'-g02N:S3Tfs!yo$5!sd<iO2S3UQ3@g02O[S3V!sX$!sV<27O2S3WQ3Pg02Q=S3X!sVA!yZ%3;O1S3YO1S3ZO2S3[!t|'!vP+G!twDNQ1:O1S3\O2S3]!u#%R_S3^!tOD37O1O2S3_!u+%TBS3`!u+H!u#$a!sc%b!sc%UeS3cg02W:S3d!sk$!smA2>!se%e!{;$!#Un&!sX=OO2S3f!v=$n!sSDNQ3=O1S3gO2S3h!s[$o!s[G8!tb%i!sX$p!sXF12Q!u~$!s]$j!v$%XWS3k!ve&!s]73LO2S3l!wo%Z6S3m!sS%!#Mi&!s$1g02[YS3nQ1>Q1>Q3ng02\3S3oQ1@O1S3pQ3pQ1Ig02\SS3qQ32g02]\S3rp,2fxftg02^cS3sQ1<!#:k01!#:q,!#=R-1Q3<!#5'$t!s,%uO1!s$3S3vO2S3wfsg02_IS3xO5Q!tA'1Q!t<$g02`ZS3y!#7w$a:S3zfwfuO2S3{g02bSS3|!#<M3!#hg,3uO1S3}!tI5~n010!s#$20000!vB$cdS40fsQ1aQ3lO1S41f0O3Q3xO5!#3$$1Eg02dlS42g02eKS43Q1@f0O2Q3@O3S44!sK%Q3pf0g02ekS45!wi%fhS46fw!}<$!sq&!#cV%!#b1'QQ1_O3S47O2Q1hO3S48!sO$6Q15O1S49!t$$yg02h?S4:!t0$iLS4;Q49!#bu3O3S4<Q!sB3xO1S4=!sE&>!sE1t!s=&?!s\33;O1S4@!sE&A!sE32<!t?&!t<4S!s?727!s:$g02ilS4BQ49O1O3!s$%S4C!s/'D!wW$jLS4EO3S4F!vN,3f1O2S4GQ1]fvf!vn$!#7x$i202rgpB1120!wN'yQ!y=$jlS4H!w>22Q4>O!#h}$S4I!sA3?O2S4JQ1a!#6G0Hf!#Hk$1!ss5AO2S4K!#h4$Q1|f!sV$}!sV/!sS-<O!#i`$2kLS4LO1O3S4M!}b%!uC%!u4+Q4E!sb+4JQ1wO3S4N!sK%!~A/i212bspB0121O2i222R1!s4$2O2f0!#3J%rQ!#:i3Q3Tfu!#8k2sQ3UQ3@Q3Vf!#4k1sQ3WQ3PQ3X!s@6!#9o6v!t&6]!t&$^!sh6_!t&$`!s@6b!s@$cQ3d!sC$!sE3!#8P;sQ!#8?<sQ!#7~<sQ!#7h<sQ3j!t]$k!tw&!s=+l!uP$m!s=%!#706!#^[$!sV%t!w+,w!t/1t!w+,!s@5!w+7w!w+3t!w+,!sh5!w+'!s@5!w+-w!w+3t!w+>t!w+>t!w+>t!w+>t!w+,w!w+-t!w+,w!w+;Q!#;1,Q!#:|&Q3qQ32!#9W'xQ3wfwQ!#9k6Q3yQ1FQ3zf{fyO2S4OQ3|Q!#9%4Q40fwQ!#8t3!#8U/Q45Q3@Q46f{!#8K+!#8$$49Q!#5/'!#4~$z!#4~-!#4x24OQ!#4s&!#4^-!#4T7z!#4T4!#4J-z!#4J$!sL,!#4'74O!#4'$!#3u6!#3o&!#3i3v!{;,y!x>1w!{;,z!s@4!{;7z!{;3w!{;,!sh5!{;'!s@5!{;-z!{;3w!{;>w!{;>w!{;>w!{;>w!{;,z!{;-w!{;,z!{;<!sk+x!vh,{!t,1x!vh9{!vh3x!vh,!sh5!vh'!s@5!vh-{!vh3x!vh>x!vh>x!vh>x!vh>x!vh,{!vh-x!vh,{!vh9!~{G|Q3wf{!~{Ap+01@f}O2S4P!~~={!~~K!su$!#3%D~!#3%?P!#3%L~!#3%@~!#3%$~!#3%AP!#3%Uz!z},}!xB1{!z}9~!z}3{!z},~!sh4!z}'!s@5!z}-~!z}3{!z}>{!z}>{!z}>{!z}>{!z},~!z}-{!z},~!z}:!si+|!vL8!y^,5!sQ0!vO&!sE'!sC1!vR&!sC9!vU,!sF'!sH3!vX<|!vX>|!vX>|!vX>|!vX+!t},!s@+!v[&!s@+!v\4!~[Ep+01AQ3w!sj$!~aEDp+01BO2S4Q!~d<!sq%!~gND!~gDp+01C!~j@Q!~jL!sr$!~m@!sH&Q1}!sR1!~s9Q!~sV~!{3<B!{32!w^&!{6-C!y70!sF&!{9-!sF8!{<1C!{<2!sK&!{?;!sE&!{B;!sE&!{E;!sE&!{H;!sE&!{K-C!{K,!sC&!{N-C!{N8!ss/A!vL0D!t;4A!vL0!sF8!vL1D!vL6A!vLAA!vLAA!vLAA!vLAA!vL0D!vL1A!vL0D!vL5!~rJE!~r&D!~rE!|`$FO2S4R!~r@D!~rOH!~rHG!~r@R!~rPG!~rDG!~r+G!~rBR!~rUp+01C!zy0F!xh4D!zy0G!sF7!zy1G!zy6D!zyAD!zyAD!zyAD!zyAD!zy0G!zy1D!zy0G!zy6!sq/E!v&0H!t94E!v&3H!v&6E!v&AE!v&AE!v&AE!v&AE!v&0H!v&1E!v&0H!v&3!}{JI!}{&H!}{ELp+01JO2S4S!}{@H!}{OL!}{HK!}{@S!}{PK!}{DK!}{+K!}{BS!}{YG!zW0J!xf4H!zW3K!zW6H!zWAH!zWAH!zWAH!zWAH!zW0K!zW1H!zW0K!zW4!so/I!u`3L!u`6I!u`AI!u`AI!u`AI!u`AI!u`0L!u`1I!u`0L!u`1!}7JM!}7&L!}7EPp+01NO2S4T!}7@L!}7OP!}7HO!}7@T!}7PO!}7DO!}7+O!}7BT!}7YK!z53N!z56L!z5AL!z5AL!z5AL!z5AL!z50O!z51L!z50O!z52!sm/M!u9AM!u9AM!u9AM!u9AM!u90P!u91M!u90P!u9/!|FJQ!|F&P!|FETp+01RO2S4U!|F@P!|FOT!|FHS!|F@U!|FPS!|FDS!|F+S!|FBU!|FYO!yfAP!yfAP!yfAP!yfAP!yf0S!yf1P!yf0S!yf0!sk/Q!tpAQ!tpAQ!tpAQ!tp0T!tp1Q!tp0T!tp,!{VJU!{V&T!{VEXp+01VO2S4V!{V@T!{VOX!{VHW!{V@V!{VPW!{VDW!{V+W!{VBV!{VYS!yEAT!yEAT!yEAT!yE0W!yE1T!yE0W!yE-!si/U!tOAU!tOAU!tO0X!tO1U!tO0X!tO'!zlJY!zl&X!zlE\p+01ZO2S4W!zl@X!zlO\!zlH[!zl@W!zlP[!zlD[!zl+[!zlBW!zlYW!x|AX!x|AX!x|0[!x|1X!x|0[!x|+!sg/Y!t-AY!t-0\!t-1Y!t-0!sC$!z&L]!z&&\!z&E`p+01^O2S4X!z&@\!z&O`!z&H_!z&@X!z&P_!z&D_!z&+_!z&BX!z&Y[!x[A\!x[0_!x[1\!x[0_!x[&!se/]!se0`!se1]!se0!sC&!y@Ha!y@&`!y@Edp+01bO2S4Y!y@@`!y@Od!y@Hc!y@@Y!y@Pc!y@Dc!y@+c!y@BY!y@Y_!x:0b!x:1`!x:0cO1O5!sZ%1B!$wJ,!$QW%!sI%!uA%!$ot$2laS4Z!vy+!s@/n?S4[!s@1!$sw$0Q!sX+Q!sH0!$g^&!t/,!vc&!t&1!vL&!s}5!sS+!sH1D!s}0!%#6$2o]S4\!sU+!tH1!t6%!si'!wm&!ss&J!s5,!$p$,!tl,b!sF/!tT/!u?2!vF+319S4]!sC-MQ!s5+Q!%4,-!sT%2WS4^!sT1!s5'!$gL%!ss-!s$9!}bJf!}b&e!}bEip+01gO2S4_!}b@e!}bOi!}bHh!}b@_!}bPh!}bDh!xD+!sR$S4`!}e>_!}eP!{A%!|$%f!{V1!|3%g!|U:g!|U+g!|UBg!|U7g!|U:g!ua+g!|U;Q!|P%g!|P@g!|P+g!|P1g!|PB!tO4!u:2!v<+]!s>-M!s5,!|K3!|7&g!|F1g!|F2g!|F>!wW2h!wW:h!wW+h!wWBh!wW7h!wW:!z:2!wW>h!wW@h!wW+h!wW1h!wW94`!t|4!wA1h!wA1h!wA<h!wA1h!wA2h!wA;!#4_Ij!#4_%i!#4_Dmp+01kO2S4a!#4_?i!#4_NmO!#4_Fl!#4_?a!#4_OlO!#4_Bl!yK+!sR$S4b!#4_=a!#4_V!{O$j!{q:k!{q+k!{qBk!{q7k!{q:k!uL+k!{qBk!{q@k!{q+k!{q1k!#4JA!tO4!u:2!|/1k!|/1k!|/<k!|/1k!|/2k!|/<!w@5l!w@+l!w@Bl!w@7l!w@:!yf2!w@>l!w@@l!w@+l!w@1l!#439b!t|4!w&1l!w&1l!w&<l!w&1l!w&2l!w&9!#41In!#41%m!#41C21p+01oO2S4c!#41?m!#41M21O!#41E20!#41?c!#41N20O!#41A20!yI'!sR%S4d!#41=c!#41P!{Z1n!{Z+n!{ZBo!{Z7o!{Z:o!{Z+o!{ZBo!{Z@o!{Z+o!{Z1o!#3tA!tO4!u:2!{p1o!{p1o!{p<o!{p1o!{p2o!{p:!vi1!xC%!vi2!s;-!vi0!xz3!vi=!sP%!vi;!sD%|!sn-J!z'/!#3E5d!t|4!vS0!s>'M!s5,!vS9!sO-!s5'!vS/!{u&!vQ3!#3CG22!#3C$21!#3CD5p+023O2S4e!#3C>21!#3CN5O!#3CF4!#3C?e!#3CO4O!#3CB4!yG+!sR$S4f!#3C=e!#@NU!tW%2!{'73!{':3!tb+3!{'B3!{'@3!{'+3!{'13!~nA!tO5H!t}1!{A13!{A13!{A<3!{A13!{A23!{A8!vR24!vR:!x62!vR>4!vR@4!vR+4!vR14!~W:f!z%/!v<64!v<14!v<<4!v<14!v<24!v<5!~UJ6!~U&5!~UE9p+027O2S4g!~U@5!~UO9O!~UG8!~U@g!~UP8O!~UC8!yE+!%,R$4h!~U>g!~UW!t'$6!zl:7!tM+7!zlB7!zl@7!zl+7!zl17!~@B!tO4H!s2-!{&47!{&17!{&<7!{&17!{&27!{&6!v;5!wb2!v;>8!v;@8!v;+8!v;18!~%:h!yU/!u}68!u}18!u}<8!u}18!u}28!u}3!~#J:!~#&9!~#E=p+02;O2S4i!~#@9!~#O=O!~#G<!~#@i!~#P<O!~#C<!yC+!sR$S4j!~#>i!#IsX!tZ%:!t8+:!zUB;!zU@;!zU+;!zU1;!}jB;!tO+!s_&H!s2-!zk4;!zk1;!zk<;!zk1;!zk2;!zk4!ud2<!ud@<!ud+<!ud1<!};:j!xi/!uN6<!uN1<!uN<<!uN1<!uN2<!uN1!}9J>!}9&=!}9EAp+02?O2S4k!}9@=!}9OAO!}9G@!}9@k!}9P!$p#$!}9?@!zV+!sR$S4l!}9>k!}9V!y~%>!y~@?!y~+?!y~1?!|dB?!u4+?!|d-?!z<:?!z<1?!z<<?!z<1?!z<2?!z<2!uD2@!uD+@!uD1@!|D:l!wt/!u-6@!u-1@!u-<@!u-1@!u-2@!u-/!|BJB!|B&A!|BEEp+02CO2S4m!|B@A!|BOE!|BHD!|B@m!|BPD!|BDD!z4+!sR$S4n!|B>m!|BQ!y^-B!y^+B!y^1B!{|B!$th'2C!{|-C!yt:C!yt1C!yt<C!yt1C!yt2C!yt0!{A&n!vs/!tK6D!tK1D!tK<D!tK1D!tK2D!tK,!{?JF!{?&E!{?EIp+02GO2S4o!{?@E!{?OI!{?HH!{?@o!{?PH!{?DH!yO+!sR,!{<9o!#MlS!t2'F!t2+F!z[-F!y6:G!y61G!y6<G!y61G!y62G!y6-!t45H!t41H!t4<H!t41H!t42H!t4'!zBJJ!zB&I!zBEMp+02KO2S4p!zB@I!zBOM!zBHL!zB@p!zBPL!zBDL!y6+L!zBBp!#6XV!xa'J!xa1J!xa<K!xa1K!xa2K!xa'g0345!s>,!u=$OQ1_Q2qQ4Bg034\S4qO1Q3oQ4qO1g035HS4rQ1F!s3%fS4s!s3'6DS4tg036hS4u!s;'7SS4vg0382S4wQ4wg038RS4xg0392S4yQ1Fg039]S4zQ1F!%X'&O2S4{g03:@S4|Q!sA&QO2S4}O4g03:gS4~O7g03;GQ!t;&Q4xO2S50g03;if0f2g03<[S51!w>$HO2S52!wL%g03=5f0f2O2!xv$dg03=a!t2$Kf1O3O4S53i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5Q1M!%Z8+QO2f0i267__arith!sI$6i277liafas!sZ%7!w/+Q!w&/Q!v}&Q!vx&Q4t!uY,vQ!vd$Q4xQ!vZ$!v:'KO2S54g03>@S55!s<'OO2S56O4Q4~O7Q50Q53!uE%!u9%!u0'!yO$!sS%7f0!t{%!tp%O5!z+,!y3%!ym%!yc/!}F$Q2l!{P'p-0!tK$!s%$4;Q4qg03>gS58g03?SS5!%qo$3@<S5:Q1FQ3@O2S5;Q!s?$Q!s:&6O2S5<!s4'5O2S5=O3S5>O3S5?g03@eS5@O2!v\'O3S5A!ze-AQS5B!t7%AoS5CQ1Ff2O2S5Df1Q!s5%3O2S5EO4Q!{%,BMS5F!w48!s=:!wb?g03C1S5G!v%$!&M-%2S5HQ4|Q!w\+S5Ig03CTS5JQ4w!x\C!ss&1!ss+KQ4|g03D6S5L!w6$}Q1<O3S5M!t-&O8Q!t$'!u99g03DYS5N!uUTQ54Q55!ta'!vk$O!uK+P!saBO!u{$K!ts'7!tsBQ!tn9g03E=S5Q!sB7f5O6S5RQ5I!t+/!u]9!t}J!vr'S5SO7S5TO8O8O8!|f;i284__x!%`/$8i294__x!#8'$9i2:4__x3!s4$:i2;4__p!sP%;!|N01Mf!}+%S5UQ1Mf3!|w$S5V!#9L&!#8F%f!x|$W!sV$f3!#8a%f5!sY%!#8r1!{_%XQ5V!}i+!s+1128!s+$9!s+$:!s+$;!$55+!~T$N!#9X$!~f-!s8%!s2+!#9q%NO1f1f2f3O7!#5\&<1H!s1$<!#:T2L!#:T0LO!&>>&g03Eap+02!&IO+Q2|p+02OQ!&/t&p+01[O6!$O,'2KQ2!&'b-iO2S5YQ3@Q1Y!s`$O1O5g03G3!t:$!t#3P!t#0\!t#/L!t#04@O2S5Z!t#$X!s`$!t#&HEp+02M!t#3Q!t#0]!t#/!&Ki03gO2S5[!t#$[!s`$!t#&I!t5$N!t#3R!t#0^!t#/N!v%1!&-e-mO1S5\O1O1S5]O1S5^O2S5_!tD$L!s}$!tD&JjS5`!zQ$G!s=&Q1F!t1,P!%Ca4f0O2O5i2=1z!{@$=p+01@!#B2%Q!tu$2L!tu/O!%DM6!sT'O2O5p!xq%!yL%W!w6&T!yL'!s5+!&K@%!|W&!#<M2!#8K$!|>$a!#<R'!#3}O!#=$G!%t]7!s8$23O1S5b!%tS%5c!s/%!s3%dO2Q55Q!#6H,eQ!#5693O6S5f!#53-P!#4;<!#43$!#3g0!ve$5df0O2S5gf1O2Q5W!~c4!~W'!|C$V!yU,!&4S11Q!uH%S5h!uB'iO1S5j!s2%kO2!si,!xg%!tn%6!#?e&!sC$UO1!~L$KF!x<&V!#F8'3\O2S5l!#Ajf54Q4|Q!#;w+0Q1:!#?$$m!#AbCMQ1KQ5lO2S5n!#Ab13!#4~+26!u6-!sT%o!zc%5o!s6$O2!u?%p-0!s%+Q!#Ai,Q58!#AF0?O2S5pQ!#As&KmS5q!s1%LV!s-%M7!#>T'r!s\'!&5T$O2S5sO3Q!#Ax$tO3Q!#Ap$!t72<!s/'s!sP&uO3S5v!sS$S5w!sV-t!s:&x!s:'!s/+w!s|4q!s+$rQ5<O3Q!tK-!#C=&!s$,!}X,B!sZ$Df!xF+O4S5y!}cZ!|M:4O6S5z!s[<Rg03MUS5{!~vl5Hg03N9S5|Q54!y~+!tk96O6S5}O7!tm<!#C5X4|Q5H!tI'!t{BQ55!|102a!wt$!#C7+!u097O6S5!sH$!#C]G{!u>VOQ!va0!sSG!uk'S60!#D<j!#85+!&/B-!s%De!#8<+!#5~%6!s522!s,%3O2!u'+4O7S65!#EC>!#8-,9!#84$i2>4__p!#EG$>i2?4__p!#EG$?i2@4__p4!s4$@!#4251If2Q1If3!&_G-f!&_%%66f4!#]$+M!#ET%Q1Jf1Q!&^Z$f!%-g,ZQ66!sf'f2!&ll$!#E_&2O2S67Q1Mf2Q!ug$2!#E`?;!s+$>!s+$?!s+$@f0Q2eQ2`Q2^Q2]!&`M,[p+02Y!#9b$Ap+02NO8!#EW&A;!#T5%_de!#T|$A!#7a+!s`%W!#?;'!s5'!to&!#7]1Q!#Hx+!#7`4pQ5vO3S68!#5I1S69!#5B6!s1&CQ1Ff4O2S6:f3!#5W,6;!#Qa+!#QEYN`S6<!{}'HO3S6=!~E$!#NF&S6>!#NGX!#3SG!#@b'6?!}kE!#Pg'!v$$@!#P7K!#QhF!#5Y'!ubY5}!s@<~!#9{Q8O6S6A!u'A6@!#@<3T!y\%B!v4+!v81!#9&o55Q6=!vO'6>!#6oB6=Q4|Q!ti/8!#S,@!#4h3:i2B4__x!#4L$B!#F2%B0!~X$012?!}391JQ1bf0f1O2S6Cf!#RO'f2!s9%DQ1Jf1f4!}{$5XQ1If7Q1If8Q1If9Q1Mf6!&pG$6E!#4i$S6F!#5:&!~w%bf4f5O2S6GO2Q1JQ6Gf6!~q%MQ6G!#K;&!#SW6!#S]<B!#5/4f0Q2XQ2WQ2V!#v/'!#Lu%X!#h5'!s0$|!s0&fAfEfQp+02CO;!#Ei,A!u62!sX&V!sl+VO!v9$H!uF&H!t5&!s=$!uN&H!uN'+02H!#is%!#k$$VQ!&{x+!t$&!%:Z'2!%:Z'g03OCS6I!#6G%ZO!&ME$g03OeS6J!#8h$!sC13g03PHS6K!sZ2O2Q!s:+[!s:&Q3yQ!sl2\!sl&!#o5I!%0x%2!%0x$S6L!#o88g03PeS6Mg03QBS6Nf3O1g03Q`S6OQ6OQ6N!tk$!v$'^!v$+^!w&%P!u9%1g03R>S6Q!#L_%`!#Mg%1Q12Q5iO1S6R!#>>$S!ug%MQ!sR4!&G{05hO1S6T!s[%U!#?'&VO2!ta'v!#U|&PO2S6WO1S6X!{F%YO2S6Z!#qP?!%3;&S6[!#qSG!%3>%S6\Q!#qV@!%3A5S6]!s}'yQ6Z!#qYO!%3DC2!%3D'!sR%S6^!#q\/S6_!#q_/6Z!#q_M1!z?0]!z?&S6`Q6I!tP,\!tP+\!tP%a!{%%!z~+!s7%3Q6K!s1&!{Y'!sh']!sh+]!#@-$!{h3!y}%!{aK!%3A%2!%3A$S6b!#ws9!{H'f3O1!zM,dO1Q6SO2S6c!zg2!s@$!z@$XO2S6dO2S6!$Z3@!%3x&S6f!y}H!%3{%S6g!y}B!%3~5S6h!y}-!$Z<P!%4%C2!%4%'2!%4%4S6i!yz1e!yzV6^!ys&jg03R[S6kg03S<S6lg03TJS6m!#_4%^g03UVS6np+02_g03V`S6oQ!#E~$1FQ1g!s/'!#cQ'!s5%o!s51v!s504!{I$`!s6+!v?+!sT&H!sE1!v%%!s6,!#fX$!s6-]!sV2|!t,2M!tL1Z!sU2Lp+02b!s6,Y!s61!#Y~'b!#Y~&6p!sQ'[!sQ+BQ1F!#W10!s$9g03W=S6q!s0$XJS6rg03YSS6sO4S6tO3S6ug03Z]S6vg03[kS6w!&f&0!s%bPO1S6xO1S6yO1S6zO1S6{O1S6|O1S6}O1S6~O1S70O1S71O1S72O1S73O1S74O1S75O1S76O1S77O1S78O1S79O1S7:O1S7;O1S7<O1S7=O1S7>O1S7?O1S7@O1S7AO1S7BQ4@Q3@Q!uOP!sa%CO1S7DO1S7EO1S7FO1S7GO1S7HO1S7IO1S7JO1S7KO1S7LO1S7MO1S7NO1S7OO1S7PO1S7QO4S7RQ4;Q6lQ6vQ7BQ5^!t`&!sR%SO4S7T!sH%g03]9S7UQ4Eg03^GS7Vg03_9S7WQ7Sg03`GS7Xg03aUS7Yg03bcS7ZQ1KO1g03d1Q1Og03e?Q3\Q7Q!}P%Q2h!~'$7[Q7[O4S7\!t\01i!t\'!u'$]O4S7^!sH&!tW$Q7VQ7WQ7[Q7XQ!tC$fMS7_Q7]Q7Z!#>K&!s%'!#gD/7`O1O2!sL'!'B\$7aO2!s5$RO1S7bO2S7cO2S7dQ7dO4S7e!tI7dQ!uk$g[Q7YQ!tI92Q6TO1S7f!tL,!%2E$!t?$!s]3!#g,&!sU/h!sU+O2!#q5$7!s'$jQ7jO4S7k!vU03g!ym,!xX%lO1S7mO4S7n!u:-Hg03hiS7oQ7mQ!wq&O4S7p!x_+i[S7qg03jiS7r!wO$!z}$sQ3L!#oa0SO1S7t!t}'uO3S7vQ!sY&!zk$w!sY0!&~c$O1S7xO3S7yO2S7z!u:-sQ2@Q3P!se$!{9${O4S7|!sH03L!sH'!{L$}O4S7~!uT/Q7oQ7}Q!sb$80Q4BQ6lO1O3S8!s'$2O3S83O3S84O3S85O3S86O3S87O3S88O3S89O3S8:O3S8;g03l5S8<!#8_&Q!#tU-bO1Q6pfAQ51!#6$31PQ1Qg03mES8=Q1ig03mbS8>!&ss$8?!{f$8@!{v$8!#?J/1EQ1?Q3pO1S8Ag03nBS8B!tN&_!#<B$g03oHS8CQ!#:8$`Q!#:3ja!#:3@a!#:31a!#:31a!#:31a!#:31a!#:3@a!#:31c!#:31c!#:34c!#:3&8D!sQ'[!sQ+!#:3JQ6qO3Q6rQ6sO4S8EQ7BO2S8FQ4@O2O1Q3@O4g040RQ3pf0O2S8GO!'Qu%g0414S8Hf0O1Q8CQ8E!#5;$3!#?e+eQ!#?6+Q6tQ7RO4eQ6k!{9$uQ7TQ8:Q!yx/!#y0,!y`$!s0'f?g0421S8IQ!#=N/1F!#Gb&!vT'f0O!#c,$=!#rJ%1!#wj5a!#rHI!#f}$O!#r5A!#W&$S8J!t]+f0!tU%1!s>$Kf0!tn&dO1O1!#Si/26!uD-8@O2g042OS8L!s=0!uAH!#\uQ!$-3H!$3/'8M!$//k!#u}&S8NO7S8O!#Z|BS8P!vx$!#fv&!zE$QQ1Mf0!$-[$8R!#ZM$!$-@%!#uy%S8S!#Y3-S8T!wN/p+02\O2!wS/O3O6!#4?48AQ!#422Q8FQ5^!|-+Q!{z,Q!{u1S!{uBT!{u1\Q89!#6O&0!xo/=!#Ma&Q!#xm$g0432S8UQ3\Q6p!$;F%!#=`%3O1Q1K!#M@0!#{K%2hO2S8!'M-$8WO!'JO&8C!t[$[O2S8XQ8XO3!tw4\!tw1^Q88!}n0!$/@,!}M$!s0'fBQ!}i&Y!}i5Y!}i;8JQ!|C%Y!|C=Y!|C/Q8L!s80!|>we!#hDF!#r5$5k!#q4+8Y!|F-!{RGZ!{R&5gQ1Jf0!ss$S8[O2Q!{63\!vA/p+02Z!{6^1iO2S8]!{9D]!{9B^!y@1eQ87!{9,8W!{2/g044@S8^!x%-7`!{+,!{6E7bO2S8_!{6%`!{63dO2S8aQ8a!{66e!tt1kQ86!tt-`Q8=g044^S8b!}0,!tw1g!twI!sd:h!sdHO!$;%&!wc%c!#J`%!u\0jO2S8dQ8d!u\6k!u\1nQ85!}l0!$8+,!}P$!s0'f@!}l'!sB,!}l+!#?J&!}l=[p!}l<!sv+!}l+!s8-!}l_65!|sPe!|s&!#9=&63O2S8f!|s6g!uH/f<!|p^3g!#9$Em!|mBn!xA1pQ84f4!y$1mO2!s1'!#LO%2!y26p!so1zQ8!$3G&5d!zh,O2!$6|+bO1!#50$!#|q'!#G/'!#Fa'O2S8h!sB$!#Fs'!$eL0E!|r&!#Ft$bO!%DN%!t:'!$oU,!sP'!#^y'!#^W-!$z'/!$CJ$Z!z4'2!s8'!t#$e!s8-!sq%f!s8/!sy$g!u/%iQ!$8[-!%SH+JQ20!tX$NQ!$&}@!'f9-!s$/S8jQ1f!~G&2Q5]!s;%kO2S8l!'ji,S8mQ2:O2S8n!#@|'!#>E%!%M;'!s5+!$G~&2fQ2jQ2m!sX,!#KG$n!sx%o!$SI+nO!$ZO:o!sR%p!$F|+!%ER1!sH'q!sd63!%B`030O!'_K3!#K{'33!#K{'rO2S8sQ1MQ8r!s9&t!sY/!}'$3!%83'!s5+!$&$&2DQ2LQ2TQ2[Q!'\u%gQ8kO2!wq$f!s1$S8!'XU/O4S8v!#3l+!#3o6!$85D!$3:Tg045;S8wQ1FQ!$%w$!$%}'!$1}%fO2S8xO3S8y!s9&!u4%zO3S8{Q!sa%8xQ8zO3O3!$#l0!#?|?!s`%5H!s|&2@O2S8|!si%8{!#|T'S8}!#IR+!$5kU!to&!u3'7uO2O3S8~!t5$!tQ13LO2S90!$7r'!u6P7xO2S91!u6&!tC'90O3S9!#BP'93!$Vv$!#~oD!wB$FQ1Z!~B&1bQ1bf0!}b%!wH$94Q8uO2!$3h%Q20f!'fQ$S95Q94O2O2S96!sg/f1!x<%97!u|$S98Q20f2!um$!sj+2!u?$Q20Q97!v/&9O2S9:!#~?,!#~,'f!'Bh-!#31%f2O3S9!#}C1!tS+g!tI&<Q3l!tB'!sj,!vb%=!sP&!tL%>O2S9?O2S9@eQ9@ei2C3CfZ!vD$Ci2D3CP0!s3$Di2E3CI!s3%Ei2F2CS!s2$Fi2G3CZP!s3$GS9Ai2H4Hws'!s7$Hi2I5Blast!s5$Ii2J7Rhold6!$',$Ji2K5!s7$!s5$Ki2L5Rbit!'8{$Li2M5CTOT!tE%Mi2N6Cflush!s6$Ni2O3CW!$'q$Oi2P5H!sa+Pi2Q3Csp!s3$Qi2R3Hmo!s3$Ri2S4Rlf!sz%Si2T4Rpt!s4%Ti2U4Rhv!s4%Ui2V4Rnx!s4%Vi2W3Rpl!s3$Wi2X3Rn!tV%Xi2Y4Rou!uZ%Yi2Z5Hmode!s5$Zp+02XfMfafUfifef]fYf<p+02Op+0!sE%Jp!$v7&HfEfDfCf;f:p+02Np!$o4&Lp+02Kp+02@OH!xa,!#>,%sO2S9B!xl$!s<-wO2S9C!z@0Q9C!zA,B!sA&!#?T5z!#>c0|Q82!#Do-!yY%!{v%DQ3P!#qf,!s0+p+01d!#D}&!sE,!#D}'!#?&&!#D}<!sH$b!#D}7!sv,PQ1QQ8=Q1iQ8>Q3!&T1$2S9E!#E=%!sP+9E!$<2;!$</2;!$</$9F!$</29G!$</2!s+$!$;s%f3!s<05E!$<6/9H!s5/O4f1Q5D!$<I`!#5|&KQ5OO3Q5|!$:[&qO2S9I!#5n'J!$9hCP!$:~f!$=e'9K!$;%ZR!$;CW!tk@9I!$8h/S9L!$:V$S9M!tt,TO8S9N!$9$R!s+$!$8rC!#FN%f1f0O2S9Of2O3Q5W!$8[%6!$8`-Mf5!$8[$9P!#OY&!#^:&4O2S9QQ1Mf4!#BC%S9R!$8DQ!$8>Jb!}~+bO1fWf[f_p+02MO:!#LrY!#LQ$sO2S9SQ2!#h/%P!#L}>{!#L}A|!#4O0~Q81!#4O-9>Q3P!#~T,!s0+p+01e!#4D&|!#4D4|!#4DC|!#4D<!sv+!#4+'|!#4+E!#428!$Wf'!$YH$NO2S9TO3!$IZ,=O3S9U!$YL99TQ9F!$XC5!#4n7!#4t05!s65CQ1Ff5O2S9VO4S9WO4!sL+!s+%6:f5!#5B-X!s51Y!#5E$!s}02Q5EO4S9ZO4S9[!#5]_!$J{+GQ1FQ2=O2S9\O3S9]!$Tb/S9^!#5>`!#6\$RO2S9_!t$2`!t$`!#7o'9\!#7o$!#7d,a!#7Be9\!su+b!suC!#7d\!$KM;6A!$KgQ9O6S9cQ!#7R+d!#7R/!s$,!#7SQBi2[4__x!sF%[!#7gH!#7m,1bf0!$W+$KO3S9e!s=%f3!s6&f!#8<+3f6O2f5O3S9!+5a$Kf7O2S9!#Xs$K!|\%iQ1If:Q1If;Q1If<Q1Mf8!$Fx%!#81$j!#8P+6O2S9k!$JP$!#8P$!#8M=!$IwH[!#8eA!#8R&!#8o,!#^P&!#8y-!#5i&f2f6!#8}->!#8}X9S!#Eo$!#8rB}!#8rA~!#8r/!$%M+!#70'!xI&!#UbT!$QAB!~y1l!|^Z6?Q5zO7S9m!sg+60!$_tP!{/-!v_$6C!zh&nQ1IQ6Df3O2S9o!{,&2f3O3S9p!yV@!$qO&|!y23O2!yG/!y&-OO5!#;q/!#c;/}!#c;+{!#c6680O4eg045^S9q!x9%O2O6!s$9g046?S9r!sg/!$/L%RQ8;O3O4S9seQ9sg047LS9t!sx$!t?'_Q8EO3!sX&80!sa'!$08'!$0c&!$16'!$2]&Q!$32+!$3e&!$5X+!$7+'!$7W&!$8t&Q7R!$0x+!s$/S9uO3S9v!s4'wO3S9xf0O4Q!uR+_Q8EQ9xO4S9yeQ9yg048`S9z!v|$!$S2&aQ47O2S9{Q!+TL$I!sD2!'j-%i!'j^$9|O2S9}Q1kO3S9~!sU<n!sU%:0O2S:1!'ht$:2!sU<r!sU&3O2S:4!sU&5!sU54?O2S:6!'gm$:7!sv<z!sv&8O2S:9!$G+/!#F7/!$G+$S::Q2qO2S:;O2S:<O2S:=O2S:>!$V[$XQ9zQ9~Q:>p+02WQ9zQ:2Q:=p+02V!s4$5Q:<p+02U!s4$7Q:;p+02T!s4$:Q2qf:Q1_O4!s$,!u0,9{Q1aQ!$3z'a!$3zkbO!$3z?!sE,!}H,!se&^!s62]!sV2|!t,2!$3z6!sU-!$&4&!s6'Y!s61!$3z'dO!#f}$!sN'!#9='!$3wKS:?!$3z0:@Q7s!$M,29}!w8&:@Q7B!sD3:1!sD-wO2O1S:A!sG04Q!s726!sX,6wQ7DO1S:!s~59!sL+g049;!$<:%2S:C!sQ&2qO!$M|,S:DeQ:Deg04:IS:EQ:@!y6%4;g04;WS:F!#ge$<7S:GO2S:Hg04=ES:IQ1FQ:GQ1QQ7sO4Q4;Q:HQ!s=,iQ7B!s=6nQ7w!s=6r!s=9tQ:!sk7zQ:CO4Q4BQ:H!wx1S:JO3S:KeQ:KQ9z!#@B'Q1gO2S:LQ1MQ1g!#pVD!s%~2Q!$u8$!#qW1:MO1S:NO1!s$_S:OO1S:PO2S:QO2S:R!ux$!u{+!&}x&2S:S!v%$!~O'!sY%TO2S:U!sY1o!sY,V!sY$o!sY0WO2S:X!sY&2g!sH$!#3-&7bO2S:YO2S:Z!s{04!#}X&O2S:[Q1M!s8,Q1NQ!v%%\O2S:]O2S:^!sc0!#3n&O2S:_Q1M!#4#+!t`%`O2S:a!u;1!$Wb+S:b!tr$!#wy'!t6%cO2S:d!s[1!#x:+S:e!s[$}!s[1fO2S:g!uP1^!s[-h!#t{+!uP&12Q:O!wo%iO2S:jO2S:k!sh1]!sh-l!#v9+!sh$OO2S:mO2S:n!tz1|!s[-o!tz$|!tz1pO2S:q!vg1!+_&+:r!vg$M!vg0sO2S:t!tk1Z!t6-u!tk$Z!t61vO2S:w!tk1Lp!#{L&S:xQ!#y8'e!uH+yO2S:z!s[1Y!s[-{!s[$!s8'!$Nf%!%5p%:|O2S:}O2S:~!uU1!#8@&e!#8@%S;0O2S;1Q1MQ;0!z#$NO1S;2O2S;3O2S;4!tQ1!#}T+S;!%4h$!s8'!$'4$;6O2S;7!#=l$;8O2S;9O2S;:O2S;;O2S;<O2S;=O2S;>O2S;?O2S;@O2S;AO2S;BO2S;CO2S;DO2S;EO2S;FO2Q9zQ:LQ:Q!#J=/!$8Uk!#vEF!s+$!#xU%jO2Q8xO3Q8z!#xG%!$D|+fO7S;G!#J3'!#UVE8y!sc&!%<YHS;H!%<\/8lf0!#uc$S;!wn'97!#tc5;S;Jf0Q2:!#t`'p+02T!%;{&!#Iw&!#^H+!w&p5f!$ydXO!${0223O1O3S;!#iH&Q5zO7O7S;L!w;I8y!%0y+!~4$;M!wFP!#W8$S;N!#W2,If1!wT$Mf0Q25O2f!#?0$;OQ1MQ97!t6$!wV5!#U1$S;Pf0Q29Q8m!w_24!#TQ/4!{k$UQ;F!s/$SQ:T!{t~!{t;!%8@%!%'>';Q!{Y&R!#SO+!%DbIS;S!{/-M!$I{&;T!{2%U!%Dh7S;Vf0Q!%Ns,p+02R!{&~!{&f!#aw%!$,/&2GO2O3Q4|Q!{&5W!#3?I!{|$!zw+S;X!zzQY!zz7Q20f0!tl$!{&0Z!$N=$!|9%[!{+=\f0Q2JQ2E!wa2!{+7XQ;E!s/$VQ:W!#l3%;SQ!xJ%C!#B/'p+02S!xJ~!xJo8|O3S;]!xE0S;^!xH+_!xH+!wsS`!ws>!+{#&S;a!wv'bQ!wl?cf0Q2BQ2;!w'2!wl7ZQ;DQ9zQ2gQ:Y!#3rx5PQ!%P~WS;d!#3B+8Q!%Pw;S;ef0Q2i!#HP'p+02N!yi:!yfs!}yC!$Pi'2h!$Pi'!v&-!~`F!$6?%b!se,!v\Jf!yg0Jf0!$o$%!~J%7b!#>}8gf0Q2g!vj?!yP&^Q;C!s/$[Q:]fh!#v]>!%@F4!s+5Ef4!#t`,;h!s51if4!#v&74Q6:O4S;j!sU/O4S;k!#uF34Q5DO4S;lO4S;m!x`C!#sVhG!s+$\O2S;n!$+R29O2S;o!#3L'p!#sle;n!su+q!#sJZ}!#sdW!tk@;o!$+00;r!%?`1!{lL:\!$Z>+;sO8O8S;t!#t5V!#6|-!s+$!#t#9!%KJ&Q20f4f1O2f3O3Q!#s>$!%>E-!$+^+Mf4!#Oz$;u!|m%S;v!s/'w!#rwK!#rq3QQ2OQ2N!#Q/%eO!+iv,!#N]$!'-:'2eO1f9fffnp+02Q!%=p0!}r&aQ;B!s/$_Q:`!#=22Z!#VY'p+02P!#=2@!s%/!$7,468!$%93!~h2!}T'!s6'9Yf2!s1'W!$6~/;xO4O4!}n~!}n-K!%v0,mO1S;yO2S;z!}v01!,G{$2S;!$H]&!}xgz!{E+|!suC!#~fu!#A=H;{!#FY1S;}Q6AO7S;!u|/;XO8S<0!#~hZ!s+$!#~`0!#~W<f!#~P%<1!}f,2f5O2f4O3Q9kQ9Q!%H~%!#B7&4f7O2S<!#G-%:!}s'5!#G'$<3!#}`7!#}lUf0Q2Y!#}c+e!#}c4g!#}c'e!,%G,f9fZf^fb!}:%<!}{6dQ;A!s/$bQ:cf`!#<oO;lf1Q;kO!$@M`!{p&lO2S<4!#|c0<5!}>gOQ!}''!|s+S<6!t$C!|IE!#;C~!#;C2{!#;C0<!%S}2!#:f$!#:c~!#:c-1f4!#:c%!#:+ZS<8!$,z4!{=C!{4%!{2%!#:/6gQ;@!s/$eQ:ff\!#D{U!#Cm,!s<-6:!#DG-!#E&/<9O4f1Q9Z!#9Kf!$HqD!#7T\!zSY!$6y'<:!z%0S<;!z+~1FQ!#7%01!#7%%5XQ6FQ!#AJ&!#6OQ!$FvE!#6H5!zX+!z;$b!z;=kQ;?!s/$hQ:j!#AD&dQ;ef0!#o1+!sx$!$e-,eO!$j7$!sD+fI!#Q%~!#Q%,5S!#GaWi!#POR<<!#PO/Mf0!$gD'Mf1!sw$!#PO5<=!&1h+!v9'!vE0H!#P\7nQ;>!s/$lQ:m!wJ6!w:'!&>I$!s5+fJ!w;~!w;/!%/l/8M!vaK>!va/8RO2Q5U!vS7?f!&5=0!vS&!u];!vS&qQ;=!s/$oQ:p!vS&!}>+!$KW;pO3Q5u!#HgB!#6Z63!s65EO4O4S<@!#Hy/<A!#T+33!#T+$<BO4S<C!#6oC!$I^C!#79E!$GO,PO8S<D!#5LP!vh,1!$Di+2!$Di&<EQ<1Q9QQ5X!#4{F!$^M'e!#4[0|!xO'5f9f^O6!{28!#N+H!$Pv$MO2S<F!#N7?!$NkD!wEha!#;Xd!$JT,!#A\+!#JhgB!$JJ?9eQ9fQ9g!#JT,!$I\'Mf7!$[%$<G!#UI+5!#UI$<H!#JTj!#;15!#J]H!yh1!#;='=!#3D5tQ;<!s/$rQ:s!#U[2S!$%M'p+02Q!#U[C!&1>+!$eC'<I!#UBA!$VH,!s63D!$<x%!#7VYz!#R?`!#LF%SO2S<J!#RJ2<K!t'X!#g+%PO2S<LQ55Q<J!sx+MQ5R!#J42X!$JEOB!#R~4!&&i$!#m]&f1O2S<N!,gv%IQ1JQ2P!#]g%!{,%!#mh5!&%u/f0Q2RQ2N!#\g+!y815!yy6wQ;;!s/$uQ:vfl!#IMI!#et~!#et-OQ;n!#Pl%!#e^'<O!wI,!#b8iQ!#MG$!#`P'!$/t'!#`P6!#`m&f9fffjp!#`P;zQ;:!s/$xQ:y!#Af4!$31$!'eQ&!s5,p+02_!~'7Q<>Q!#?l,!sW+!scB!t\&~Q;9!s/${Q:}f?!#Bd|Y!#FyW|!#FySP!#C>/[!#Fr'|!#Fr8Q!vW%!%6?'!vW&Y!vW-]!vW7;4Q;8!s/$1Q;3!x55!$73'gO!$73%<R!$HU$<Rf@!#Fy~!#Fy-N!w;W;2O2S<S!w>RT!#K935!#K9,;2!wE9U!zv+<R!v:8!w4&7Q2q!s/$5Q;6!|C6!}=+63O2!s5,f?!w0~!w0/64!w0-64!vSKV!zk0f!vL'63!vL9W!~D,[!zk-!ud;O4!$R}1!s$9!$>B-g04=eS<X!$S=%b!$S=k!%^K,!$S=6!%^z,}!s61!$D}+!s6&]!sV2|!t,2!$S=6!sU-!$Bh'!s6&Y!s61;0!s?'!#8;'!%`#Y<YQ7@O2S<Z!xE$Q<ZQ:PO!$yP&!$=b&<XQ<YQ7AO2S<!#4[$Q<[!sO>CO2S<\!sO&\!sO>DO2S<]!sO&]!$#l$!sO8EO2S<^!sO&^!#wO$!sO8FO2S<_!sO&_!tI>GO2S<`!sO&`!sx>HO2S<a!sO&a!sO>IO2S<b!sO&b!#X`$!sO8JO2S<c!sO&c!%Aq-!sO2KO2S<d!sO&d!tI>LO2S<e!sO&e!ul>MO2S<!}y%Q<f!sx>NO2S<g!sO&g!tr>OO2S<h!sO&h!#;S$!sO8PO2S<i!sO&iQ;2!sO;lO2S<j!sO&j!%Bu'!$Xp/!s$9S<keQ<keg04>oS<lQ<YQ4;Q:FQ42Q1!y1$mQ:I!s4%Q7@Q:PO4S<nQ4;Q!s@0A!s@&o!s@4C!s@&p!s@4DQ7bO4S<q!s@4EQ:\O4S<r!s@4F!st&s!s@4G!sZ&t!s@4H!s@&u!s@4IQ:iO4S<v!s@4JQ1OO4S<w!s@4K!st&x!s@4L!tj&y!s@4M!sZ&z!s@4N!t6&{!s@4OQ:|O4S<|!s@4PQ;2O4S<}!s@4lQ63O4S<~Q4BQ<mO1S=0!#57DS=1O2S=2eQ=2Q9!%G-$!yx'6rQ35f0O2S=3!yw%=3Q1f!yR$=4i2\1xpB112\!sY$!s_2!&\d$!sd%5!sd&5Q1NQ61O1S=6!sl%7!sg%S=8!sj76!se%9!se&9!{m&S=:!s]';!$Qo$=<O!u{$!#?+$!#>D2!#R%%!#>I+!#P@U!%6T%!#vQ'==!sVD4|Q8x!#BQ&!&b+=!uh'1KO2S=>Q1!-+g$!w-$!&b<0Q=4eQ=4!%@Z$\Q9zQ=8Q=<!upd!uCI!#Dy$!x$$!uKG!u@+!xZ%!u@37eQ=7!u@/;!#d_&!u@~!u@&!#G0+!u8I!z5%!u83:eQ=:!u8'!#Bt&S=?!{02g04@>S=@!#B^%d!#B^k!#@p+!#B^7!#AG,}!s61!#pR+!s6&]!sV2|!t,2!#B^6!sU-!#R='!s6&Y!s61<R!s?'!#S`+!#B^X=A!#4?$3S=B!~r&B!|7&!#478=@Q=A!#4:,3S=C!s_&C!zV&!s_@6!sZ%D!sZ&D!xx&!sZ&!#<S&S=EeQ=Eeg04AIS=F!xX&c!xXld!xXAd!xX2d!xX2d!xX2d!xX2d!xXAd!xX2f!xX2!s6,!#S$'f!#S$&=G!sQ'[!sQ+!xjZHQ!#;8135Q1fO4!s=4!,~+%=6!sB66Q;2O4Q!#;`&S=IO2S=JeQ=JQ9zg04BXS=!&z%&cQ=AQ:Ig04CfS=LQ3yQ7r!&8,%!$q4';y!$nu%=MO3S=NQ4EO4S=OO4S=PQ1IQ!su3Q!sp&y!sP&QO4S=R!sP?v!sP&SO4S=T!szBHO4S=UO4S=V!#;b%WO2S=X!$ej$!{D%5YO2S=YQ!%W:%!zO'=M!%zb%S=Z!#S]a!$\L,!#<EE!$Yf11iO2!&m|+!#S~H=[!tz&;U!u[&20f!''x$!#T#7=\f!$]+3!$e0s!$[dJ!uv2=MO2!$hu%!$cpW=]!u',;!%WC%f!xM-!v,5!s+$>S=^f!$[Y6!$c_4!#5~'!%Jn$=A!&3w$=_!%uz$=`O!%X1&=_!tF,O2eg04E2S=aQ=AQ=NO2eQ3yp-0g04F=S=b!{-&=OO3S=cg04FZS=d!{R-g04GdS=e!sO0fO4Q!sy&fO2!%wc,101eQ=PeQ9zQ=RQ=X!{i,3!{M$gQ1JQ9=!{[&h!{[~!{[>90O3S=i!#E0'j!{YKk!{Y83LO2S=!uG$m!{_7nf!$`A3U!{_1S=o!{bf_!{bR!%gw&!';h+=p!{]Q!t~-;b!{]+!%_H$!v-$r!{`=sf!$_M6UO4S=t!{cEwO2S=u!wA&v!{c,u!tL,O2S=we!zf&7y!{a+Q!{\,QO3S=xQ!{W0Q!{R,!sE$y!{R,y!{R6R!{R%TQ=W!{R,9>O2S=!s4$9<!v%&{!{Rc!$v0O9!#laQ=|!x6'!w2'99!#7m8}f!$uw3V!#7ms!$tWJ~!#7Z]~!z{-O!wq$8!#7S@>0f!$t46V!#7SFsO2S>!#31%>2!zn+>1!%i+%!#7S$!zk'v!zk7SO3S>3!zk<!sE$4!zk+>4!zk6T!zk%V!#lw%1IQ=gQ=hO2S>!#Ru&3L!%p8$>6Q!'S|%4HAS>7!tC+4!&'Q%4HO3S>8O2!#l~x;Q!s@<^Q5fO!&vyE=jQ=p!{hL>9!#m^'Q;T!s+$af!&'D%IQ=mQ=r!{w8>:!#4w$!#8,=Q9zQ>6Q>8!#SqI!{Z@90!~>$1!{Z&!#SU;>6!#SE0S>;g04IAS>!%a^&c!+p@%!#9s~!#9s8=iQ<LO3S>=!}v]>>!#9s4Q=lQ2P!#BSB>?Q!#9Y0!uu%g04JVg04KAS>@!#LC'3@!}c%!&9b&2PO2S>Ag04K[S>B!#LU%>@Q8>Q1Jg04L!sb,!sZ'!&;h$!&:V+3@Q2P!&;~&!sv$CO<!y+a4{Q55Q<L!y+DA!y+'!#4d%7S>DQ1=!~\'lg04LbS>EQ1<f0O2S>F!#T9$>FQ20Q3lQ8?O2S>GO2O2S>Hp+01if1g04ML!sj+Q!se%1O2S>IO2S>J!sh$IQ>GO2S>K!|a%!s<+!s~%2!$g&%S>Lg04N3Q>JQ>K!sL31F!%zX%\Q2PO1S>MO2S>NO2g04N\S>OQ>JO1Q>B!w8$FQ1M!sY/!s4$!wv$OQ1M!%nQ$O1i2]1y!sH$]!sN&>IQ>I!wg&>IO2Q>GQ>Ng04O!$@f-!s%'20!t20!s18!sJ$Q1F!s{%g04O!'NT$Fg04PCQ9OO4O2i2^1m!sW$^i2_1n!s1$_!}\$l!t\&3lO2Q8?Q>Mg04Pg!z=&!s%%8>!zC$!tN842!sg&8>f0O!&oH&\!zI&>CO<OBO<O6f0O4S>PQ!wK$QLS>Q!&&d,iO2S>RQ:V!#:}%1i!|&&KQ2A!}#-000S>SQ>Q!-p_1>TQ2]!sW'!s7$!#Gn'd!se3Vg04R=S>WQ1QQ24O2S>X!#f#&QO2S>Y!sa'4!z_%1KQ25!sl3Z!tx'!sY$[!~D%ReS>\!s}%f1O3pB0000i2`2Ha!v4$`S>]Q!sS$!t1'!s~/!sF$^Q!tg%3\O2S>_Q!t\+3\O2Q5n!tT1`!st&!tD%3\!tD,!t>'a!t>05lO2S>b!tA1c!tA&2yO2S>d!tA,2y!uw,z!uw3e!tI02y!tI5f!ua1z!ua3gQ>Q!-ne,!w}$!%fD%!/$\-!x9,8!tR3i!u0&4]p+031!sU%!u4'!s;%2O1O2S>j!xP'!$V$+3!'M3$>k!s|1!uM0!sO%4O1!uT3!uQ0!s{/!+LS%!u`/!v}'bO2S>l!v}-b!v},c!uQ3m!v}1b!v}5n!v}1c!v}3o!tF&1UO2S>p!tF,1U!tF+1!'a%1S>q!tF01U!tF5r!ur1V!tF3s!tF'OO2S>tQ>YQ57!u^'l!t>3u!t>1O!t>5v!u^1l!t>3w!y]$Xp+03;O!%X[%!tj&!s;'O2Q>b!sg'!&A/&=!sS&S>x!xp3Q!'_2,!zU$yQ:S!zG-I!u<3!#^&$!#@m5!'Q[Z!#=%?=iQ!&?WL!'mv$>!'=I&O7S>{!#F^B!$9CB!tLS;]!tL-|!$CBH!#9t&IQ!#UT$0!#LQ%}!&>9$Mf1Q20Q>}!#=u,!%MG$Jf1!$Ue$Mf2Q95!#ak79f0!#?1%FO2S?!&<{+fD!#H/&i2a7__sat9!'hw$ai2b!s7&!'JW$bi2c!s7&9!s7$ci2d8!s7$10!#AA$di2e!s8'!&$d$ei2f!s8'!&Qo$fi2g!s8'!tI%gi2h!s8'!v7%hi2i!s8'!$IE$ii2j!s8'!#EB$ji2k!s8'!u$%ki2l!s8'!u%%li2m!s8'!u&%mi2n!s8&1!u&%ni2o!s8'!u&%oi2p!s8'!u&%pi2q!s8'!u&%qi2r!s8'!u&%ri2s!s8'!u&%si2t3Hx!t5%tO2i2u2Hx!x\$u!#>s$O8!$:P&=wQ1IQ!#P9&Q!#P4,1aQ=vO1g04SIQ1bQ7x!%u'%S?1!#PK%!#RP%!#R,/7yO4!#RX4UO3S?2!#RX;!sE$3!#RX'?3!#RX5Ve!$<u,g04SiS?4!su/!$0V$!sx$O2S?5Q=OQ4;Q?5Q=Q!s/'S!s/'UQ4BQ?5O1O3S?6O3S?7O3O3S?8O4S?9eQ?9g04U8S?:p,2fxQ32g04VJS?;!'&{&lO1S?<O1S?=Q4;Q3yQ4E!s/=H!s/-BQ3y!tH%>!#qo&S??Q4;Q1?Q:G!w;$WWS?@Q7QO1S?A!sA-Q?@Q7SO1S?B!s<3]O1S?C!s<3mO1S?D!s<3{O1S?E!s<3}O1S?FQ4B!s<'O1S?G!#sg-S?HQ:JQ=1Q?8p+02eQ!#tZ%!#wQ]!#uc,!#wQ6!#v:,}!s61!#wQ$!s6-]!sV2|!t,2!#wQ6!sU-Lp+02hO!#wQ0!s6,!#wQ'hO!%lz5!sN$!#wNJS?IQ6q!#wO$Q3v!'>N%dQ3xg04XbS?JQ7ZQ3~O1S?KQ4;Q:GQ6w!#QJ$!s4,!'h4%1S?L!s<&7s!sE-?O1S?M!s7-@O1S?N!s7-MO1S?O!s7-NO1S?P!s7-OO1S?Q!t+'B!s@,6xO1S?R!s@']!s/&:!sI'7{!s/'w!s/'}!s/'i!s/'c!sv,71!uQ+!sX+6wQ73!s=+:C!s=-!v#076!s407!s408!s409!s40:!s40;!s40<!s40=!s40>!s40?!xh%!|>$!xhFS!s,%T!sJ=!%pT$Z1S?Ug04[=Q!'/x$3@Q7jO4Q4BQ?U!#3F$VQ?<Q!#}G$!$>c'!$>R'!$>A'!$>0'!$=w'!$=f'!$=U'!$=D'!$=3'!$<z'!$<i'!$<X'!$<G'!$<6'!$;}'!$;l'<~!s/&!$#c-:iO!$#c;!sB86!s=9?!s=9@!s=9M!s=9N!s=9O!s=9P!s=86x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=870!s=9!w6972!s=93!s=94!s=9!xV97!x:977!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9!zB&!$CxF!s$cS?WQ4;Q=LQ=N!s/&7y!s/'v!s8-BQ=!-no$?XO3S?Y!sc%ZQ4!#AR&=LO2S?[Q!$-~$!se%7yO!#3[$[O1S?\O3S?]Q?X!s[&!s%&GQ1FO2S?^Q42O2S?_Q:GO2S?`Q:IQ!s4$!s/$^Q42Q:I!sV%!'<h$O4!&:e$7}!vc%!sYD2@!sY+{!sYHBQ3gO4!#o;$7m!sYJ1i!sY+]!sYJ5^!sY+S!sYJ4@!sY+Q!w+&`!#8u+S?a!s,%bO9S?cQ9xQ51Q:Fg04\IS?dQ3o!&5t$2S?e!t/$!s9+Q!sU$O4S?fO2Q1EQ?eg04]XS?gQ32Q?;Q?=Q4HQ??Q?Hg04^_S?hQ3v!#CD%43Q1FQ?IO2Q?8O5Q!&7,&8Q?fO3dQ5!#bL$=Q1aQ3vO1S?iO2S?j!/i\$f1f0OL!'X<+1Ig04`1S?k!$<v%f!$<vk!$@b+!#DK7!$A9,}!s61!#DK$!s6-]!sV2|!t,2!#DK6!sU-Lp+02i!s6,Y!s61!#DK'i!#X=&?l!sQ'[!sQ+!$<vX?mg04a<S?nQ?cO1S?of0!'Y2%!/#^%Q!/#Y$4bFS?pg04cTQ:Jg04dbO2S?qQ?oO2O2Q4EO3S?r!&1k%1]!'kj%?s!&9Y%h!s5%tO!%I4%i2v1rpB112v!xR%ekS?u!#N3%eQ?mQ?cO4!']w4!,_V%2!,_V$S?v!']w'0!&3-%!uI$g5S?w!uI&xO2O1g04h=S?yQ?m!se$g04iJS?z!sJ&{!+Vh'!#W0$i2w1RpB012w!+XT-1IQ!zG+g!zGlh!zGAh!zG2h!zG2h!zG2h!zG2h!zGAh!zG2j!zG2j!zG5j!zG+|!sQ'[!sQ+!zGZ}Q!z:0!ya+!yX+i!'a-3v!wV$!yK'fQ?}!yK:g!yK&f!+]60!yH+}Q!y;%Q?yQ?!#Op$Q!y%4!x|%!'e^Ii!t@&h!ze&~!'e^4~O2S@0!'d\%h!'d\&@1!'d\G!,N?$3S@2Q!'d\@k!}-$@3!vW00S@!t$+!#VH$HO3S@5Q!'dbI!,Si$!'db>!,UQ'!sR-!'db'@6!#e|%!tN,EO3S@7!'de'S@8O!$cb,!wA$!+^E1!}C1i!}Clj!}CAj!}C2j!}C2j!}C2j!}C2j!}CAj!}C2l!}C2l!}C5l!#V16l!}@OS@9!}C1@:!}C=!ya2!}:1hQ@:!}:/!{^-!|{'@:!|{-@:!s\%!|{4!xK0j!xKlk!xKAk!xK2k!xK2k!xK2k!xK2k!xKAk!xK2m!xK2m!xK5m!#6h&@;!sQ'[!sQ+!#6hX@<Q?of1!xK5!#3:'l!#3:$=!xW>iQ@<!#6k9!,h/%2!,h/$S@>!#5Q,!xq&<!xq/<!sS%!xq2!#6fIm!t;&l!t;&?!t;-!#6['l!#6['@!#6[F!'6:$O3S@A!#6[Ao!vG%B!#6[2CQ1IQ!#6MLo!#6MC!,X&'!sR-!#6M+D!#6M%!#63@S@Ef0!|c,l!|clm!|cAm!|c2m!|c2m!|c2m!|c2m!|cAm!|c2o!|c2o!|c5o!|c+!uu+[!sQ+!|cZGQ?of3!|c51]f6!y<%HQ!y?2!|`1l!w^&m!w^ln!w^An!w^2n!w^2n!w^2n!w^2n!w^An!w^130!w^1!s6-!#}e'0!#:h5!sN%!#:hLI!w^2J!#4T-!~}-4!#4:&J!#4:-J!wP%!#4:2!xB57!xB%K!~g%3!%CJ$@L!xN>m!xN&n!xNlo!xNAo!xN2o!xN2o!xN2o!xN2o!xNAo!xN21!xN21!xN51!}-+M!sQ'[!sQ+!}-ZN!#9|9!,mz%2!,mz$S@O!xh+5!xh'N!xh/N!sS%!xh0!#9zH31!t9%30!t9&P!#9z530!#9z'Q!#9zG4!#9z&R!#9z@3!/R6$@S!#9z2T!#9zO!$5`$!#9z>3!,_6'!sR-!#9z+U!#9zIVf0!|Z39!u8%W!uG&2!#ON@30!|W%31!|Wk32!|W@!sE-!uu%2!|W1!s6/]!sV2|!t,2!|W6!sU/L!xh&!s6'Y!s61!|W+4!#6#64!|TOS@X!|W2Y!#6#/!{&,8!|='Y!|=/!#7i$!|=2!wl/1!wl&2!wll3!wlA3!wl23!wl23!wl23!wl23!wlA3!wl25!wl25!wl55!#5E'Z!sQ'[!sQ+!#5EY[!#5E83!,o|%3!#V<$S@\!x-+!&j]&@[!x-/!#6v$!x-/!#5CI5!t7&4!t7&]!#5C64!#5C'^!#5CG8!#5C&_!#5CA!#<e%`!#5C2a!#5CP7!#5CC!,b9'!sR-!#5C+b!#5CIcf0!{x,3!{x&4!{xl5!{xA5!{x25!{x25!{x25!{x25!{xA5!{x27!{x27!{x57!{x+d!sQ'[!sQ+!{xZe!#4f/!zM,<Q!&xm,35!w;l6!w;A6!w;26!w;26!w;26!w;26!w;A6!w;28!w;28!w;58!w;+f!sQ'[!sQ+!w;Zg!#3R-gp!{<$!#3R/!#3=2!,qu%3!,qu$S@h!wn+!#rf$~O1S@i!#3E%5Q41!~~&!'fc$!'|g&39!'|g6Q!'|b$!ug+9!ug+jO!'|tD!'|i$!s|0!'ru&!sp$!'uTJ!'uI$Q8=Q!'tN6!sq%!'tNZ!sd%!'tNK!'tC&!wV+S@k!$ZK'!|7&!wG2!|7+6!|7l7!|7A7!|727!|727!|727!|727!|7A7!|729!|72!s6,@j!s?'[!s?+!{}ZlQ?K!{}+lp!{1$?V!{}>7!{}&6!{}&m!w\+>Q!{u+6!{u<:!{uG:!{u+n!{ub:!{um:!{u`:!{ua!#=T$ef0O1Q@kg04jSS@oQ16!s8$16f1O1!#>X&6f2O1f1!#j'$EQ1FQ>Ef3f2O2!s/%!#@G%p!#o8+!sI%!'hm$!s/$0!tI$!ss%3O1!sA$!tR&S@qQ@p!sB&4O1!0kn$!sB%g04k1!$%G%3f0n20!uO'1!uP$000i2x2b!#?V$xi2y2b!,>-$!$h>$_S@rQ!uM4@qpB112!%Ni$y!s+$_S@sf0Q1!0db$<Q3~!'7l$@tQ@i!$gA&~O!'xw&>EQ1<Q@t!uU$!s1$iO2O3d!$lb%<S@u!#OB&!su,Q1`!#uK&dO3Q@iO3S@vQ8IQ1=Q@iQ1=!|'59!|'&8!|'&w!|'+@f!#E@&8!|&<<!|&G<!|&+x!|&b<!|&m<!|&`<!|&VS@y!|,-i2z1b!yY$zf1Q@tf0O6!wd58!wd&7!wd&z!wd+?Q@t!we&7!we<;!weG!$`[&S@{!web;!wem;!we`;!#4i`Q!,Ag$@!s~$!wZ4!-&:%3!-&:$S@|!wZ+A!wZ,9!wZ+f0O2S@}!#5n,012=f0!|Y7!u@&!+mV$!|J+!+o#$Q1O!u37!sY&K!zW,g04kUS@~!uk&dO1SA0!sa>M!sd3m0SA1!+ix%!s=-nKSA!vF$Q1f!su6SA3g04ogSA4!uH-!u<-!sq'fWfVO5!{T+!#3x-!v^,!#3y,A3O2O3SA!#FT$O3g051DSA6!#SOF<!wr&;!wr%A7!#SO6;!,cLM3!,w5$3!#SIA>f1O2SA8!#SI0!#SFP>!#SFC>O!#SF&>!#SF3!#SCEfAQA6!v[>;!v[&:!v[&9!v[+B!v[,:!v[O>!v[,!#bw'B!'Na$A:!0;^$A;!vs31]fD!vm%<!v|&=!#cC3!vy-!s[+C!08R,A=!sA3?O2SA>!w@9=!w@5!s[%AO2SA?!wJ0=!wJ+!s\-!sY-!08[$Q!08V%A!+ZZ$2SAA!wg'7!sU&A>!'O_$AB!#@D%AC!x%5!#858=!#3A7=!#3AQ=O1Q@~O2Q!#34J=O1Q!#3/0!s8$!#3&=O2SADQ9z!~Y'!#69/0!#69-ADO3SAE!yl-1EQ42Q43Q1@QADO!0Bt%AF!z&+QAD!z'0!wV$SAGO3SAH!x80A!z1&I!z1&J!z16C!z1%!#t&&!%/2$A!#t&00SAM!z76B!z7/N!sA3!z7$O!z79<!z78B!z7&P!z70!-:,'!s\/!sY-!z72Q!~u/SAR!z7-O!z7&!+CF%SATO2SAUO2SAVO2SAWO2SAXO2Q@rQ!#FC1v!#FC$AYQ?!#FC'vO!#FC0AY!#FC'?!#FC1AZ!u%'!su,!#FC&v!#FC$?iO3SA[Q5`!tz$YQ!#FC6<f!#7o%3!$>x-C!#OD+;!#AY;?!|J8?!|JR?!|JS?!|J4?!|JD!#?%0zQ@uQ@v!v7&@t!v78=QA!#<e$!#7i%!#i$+D!#IT'<!v:<@!v:8@!v:R@!v:S@!v:4@!v:BSA]!#>b$^!v@1AZQA[!#Ln%?!#Ln8>!yQ%!-<T1E!#?p+=!v=<A!v=8A!v=RA!v=SA!v=4A!#6uE!}]$`!v=0f3QAY!#K>,!y4/Q@tQ!vl+f0i2{4Hms!$zF${!}t%Q@if0!&Sx%<Q?!s3/9zQAFQAXQ51Q42!,s/$Aa!s=$HQAWQ51Q3pQAG!%dO$AJQAV!wl&!#6l$:Q!0S/$=!~}%f0Q1h!u+'SAbp+031QAIf9Q47Q!,xw%:Q47Q!0QC$4>Q4CO3SA!#IO%SAdO6!t8$MQAU!#88$f;f1g051^SAef1QAcQ4DQ52f0O5O2i2|2Hr!t>$|i2}2r!#`f$}SAf!sm$RQATQ@5Q5`!tI$EQ3y!${9$f0g052oSAgQ2qn0112z!wM'i2~1!%th$~SAhQ1_Q4Hf0O6SAiQAgg053LSAjQAAf0O!$~<$<i303HndpB0130Q@7!vB0;Q4?!vB2w!vB,k!$&}$AOf:Q4?!vB-?Q!v4,lO6!t&%!&:&2!xU-!x[&i314__rcpB213!#XO${i324Hinv!sj$!#Y9$2n211!z;$1012!zD&!sT$<i334Hfr!sb$33!sTE43H!0RC$34!sSC!s+$!tO+0!sL-12\!sL$212~i354Hsok!u9$5i363Hfb!s3$6i373Hv!s3%7i385Hpins!s5$8i394Hsc!sk$39i3:3Hs!u}%:!#wt>!,7;CQ4HO1Q!,7&$dO2SA!-?n:!,6Y5!,6=-!,5l-A!->{%!,4^1A!-=mMei3;2O!vw$3;f0O1Q3BQ6jO1g053kSAn!#3z$2b!,9<%g054MSA!'[C$!s@0Q1JQ6S!s;,O2Q!,9`'!sJ'O3!s:,c!s^'3yQ!sv/d!sv7!+WU$!$EUHe!$3l%d!#;K%p!w`<f3!,;V/h!,;V/AqO2SAr!,;V?d!#}&&As!#M#F2!/2F$3SAtQ!#P_?2g!#EV$u!#EV2v!xk-r!,;YOg!#PmB2g!#E8&!sR-!#}5'Aw!yy1r!,;YP!'_>-!xK$6I!#oG+2P!,B<-!s=/3SAxQ6WO2Q6WQ!,Aw$Ax!xu?!$Zr6!#<@'!xV'l!xV&SAy!,Ad%O2SAz!xX:!$[C5!$[#-!$ZS-Az!wY%!$YB1Az!vKPAxQ!},+j!zQ'!|0/!s;+1JQ6V!s;,!}$/!sJ'!}$/k!s^'!}$2l!sv7l!}$C!$O=/!w11f3Q4EO2SA{!vr;!$OZ4!$O>-!$Nj$!v[&{!vr&D!vr1{!z?Ym!~B+k!+%A/j!$D8%k!$D8kl!#wQ?!$\3-}!s61!$D8$l!#wQ0!sV/|!t,2!$D86l!#wQ0!$Ip-Y!s61!$N@'n!#g?&A!$gg0n!#wc\A}O3SA~Q!,>H'!++9+!++K'!++]'!++o'!+,%'!+,;'!+,M'qQ!,8J$7wQ3ZQ7xO3SB0O2SB1!sH'!+-2'!,7V-E!,7V-B2!s@/g0551SB3!,;i+!,U0%B4O1SB5Q7]O4SB6!st1VQ:BQ7Z!%]%$B7O4SB8!sH-Hg055cSB9!,=F,2Q!,UM'B:O1SB;!t%&<!s_&6v!uM&3PQ7WQ6wQ7FO1!s-$GO1O2SB=O4SB>!$wc'3SB?O3SB@O3SBAO3SBBO3SBCO3SBDO3SBEO3SBFO3SBGO3SBHO3SBIO3SBJO3SBKO3SBLO3SBM!+J%+j!,9s/nO1QA|fMQ!,9s1n!+tG%!,9N6!+:@-kQ!+L?'@G!&$O$BN!,5H-!+:K8@G!,57>jQA}!,57$SBO!}~&A~Q7TQBL!u?0!,5:,nO1!s0,fKQ!,55-!sB$!&zT'!s9$o!+L?>Lp!$\}%!,3g9n!+w\-!s8-!sn'PQ!,0/+30!%mV$hO!+v,Q!vx'BN!,0/D@G!,0/>!vm%T!vm$P!vm-\QBKQ!,021n!#sg=A|!#sUKSBQO!+}4,A}!,/z$BRQBR!+:p/!tj%\!tj$S!tj-^QBJ!xY0!,/},!x=$!s0'fN!,/}/!xY1Y!xYDY!xY=Y!xY4Y!xY5ZQ!,,R+!xY'f!xY^1iO2SBT!x\D]!x\B^!vp$U!vp-eQBI!x\,BQ!#x@7!uT$!#x@PSBV!xY3dO2SBWQBW!xY6e!tg$X!tg-kQBH!tg-V!#y9:!tj%!,,C[n!#y9W!uO1jO2SBYQBY!uO6k!uO$Z!uO-nQBG!{&0!,,;,!zf$!s0'fL!,,;/!{&1[!{&D[!{&=[!{&4[!{&5eQ!,'a+30O1fH!{#^!,'aC@G!,'a>!vj%n!vj$[!vj-pQBFf@!wT1!,'d%A}!,'d9!sr%p!sr$\!sr,B1QB!1gp$!&tN,!/G{%J!yC-!,'g$SB!,j&$J!$jf,!$j@'!sY&!$jO'!+Io+SB^O2SB!1cA'0!$ev-[!t@-!,'m'SB`!sS,!$b&+!$a|'O!,'p-SBa!%dA%!$<f$!/KD$B!%eA&!$>I$1!s;%c!%ek&!$YM&O2SBd!s;'!$\I+SBe!s;'Yp!$Fs$O2SBfQ!,&a33!1w|+!s5'!&eE%SBg!,&d:3:!sv%!+4;$!s8'!s^+i!sU-^p!%gd'!,&%'!/#B1!sE%SBj!sd%k!sd3!-}X03<!,&g'SBl!sR,!$/Y'?!#G@&Bm!s]%Bm!s6$O2SB!ut/!vv$!-u>'!s5+!&fp%SBo!,&j/!,&@c!,#rb!,#\7ZO2SBp!,#\+!+~cS!+}}'!+}h'ZO2O2Q!+}K8Q!+}379<Q3[O2Q9?O2SBqeQBq!#dz$C!s+$D!s+$E!s+$F!s+$GSB!#f>$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$!+|v$Q!s+$!%8j$!+}=$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$!}i$dfYfmfafufqfifef!}Q$!}y$fp+02Vp+02Up+02TfQfPfOfGfFp!+zg&Yp+02Xp+02Wp+02L!+zI1A}!&8V$Bs!,$7$Bt!s?-wO2SBu!v|'!sZ%B!&@\&0QBs!+zL%SBv!#6B4B1!+[2+A~Q7|QBD!#:'-!+zD-l!#3n'l!#@P$0!+zD/l!#:-/!#5\&f!+zD@nO!+zD;l!+l~-!s8-!&3y-!&6w&!|G%!'Bw0<F!+lb,uO3SBw!'HJH!'HD2!s+&D!'H9-!+z13<AO4SBx!}aBg056USBy!}[U!+kq%!'iy&!/9B%Bz!'u4+!&if&O6SB{!'7MB!%s_\B!'jH&!sSABzQ55!+kT+O7SB!'aTD!+|<+!+yJfSB}!';96!z^%b!$Ir$Q1KO3QAg!$%9%B!%tQ+3!|[$!$Jl$O2SC0Q67Q!+yn44!+hD,Q!+yO`SC1!'EO/!$}_'!'EO+!|B'f>f[fgp+02Y!+yRR!#T91sO2SC2!+yRD@G!+yR>!#Az$|O4eSC3!#3U,~QBC!#3U/!+yU,l!#AY'!#3U%1!+yU/!#3U0|!#3UC|!#3U<|!#3U3|!#3UE!#3X49TQ5>O!+y-2Bw!+x{V4Q;jO4SC4f4Q;iO4f1Q;lO4SC5!#>+B!#3D99^O6SC!'kjC!'CHD!~yW9\Q!-Cx/C!-NeE!~|-SC8O7SC9!u3D!+w&C!'eK,!+uF-!#3MQ!'D{5SC:!y:9!#3V'0!#39$!#3V/C;Q<!$WT$Jf5!&%+$Jf2!-?{$SC<Q9k!+$Z,1If:Q!-?t&Q1IQ9i!'RB$2!+tcH!#3g6!'m^6C=!'R>4!#3m0!#OI&!|d,f>fB!#3y+<!#3yXC!,Bt$SC>!#3qC}!#3qA~O4eSC?!#Nm,2QBBQ!&P_-!#GqW!|k;lO!|hE!+st+!sl:60O6!zLP;SC@!uD,9n!yo+Q9oQ9p!s5+!xw@;SCAf!+t%,n!#Q80CB!xq/!x^-[!+t+13B!#S^0}!#S^+!#8g$1!#E332!wl$C!wl-6QBA!wl3!wo7!#6&/!s6'<@!#Br'<B!#B`0O4SCD!xKC!#4AB!'%o'6SO2SCE!#@w&!xgB!#CU\BzQ;zO3SCF!#CH2CG!#7Mv;z!#CH/SCHQ5RO7SCI!&T2H!+AN-B4O2SC!'YB&!#C4XSCK!#6M0Mf0!$'z%!#6T&3!'fy'!#6T,!&P?%f3f!tS$Mf5O2SCN!s9$!tg$!#B_LSCOf0QCB!|'/!{u,!#f-&f:!{w$7!{w01J!{f']O2SCP!s4&B5O2!#N#56!{r$Q!{r-8QB@!,b%-A}Q:B!|c+B7!#]>6B8!sm$R!sm-<QB?!|aF!|,oVO2SCS!|,J!{1E!z=X:O2SCT!z=`!z:6VO2QCLQ!yb+:!ybO!y_G2!y_%SCU!yb3!yW,;O2SCV!yZ6<!#T[/!#xP+!#H1-!-|A:!%rm$CWQCWfJ!#H8%CWQ!#@P'!sX5mO1O2f!-'d5!#<H@!#\Z@!'fi'HO3SCXQ5|QCX!y`+!x-ESCY!ww'!u,$<NQ<NO3!wY/SCZf!#dJ&n!+7@,!#h}0Q26QCW!#J1'!s1$!|U6!|^,!+A[3!#VN,!'rq7PO2SC[!#W43!'x^';O3Q5!&<x%!#JaC!-gW,!s+-6:f6!#W;,6!#<#16!,Dp%6O2SC\O4SC]O4SC^!sO+!sU39VO4SC_!#<J2!#3@B!~AE!#K=[CH!#VfF!+9\+C`O7SC!,CA`!#d9'!+:c4C!#KHC!+:c[;QQ!+Be/!'F9\!|_,!sS@CXQ!/:D-O7SCc!#MI+!#MKY[i3<4__x!$J@$<!#=~&d!|c9!#=}'5!,Cc'!#=},eQ9f!#>$%6f7O2SCfQ1Jf7!-su$!~_'2f6O!,tB%f8O2SC!+{%$M!,Cs%!s3&20f5f8!+_x&Chf;!#M|&!#lR%0!t2'!'T8%Ci!#N6J!#N<B[pB1!v%$!#?V$jf0Q2Y!#8u8!#N@5!#4u3!#NI%c!#NK&!'yY0!#[FRwO2SCk!#l]$Cl!#NVBB=!#NV@B>O4eQ!,>n$A~O2SCm!,>q:!s$'!,<H+!sh$!,=7'BMO3O4SCneQCnQ!,>o1kQ@GO3SCo!sV&B>!s/'!$5[&!$6E'!$6p'!$7U+!,?>3B1Q!,>3&O3O3SCp!s/'q!,>;0kQ@GQCqO4SCreQCrQ!,>61m!$gH$Cs!,>67mQ9|O2SCt!,>$$Cu!sG5:0O2SCv!$g'$Cw!sG63O2SCx!sG&y!sG54?O2SCz!$er$C{!sh6!|3$|!$I%/!zE0!$I%$SC}!'?;$C~O2SD0O2SD1O2SD2!,=V$dQ9zQCuQD!s4$c!s4$wQD1p+02b!s4$yQD0p+02a!s4${QC~p+02`!s4$}Q2qfF!,=V;CsQ!%`P'!,9b4Ct!sD-!,8b3Cv!sD-!,9b$D3!sG0xQ!s72z!sX,!,9Z4!vI%!sD&!,9M9D4eQD4eQ:E!%bE%mQ:JO3SD5eSD6QD5Q9zQ!,4L$!,3w$!,3J$!,3-7!,~7$D7Q!,3-'o!,-,&D8O2SD9!sa$!,2Q6!sa&:Q1M!#~Z,!sa%;O2SD<!s[1!#~s+SD=!s[$}!s[1>O2SD!'RD$IQ!-$<2:iO2SD@O2SD!-t$0!%bQ'O2SDB!#}_'!$$7$OO2SDCO2SDD!t[1|!s[-E!t[$|!t[1FO2SDG!us$!,1]6!sa&HQ!,1]'!sa,IO2SDJ!t>1Lp!$%3'DK!$$4+1!ts+LO2SDM!s[1Y!s[-NQ!$J+&!s[$:|O2SD!s`$P!s[0@MO2SDQQ1MQ@M!'wF$DRO2SDS!t&1!$&l,DT!#~w+1!#~w%SDUO2SD!'Ia%DWO2SDXO2SDYO2SDZO2SD[O2SD!ug$]O2SD^O2SD_O2SD`O2SDaO2SDbO2SDcO2SDdO2SDe!,163Q;HQ!,,b6`O3!#Kx0!sS%NQ!,%Y9`!,%Y9De!s/$!,%Y+!+4j+!'Hq0^!t?9YQ!+zl9^!+zl9Dd!s/$!+zlD!+&~8;`Q!+w?9_!+w?9DcQ!+w?0!'{2'!+uB1Z!t?9fQ!+r'6!sS2!t<%D9QDb!s/$7QD8ft!#o31!#BS8!+r4H!#Jv0!s2+SDf!#J\;6:!sR1!,hK,!sQ3C]!#Ku,C_f2!t0/gO4O4SDh!#K=~!#K=D6AO7SDi!#IfC!+r_C!+r2[9c!s@;!,f<9:O6SDj!s[R;O6SDkQ!+r;3!+q^%DlO!+CEc!#I~&!s+$!+CK&B012@SDm!zlBCe!#pQ%Cff8O2SDn!#Eo%20f6f3!,fj$Q9hQ!,fF$If=Q1If>Q!+Cm-6!#8U%o!#I&-SDp!#IEd!s+$!/?H/SDqf!+9+,!#k=&!#9N$!#k=+Dr!s>/}!s0'!$<V$!s:$!+9[/!%hq$!#8^&fAfEf^frfzp+02]O@!#465aQDa!s/$!+s1D\!#466!wW9!#{X4!+s1T!#3o1!,t_,f5Q9WO4SDs!,u=1!si'5!+~u$Dt!#37-!#WH~!#WH-!#VTD!#UR,!+pNnSDu!|,:!#SE&4!#yr5Dv!#yr-6O2SDw!#SQ$!/:r$!#yr$!+ph/6O!+pe/!+p[lSDxf!+p^'!{]6!#RW13!#RM-!{R%j!zg%!+p^5D<QD`!s/$:QD;!+F'3!vU6!+hXA5!+XA$Dy!zp+!zN-Dt!zo/!z9i!+q&D!#:D<5!#kHE!+q0}!,yW<!#:[<DjQ!+p[&SDz!#9f1!|Dm!#9]0{!y#?!|9+Dwf7O2Q9g!#9G%;!#9L,!#9G'!#9=0!|'e!#940|!$&{-!#8t9!|=6!$N5$!#8j+!+KK%\O?!|@6?QD_!s/$=QD>!,7i=!-;},!$@%CQ!$>sD!$=XD!-8%,!x}'!$=X_D!$=X6B~QC0Q!/uE$!$<~+Mf3!$<y-!s6$:\!#r]N!x</SD~!$<z3!x%2}!ww,^!wq%9!wq6AQD^Q9zQ8pQD@!#Jm1!$Q-'!t#$P!'@x1O2!sD,fU!#K17<<Q!+le2!sb%!s`-T!#K>7DQD]!s/$BQDC!te6!tU'!+le,!st$!'`?7!+Qz1!u:-!s`=!tV&GQD\!s/$EQDF!{-+!xZ,!-DP5!+j`=!+iWD!$;g}C7Q5R!#7s,!+in$!$&3UE!{U1<E!$2U+!#>O'4f!/_]%Q9iQ9Q!#4sQ;SE1f0QDr!#4B-!#49+|!#490j!/_0&!xb/!#728!+bY,!$@WD!wRg!$>r,!+|NlSE2!uU9!$=e$C<Q!,>Y&!#9#K!#3c0E3!$<p3!#8f;!wS1!#3o$!+]/6tQD[!s/$!+g|D]!#JN<!x?>!#J'8C4!,IX;5EO4SE4!,I7%!#BIh!#B#=}!#B#D!#S_:!,'V;!+hB<<MQ6A!+gb5!z@k5!z@:!$-Z$!$Q8$!#In%2f3!#In%!#bk%2Pf3O2f8!#;Q/PO2SE6!zua7f!+hZ&!#@g:!+hq2!#;c&]!$Q]1!#8L$JQDZ!s/$HQDIfx!#^<R!#\P~!#\P+!#\1D!+i2,!#Yd~2@SE8!v<B!#Yd$DnQ9gQ!#XnyE9!#Xn-!#XV:[!y%4!#XV,Z!#9W0rfv!#XV;DMQDY!s/$KQDL!#@84!#lc$3O!+k7-33!#5>$k!#@;E!sW+!scB!t\&PQDX!s/$NQDOfK!sy'PQ!+hY2!sy'Y!sy-i!sy8SQDW!s/$QQDR!uW28tQ8rfL!u>9TQ<Uf0Q8s!sJ6!t&&!'wV&DTQDU!v[6!wY+!+eO+33O1fK!t@9VQ!+cK2!u]'!s`;!+cKUQ<XQ@N!+_d$E:!$'S$E:!+ZY9@N!+_d$E;!sO&;!sO>CO2SE<!sO&<!sO>DO2SE=!sO&=!+_d9@N!+_d$E>!sO&>!+[|9@N!+_d$E?!sO&?!tI>GO2SE@!sO&@!sx>HO2SEA!sO&A!sO>IO2SE!+Gj%EBQ!+_d8@N!+_d$E!+GZ%EC!+]p9@N!+_d$E!+GO%ED!tI>LO2SEE!sO&E!ul>MO2SE!'s6%EF!sx>NO2SEG!sO&G!tr>OO2SEH!sO&H!+_d9@N!+_d$EI!sO&I!+_d9@N!+_d$EJ!sO&J!+_dOEKeQEKeQ<lQ@NQ=1O2SELeSEMQELQ!+PT3Q!+PO&30!&=Fk1O!%Ds>!sE-!#7i,!se%^!s62]!sV2|!t,2!&=F6!sU-!#7U'!s6&Y!s618r!s?'!#8|+BQ1!%DaUEN!+PO&E!0W'%EO!+POBEN!+PO/EP!s_&P!+POBEN!+PO&EQ!sZ&Q!+PO9EReQEReQ!+PJ'o!xSl0!xSA0!xS20!xS20!xS20!xS20!xSA0!xS22!xS2!&^h,!%&-&2O!&^%52!xb^SQ=IO2SETeSEUQETQ9z!+MW+oQENQ=OO4SEVQ!+Mp-!s?$!+Mp'B0!+NB$EWO4SEX!sP5=SO4SEY!s?6UO4SEZ!$'g$E[O2SE\!$&~$=YQ!+M~&Q=[Q!+KX6!$&~8=]Q!+Hx9`!+8KBEN!%GO$E]!+M1%Q!$~Z$E]!+Hu/Q=a!u2$!+Hp+Q=c!'d`+!uO%!+HE%!s1%!'dR3EVeSE^Q9zQEXQE\Q!+HH+!uz$_Q!+H=~!+H=>!%->,!#H_G;SE`!tr&!+H71ZO2!%-45;SEa!$,^4aO3SEb!x;7qQ!+ES9aO4SEc!sY/SEd!xA9wO2SEe!%'u0Ee!+Fy,Ef!xD,B0!+=f5EWO3SEg!xR3e!sE0h!x`+Eh!x`6Xe!x]$YQE[!{F$zQ!+E=&Q=|Q!+C16b!{F9~Q!+@k9b!{FGsO2SEi!/&H0Ei!+@h3EN!+@h/!+@Z-!ur$!+@L&!s1%!ud5Y!ud%Z!#Gt%!+@A$!'n{4o!+@10EjO!+@1%Q>9Q!+=D6a!v22!+=D$EjQ>;Q!+;s'o!+;s%!vO&kQ=nQ!yu1SEk!t6'>Q>?Q!y`1Q!+6e$>Hp+025f1Q>PQ>LQ>RQ>SQ>TQ>VQ>XQ>ZQ>]Q>^Q>_Q>`Q>aQ>cQ>dQ>eQ>fQ>gQ>hQ!+&n1=O1!+&n4>O!%:T&!+%n0!12m%!#Q<-!+&h5@!+&hM@!sx2!sR$lQ>mQ>nQ>oQ>pQ>qQ>rQ>sQ>tQ>uQ>vQ!+#4-G!#9t&!t&&!s;'!+#47I!sS&!u93yQ>z!#T92!$o48!#^c8E4O4f2QC!$6'$!#z7'!#5gB>!#qcD!%3'a7tO2SEl!-uo'!$n\,!#_MY!%#$EEl!$aA'!#`]->|!#_?^SEm!wh3>~QD!%oi$J!0=;$f6!#Ik$CM!%1K$20f3!%/;$2O2SEn!#^vRSEo!$vr,3HO!-ku0!s;,}!s0'!+$3/fXfu!#k</a!s+$!~T%!~<%d!s+$e!s+$!0yk$g!s+$!0y3$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$!0L?$q!s+$r!s+$s!s+$t!$U<%!'}Q3!#7,-Ee!$}h$EpO2QEfO2SEq!#5r:1aQEpO1Q!'}]:oQEN!'}]/!'}O-!sC$!'}A&!s1%!#7M4Z!'}A&SEr!t|$!'}?'!se$!'|q%!'}4&EWQ!'|k%EsO4SEteQEtQ!'|f+!']b&!'|QL!sJ7?>O3SEuO3SE!$V`-EwQ4!'{J,!'|X0!'|P0!'|H0!'|@0!'|80F!s40@QB=O1Q?GO3SEx!#G[-SEy!'_u%Esp+031Q@X!'xe430Q3xQ!'x`$1!-aw-!3`,-!0fK&!3_x$!s$5SEzO1SE!'w;&!'yB0!t#0!s|+!s+$!3_D5E|O1SE!'ws'!'yh&!'y`'!'yX'!'yP'!'yH'!'y@4!'y8+!'xC&B=!s/&:CQ!'u{>SE~Q!'uV$!'j;4B0Q!'ir$Q4;Q!'id1B0O4Q?\O3!'iY%!'fAAwQ3Z!'h]&B=O4SF0Q?bO3O9SF1QCqQ51Q!'er3!s@$O4SF2O!'er%Q!'em1EwQEyQ!'eh4@XO2SF3QEs!'ek/F2!'ek%!'eX<Q?kQ@[Q?nQF1O1SF4f!'aZ6Q?pQ?qQF!$9q$4EO3SF5!$YW%!'Zc&34f1O2SF6O3SF7!#6d,!'2A01Q@[QF1O4SF8!%y9&!&98+!'PX'[Q?w!ta&9O2O1SF:!'%S/z!sC&;O3SF!&@6$!'Zk0O!'`i833!#T^k!'1s,!#T^6!'2J,}!s61!#T^$!s6-]!sV2|!t,2!#T^6!sU-Lp!&yt0Y!s61!#A;'6!#A;%SF=!sQ'[!sQ+!#TaXF>Q!yI0!y+55!&kM%F?!y%<2QF>!y%$!&BF43!#4{%2!&1;$F@!y@4F>Q!y8%Q?yQF>!sv&;O3!y&6!&$V?]!&+a<4H!&$W$FA!&$W8SFBQ!'/u5!'/Y-!'/,$!|`%FA!#K$$FCQ!'-,'!s@,!|k$D!'^m+F!%>Q%!u?-!'^m9@g!wS=@`O3SFF!wJ<4!sd$!}M$G!v05!}M+g!w3&SFH!'#F-!}=%I!w90!tc'lQF4!'W9,!tc+!&^4'8!#3>$JO3SFK!to<5!sp$!to$L!to'!&{o+!'V}'l!to+M!&x8-!to%N!to-!xz@!&b;+1QFB!&b;,f0O3SFO!&7LF!&Sg%3SFPQ!&7L?3;!uw%QO!&7L0FRQ1IQFCQ!&7AH!%cs$O!&a0>!1ew'!sR-!&7A'F!&Tw%Q!z/D!#6J'8!#6Jk9!#6J@9!#6J19!#6J19!#6J19!#6J19!#6J@9!#6J1;!#6J1!s6,@{!s?'[!s?+!#68YTQF4!'VT,!{~+@HQFQO3SFU!{r<8!wF&9!wFl:!wFA:!wF2:!wF2:!wF2:!wF2:!wFA:!wF2<!wF2!s6,@x!s?'[!s?+!wFZV!#3T%W!~S5!'V?&FV!#3T'XQ?yQFV!wD%!#3T$Y!#3T-!x33KQALO3SFZ!x3<9!x3&:!x3l;!x3A;!x32;!x32;!x32;!x32;!x3A;!x32=!x32!s6,>!x31=!x3^!#Dy&\!&gB4!'Ub&F[!x3+]!x3$!#3w$!x3&!#=L&!&J5J3=!#?x%!&^Z%F_!#8y6<!#8y'`!#8yG!3fc%SFa!#8yA?!&o&4SFb!#8vP?!#8vC!1n1'!sR-!#8v+c!#8vJ!{w0WQA8O3SFd!{w<<!{w&=!{wl>!{wA>!{w2>!{w2>!{w2>!{w2>!{wA>!{w2@!{w2!s6,!#Hp'@!#Hp'!+R@'[!sQ+!|1Zf!#H%-!zm-!'US&Ff!|-+g!|-$f!wS%!|-%h!|-,!wr/=!wr&>!wrl?!wrA?!wr2?!wr2?!wr2?!wr2?!wrA?!wr2A!wr2A!wr5A!wr+i!sQ'[!sQ+!wrZj!#Lu9!1}l%!&h>%SFk!x4+!'UY&Fj!#Lu-j!sS%!#Lu,!#54I!3i[%3!&Mo$SFl!#546!3i,&SFm!#54G!3i0%SFn!#54A!3i35SFo!#54P!3i'C3!1sA'3!3i'4SFp!#G+K!{r'?!{r&@!{rlA!{rAA!{r2A!{r2A!{r2A!{r2A!{rAA!{r2C!{r2C!{r5C!{r+q!sQ'[!sQ+!{rZr!#4f/!zG,!'US0A!w;lB!w;AB!w;2B!w;2B!w;2B!w;2B!w;AB!w;2D!w;2D!w;5D!w;+s!sQ'[!sQ+!w;Zt!#3L-tp!{<$!#3L/!#372!2%r%3!2%r$SFu!wn+=Q1aQEzO1SFv!#3?%A!&uk;EO!'>qEE!ug+w!'>qaE!'>qlE!'>q_E!'CXVFx!#6M$y!w\&SFz!'UY1!wM3!|=+B!|=lC!|=AC!|=2C!|=2C!|=2C!|=2C!|=AC!|=2E!|=2!s6,Fw!s?'[!s?+!|'Z{QE{!|'+{p!{7$?VO3SF|!|-<C!|-&B!|-&}!w_+>Q!{~+B!{~<F!{~GF!$$k'!{{`F!{{mF!{{`F!'GnYSF~!wN&!#=Z$!'U\$Fz!'3H4E!/cS%G0QFv!&O}%EzO!'3H0G0!'3H'FvO!'3H/G!-d[$=!su/!'3H%E!58-$QFvO3SG2!&|k%FvQ!'+u6!3y6%3!3y6$SG3!y4+!'Re+D!y3<H!y3GH!y3iH!y3mH!y3`H!#60VG4O!'4v2SG5f1QG0!'R`8D!w_&C!w_&6!w_+?QG!w`'C!w`<G!w`G!$4/&SG7!wcbG!wcmG!wc`G!}p[G8!#6@&!'Rc$G4Q!'Rc6!2:/%3!'C$$SG!'J:+A!w],EQ41Q@}O3SG:!xa/!'R\5H!'6J7H!t}$O!'6JKH!'6JRH!'6J3H!'9aBG;Q!'R@'!tn$!tx,!sg'fcfbO5SG<!{7+!#3V-!v>,!#3W,G;!wD%=!wD'!'R>HH!wM&G!wM&>!#P46G!#P4&G?!#P4G!&YQ%SG@!#P4AJ!#P45GA!#P4PJ!#P4CJO!#P4&!sR&SGB!#P7-GC!#P7E!'RJBG!vg&F!vg&D!vg+B!vg,F!vg+E!vgHJ!vg'FQ1IQ!'R84!'R/'I!vg7G!vg,!'Qu-!'Qk:I!vg5!'Qa1I!vg+!sR&SGHO3Q!'QJ'GI!vg'DQ!'Q<&!vp5!#6f8I!}v8I!}vRI!}vSI!}v4I!'ABDGJQ!'Q9'!#4g/!xW+EQ41QGJO3SGK!xX-!'Q9-GJO!'Q9%GL!xn+QGJ!xo0!w-$SGMO3SGN!x7$!'Py3!'Pp'!2Gc5SGO!xr-!'PX,!'PN:!2G/%SGPO3SGQ!sW-!'PJ0!$A$/!sX%RO3SGSQAQO2SGTO2SGUO2SG!2--%SGW!y+$!'P1&GXO2SGYO2SGZO2SG[O2SG\O2!'H@%!'Nk?H!'H@$!#4a&!$$j+C!#HV+G!#=g;K!z#8K!z#RK!z#SK!z#4K!'NnESG!'KW1G1QG2!v=&G0!v=8I!'Nq%!44s$SG!#gN+!'Nq+H!v=<L!v=8L!v=RL!v=SL!v=4L!v=H!'KW0SGa!'NqFJ!yW%!$-c$SG!'BG+E!#<I+I!v@<M!v@8M!v@RM!v@SM!v@4M!v@Hc!v@0!'Nq2!y4/QG0Q!vo+!,fb%!'Ni&Fv!'Ni=GLQG\Q!'N^$GNQG[!'N^%GMO2SGdQ!'Na$GZ!'KE/F!%v`$GeQ!'NN$=!'NN8D!#6p$fO2SGg!'NC$GOQGY!'NC+QAef1Q4D!'N>+SGh!#9c%|!s+$}SGi!s_$WQGXQFC!t_$NQGUg0579SGjQ!'^3&!057$4=!#Ok&5Q4=!#Ok$49eSGkO2SGl!#Y}/G!#Y}kH!#Y}@H!#Y}1H!#Y}1H!#Y}1H!#Y}1H!#Y}@H!#Y}1J!#Y}1!s6,!#Ld'JO!$lc5J!#Z4\Gmg057WSGnQE~Q!w3%o!|`%pf>QGkO1SGp!,,,&pO2SGqO!/AP$=QGl!%|8$Grf0i3=3Q!,RD$3=!xg$QQGTQ!xV/u!x?%sO2SG!%y{&GmQ!tI&!s=$u!tI$GPf>QGsO1SG!#V]$=QGPO2!tF,tQGPO3f0i3>3Q!,SO$3>!tC$SQAQQ!ys5@!ys-@!ys-wO2SGx!tZ4!s=$y!tZ%Rf>QGwO1SGz!tZ'R!tZ/xQGRO3!|u&GHQ!'U2,GB!#9:'!s`&HO2QA?f0O6i3?3Q!,UH$3?!u$0~!ti%{O2SG|!ti4!s=$}!wh%aQE|O1SG~f>QG{O1SH0!t7'~O2SH1!tt,|QG~O3SH2f0i3@2Q!vR%@!%+o$p!'WR$FD!'Xj%FAQ!'Xj+Q2qQAg!'Xe0!uK$~SH3Q1_Q4Ef0O6QAgQAjQABf0O2SH!#[1%p!'WPIp!'WH,p!'W@Gp!'W8Gp!'W1m!tr$5!s+$6!s+$7!s+$8!s+$9!s+$:i3A2K!'T6$A!+2z$!'H[,!'#s$!&ev+!'B,j!0Hf'!'Al3!&1+'!&1>+!'@o-EQB9Q!'@P&H!$Qq+3SH6O3SH7O3SH8O3SH9O3SH:O3SH;O3SH<O3SH=O3SH>O3SH?O3SH@O3SHAO3SHBO3SHCQ!'=m1HBQ!':81HAQ!'8^1H@Q!'4~1H?Q!'3O1H>Q!'181H=Q!',^1H<Q!'+|-7zQH;QB]QB_QB`QBaQBbQBcQBdQBeQ!'%t$!'%K-BiQBkQBlQBnQBoQ9A!y7$!&zs~!&zs~!&zs1!&z]$Bu!$rV&!&z76!0u`-!&z7$H:Q!&mr1H9Q!&a91H8Q!&\]1H7Q!&S{1H6Q!&SF-!z3,!${&/1!$lx7!&SKaCS!&jE/!%R;C!&S@kCTQ!0+H-!%`$Y!$kK/JQ6Vf0!&S5+MQB:f3O!%_VMQ!&Rb2MQCVQCP!x{5H5O4eQ!&?2B!&?0:HCO3O4SHDeQHD!&?0%!&>x'H5!#4E2!&>o-9wO3SHE!#@E$SHF!&>L5HFO4SHGeQHGQ!&89$!%7}$!%->'!%-'6=QO4SHHQE\O2Q!%&Y$!s4$Q9z!-;_$QEkQEdO4QEq!${H'!-Dw-x!$~<2y!%'h+!-D[5HHeQ!$jr7?8O4SHIeQHI!$jYs!s/,!,hG&!vf'J!s1,KQ!,fX0!$iCB!,bu9!,bh4!$g~b!,b83B;!$g~?!$g{+?ZQ!,R#$?bO9SHLQHF!$fl7!s@$O4SHMO!$fl9!v<%!$fl-F3!,MN2HM!$faMHLO1SHN!$fa>HNO2!$fa&HOQ!$fGBHL!+`-+!$fD:!tD%P!#|h&!$fA,!s@%Q!$`:7!$f>4F>Q!u20HOQ!$b3B!tm-!$aq8!te,!$aq&!t]:!$aq[E!$aq$H!4rT9SHS!$aqNH!4qd$SHT!$aq2H!4p\$SHU!$aq+H!%ow'O!$aqD!vz4!$acA!xi/!$a`7!xa-!$a]%!vz4!tL'lQHN!$aZ,HOQ!$a@B!tL/!$a=7!tL-!$a:%!tL2!$a7KHSQ!$a$5!$`d-!$`8$HTQ!$_&'!w@D?kQFTQHN!$[H,HOQ!$[:?FV!ul0!$WU7!{6-!$WR%!ul3!t:,!$WA>F!~91!$S\7!t:-!$SY%!t:0!v~?!$S</HSQ!$S,5!$Ri-!$R@$HTQ!$Q2'!v~D!uZ&!$P|>Ff!~~0!$M07!uZ-!$M,%!uZ1!$M&0Fj!sx0!$Ht7!sx-!$Ht%!sx-!vR@l!vR2!$HK4!$H/-!$G^$HTQ!$FP'!zRE!$FP+Fr!u@0!$B\4Ft!u@/!$>h%!u@0!s`%!$:#-@iQ!$:R+HW!$:RDF{!+eK&!$6`2!$6F/@iQ!$2X7HW!+:K%!+\y'G5!+XD2!$+H/@tQ!$$W>!#rT/@tQ!$$,4G;Q!#}U:@tQ!#}=G!#|{/HSQ!#|l5!#|P-!#|#$HTQ!#zn'!xU?!#zn7!#zT/HSQ!#zE5!#z%-!#yX$HTQ!#xG'HU!#xG>!#v6;HSQ!#u~/!#uh$!#uH-!#tw$HTQ!#sW'HX!t<$!#sW&HYO2SHZO2SH[O2SH\O2SH]!#sW=!#s>/@iQ!#px2!+@k1!#mp=!#mW/@tQ!#k9N@t!#k9;!+:|?GLQH]!#k9+H\Q!#k-'H!tr'!#jy/Q!+9y&GOQHZQ!+9>$HXQHYQHT!#_R%HRQ!+8g-!#_,%GI!+8_+p!#`+$HU!#l9/G!+8X$Akp+03:QAOQ!+8$Np!#_V~!#_V~!#_V3B2K!+9#$Bf0O1n2002!#c/$0102!t$$!s'$i3C2b!#hl$C!t,$zQ!+,WYAy!+7n&O2SH^!+,FdH^!+,F7H^!+7fOD2F!#fF$D!+7f&AxO1!#Y`%!#U#'fQ?}O3SH_!#b\k!'}J=!#b\4!264%VQ:BQB7O4SH`QB?O3SHaO3SHbO3SHcO3SHdO3SHeO3SHfO3SHgO3SHhO3SHiO3SHjO3SHkO3SHlO3SHm!'&`+f!'{?/jO1Q?|fI!'{?2jO!'{?HgQ!&qd'!%ad$h!+,-k!,sJ,!#t#5!,sy-}!s614^!s62]!sV2|!t,2!+,-6!sU-Lp!,^=0Y!s61!vR+k!$Ae&Hn!sQ'[!sQ+!#t&XHo!%^b$Hp!+#3DHo!+#3>fQ?}!25D/H_Q7TQHl!y00!+#0,jO1!s0,fG!+#0/!sB$!&OE'!v>'f!+#0?2lO!+#0;jO!+#02jO!+#0:!'ST&dO!'qTQ!zi'Hp!+#0DHo!+#0>!vj%T!vj1\QHk!+#,2j!$H4=?!+#,MHqO!'w%,?!+#,%HrQHr!'<1/!tg%\!tg1^QHj!xS0!+#&,!x7$!s0'!'65'!sB-!xS+Y!xSDY!xS=Y!xS4Y!xS5!+#&-!xS'b!xS^1iO2SHs!xVD]!xVB^!vm1eQHi!xV,Hq!+##8j!+##THt!xS3dO2SHuQHu!xS6e!td1kQHh!td-t!'~|;j!'~|_j!'~|a?!'~|%HvQHv!uL6k!uL1nQHg!zy0!'~y,!z]$!s0'fH!'~y/!zy1!#7'&f!2,6@!zy9!sv+!'~y0!zy1!'~y-2lO1fD!zv^!'~yCHo!'~y>!vg%n!vg1pQHff<!wN1!'~v%?!'~v:!so%p!so0B1QHe!u5$!'~s,!2$f%J!y:-!2'\5iO1!#<h+O!'~p,!s?$!&hG+HwO!2'\3jO!'~m&!t:&!2'\;!,}Q1!'~j,!%g+&Z!xZ'!%e-&!t#%!+$U+!'$;&!+$$$D=!s;'Yp!'~v&!'~I5!2#<+!s5'!&+&&!'~F:!+#>$HxQ!&QE'6!s[,!sR,^p!,O,&Q!&SU'!41K1!sE%SHy!sa7!4//038!2&%5@{!sH%@{!$_n&!uS,[p!+#+-!s5+!&,4&!'z'~!'z'>`fUfif]fqfmfefafDp!#}\&bp+02Rp+02Qp+02PfMfLfKfCfBp!#~O0p+02Sp+02H!'z'1?!'z'%Hz!1uN-?!'z$%H{!%u10H{!'z$'Hz!1uN6!|U$!'y}-H_Q7|QHd!#5/-!'y}-h!{%+hO1p+01l!'y}/hO!'y}3i!'y}CjO!'y};h!'y}3h!'mN,QB}Q!'qm6jO!'qm3jO1f:fWfc!w&$!'qmR!#Jg,Ho!wG&|!'qmDHo!'qm>!#4q$|!wB1~QHc!wB0!'qj,h!#4S'!wB&m!'qj/!wB1|!wBD|!wB=|!wB4|!wB4C:Q!'iB6!wB1!#9j&!t<,f:f>!wN,<!#:#Y|!%jX$H}!wFD}!wFB~!#9902QHb!uW'@Q!'f:0j!#8Z1~!ui/!uV-W!'f:=?!'f:+?!'f:7!}H%2!td16QHa!td'KQCOf0QH~!td/!tV,!#Ew&f6!tX$!'^s6?!'^s$!s1&!'^p3!tP%6!tP0H`QB?f0!uA3!'^p&?!'^p&!uA5H`!uA1!'Y,5f!'Y,;!4zC$I0QI0fF!{S&I0!{L,!sX5iO!'Y,6CYQ!'W=,j!'W=?I0!{\+!s1$!si'dQ!'J[0!w>2!{Y6!t;4!{b&_!{d'=!#44_wO2SI!&0+%!{lB!'JX=!x\%!'JX,H_!1bH<!$2I2!sc$!#[a%RQHmO3O4SI2eQI2!'JS2gQHoO!1bD&!'JP'H`Q!'Ie$SI3!$2=0gQHoQI!sv$4eQI4Q!'Ic1i!$R%$I5!'Ic7i!'Ic$I6!'Ic$I!1_>3i!'Ic$I8!$L0$I9!sG63O2SI:!sG&;!sG54?O2SI<!'Ic$I=!sh68O2SI>Q!'Ic-!yM0O!'Ic$I?!&:T$I@O2SIAO2SIBO2SIC!'Ic$`Q9zQI7QICp+02_!s4$9QIBp!1~3$zQI;QIAp+02]!s4$=QI@p+0!/rM$!t&$fB!'Ic;I!,}K':!'Ic5I6!sD-!'Hk3I8!sD-!'Ic$ID!sG0:Q!s72<!sX,!'Ic4!vI%!sD&!'Ic9IEeQIE!'Ic$:!w,&JO3SIFeQI!1CG$!'I`Hk!#3b$GQ!'I`'k!'F0&IHO2SI!sX$!'I`7!sa&JQ!'I`'!sa,KO2SIL!s[1!#Ii+SIMQ!'I`'!s[,NO2SIO!ts1^!s[-P!#GJ'!s[%iO2SIQO2SI!1Yj0!#b'$!s[&S!#I3'!#K?$OO2SITO2SI!1Yl1|!s[-!1Ym$|!tm1WO2SI!vh%!'Ir6!sa&YQ!'Ir'!sa,ZO2SI[!t>1Lp!#LA&SI\!#K]'!+Ms$!ts$]O2SI!1Z#0!#:v$!s[&_Q1!+lx-:!~I$`O2SI!wt1@;O2SIbQ1MQ@;!'Ir$IcO2SI!1Ys1!#Mz+SIe!#Ji'!+m|$!~c$fO2SIg!}[&hO2SI!wH$jO2SIkO2SIlO2SImO2SInO2SIoO2SIpO2SI!sX$rO2SIsO2SItO2SIuO2SIv!'IrK!'8o7!'Ir=\!'Ir9IvQ!'IrH!'G@9!'Ir;Z!'Ir9IuQ!'IrH[!t?9!'Ir;[!'Ir9ItQ!'IrH!&|78!'Ir9!&|&7IIQIs!s/$GQIHf!0gn&DmQ!'?h0B^!|\&m!#8F'mO!0Qh&!s:$!0R,0o!#VK'mO1f=fAfZfn!&ex$Y!'?P9IrQ!'?PHX!ul8DuQ!'8n2!t{2!#@j1o!#@`-!tp%f!t,%!'8n5ILQIq!s/$JQIK!'/T&QD{Q!'0z0!vF:!tI6!#6o$!v<,b!tL'!'0z5IOQIp!s/$MQINfd!tL'}Q!',85!t?2}!t5,!ws$X!',86IRQIo!s/$PQIQ!z32!#7Z'!t#$!0u\,!56#$2!sD,f!0aa7!',86!sb%!s`-P!z\8UQIn!s/$SQIT!te6!tU'!',8,!st$!1UF7!',86!tV'!s`;!tV&XQIm!s/$VQI!~c'E0QE1f0!xa$!xW,!xN,|!xN1f!'%76QE2Q!&}^5!yJ<!sz1!x=%!&}^8IlQ!&}^HY!vI8E5Q!&wO,!{<;!&wO3!yz&Y!&wO6I[QIk!s/$YQIZ!'Ve&QE8Q!&rk0!#3q:[!tE4!#3q,Z!w31nfrp!#3q:I^QIj!s/$\QI]!yk5!#=\$!'bE&!s5,p+02g!ynF!sW+!scB!t\&aQIi!s/$_QI`fG!sy'!&rk4!sy'Y!sy-e!sy8dQIh!s/$bQIc!uW5@F!$q1$@F!0|}2!tK'!&rs%!#?d%F!sR8!t:&gQ!&R,$IeQIf!vk6!wi+!0YL,oO1fG!tH9!&r{4!um'!s`;!&r{Z<!&r{$Iw!#eL$Iw!&mp:<!&r{$Ix!sO&x!sO>CO2SI!/Ww%Iy!sO>DO2SIz!sO&z!&r{:<!&r{$I!#gb%I{!&o;:<!&r{$I|!sO&|!tI>GO2SI}!sO&}!sx>HO2SI~!sO&~!sO>IO2SJ0!sO%J0!&r{:<!&r{$J!#i]%J1!&q/:<!&r{$J2!sO&2!tI>LO2SJ!0JK%J3!ul>MO2SJ!/_R%J4!sx>NO2SJ!0J_%J5!tr>OO2SJ6!sO&6!&r{:<!&r{$J7!sO&7!&r{:<!&r{$J8!sO&8!&r{OJ9eQJ9!&r{$<!&r{$J:eQJ:!&rx8@G!&o>&J!&{:%J;!&o>B@G!&o>/J!&{J%J<!&o>B@G!&o>&J!&{U%J=!&o>9J>eQJ>eQ=FQA}!&kM$J?eQJ?Q!&kJ-kQ@G!&kJ$J@Q!$dE-!s?$EWO4SJA!s?5=SO4SJB!s?6UO4SJC!#M-$JDO2SJE!&k9K!#LE8!&k9<\!&bq<BTO!+jZ'N!&j~3@G!&j~;!u<%!&j~%!s1%!$f<3J@eQ9zQJAQJEQ9zQ!&jp,QE`Q!&hR6]O3SJF!uT7!&hR;]O4SJG!uW;C!2nW+Ck!&h<,JH!uZ,!&h<-!&h--!xJ%h!uZ+!&gx6JA!uZ%BQJDQ!&gxH!'s#8!&gx<^!x,=C>!uT,2!&ge3@G!&ge;!uQ$!&ge&!s1%!uQ5B!uQ%CQ!&ge@k!&ge0JIO!&geA!'Bf2!&ge$JI!&ge/k!&ge5!y08!&gb$!xp1!&gb/1!&gbm!7vE$>YQ!+}?$1KQBjO!&gDB<!&gDM!4{C%!$[D,!&gDQ!%u$&!t&'!s;'!&gD-FwO!&g55QEmQ!&a50DO!&a55!4p/'!s0$!&a50Tfq!&a5~!&a5jCk!#u[$JJO2QJH!#;a$!{?71aQJJO!&a2<!|U$!&a2:!sC$!&a2&!s1%!|r5C!/_M-!$u;+!#4%$sO4SJKeQJK!$u;X!&`I+SJLQ!&^|02mQ@!/Xc6lQ3xQF1QI3!&ZI:I3O4SJ!$r[;!t8%!&ZI5IO2!&ZF2J!$rcIN!&OF=!-n^@@N!%||-!-jP,!$l^'N!%y0,!-jP&!&SM9!$r94ES!&U]B1!%Q^3!tq1n!sj$!&/c62o!wY&n!tY$!u04ES!u0-ES!sP%!&UWVP!$Ta<!,XJ&34!,UN&4HO2SJN!$Tk:!-lw4!-l[-!-l/$!|u%JN!$Tk%U!$Tk/JNQ!4lhO!y:+Y!y:>S!wG=30!sa$!y:-P!y:5Y!y:/!v-$0!w05!tW'[!&UN<F6!tW5!&aD61QF:Q!&`l/Q!$wmY!x/+8!x/1!77+:!$wyMJ!76B%!$wv1J!75@P?kQ@e!&Ox<!-dE1!vP%!&ZG54QFHQ!&Z#/!ss4KQFJ!ss6!&YK55QFMQ!&Y',Q!$vpJ!wC;<!wC1!7/I:!$wTG!w+&!7-\%!$w_'!s=,!wCN!&F#1!#4`$:f1O2SJQ!vJ6!&PA58QFXQ!&Oy,!sN$!&K\59QF]Q!&K<'Q!$vbJ!vp;@!vp1!6sa:!$wFG!vY&!6rn%!$wQ'!s=,!{5O!#3]&;!%S8%<!%S8k!&PV+!%S87!&Q,,}!s61!$Ci$!s6-]!sV2|!t,2!%S86!sU-Lp!&Dg0Y!s61Bm!s?'[!s?+!$]}W!&I69<QFgQ!&Hn'!sF'!$zR+=!%dF+!-,c@!$Yy:Fi!%zuaA!%zulA!%zu_AO!-e9`JS!${22!w,/!$~Y'!&2|,!$~Y%!-aW??!%:z%>!sH$SJT!sz+!&2y,>!x%<BO!&$2EB!&+lhB!x8mB!x8`BO!-aTkJS!%jv%!&1X4!%%f,!&1>+@!wP<D!|S?s!wAbD!wAmD!wA`D!wAc!-\c%!&1%:@!{u&!%%f$SJU!wJ+!&1%,?!wK<C!wK?q!wKbC!wKmC!wK`C!wKaQ!#>w'D!#>w%SJVQ3y!t8$!%D9$HQ6Mf0Q4HO2O3f0!%k^%!&{K%H!uQ$!s9,E!s9&!%`'2212z!sw/QJV!sx&!-:[&H!tD$!#A4<!%0J,!#A4/f2!-/p>3!75T&SJW!#A$31!&&J5!75W%SJX!#AD+!&-37!75Z5SJY!#Am'f!58%$!se$!#Y[$!se%!&-=9!75\C3GO!#\M&!sR&SJZ!&-=-J[!#B}-f2!#B|L!}?%!%55%FxQ!%55'!%6R,B!}$,B!&6L&!}~/=!0B=$!}6/E!%uw7E!zW$O2O!%uwIE!%uwRE!%uw3E!&6IBJ\!&6I+!tn$!tx,!sg'f`f_!-ac,!%:9,!&9^,!&R+,J\!y\%]!z3'!%8/>!{@6|O2SJ^Q!zs6!zW/!z--!}D&3SJ_Q!xy1!'-'%3SJ`!%J#+Ja!y$=fB!%8b6!%;]+CQJ^!&A#,f!-_\J!zv%!{H-!-]0$!7t9&!|x31]fEf1O2!%xw&!|~5!uy$_!sv0D!-XB+!s>3?O2SJb!}59F!}55!s[%AO2SJc!}?0F!}?+!s\&SJdO3!s\0!-XB/!w%'!wX$J!,k4$=QJb!$Nc$Je!}W;!#:t8F!|d8F!|dRF!|dSF!|d4F!&57DJfQ!%>#'!#3R/!yV+BQ41QJf!yW0!&54-JfO!&54%Jg!ym+QJf!yn0!wM$SJhO3SJiQ!&;$@E!#7\6j!y_,!&;$FE!xe'kO3SJl!sW-!&;-0E!y?+!sX+mO3SJnQA@O2SJoO2SJp!y1'SJqQJ`!%An'SJrO2SJsO2SJtO2SJuO2SJv!&51HE!&-X$!7Jc1DQFv!%EI+!#8D%!&2hEF!&2h%!&H2%J!#X2+Ef0!%C8+!sw&!&0GEG!tm%F!tm1F!#6G+F!#C[;J!{e8J!{eRJ!{eSJ!{e4JO!-^eQ!%D-2!ve/QG!vf-!&0ANJgQJv!%D-%JiQJu!&0A%Jh!-Wy%;QJt!%C'/!#6o%!%D@$:QA:f:Q47QGfO2!%DG$JjQJs!|K%f<f1Q!&/k2!sJ$qQJrQJ_!t1$=QJp!%~l+C!&'8$J!&$P&!#[3$D!#[3kE!#[3@E!#[31E!#[31E!#[31E!#[31E!#[3@E!#[31G!#[31!s6,G7!s?'[!s?+!%:2XJyQ!&-~+?QGkO1Q!&-p,J!,+&$f!&-f,JlQJo!wY0sO2SJ!,$d&JyQ!&-T%Jkf?QGsO!0xg$=QJk!&+u,JzQJk!t#+>!t#$nQA@!t#0wO2SJ{!t#-!&,y$Jmf?QGw!t#,m!t#/{QJm!&,v'Jd!st$E!&,v$JZO!&,v0JdO2QJc!{]'!&,o-C!&,Q$J|!tM-!&,]$G~f?QG{O1Q!&,G,J!&,G$!uF&!&,>0J`!#KM+!&+q-SJ}!%Lm%Je!%Lm2!$?}2!}l%!#ec/E!#ec-!}p,!~>/p!%Le~!%Le~!%Le1Q!%L&`E!#=Z$~!%L&dJ~Q!%L&6J~!%L&Mp!%K|'n10212z12v!%N{$12~1112_!v7$z!s+$}!uq?!-['=Q4HQAqO2SK0!ul:!-Z[5!-Z?-!-Yk-K0!ul%!-X]1K0!%NpOE2B!&2H$E!&2H'!-^#&!2E_$!%Nz1bQ=HO3SK1!&2X~!&2X3!%Nq$B3Q!-Ls&K2!&2F,K3O3SK4O3SK5O3SK6O3SK7O3SK8O3SK9O3SK:O3SK;O3SK<O3SK=O3SK>!$xL+b!%Nq/fO1Q=GfE!%Nq2fO!%NqHc!#Dt%=_!%JrD=A!%Jr>bQ=H!%Jr/K1Q7TQK=!u10!%Jr,fO1!s0,fC!%Jr/!sB$!%Jr0g!%JrCh!%Jr<fO!%Jr2fO!%Jr;!%+\$2`O!%=MQ!vj-!%JrC=A!%Jr>!vj%T!vj1\QK<!%Jr2f!#a}==G!%JrLK?O!%Bw,=H!%Jr$K@QK@!%>E/!tg%\!tg1^QK;!xS0!%Jr,f!#WN&!xS$F!%Jr/!xS1Y!xSDY!xS=Y!xS4Y!xS5!%Jr/!xS&^!xSX=`!xKD]!xKB^!vb1eQK:!xK,K?!%Jg8f!%JgTKA!xH3dO2SKBQKB!xH6e!td1kQK!4[8,KA!%Jg;f!%Jg_f!%Jga=H!%Jg$KCQKC!uL6k!uL1nQK8!zn0!%Jg,!zR$!s0'fD!%Jg/!zn1!s9$g!%JgCh!%Jg<!zn0!s8-!sn'!%Jg/hO1f@!#4@]!%JgC=A!%Jg>!vg%n!vg1pQK7f8!wN1!%Jg%=H!%Jg9!so%p!so1zQK6!u5$!$bd,!4Lv+!y:+!%Jg5!2P\/O!%Jg,!2Q:-!yD-!%Jd'fO!$fi&!t7&!%Jd;!-r@1!%Jd:!7%S+K!%c:+O!%Jd0!%Kw$IM!s;'!uP$!%Jy$!%Jd4!4K~'!s5+!%Jd6!17s$!#P>$2O!%JR:!|c&M!s5,Q>k!sO7!6]L034!%J@6!23Q%@d!%J@9!-L8+!s5'!$\Q&!&IP~!&IP>\fQfefYfmfifaf]f@p!%If&^p!4@O0fIfHfGf?f>p!%JY0p!4AB&D!%J@1=H!%Ew$KD!%J@-=H!%9#$KE!+=F0KE!%J@'KD!%J@6!|-%z!|-1|QK!4^Y,b!%J@/d!z]+!4e=$1h!%J@/dO!%J@3e!%J@Cf!%J@<d!%J@3d!%J@EfO!$xy3fO1f6fS!3}\$Q!%J@R!#50&>1!%J5D=A!%J5>!w7%|!w71~QK4!w70!%J5,d!#3y'!w7&i!%J5/!w71|!w7D|!w7=|!w74|!w74!%J59!w71!#98&!t<,f6f:!wC,<!wCV>!w;E}!w;B~!w;0B2QK!2Pl&!%J&3!uF/O2SKF!u^/!uK-S!%J&==H!%J&'=H!%J&6!td$!%J&-K1Q!#N}+!ti%!&S8~CE!&S8~!&S8>J!&S8vS!&S814!&S8Pf0QKF!xm/!x_,!#I8&f2!xa$!%N31M!xP&B5!x[,]!#6e6K2!%HU+K1!%HU>!%GN+!s_$!%HQ'K>O3O4SKGeQKG!%HQ2cQ=A!%HQ'K2QHEO3SKH!%HF0cQ=AQKHO4SKIeQKIQ!%HF1e!%HF$KJ!%HF7e!%HF$KK!%HF$KL!sG5:0O2SKM!%G}$KN!sG63O2SKO!sG&P!sG54?O2SKQ!#xa$KR!sh68O2SKS!#sf-!wx1!#z]$SKT!$oa$KUO2SKVO2SKWO2SKX!%HF$\Q9zQKLQKXp+02[!s4$NQKWp+02Z!s4$PQKVp+02Y!s4$RQKUp!4&;&!t&$f>!%HF;KJ!#lb-2e!#lb%?!0M<1KY!%Hd5KK!sb&KY!%Hd5KM!sD-!%Hd$KZ!sG0OQ!s72Q!sX,!%Hd4!vg%!sD&!%Hd9K[eQK[eQ:EQK!#^@$!%Hd$K\eQK!vf$!%HdI!4mr$K]Q!%Hd'g!%Dz&K^O2SK_Q!%Hd:!sa&`Q!%Hd'!sa,aO2SK!$M}$IQ8iQ!%HR'!sI,cO2SK!%DG0!%6d$!s~&e!#E\'!s[%iO2SKfO2SK!3w<1]!s[-!-j#+!#I,$OO2SK!s`$j!u81|!s[-kQ!%HR'!tm,lO2SKmQ!%HR:!sa&nQ!%HR'!sa,oO2SKp!t>1Lp!#J/&SKq!#IK'!%oU$!ts$rO2SKs!s[1Y!s[-tQ!%HR'i!%HR&KuO2SKv!s[0?!u/$wQ1MQ?l!%HR$KxO2SKy!t&1!#Kh+SKz!#H{'!t&$6!~o${O2SK|!}g&}O2SK~O2SL0O2SL1O2SL2O2SL3O2SL4O2SL5O2SL6O2SL7O2SL8O2SL9O2SL:O2SL;O2SL<!%HRK!%Aq8!%HR<X!%HR9L!2y2$!%HRD!%Ex9!%HR;V!%HR9L!2sP$!%HRDW!t?9!%HR;W!%HR9L:Q!%HRH!%?Q8!%HR9!%?D7K_QL9!s/$]QK^!,Vz&!%HR4Hw!|\&i!#8R'iO1!&5a,!%;_1k!#T9'iO1f9f=fVfj!%;_$U!%HR9L8Q!%HRH!2:Y7!%HR7!t{1!#Gb1k!%HR-!tp%b!t,%!%HR5KbQL7!s/$`QKa!%G++!%HR2!vF:!tI6!%eB'!tJ&!3MH%T!%HR6KdQL6Q9zQ8iQK!3MH'!%HR:!t?1}!t5,V!t/%!%HR5KgQL5!s/$eQK!%<95!#7Z$!t#$!%HR,!7e4$2!sD,fM!wa8!%HR6!#Y?$!s`,!,1u7KjQL!s/%hQKi!te6!tU'!%HR-iO1f!3jc7!%HR7!tV&!s`;!tV&mQL3!s/$kQK!|2'!%HR&Hw!xW/!xN,|!xN1b!%HRN!yJ;!sz1!x=%!%HR8L!#7=$!%HRD!,S_8!%HR0!{<;!%HR3!yz&U!%HR6KpQL1!s/$nQKo!%UE'!%HR3!#3q:[!tE4!#3q,Z!w31j!3az$!#3q7KsQL0!s/$qQKr!yk5!#=\$!%`}&!s5,p+02c!ynF!sW+!scB!t\&vQK~!s/$tQKuf!,W1&!%HR6!sy&Y!sy-a!sy8yQK}!s/$wQKx!uW5Hn!%,-$Hn!1g3+!uF1!%HR/Hn!sR8!t:&|Q!%2r$KzQK{!vk6!wi+!%HR,kO1fC!tH9!%HR5!um&!s`;!%HRY?m!%HR$L!%>U%L=!%CG9?m!%HR$L!,;+%L>!sO>CO2SL!,;+%L?!sO>DO2SL!,;+%L@!%HR9?m!%HR$L!,;+%L!,;+:?m!%HR$L!,;+%LB!tI>GO2SL!,;+%LC!sx>HO2SL!,;+%LD!sO>IO2SL!,;+%LE!%HR9?m!%HR$L!,;+%LF!%F^9?m!%HR$L!,;+%LG!tI>LO2SL!,;+%LH!ul>MO2SL!,;+%LI!sx>NO2SL!,;+%LJ!tr>OO2SLK!sO&K!%HR9?m!%HR$LL!sO&L!%HR9?m!%HR$LM!sO&M!%HROLNeQLNeQ<lQ?m!%HR$LOeQLO!%HR8Ho!%HR&L!,81%LP!%HRBHo!%HR/L!,86%LQ!%HRBHo!%HR&LR!sZ&R!%HR9LSeQLSeQ=FQ?!%HR%LTeQL!,4v0gQHo!%HR$LUQ!%Gx-!s?%QO4SLV!s?6SO4SLW!s?6UO4SLX!#M-$LYO2SLZ!%HRK!#LE8!%HR<X!%CK<HsO!&9+'p!%HR3Ho!%HR;!u<%!%HR%!s1%!%9W3LUeQ9zQLVQLZQ!'0t'!t|&kQ!2S16!%`,1SL[!sV'!%HR;YO4SL\!uW;20QI!2HX%L]!ub+I1!2PH/L^!ue'!'2O:!ue%y!ue,!'2O5LV!ue%WQLYQ!%H]H!%qj8!%H]<Z!x8>}!x8,|!%H]3Ho!%H];!uQ$!%H]&!s1%!uQ5W!uQ%XQ!%H]@g!%H]0L_O!%H]A!%ee2!%H]$L_!%H]/g!%H]%!x{+!%HE$!xc1!%HE-1m!%HEm5O1!%HE$!&G>$1KQHyO!%HEB8!%HEM!7Nw%!#i=,!%HEQ?!%HE6!7>i$!%HE+iO!%HEG!7>I0!s;/}!s0'!%HE0Pfm!%HE~!%HE^L^!zd;1aQL]!%H&=g!~j&!%H&7!sC$!%H&&!s1%!|?5X!%H&8!sb%8O4SL`eQL`!%H&Yu!$Re&SLa!'=c12iQ@9!%H&5h!'=c~!'=cH5!'=cWLbQKH!%J-7!s@$O4SLcO!%J-9!v<%!%J-59!1d;4Lc!%J-H<Q?nQLbO1SLdf!'=k=LdO2!'=k&L!5%s$!%D?$!1I=CLb!%D?+!'$g+!%D?'<Q?w!tO&fO!%DG&!1I'&z!s@&g!%JcIA}Q!u=0!tx/!#qO$m!%JcAj!sj$b!%Jc6k!z:&j!$cL0!u@'A}Q!u8,A}!sP%!u0:Q@Ef!%H@-J!u,=!1C\A@J!w#0?!w#5J!te-!1?h&!te4!tW'NQLd!%H@,!tW+4G!%P,E!tW/!%P,+!'<?'N!tW/!%P,%!tW2Q@V!%FG$E!tW$3!tW5@H!%KJE!tW/!%KJ+!1Br'Y!tW/Y!s\%!tW3!tE3K!%K87!tE+1Q@[!tE0!%KH+!&@&'[!tE/[!s\%!tE0Q@c!%Dx$!tE,!%Dx&6!zuA!'B,$!tN/!%IF+!&@n'g!tN/!'B,%!tN11!'AY2!sx/!%IK+!12R'l!sx/!'AY%!sx-Q!%IcJ@0!%I#H@5!%Ht+!1`QC!u@+7QFT!u@0!tI,!':%'V!u@-!'A,&!u@0!s`%!%HS+=!0Na+9!$nz;=!$PX=>!0mib=!%3Wl=!%3W_=!%AQaLh!1#d2!w,/!wg&[!0|&,!'DZ&!%AQ4!0`x,!0{h,:!wg<>O!%A7E>!%A7h>!wvm>!wv`>!%A7lLh!'AU2!%A7+!%K,+!%A7+!0T`@!%<j;e!wAb@!wAm@!wA`@!wAVSLi!$yQ4!'EY1!0m5,!0v],!0\&@!w4;Bm!w4b?!w4m?!w4`?O!0vKfLiQ!%:~+!%Ns+A!0Y_1!0v#6A]!%8u+@O!%8u&!s0$!x}'f[fZ!%8u-!|D-!0Wp/!%8]>!%Ff,!0r{,?!%6hN!+o,$3!#<_+!%@P7B!%6P8!0rxL!9Y'$!%@C>BO!#TK&!sR,!0rxb!%Ru,!0r^,>!v>OB!v>,!%32=A!v>?!%3/FA!v>5!%3%1A!v>+!sR,!+G-'Lj!vA&!0q87A_Q!%6[+!{/00QA!%`l-!0no/_!%6N&Lk!v;+QA_!v<0!tY$SLlO3SLmQ!+D\@!7vv5SLn!vE-!+D\E!7vn5!+DV1!#[&/!vE'!0m`0LoQATO2SLpO2SLqO2SLrO2SLs!%60H@!%4A$!%Py$!vk+!0l$,!%Pv@!#4\%!%4A,CO1!%4AOC!%4ARC!%4A3CO!0l$uA!%8K%!+~>%Lt!v;+D!%XWI!v:5D!v:RD!v:SD!v:4D!+@sFLu!v=1!%:iEB!yN%!7x71EQ@tQ!%Ir'!#={%!%8N1!vh/Q@tQ!tK+!'UVNLkQLs!%8N%LmQLr!%8N%Ll!0iI'Lq!%8N/>!%8N-5!'Uh-LnQLp!'Uh%!|\$Q@5QAi!%/f%Lj!'UU3!0g/1?!'UU-2!'UU~!'UU~!'UUb!%+{[E!%+{$Lv!%+{dLv!%+{7Lv!%+{OF2B!'Wm$Ff!'Wm>!um$!'WgE!0hWEEO!0hW-Lw!0hWdLw!v$%!0hW1Lw!v$PG2O!v$%G!%2qf!7+P:Q6M!0kU+YO2SLx!uw;!7&&4!7%f-!7%=-Lx!uw&!7$+0Lx!uwPH2W!%2v$!$cB$3BQ6`!'Zh4Z!$V7%[!'W9k\O!%Cs>!sE-!$:v$!s6,!$A?$!s6-]!sV2|!t,2!'W96!sU-Lp+!70b$!s6&Y!s61!%2r'^!'W9&Ly!sQ'[!sQ+!%D,XLzO3SL{!%6`c!0\\'!6o]-L|!'^'$L}O3SL~O3SM0O3SM1O3SM2O3SM3O3SM!$lW,Z!%5r/^O1QLyf=!%5r2^O!%5rH[Q!'+n'!yR%\!yRl]!yRA]!yR2]!yR2]!yR2]!yR2]!yRA]!yR2_!yR2_!yR5_O!+Rf4!sN%!yOYM5!']b$M6!%9nDM5!%9n>ZQLz!%9n/L{Q7TQM3!y,0!%9n,^O1!s0,f;!%9n/!sB$!%9n0_!%9nC`!%9n<^O!%9n2^O!%9n;`!$3;&!%+TQ!zf'M6!%9nDM5!%9n>!vj%T!vj1\QM2!%9n2^!#Zs=Ly!%9nLM7O!%1~,Lz!%9n$M8QM8!%,L/!tg%\!tg1^QM1!xS0!%9n,^!#XG&!xS$>!%9n/!xS1Y!xSDY!xS=Y!xS4Y!xS5!%9n/!xS&V!xS^1i!xSF]!xSB^!vj1eQM0!xS,M7!%9v8^!%9vTM9!xP3dO2SM:QM:!xP6e!td1kQL~!td-9!%9v;^!%9v_^!%9vaLz!%9v$M;QM;!uL6k!uL1nQL}!zv0!%9v,!zZ$!s0'f<!%9v/!zv1!#7$&!%9vA`!%9v<!zv0!s8-!sn'!%9v/`O1f8!zs^!%9vCM5!%9v>!vg%n!vg0L|!'GK4Lz!%9y'Lz!%9y-!$~g/!st$L|!st0!'GP6Z!'GP;!7E{$M<QM<f:!wl&M<!we,!sX5]O!'GPD^!'GP?M<!%+w'!s1$!si%!-p2-p!-p57!#@@$!/,0-!/wO'9T!/wO2<FO3Q9U!#=J%!/x?6<FQ5?O!6=KO6:f7!/Fw,!/FM,!/GN79V!sU07!-Dv17!/x7%7O2O4!sF-!sL3C\!0Q12!-EAD!0:q:`O6SM=!-|aZ!/u3\F!%'Y%SM>Q9cO7QDj!-~8[!t>F9_!t>+?QDk!/#K\!/T+8<O6SM@QC`!%/CE!/yr~!s@<}!u0;=O6O7SMA!v0F!0b389`!-J1A_!5BT,8O2SM!7a\+SMC!tD+!/zT0!-|jbi3I4__x7!s4$!%Bo$!-|x5i3J4__p!sx$3J!#3wG<1!/NZ+M!/ir1bf7!7aR$f8O2f9O2Q1IQ9Qf;!s0$f=Q1Jf9!~<$!%I++f5f9!sW$!/{C&:!s]%1M!6?[%!s3&20f6!sB$25O2fA!sj%!;c-%f9!/PC$!s3&f:!$3O&!$Qg&f8f9O2SM!$]u%ME!#FE%!#mW'!s+M!/#XG3I!s8$!/#^5!sD$J!$u8$1!%LZ&^O!$m+&^!#@2$M!#=2+!$eI%MQ6PQ1!19L&P!#9M+O2!sa,!su/!$n6'!7rz0`!#:U'!#:1-f2f7f8fKfSfWp!6aC&UOD!#>SX!#>2%wO2!'YJDM5!'YJ>ZQLz!'YJ/L{!%7s6!%6s+!sW$!%7k'M4O3O4SMFeQMF!%7k2[QM5!'Y>4L|Q9uO3O3SMG!%7v0[QM5QMGO4SMHeQMHQ!%7v1]!%7v$MI!%7v7]!%7v$MJ!%7v$MK!sG5:0O2SML!%7U$MM!sG63O2SMN!sG&O!sG54?O2SMP!%7v$MQ!sh68O2SMRQ1aQ6PO1O3SMS!$^o$MTO2SMUO2SMVO2SMW!%7`$TQ9zQMKQM!y,$S!s4$MQMVp+02R!s4$OQMUp+02Q!s4$QQMTp+02P!s4$SQ2qf6!%7`;MIQ!%7`-]!#Y{k^O!#Y{?!sE,!|>,!se&^!s62]!sV2|!t,2!#Y{6!sU-!#UT&!s6'Y!s61!#Y{'`!#Y{6!sN$!#Y{YX!%;35M!%;o&MX!%;35ML!sD-!%;3$MY!sG0NQ!s72P!sX,!%;34!y|%!sD&!%;39MZeQMZeQ:EQM!u~$]!%;3$M[eQM!/CM$!%;3H!7iR$M\Q!%;3'_!%7[&M]O2SM^Q!%;3:!sa&!'XX$H!sa1`O2SM!s[2}!s[-!63[$}!s[1cO2SM!%;E6!s[&!%;E,_!%;E&MfO2SM!%;E6!s[&!%;E,_O!%9P%M!s`$!%;E6!s[&!%;E,!tm,lO2SM!%;E<!sa&!%;E,!sa,oO2SM!%;E6!70O$M!%;E,a!ts+rO2SM!%;E6!s[&!%;E,a!%;E&MuO2SM!%;E0!|:+a!#ic&MwO2SMxQ1MQMw!%;W$MyO2SM!63Z1[!t<-{!#<J+a!%;W&M!tA$!02E%M~O2SN0O2SN1O2SN2O2SN3O2SN4O2SN5O2SN6O2SN7O2SN8O2SN9O2SN:O2SN;O2SN<O2SN=!%;WK!5c#7!%;W=P!%;W9N!5B%$!%;WD!%/|8!%;W<N!%;W9N!%<p$!%;WDO!t?9!%;W;O!%;W9N;Q!%;WH!5G{7!%;W:!5Eq7M^QN:!s/$\QM]!%87&!#GC>!/Z@5!0|d'>O3SN!s'$?!6wx2N@!#Sc>;!/s\1!#SK%W!/l&0f1QDyO4SNA!#RbB!#RF[M?Q5~O7SNB!#NzC!0#-|!/kkY!/~P3!v;;!#NI+;sO8SNCO8O8SNDO!/l8u!ya?66!#Mx+NEQ1IQ67f6O2SN!#\r+f6!/^8%!/~r&!6fD-!/~r+!#M6&6!#M6-6f7O3!/lo9SNG!#LdV!#LX6f!/~}-!#6s&c!#6s&NH!#9U%aO!%7r-!#Ks0cO!%8@&aO1f5f;fb!/l~$Mp!'c/::aQN!57r$!%DqD!/Jo7!#Rc1!#Rf8!/~~4N?!/~~BDf!/[t+^f6Q!02>$!}i|!~$;>Q6AO7!#\a$!~k\!#]B]Dk!#[lG!#[J[M@Q!#ZkF!~L/X!#Yml!~N<B013Ji3K4__p!$9T$K!z$H!~_%!#@[+bf6!0UN$f7!#Y]$Q1IQ5X!#Y+%f<Q1Jf8!8<O%CgQ1If?Q1IQChf@!~q17!~q/7f8O!}L$IQ1Mf!6CS1!#Xdk!#X^<!s+$Kf!%Nv&8hQNHQ1M!%bS+a!#X''!#CO$NJ!5Q|$NKQ1JQNJ!#I1%!sC&L!s\7!#Xa;c!#XW-5f:f;fN!'gl$L!#3m$C!#>_5aQN8!s/$_QM`!5l`3!x:6!#>$3!0&w,9Yf5Q!5~_H!#i=9<5!/-Nx!#gc$<4!%nw'!0'-~!0'-,!0&/,!uD;!#ed8<5!uGA!5x7$!#j+'!/i,-!0'?}!y/@EQ!#=o-2!6}O&Q!#<ylSNMf!%Pl,NH!{|J!|c+f5f;fV!{{0!#<j5MdQN7!s/$bQMcfX!{{V!{v&X!0;?19V!#G01!#F}0!5u[F!#<7D!#F[D!5u}}!#F[Y!5u}&!tD+NCO8SNN!{,~!{,:!#lz$5X!#ky$!{4'3f2O!0hh$9QQ9jQNI!03>~@!{L3!{BG!{r,!{L&^!{LBgQN6!s/$eQM!%^d;!t#$!%^d,aO!%^d-aO1fE!#Q\7!%^d6!sb$!s`-!%T27MjQN5!s/$hQM!%^d;!#Z6&!s5,fF!tV9!%^d5!tV&!s`;!tV&mQN!s/%kQM!5^q?!93?+!#RZ55E!1Cb%!6%7/!1Cd$!#GZ~!#GZ6!#|MF!4CA&!/C8%~!#H+^6!#F>E!1CJD!#F`,5P!#:wa!~j1!x<8!#F#4!8[|%!/E--5Xf8!0HB%!#E^&5!#E^-5f6!#E^$OQ9i!#3#]!~y0f0QNHQNKQNL!#;>-!~q6|!~g,:f;!+-]&<!|,5!#5_-!v#3!#P&'N>!1XuF;hf4Q!61C%!{C~!#Zb$!0+K_C8!#9^-N!yelB!#M7+!vv?!#XY'!0'h$f7!1I{$!:hK&!5u=/!1Iu'NOQ!5u+_!#}X?!#9`&!#Ku%!#9c>!yp-;fNp!#9W+>!#6@4:tQN3Q!%k~HM!#Wi?!v[,!5t{K3Q9Z!#W>~!zE$R!zE]!68\;!03j?!8|I&!#Ic+!03jX!#5^B!zb+!8x8$f!&Qr$!03e%4O!03e24!#Tu$!zh$!03[M!#542!%qU$NH!%oz2c!%qK-5f;!yG%!%xG5MpQN2!s/$nQMo!0Lx3!#I/@!#hEf!#HID!02{,!#ehxQ!#M:$!#c8&NH!#bX+!#b~@Z!~9/!+G&%!#b~<MsQN1!s/$qQM!%s~;cO!%s~/c!~K%[!#C0E!sW+!scB!t\&vQN0!s/$tQMuf;!sy'!%s~5!sy&Y!sy-Y!sy8zQM~!s/$xQM!5x%58D!$$x$8Df<!uF9!%s~/8D!sR8!t:&}Q!%^;$M{QM|!t:2NH!wl,f;!t99!%so5!u^&!s`;!%soY!$-`$^!$-`k!$_o,!$-`6!$`F,}!s61!$#_+!s6&]!sV2|!t,2!$-`6!sU-!#~+'!s6&Y!s61M!-hD/!s?%B!~<$!$-QRNP!%wQ$N!%n0%NQ!%rF9NP!%wQ$N!%m}%NR!sO>CO2SNS!sO&S!sO>DO2SNT!sO&T!%wQ9NP!%wQ$N!4mQ%NU!%si9NP!%wQ$NV!sO&V!tI>GO2SNW!sO&W!sx>HO2SNX!sO&X!sO>IO2SNY!sO&Y!%wQ9NP!%wQ$N!5qq%NZ!%u]9NP!%wQ$N!5qq%N[!tI>LO2SN!5qq%N\!ul>MO2SN!5qq%N]!sx>NO2SN!5qq%N^!tr>OO2SN!5qq%N_!%wQ9NP!%wQ$N`!sO&`!%wQ9NP!%wQ$N!5qq%Na!%wQONbeQNbeQ<lQNP!%wQ$NceQNc!%wQ88E!%wQ&N!&e;%Nd!%wQB8E!%wQ/N!5qv%Ne!%wQB8E!%wQ&N!5r%%Nf!%wQ9NgeQNg!01=$t!%wQ$NheQNhQ!%wQ-_Q8E!%wQ$NiQ!%vw-!s?$EWO4SNj!s?5=UO4SNk!$0g$Nl!%w3K!$/y8!%w3<P!%qy<8!%tO+8F!%w338E!%w3;!u7%!%w3%!s1%!%h`3NieQ9zQNjQNlQ!+@_HQO3SNm!uT7!%w3;QO4SNn!uW;!$H=$8E!&hc$No!,3}0No!+@r,Np!um,!+@r:!x?%h!um+!+@r6Nj!um%kQ!%th@_!%th0NqO!%thA!+`J2!%th$Nq!%th/_!+>G5!vp8!%u$$!vX1!%u$/e!%u$l!+`S%>YQ!8@F$1KQ8qO!%u$B0!%u$M!:[U%!#Jv,!%u$Q!3bv&!t&'!s;'!%u$-@!+@K3!/~V3!/~S>9H!$a71!/~F~!/~FEMB!/~0~!/~0%!#av$!$Zr'!#R{0!/~0Y!&eH0>~Q9f!0is+!$YI$5O2Q!/}fM;f!0RH,:!&<w/!s5$!%yw0LfR!&eQ/!+C>~!+C>]No!&,\$NrO2QNp!#=z$!#4661aQNr!%z:=_Q8E!%z:;!sC$!%z:&!s1%!#5i4k!%z:+!%z8+!s`$!/}E56O3O3SNsO4SNteQN!/}E5HJQ4!/|GY!/{k+SNu!%wI%Nsp+02aQ:?!%ze5`!%ze%!/z}9!/zJ~!/zJ+!sA27mQ!4q`$!s$=SNv!/z`?XO3O3Q?\!/zG+F0Q?aO3O9SNwQMG!%{G7!s@$O4SNxO!-:+:JQNu!%{G5:?O2QN!+FO0Nx!%{GG<YQ?nQNwO1SNy!%{G>N!,N{$4EO3SN!$\m&!%yM'd!%yMAaQ<YQNw!%yM6b!xz&a!%J00!%wf&<YQ?w!to&!++K'<!#P:$Q?z!s@&|O!%wv0!}r$!%{g5=HQ!u]0!u@5e!u@Bb!sj$!u@8c!u@&b!u@9=HQ!u8,=H!sP%!u0:!%G;KJ^!%FfHJ_!%F[+!'o1>!+FI0KY!vM=!3$a1!vD1d!sa$!vD,!u&-!v,'KY!v,-!&n/$d!v,5!tW&?mQNy!%}/,!tW+4GQ!4c<+!tW6e!sa$!tW,!4bp,!%}/&?m!tW-!4b^%!tW3Q!'T[JJ^!'T%HJ_!'Sv+!wVD?kQHoQNy!%~O,!uw+@H!4UJE!uw/!t|,!%~O':!uw-!4UJ&!uw3!tE3K!&-yE!tE-!&-y,!%~O'<!tE/!&-q%!tE0!w<?!3$C/J^!3#oHJ_!3#d+!w<D!ue0!&#o%2n!~}BlQ@J!un0!tu,!&#o'J!un/!&,h%!un1!&,13!sx/!&,1+!&#o'N!sx/!&,1%!sx-!vf@P!vf2!+S>FJ_!+S3+!z|E!u@'oQE!u@1!tI,!,DA'!~s/!&,r&!u@0!s`%!&,5+!+BB,1!%_<;5!%>Y=@Z!%rNa5!%rNl5!%rN_5!&#oaN}!&#o2!w,/!wg&[!+BB,!-PV'!&#o3!-OQ,!+B$,2!wg<6!wg>F=!wgb6!wgm6!wg`6!&#`lN}!+Aq;!&4j,!&#`+4!wA<8!|&?f!wAb8!wAm8!wA`8!&#`VN~O!+AtM4!+At%!sW%!wJ+!+Aq,3!wK<7!wK?d!wKb7!wKm7!wK`7!&#wgN~Q!&#w'!&<D,!+8e,5!&#w:!{a6!tt&!%p{,8!t]$O!%p{K8!%p{R8!%p{38!+;wBO0!&&$+!tn$!tx,!sg'fSfR!3v\-!~d-!v8,!~e-O0!vy/!&&==!4#b,1!+3O+7!%~}N!0:J$3!#?,+!&&=1!+`q1!+9^,!&&4F:O!&&4B:O!%{U&!sR&SO!&&75!+=9?!&&76!48_,!+6a,6!v8O:O!&&7F9!+<y>!&&7F9O!&&7B9!vA+!sR&!3TS$!&&:&!vA'r!vA5!#5$89!|j89!|jR9!|jS9!|j49!+;}DO3Q!3tI+!#3X-!xB+5Q41QO3!xC0!&+U-!#Kt$@O3S!%3+'3pQO3!xZ0!vw$SO5O3SO6Q!&+U:!+m110SO7!xZ-!&+LE!;9P%SO8O3SO!,iK,!&+R18!x`+!sX+:O3SO;!/J&$O<O2SO=!xi'SO>QJ`!-UN+O?O2SO@O2SOAO2SOBO2SOC!&+jH8!%~B$7!#;o0!/I|,!44G@!ym5;!ymR;!ymS;!ym4;!&+jS!+>7E9!&+j%!4<B%O!-[]+Df0Q!4//'!sw&!&&LE:!w0%!;741EQG0Q!3|R'!#@g%!&&L1!tJ/!sU$!tK'!+;tNO4QOC!&&L%O6QOB!&&L%O5!&&L'OA!&%J/6!&&L,2mQAIQ!/Dl&O7QO@Q!/D?$O>QO?!+;U&NQO=!+4R%!/Cj17!+;Kk8O!$5K>!sE-!|_+!se'^!s62]!sV2|!t,2!+;K6!sU-!{k$!0H;,Y!s61@!-NW/!s?%!$5KXOEQGnQNvQGk!{3$1Q1pQGp!+;O$Gr!+;D-O9QO<!wH'!/Bs&!sf,s!sf&O8Q!/Bi'O8!/Bi0O8!+;>0O;!/Bb+!/B:'!sy,w!sy':Q!/B0'O:!/B00O:!+;8'O!3p</O1!|P+!s`&2O!/B0&!tP$!+;8&!/Ap'!tG,{!tG&G~QH0!+;2$H2!+;#:!+:i$!/@U~!/@U~!/@UbQ!&'X]E!&'X&OF!&'XdOF!&'X7OF!&'XOL2W!&-Q$L!&-Qf!#7I+2!<E;%2!<E;D2\p+02ZO2SOG!+eY>2!<E;N2!<E;G2!<E;?OG!+eQN2!<E;C2!<E;'2!<E;AOG!x3PM4G19'!z^$Mi3N4Hout!s4$N!wy$!:ht$I!s+$Ri3O3Hla!sE$Oi3P3Z!$%q$3Pi3Q3C8!{S%Qi3R3C6!~`%Ri3S3C!/NO%Si3T2C!sL%T!xzJN!xz&M!xzEQp+02OO2SOH!xz@M!xzOQ!xzHP!xz@H!xzPP!xzDP!xz+P!xzBH!+EGO2!'}~1!#5J'0!#5p8i3U5Routp!~d$U!sUC!s+$Y!#6G6!s{1V3Rin!sy$V!sSC!s+$W!sLHS!sLHT!sLHX!sLHU!sLH!uZ@2!v/$W3Z88!v/$Wi3X3Z9!%3z$X!wfEY3Z8!&;|$!w>FZ3Z7!x}$3Z!sSE[3Z!9G]$3[!sSE\3Z5!u&%\!sSE]3Z4!ud%]!sSE^3Z4!uW%^!sSE_3Z3!uW%_!waG3P!syE`3Z1!uP%`!sSEa2Z!uO%a!sREb2Z!uN%b!y6Ec6Mmap_WpB213ci3d!s6%P!s6$di3e!s6%S!s6$ei3f!s6%Z!s6$fi3g!s6%f!s6$gi3h6Mleft!41P$hi3i5Mou!s5&ii3j3Mfr!s3$ji3k3Mz!42<$ki3l4M!#95&li3m4Minp!s4$mi3n4Mwin!s4$ni3o6Mcode!s`%oi3p5Mwor!43V$pi3q5Mle!43<%qi3r3M!43-%ri3s4Mrod!s4$si3t3CS!43s$ti3u5Csp4!#BX$ui3v3CP!v3%vi3w3CI!s3%wi3x3CI!v=%xi3y3CS!s@%yi3z3CS!s@%zi3{3CSI!s3${i3|3CZ!sM%|i3}3CZO!s3$}i3~3CZ!sM%~i403CZ!w0$40i413Cf!sZ$41i423Cf!t%$42i433Cf!sZ$43i443Cf!sZ%!#F|$Ci453Co!s`%5i463Co!s`%6i473Co!s`%7i483Co!s`%8i493Co!xC$49i4:7Cno!;5~&4:i4;6Chook!vs$4!'\P$M!s+$!#>$$!uD$2!%m;$E!s+$!,_w$!,_b$Qi4<4Cre!st%<i4=3G19pB014=i4>3G11!s3$>i4?2G!{L$4?i4@3G13!s3$@i4A3G27!s3$Ai4B2G!}A$4Bi4C3Hws!s3$!3Wi$Zi4D5H!9TW&4!3Wx$Pi4E3Hno!s9$Ei4F2RI!s2$Fi4G2HM!s2$Gi4H1!s1%!+9t$w!s+$vi4I1c!s=$Ii4J1!t;%Jo").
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
    ltac2:(KReplay.run1z (kr_t_Infl6B ()) [] "#-pcp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g001Vg0034g004Rg005>S10g005\S11g006AS12g006fS13O1O1S14O1S15g007KS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g007nS1?Q!sv&8!sd%@O1pB1!tv%8Pp,1vg009bS1Af4f3f2O3f0O3g00;=S1Bg00<VS1Cp,1vO1g00=gS1D!s4%f3!sN$BoS1Eg00CJS1Fg00F\S1Gg00G9S1Hg00F>S1I!u6/JQ1IQ11!s%-!s?&KO1S1LO1S1MO1O2S1NO1S1Og058aS1Pf4O1O2g00EbS1QQ!s7%Q1NO2!s<$?8S1R!un%PQS1Sf4g00QXS1TQ15Q1Jg00R;S1Ug00RWS1V!s<%O2dO3!sf$S:S1Wg00TDS1Xg00TaS1Y!u`%Q!u7&2Q!w/%ZO1S1[O1S1\O2S1]O1S1^O3Q!tN$Q1Sf5Q!tD&!u_%!xL$_O1S1`Q1UQ!tJ&`!tJ&Q!tE$XSS1a!t=%O1S1b!su/6!su1!sp$cO1S1d!su-d!su/2n?S1ef7O1O1!sp/7!sp11!uJ$!wH,fO1S1gO1S1hO1S1i!t,-i!t,$S1j!t0$Q1Pf!yg$!xq$\bp,1vp,1C!vh$^4Q1Sg00_:S1k!v`'!tE+3O1!s}-!s7%!u1&!yx$`K!ss,Q1EQ!yk$a\S1lQ1lg00b9g00cMS1m!t;$dbS1nO2Q!wr'!s[&Q!s7+Q1HQ!z2,MO1S1o!yu%pO2Q1Rg00?RS1qg00f9S1rQ!xd0!|q$s!t8$CfS1tO3S1uO2S1v!s:$fY!t{2QQ1tg00WBS1w!t_3lQ!s:'!yg-!s%%K!vj$1S1xO1S1yO1S1zO2Q!tq&Q1qQ1r!sd1!~_${O2Q1t!vY$2g00gj!t\9V2S1|!t\6|!t\71!s/'y!t`%}!ti%!s3%~O2S20!tf3!sn+s!t^1i:!t^9jKS21!t^'S2!ta-!s='Q!#3y&!u{&S23!xz%!tz$7O1S24!sJ-S25!sg$!s7&!~s$S26O2!tW&k\!tW9lmS27!sk,8!tW-!s=&Q!#5D&!tW+9!tW't!sB-S2:!s_$D!tO-!tL+n>!tL2F!tL%oOS2;!w]5!s:'g00O@S2<!tN0g00MG!sR$!wD$!sD'!w<$S2=!s=';!s=-!t&&!ul&Q!sw/F!sg-!|4%d!u+%!sU-!tp-!x_'!t,,!x_/!uf'10`!uf6Q!#54'2S2>!s:$!s7&!xA$fO1S2?O2S2@!sj$24!vR813GS2A!t`,QQ!s4'!~E-;O1S2BO2S2C!t`&4Z!st2!sw,5nS2D!sw0!x2'!sd%!sU27?S2E!sU0E!sU5!sR&8PS2F!sR0F!sR0!tk&9!#6</1;7S2Gg01;S!s=0<eS2H!~a-z!s<$>7!uO-2H!}A-~!sF$?I!uo/!x?$!|D/IQ2H!}&7!#>`&1@[!sf5!{[-J!sf$!|95!sf+Am!tn1!yP+!zD,g01C?!ua0DRS2KQ1X!s%$!#73'mO2S2LQ1nO2S2MQ1lQ1m!s4&N!v604g01E!#7>-2KQ2MQ2N!v<04g01Fl!sL/I!sO,!v154!uI+H!t{-Q2J!s[-!u~4!s[,IR!t^7!v+54g01Je!sR1!uR-!u84L8!sR=!u;6g01MK!sX>!u85g01N^!sX>!u88P1p!vv3!u/-!v|@QDp!v|3!sa0!w&>RW!tv2!s^/!tv8Sj!sX1!tg4!v0:U=p!yN4!sa5!tA5!ty+VPp!yZ4!t83!sg@Wc!sg-1F!#@{9cO1O1!#3l%Y6!sX120Q2M!s@$Z!y$$Q1Af\f[fZO3fXfW!u^$[]fXO1g01]3!sI']f\f[O3S2OfYfX!sL$^DfY!w3+g01_V!y9,!#94+g01`fg01bFS2PQ2O!sQ$c`!sE'!sp$e1!t5'^f]f\O3S2QfZfY!sC$fDS2Rg01gMS2SfZ!#@OB4O1S2TO1S2UO1O1S2V!v'%S2WQ1Jg01h_S2XQ2Xg01i>S2Y!sL%Z!#By32Q2T!sB%[O1S2\O1S2]O1!u6$i]S2^Q1qg01k5Q2PQ2Q!w9&7g01lS!uE'_f^f]O3S2_!w$$4Q2RQ2Sf[!u;C!s+%fO1S2`O1S2a!#Bj+!uB%bQ1JQ!u'811Q1!#Iu$1S2cO1S2d!s4%Q!u$'mf!u$$_!u$-oD!u$'`f_f^O3S2e!x_$!u$'\!u$E!w6%!tu1fQ24Q!w4$Q2ZO1S2gO1S2h!sg-1!s/1_O1S2i!so1!u/'20X!u/$e!u/,2!|L%Q1Afaf`f_O3!yV$4g023IS2jQ2=O1S2k!u<&^!#@P,!#KX%2XQ2Y!|z-!t;+3bQ2PQ1Afbfaf`O3S2l!tF'!}D'25B!tL$2l!xU$4!t4,1!t4:!#3'+!t4&6Sg0282S2mQ!t-,g029L!uN'cfbfaO3S2n!w`$!t3'_!#3?,!t31g00ARS2og02:^S2pQ2n!vd0<8Q2m!s;&!t<&=X!t<'dfcfbO3S2q!vm$4g02>ip,1vf`!s\$q!#O`$2@9!sX'efdfcO3!vC$4g02AJS2r!sX$aO2g02B]!sP'ffefdO3S2s!uI$4g02D0S2tQ2SfbQ1lQ2L!y/,!xs'S2uO2!yY'!s%%hO1S2vO1S2wO1S2xO1S2yg00YgS2zQ2pQ2s!sb$5g02E8!tL'gfffeO3S2{!uY$4Q!tG%c!tG'zO2Q!sm$[DS2|!sm${!sm+F!wU+hfgffO3!uk$4g02G`S2}fd!#=o$!v9$Hj!sR'ifhfgO3!um$4Q2}fe!#@>/3g02J>!sS'jfifhO3!tt$!sS$f!#>3/3g02KR!sS'kfjfiO3!tZ$!sS$g!#:P53g02Lf!sY'lfkfjO3!ta$4Q2kQ2}fi!#9b53!{D%f7Q!x5&i!#F[%q!yU$5:>g04;WS2~!s9%O2g04=ES30!s6%f1f0O4g05:UO3S31!w-&mQ1lQ1]f1O2S3!w0%4LbS33Q1<Q1SQ!#V/&g02^cS34Q15f!#GQ%S35O5!td%i201opB1120i211r!s1$1Q1E!t4&j!t4%!#4O38O1S36!#3W&S37O2S38Q2y!#Kd+5!sl9ZO!u$$9Q2yQ2W!sL;!t:+L!t2,:O2S3;!t2$G!#6<31Q!#:6&O1S3<!s~Dg!s|'=!t^%>!v`$3M7S3?!#6@01!#6R,oO1S3@!ta'!ti,A!t>C2`O1S3BO1S3C!tu%S3D!uA$!#7_-1!to-!s;-2c!t4%EO1S3F!tL3O1S3G!tN:2\!t9%H!t9'1!t&1!s+$!uG7I!sw;dO1S3JO2S3K!sz$X!#7%,4O2S3L!v%;x!tY%M!s]$!#;B=!s%/h!uc5O2S3N!t2:!vz$2S3O!ti'!#Rw-4!sB%P!uP;[!sF%Q!tn62]!sB%R!uR;:O1S3SO2S3T!{>$b!to;B!so%U!sL$f!sL8sO2S3V!tT3!|p%WO5!sU3{O2S3X!vs=1Q!}^,O2S3YO5!#Vb+!s$3g02[YS3ZQ1>!s%$Eg02\SS3[Q2Sg02]\S3\p,2fxfmQ34Q1<!z~1!x/4!zl7O1S3]O2S3^flg02_IS3_O5Q!t#'0!t#%g05;lO2S3`flQ3_O5O!#]N$!#eV&0!#d7+2TO1S3aQ1UO3S3bO2S3cQ1Wg05=?S3d!xt+fnO2!#fC$!sn7J!sf&eO2Q1^O3S3fQ16Q15O1S3gQ1Rg02`ZS3hg02h?S3if0g02iLS3jQ3gQ3bQ!s/%!su&`!su&k!s=1I!~h$!sB&l!sB31g!sB+m!sB1i!s=&ng02ilS3oQ3gO1S3pO3!s$'S3q!x/$jLS3rO3S3s!u\,2!#8u$tQ1Sfof1O2!#:4&i222rgpB112!xq&i232R1pB0123O2f!#9{%Q!#9n'oQ32Q2yQ!#9:+!#95$!#902mQ!#8^<mQ!#8N6mQ!#8+$!#7d0mQ3>!s<$A!s<2D!s<$G!s<2H!s<$I!s<2K!s<$L!s<2M!s<$N!s<2O!s<$P!s<2!~u$!~_1mQ!~L7mQ!~<7mQ!~1%!}x-mQ!}m%!}HA!si,n!vo>n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo8n!vo5n!voFQ!#52,Q3[Q2S!#4#'qQ3^fpQ!#4;2`!s:&!#3>-3cQ1WQ!#3a-r!#3a+3f!~n$!}4'!}'%s!}'/!|}/!|w-!u<%p!xU>q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU8q!xU5q!xUG!sg+r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ8r!vQ5r!vQD!{~>uQ3^ft!{~6t!{~Fv!{~Bw!{~Lt!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x78u!x75u!x7E!se+v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v98v!v95v!v9B!{H>yQ3^fx!{H6x!{HFz!{HB{!{HLx!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww8y!ww5y!wwC!sc+z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy8z!uy5z!uy@!zp>}Q3^f|!zp6|!zpF~!zpAp+01@!zsL|!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb8}!wb5}!wbA!sa+~!ua8~!ua8~!ua8~!ua8~!ua8~!ua8~!ua8~!ua8~!ua5~!ua>!zC=p+01BQ3^p+01A!zI5!s=,!zL@p+01C!zOED!zOK!tE&!wY5!t}&!w\5!s?&!w_5!s?&!wb5!s?&!we5!s?&!wh5!s?&!wk5!s?&!wn5!s?&!wq2!s<&!wt=!se/C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud;C!ud8C!ud<!zXAF!zX&E!zX9E!zXIG!zXEH!zXOE!wY;F!wY;F!wY;F!wY;F!wY;F!wY;F!wY;F!wY8F!wY=!sc/G!uI;G!uI;G!uI;G!uI;G!uI;G!uI;G!uI8G!uI:!yzAJ!yz&I!yz9I!yzIK!yzEL!yzOI!w>;J!w>;J!w>;J!w>;J!w>;J!w>;J!w>8J!w>;!sa/K!u-;K!u-;K!u-;K!u-;K!u-;K!u-8K!u-8!yDAN!yD&M!yD9M!yDIO!yDEP!yDOM!v{;N!v{;N!v{;N!v{;N!v{;N!v{8N!v{9!s_/O!tk;O!tk;O!tk;O!tk;O!tk8O!tk6!xfAR!xf&Q!xf9Q!xfIS!xfET!xfOQ!v`;R!v`;R!v`;R!v`;R!v`8R!v`7!s]/S!tP;S!tP;S!tP;S!tP8S!tP4!x0AV!x0&U!x09U!x0IW!x0EX!x0OU!vE;V!vE;V!vE;V!vE8V!vE5!s[/W!t5;W!t5;W!t58W!t52!wRAZ!wR&Y!wR9Y!wRI[!wRE\!wROY!v&;Z!v&;Z!v&8Z!v&3!sY/[!sr;[!sr8[!sr0!vtA^!vt&]!vt9]!vtI_!vtE`!vtO]!ug;^!ug8^!ug1!sW/_!sW8_!sW-!v>Ab!v>&a!v>9a!v>Ic!v>Ed!v>Oa!uL8b!uL-!sL%1B!$_w,D!t^,e!u$&!$Xt$2laS3up+01fO!$^E&!$[v$e!s;1!$\k$lQ!sS+!sH1!$PY&!t&,Q2o!s}62|!s}9!sS+!sH1D!s}0R!$Aq$o]S3v!tT+!tH1!t6$!si+Q2z!ss-F!s5,!$X{,!tl,X!sF-!tT/!u?3!v[+319S3w!sC-QQ!s5+Q2B!t&/tg032WS3x!sT1!s5'!$PG%!ss-!s$9!zoAg!zo&f!zo9f!zoIh!zoEi!zoF!x^%!yE%h!yr7i!yr:i!yr+i!yrBi!yr7i!yr:i!xD+i!yr;Q!ym%i!ym@i!ym+i!ym1i!ymB!tO3!u:3!u='!xs%i!yh1i!yh5!yT&i!yc1i!yc2i!yc>!wW2j!wW:j!wW+j!wWBj!wW7j!wW:j!v-+j!wWBj!wW@j!wW+j!wW1j!wWB!tO3!u:3!wW1j!wW1j!wW<j!wW1j!wW2j!wW;!~:Ak!~:&j!~:9j!~:Il!~:Em!~:L!y&%l!yL:m!yL+m!yLBm!yL7m!yL:m!w{+m!yLBm!yL@m!yL+m!yL1m!yLB!tO3!u:3!yL1m!yL1m!yL<m!yL1m!yL2m!yL<!w@5n!w@+n!w@Bn!w@7n!w@:n!uo+n!w@Bn!w@@n!w@+n!w@1n!w@B!tO3!u:3!w@1n!w@1n!w@<n!w@1n!w@2n!w@9!}dAo!}d&n!}d9n!}dH20!}dD21!}dG!y5020!y5'20!y5A21!y56!s;-!y5021!wd'!sH'!y5;!sP$!y5<!sn%z!sn-F!s5,!y5?!tO4!u:3!y50!s>'Q!s5,!y59!sO-!s5'!y5/!sE%!y56!vi22!vi72!vi:2!u@+2!viB2!vi@2!vi+2!vi12!viB!tO3!u:3!vi12!vi12!vi<2!vi12!vi22!vi7!|v@23!|v%22!|v8!s=&!|vD4!|vE5!#;\K!vJ%4!x^75!x^:5!w5+5!x^B5!x^@5!x^+5!x^15!x^B!tO3!te+!x^85!x^15!x^<5!x^15!x^25!x^8!vR26!vR:6!u%+6!vRB6!vR@6!vR+6!vR16!vRB!tO3!te+!vR86!vR16!vR<6!vR16!vR26!vR5!|0A7!|0&6!|096!|0I8!|0E9!|0M!vT$8!xG:9!vv+9!xGB9!xG@9!xG+9!xG19!xGB!tO3!te+!xG89!xG19!xG<9!xG19!xG29!xG6!v;5:!tj+:!v;B:!v;@:!v;+:!v;1:!v;B!tO3!te+!v;8:!v;1:!v;<:!v;1:!v;2:!v;3!{ZA;!{Z&:!{Z9:!{ZI<!{ZE=!#B\N!vI%<!v_+<!x0B=!x0@=!x0+=!x01=!x0B=!tO+=!x0-=!x0:=!x01=!x0<=!x01=!x02=!x04!ud2>!ud@>!ud+>!ud1>!udB>!ud+>!ud->!ud:>!ud1>!ud<>!ud1>!ud2>!ud1!zlA?!zl&>!zl9>!zlI@!zlEA!zlL!wY%@!wY@A!wY+A!wY1A!wYBA!wY+A!wY-A!wY:A!wY1A!wY<A!wY1A!wY2A!wY2!uD2B!uD+B!uD1B!uDBB!uD+B!uD-B!uD:B!uD1B!uD<B!uD1B!uD2B!uD/!yuAC!yu&B!yu9B!yuID!yuEE!yuG!w9-D!w9+D!w91D!w9BE!w9+E!w9-E!w9:E!w91E!w9<E!w91E!w92E!w90!ta2F!ta+F!ta-F!ta:F!ta1F!ta<F!ta1F!ta2F!ta,!xrAG!xr&F!xr9F!xrIH!xrEI!#D3I!vV'H!vV+H!vV-H!vV:I!vV1I!vV<I!vV1I!vV2I!vV-!t45J!t41J!t4<J!t41J!t42J!t4'!wbAK!wb&J!wb9J!wbIL!wbEM!}VL!v%+L!v%1L!v%<M!v%1M!v%2M!v%'g0345!s>,N!sw$Q1UQ2GQ3og034\S3yO1g02\3S3zQ!s3%35HS3{Q1q!s3%fS3|!s3'6DS3}g036hS3~!s;'7SS40g0382S41Q41g038RS42g0392S43Q1qg039]S44Q1qQ1!%cM&g03:@S45Q!s>&JO2S46O4g03:gS47O7g03;GQ!t8&Q42O2S48g03;if0f2g03<[S49Q3hg02jlS4:O2S4;Q1R!s9$3=5f0f2O2Q4:O3dg03=a!t7$tf1O3O4S4<i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q1Q!u5'!t}$f0i277__arith!sI$7i287liafas!sZ%8!w6+!v|$Q!w+&Q!w#&Q!vz&Q3}!u^,0Q!vf$Q42Q!v\$!v?'tO2S4=g03>@S4>!s<&2BO2S4?O4Q47O7Q48Q4<!uE%!u9%!u0'!yV$2BO2f0!tx%!tm%O5!z0,!y7%!yq%!yg/O!#34$CO!%WR%p-!%#Y&1qQ3jQ3yg03>gS4@g03?SS4A!xa%@<S4B!tr$hO2S4CQ!s?$Q!s:&ZO2S4D!s4'YO2S4EO3O3g03@eS4FO2S4!vV+O3S4HQ!za,AQS4I!t4%AoS4JQ1qf!y5$Kf1Q!s5%3O2S4LO4Q!z},BMS4M!w-9!s=9!w\?g03C1S4N!u~$!%qh%2S4OQ45Q!wV+S4Pg03CTS4QQ41!xVD!ss%1!ss+RQ45g03D6S4S!sG$6Q1<O3S4T!t-&O8Q!t$'!u99g03DYS4U!uUTQ4=Q4>!ta'!vk$V!uK+W!saBV!u{$R!ts'7!tsBQ!tn9g03E=S4X!sB7f5O6S4YQ4P!t+/!u]9!t}J!vr'S4ZO7S4[O8O8O8!|`;i294__x!%0U$9i2:4__x!#8+$:i2;4__x3!s4$;i2<4__p!sP%<!|K01Qf!}%+f3!|q$S4\!|t%!#8D'f!xy$]!sS$f3!#8_%f5!sY&!#8p0!{\%^Q4\O2S4_!#9u'!s+/129!s+$:!s+$;!s+$<!$+r+!~Q$P!#9Y$!~c-!s8%!s2+!#9r%PO1f1f2f3O7!#5V&=1H!s1$=!#:U2N!#:U0NO!%fZ&g0421S4`Q1=Q1WQ1P!#3{&1!s8$R!s+$S!s;$Q3nO2f0O3i2>1b!vp$>p+02F!s_$r!sb,!t%%1S4ag05>WS4b!s~/O6!s}0NQ1jO2Q4aO3g03KF!sQ&P!sm$!#7gg=!yx0!#7L<!%m]$C!#7L33!vk,!u\+!tm%O2S4c!vv%4c!vo+3Q`S4dg03PeS4eQ!s1%HS4fQ1XQ3L!#tA%Q!wX%tO2Q!s@%!#DV$Q!#DV'!sG,!sI&!#A;%g05?eO2S4g!s>&P!sT&g05A>S4h!#Bh$hQ49Q3hf0O2!#='$Q4dQ!t]$Q!tX2R!tX9R!tX+R!tX0!tE0RO1Q!t@%f0O3Q3h!t:BT!t:9T!t:+!sG,O2S4i!t=2T!t=2!#EE>U!#EE%T!#EE8T!#EEHV!#EEDW!#EEBi2?2ER!s@$?f1!v@BS!v@9S!v@+S!wT=S!v=+S4jQ4:O3g05BSQ2j!#X=$g05BnS4kg044^S4l!wv$qg03R>S4m!{D$l!ut+Q3?!%z`$4n!#?h%!#Dm+S4o!#Bk+ti2@1an0112@00020000S4p!t'%Q4mQ4lg044@S4q!xw34q!xo9!t:1r!t:-!t5$>!t5'!{O%!t4%!}R+T!}R&!si/s!t}0A1c!sn$A!sn-1tO3S4tO1S4u!wi1mQ4lQ!u2/U!u21U!u2+U!u25vQ4oO2!tn0U!#3B'w!sP/x!#GS%!#9x&!tQ/r!sl&s!sJ&!x@+Q4k!tl$!w4+v!vJFx!sJ3!u~3!&69+5CLQ4o!tO$sO3Q4`!tc$!#4;+!%QL$4y!~X4vf0O2Q4xO2S4z!uN&012>!si-!ws+!#H'${!sj5Q4y!~H$2S4|!sj6i!sX2f0!sW$!t',U!t'&O2S4}!sg-f0Q4rg05D[!zO0!zJ7!#9x$p-0!s%%Q1q!#:+3!#Fq$!x2$~!#:1'!#BKOQ!#BF93O6S50!s[R4O6S5!#Bn;!#LZE!xA$52Q4>Q!#EM+53Q4YO!#E#0!#FADg03N`S54!#Cp%52O3S55!sz+6!#Ci<!#Ca$!#C=$i2B4__p!#6N$Bi2C4__p!x9%CS57!wc01Ef1Q1Ef!#Bu&24!yV$58!#CD$O2!#=`&Xf!z{&59O2S5:!#C%3<!s+$B!s+$CS5;f0Q26Q23Q2!$2h+p+02HO5!#B]&D;!#Q5%_de!#Q|$D!#@P%!yM7!yCEW!#H++W!vICS5<!uv$FQ1t!ui%=Q4]!uL/S5>f0!{T&VO1fYO2!#@v,D!{P+Q!#Pk,Q4@!#PH&D!#PQ0!%l'$O2Q4EO3S5?O3S5@Q4FO2!#PF,5A!ue,I!sc$!s+/Kf2!#CQ&O4!s20!#Ci'!#PQ+!|`R!#ORF8O2S5B!{N0Q51!#MHD!#NyE5B!#EE'!x0-!{UH:!#Kr3EQ1Ff1f0O2f!{#+f2O2S5CQ5C!#K$?<S5D!#J}$!#52$V!#h@/!#5=%V!#5Q'VO1fAfM!{8'!{%05<Q!yW$!sZ+fM!yW1O8S5EO6Q4sg05En!#8/-!{j^!xMUg05G@S5F!wT$!#Ti'0Q1M!zR%GO!#520!#QWF5G!#4c'HO7S5I!xF+5I!xDC!x2+Q1O!#H]$Qf0!&=Q$5JO!#PN'Of!#Na$f!&<D&!xA/f0!vm&V!#3{$Q!wA22S5KO6Q4og05Gc!#=5+!w@u!#U#F!#^^'?O2!vV+LO7S5M!vV,M!vVJ5=Q1Ff0!ss$S5N!vO%4]!{z$!t0%!vH4!#I6,E!vG5OO6O4Q4ug03R[S5Pg03S<S5Qg03TJS5R!$a_$2Sg03UVS5!s3$Tg03V`S5T!vj$j!ti$]!s/'t!s/4!#Gi'!s5%!#Dd&!sW<!#Dm'!sH=z!sHC3L!s/&4wQ3o!#6<$3!s$?g03W=S5U!s0$XJS5Vg03YSS5WO4S5XO3S5Yg03Z]S5Zg03[kS5[!%zx0!s%_yO1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5pO1S5qO1S5rO1S5sO1S5tQ3JQ2yQ!uGM5!%}:$1S5uO1S5v!s4'w!s/'x!s/'!uO$zO4S5{Q3jQ5QQ5ZQ5tQ1z!t@&5wO1S5|O4S5}!sH02u!sH'xO1S5~O4S60!sH%g03]9S61Q3rg03hiS62g05I7g03g[S63g03aUS64g03d1Q2Bg03_9!sq$uO1S65g03bcS66Q4!$Nd%Q66!#KC'1S67O2Q64Q!so$fMS68Q5z!se$vO1S69O2Q68Q5~Q5|O2S6:O2Q67!sm%4!vc&!un$6;O1S6<!sC$S6=O2S6>!t8$tO1O4S6?Q3oQ5QO1O3S6@O3S6AO3S6Bg03l5S6C!}1'!%0r'Q3LfyQ4`!{G&1q!#Le%3L!#\w$E1zpB012E!#5@G!#4g?55g03N9S6DQ!#Ey'!#4OE!$4c$Xf0!#D|$6EQ6EO3!#4:+!$,,&1!#45-Q1r!uE$HQ1Jg03mEQ1{g03mb!{~$O2O2S6F!#`'$OS6GQ3LQ6F!#KQ-Q!#7yn!#K%<!#Jf<53Q5H!#J-1!sQ;6!w?C!#`//!#jw$!#J4D!#J+$!#Ip958Q5J!#Ig&EQ5:Q1QQ59!#`2%!#Ib:f0!#IV5IO4!#98/3O6O8Q3ZQ3zQ1@O1S6HQ6H!#\5&?Q6HO1S6Ig03nBS6J!{9&TQ1WQ1lg03oHS6KQ!#9M$UQ!#9H^V!#9HCV!#9HCV!#9HF!#Wa'V!#YQ&!#9WGQ5UO3Q5VQ5WO4S6LQ5tO2S6MQ3JO2O1Q2yO4g040RQ6Hf0O2S6NO3!#]@&414S6Of0O1Q6KQ6LQ5zO2O3O2i2F2bs!xl$FO2eQ!#=G+Q5XQ5{O4eS6PQ5PQ5QQ5YQ5}Q6AQ!#3b,!%}p%zO2S6QQ2y!#<l,!s0+p+01_!#3~%!sE,!~N+!#G&+0!#VR%ES6R!#42d4VQ6D!#Ep,!#OX@6S!t`+f0!tX%1!s>$T!#Hu'W!#4$2S6UQ1r!uJ-6FO2S6VQ6G!s;0!#XF51!#ym/!#P$,CQ5@O3!#Ob1!#O_=!#OB%f4Q4KO4f4!#O_/!sU@JQ1qf4O2S6!yh$X!sb04!sV5!sl%L!sM/O4S6Y!s,%Z!#PjwV!#wa+2aO2S6[!#K-G6[!s^-`O2S6\!#5g'S6]!#QJ^g045;S6^Q!#RY+cO2S6_Q4VO3Q6DQ!t:+S6`!#x~CW!#R~e6_!t?+a!#z?X!#^=:6O6S6b!s[R7O6S6c!s[R8O6S6d!xDB\!#PL06e!#;z$S6f!um,[O8O8S6g!#{;@!#Uy3;i2G4__x4!s4$G!#;\/B012C!}t9!#VM$0f3O2Q1Ff3f!#?V%h!#@Z&l!s:%f2O3S6iQ5C!#Vp%5O2S6jQ1Ef8Q1Ef9Q1Ef:Q1Qf5!&g,,Q1EQ6j!s<%!#<[1000S6k!#{]KG!#=0-!s+$Cf0Q2:Q29Q28!#:]%WO1!$;Q%W!#X$,!#5S+fBfJfNfRp+02HO<!#=_8!#=W-6IQ!#=J2Q6MQ1z!#:P'Q!#:D+Q!#:?0|!#:?$!#:9&S6l!#:<3}O4S6me!#:<+60Q6@!#:<42uO2S6nQ2y!#m{-z!#:<,`!#:<&z!#:<4z!#:<5o!#:<%6SQ!#8n$z!#8n9pQ1r!s|-!#8n$qQ6G!s;0!#8nN!#ag$vO2Q5?!#8v'!sJ8wO2!s71gO2S6rQ!$3d$!#9X1!#9Z?6X!#9U>!#8q+!#8Z&s!#bF|3BO2S6t!#jn06u!#9=F!#7>,vO7S6w!#6y_!#8P$6_Q6t!#8E3x!#7{ft!su+y!su+!#5,T!#4}V3!#_?$Ff0f1O2S6zO2!#4}-4!#4}&{Q6jQ!#43m|!#43>z!#43q2u!#43E~!#432|!#43260O4S6}!#43-!#TF'f0!#yQ+6K!sT$>O2!s1'!#Tw%!vh$~O1!t#4?O4eg045^!s~%O2S70O6!s$%g046?S71!sW/!#XK%{Q6BO3O4S72eQ72g047LS73!sB$!t/'TQ6LO3S74!s[&6?!s/'!#Xp%Q!#YC+{!#Vd+O3O3S75O3S76f0O4Q!tO+TQ6LQ76O4S77eQ77g048`S78!us$!$3c&VQ3eO2S79Q!'-v$E!sD3kO2S7:Q1bO3S7;!sG5!&DN%dQ1UO3O2S7<!x=$e!#6z'O3S7=!t#6nO2S7>!$5p/W!#~v&7?!s^%@Q2GO2S7AO2S7BO2p+02QQ78Q7;Q7Bp+02P!s4$=Q7Ap+02O!s4$@Q2Gf7Q1UO4!s$%!tL,79Q1WQ!#QT'V!#QT_W!#QTCW!#QTCW!#QTF7?!#QEV7CQ5t!$1S+!uw&:!uw&7CQ65!sD4<!sD-9!sD4>!sD-!$j1&2G!#AO&S7DeQ7Deg04:IQ7C!xV&jQ2~!#Hq$<7S7EO2S7FQ!&\J$7EQ1JQ5tO!{Z$!s=0`Q65!s=6dQ69!s=6iQ6<O4Q3oQ7F!vC,S7GO3S7HeS7IQ7HQ7!'+D$!#{d$]O2S7JQ1QQ1]!'+>$7KO2S7L!sJ$EQ2>!sB$!#m}'IQ1KO1S7MO2S7NO2S7O!sP&!sw&!y%$XO1O2S7P!sb$!s8'!#op$7QO2S7R!s[0!y<%!s[&SQ1Q!s8,!s[&TO2S7U!s[1z!s[-V!s[$z!s[1WO2S7X!s[03LO2S7YQ1QQ3L!sM&ZO2S7[!u<1!}A'X!}A+\O2S7]Q1QQ7\!s9&^O2S7_!}R&`O2S7aO2S7bO2S7cO2S7dO2S7e!}C$JQ7K!#|g/!#ux~!#ux'!#>H&!#Ox$!$U0'2!s%@!'56,!s$/S7fO2!sk'!v+$gO3!s{03=!sN%hO2O3!#|\10O7S7i!$,$MQ!$+{'7gO3S7j!#S'&!#ajH!#aa&!x?$lQ1lQ7f!u,$Q7hO2S7kf0O!&T<$7l!$+X-!uP%m!#aq6f0Q1v!&z7'p+02OO3!#=z-!#f6~!#f69!#zpE!#{`/o!#9G$n!w^+1O7O7S7o!w`I7jQ45Q!se+!#f>_!#{d%p!$${$O2S7p!|l$m!s:$!#f8=1uQ1FQ7k!'@p,S7q!w_2!#fI04S7r!}=$OQ7dQ78Q2>Q7N!}Fy4W!{T$!$1HM!vE%S7s!zt,5=f1O2!$1N1!u~%S7tf0Q2@!#{D/I!zH:!zEs5L!$7}K!z;%!}{$7M!#~]'!}uRf1Q!#~H$Qf1!sm$!}M82>!v'?O4S7u!xl$RQ7c!s/$PQ7Qf[!#R9;!#Qj16r!#c~6S7v!#QM7!#Q%&3!$4l+3!#bt-f!sUBL!sU1S7w!s71!x'C!#8^E!#b[%UO2S7x!#aR'!s<&TO2S7y!#OG&7z!#P>e7x!su+{!#a;ZY!s@;!#a:<6c!#4|Ay!#`B07|!#u>15H!#R1W!#R'C!#Qf&2!#9{%3Q4^!$[u%Ef6Q1Ef7!$\#$!#@/$}!#E/&~Q7}!#R0K!$?}080f0Q25!#uM%!%K}$ZO!''?,!#C,$ZO1fYfap+02LO9!|T1!|H$UQ7b!s/$SQ7TfO!|Q<!|':!{Z4KO4!{E/S81!#ZZ33Q7w!{_G!#iHD!#hQ\!z<Y!#g''82!yj0S83!ymcQ!x?%!#WF'o!x?+!#dI0ZO1fMfUp+02K!x?8XQ7a!s/$VQ7W!$Ca2!$Bu@!wl02!x:%!$C/|6u!$BRG!#]$,!$B$RQ!$A90!vl/O2S84!vq,!sH,fEfQ!$A<0S85!{|2!#vUE?!#vU<!#c8[6bQ6v!vOFx!|E|!#px<6d!|y<!#q:89O6S86!|`+!#7I3!#bVfi2H4__p!#pu$H!x,<1Ef4Q6zO2Q6{!#p@%4O2S87!#p@54!#7i$88!#pC%88!#7f7!#bvO!s+$H!~\/!%2_'!zY0!$I,'Z!#c='Z!#c=4!{&%!#3%'<!#3%5[Q7`!s/$YQ7Z!#mt%57Q!$RH<L!$J66!vk0!$4A~!$4AC4Y!$4A4!#>g?!$4#$!#>g'!#LeOB!#>C4!$4-,f3!$4,,QQ59!yF$!#Lk:!xn%!#=_-!w<>!x'&_Q2G!s/$]Q7^!x'&7sQ7tf0Q1Q!#X8+Z!#X8&8!$5S$Q89f9!#Jt~!#Jt,4Z!#4U-Z!#JBT1Qf0!#y|%!$wU%C!#Tp:FQ1tQ89!uW8O4!#d\%S8:!#dc&!#de%!#[`%g04=eS8;!#dg%W!#dg_X!#dgCX!#dgCX!#dgG\!#dgV8<Q5sO2S8=!z[%8=Q1p!#~9&!#^i'8;Q8<Q5uO2S8>!sO&>!#OX$!sO8vO2S8?!sO&?!$#7%!sO7wO2S8@!sO&@!sO>xO2S8A!sO&A!sO>yO2S8!%/a%8B!sO=6;O2S8C!sO&C!yo'!#fa+!s$%S8DeQ8Deg04>oQ8<Q3jQ2~g02dlS8EQ1qO2S8FQ30Q!s4$Q5sQ1p!#f4$!s=0uQ7MO4S8G!s@4vQ1N!sW6w!s=9x!s=9y!s=86;Q2C!#gR$8FO1S8H!xy1S8IO2S8JeQ8JQ78!yn$!vD'5VQ2Yf0O2S8K!vC&KQ1\!v2%Li2I1x!|~$I!sY$!s_2!$aE$!sd%M!sd&M!#bt?[!#bh38NO1S8O!t?%P!t:%S8Q!t=7Z!t8%R!t8&R!#d-E!s%48NO1!s$?S8SO1S8TO1S8U!tc%V!tc'W!#gE$8XO2!tj$U!%$5F!#6$9!#SpE4=!#R'&8Y!sVE5Q7g!#:r&!%$~=!#j4'tO2S8ZQ!'im%!x_$!%%90Q8LeQ8LepB012IQ78Q8QQ8X!upd!uCI!#\[$!y-$!uKG!u@+!y`%!u@3PeQ8P!u@/W!$C:%!u@~!u@2U!u@TU!u@7VeQ8V!u@'!#x]&!|;2g04@>S8[!#:w%Y!#:w_Z!#:wCZ!#:wCZ!#:wF89!#:wW\!#4n$3S8]!~v&]!{5&!#4f88[Q8\!#4i,3S8^!s_&^!yT&!s_@Z!sZ%_!sZ&_!wn&!sZ&!#9N&S8`eQ8`eg04AI!wN&X!wN`Y!wNDY!wNDYO!$O^NYO!$O^[Q!#:@12YQ1\!s=6!'ah%8O!sB6ZQ8UO4Q!#:k'2S8aeS8bQ8aQ78g04BX!$+D%XQ8\Q30g04CfS8c!%Jj$jiQ!$a$$3:O3S8dQ3rO4S8eO4S8f!#Gn%!xG%3KO2Q1FQ3;!%+p%!#G@_!#uoP!#fB$7j!#3+%3JO2O3!#j}V!#uP+lQ7m!so%!#uNGQ!#uNr!#t-J!uq3:!#y`'T!#tA_7p!v$$!u}%:!%Lv0B!#t18!#sx1Q!#sx2!#;},lQ6KQ8\!$W|$8g!w/&!t@&8g!t@,O2eg04E2S8hQ8\Q8dO2eQ3hp-0g04F=Q!zf$Q8eO3g04FZ!{1-g04Gd!sF-S8iO4Q!sm&iO2n010!s#$20101eQ8feQ1UO4g04Si!{y0jQ2~!so%O2S8jQ8eQ3oQ8jO1O3S8kO4S8leS8mQ8lg04U8S8np,2fxQ2Sg04VJS8oQ5!#]z$hQ3r!x{$h!sc%pQ3jQ1?Q7EO1g04WWS8qQ5z!#3g%!s>%Q8qQ5|!s95~O1Q3o!s9'!#3_&S8rQ7GQ8IQ8kp+02Z!#4>&!#6#Q[!#6#C[!#6#C[!#6#O[!#6#OS8sQ5U!#6$$Q3]!%?W%YQ3_g04XbS8t!$km&!#F8-!'bh11Q3E!#F?:uO1S8vQ3jQ7EQ5[Q!#8E&!s4&!%'J%1S8w!s<'t!sE-gO1S8x!s7-hO1S8y!s7-vO1S8z!s7-wO1S8{!s7-xO1S8|!s7-yO1S8}!s7,5\O1S8~!s7&66Q3?!'zs$90O1S9!t}'6=!s/':!sb'~!sk-aO1S92!s7-bO1S93!s7-cO1S94!s7-dO1S95!s7-eO1S96!s7-fO1S97!s7-gO1S98!s7-hO1S99!s7-iO1S9!tp'6!s@/kO1S9;!s7-lO1S9<!s7-mO1S9!u]'9!wn-5o!w|/5p!s40q!s40r!|^%!|[$!y{'9>!zB?!s$?S9?Q3og04Z1S9@O1Q2XQ6;O1S9AQ!#QF2s!#NAV!s%P8T!{M9!s$KS9B!#nf$!u0$!#TF8IQ8SO1S9C!#TN7!s=8x!s=9y!s=86;!vE&!tZ$1S9D!#AX7!s=8!#AX%!sB8Z!s=9g!s=9h!s=9v!s=9w!s=9x!s=9y!s=85\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9!wM95!wM95i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=%!#\x2!s$cS9E!t9$cQ8dQ3oQ8cO1O3S9FQ3o!#@z%8cO2O1S9G!sF'Q!#A=$!s%%7EQ1qO2S9HQ8EO2S9IQ7!s-$JQ30Q!s4$!s/$HQ8!s/$!sV$!%',$O4!$T3$5~!uf%!sYD1z!sY+|!sYJ3J!sY+zO4Q3oQ9J!#AV'9KO9S9LQ76Q49Q2~g04\IS9MQ3z!$RW$2S9N!s~$!s9+Q9!$RM%9OO2Q1RQ9Ng04]XS9PQ2SQ!#Ce$4:Q8pQ8rg04^_Q3]!#Bd$g02eKQ1qQ8sO2Q8kO5S9QQ!$Sj&8Q9OO3dQ4;Q49!%a=%3]O1S9RO2S9S!+^m$f1f0OL!%Yh-g04`1S9T!#Rq%[!#Rq_\!#CpC\!#CpC\!#CpO\!#Rq\S9Ug04a<S9VQ9LO1S9Wf0!%[j%gQ!%QG$!'to$4bFS9Xg04cTQ7Gg04dbO2S9YQ9WO2O2Q3rO3S9Z!$Q8%!%\@']!%\@$S9[!#L[,1!w:%ekS9\!#J9%ZQ9UQ9LO4!%^<4[!#Ec%ZQ3_O5S9]!%^?,!$RE$!u;$g5S9^!u;&_O2O1g04h=S9`Q9U!se$g04iJS9a!sJ&bO3!%^v%!#Xk$i2J1RpB012J!%~=1!y/+\!y/`]!y/D]!y/D]!y/P]!y/_cQ!xz0!xI5^!xI'd!xI2Q!xD+[Q9c!xD:\!xD&[!xD&e!xD5cQ!x7%Q9`Q9c!sv&!w}3!wx%!%dn@!#L=&\!%dn8\!%dnH^!%dnD_!%dnBS9ff0!ym3^!ym`_!ymD_!ymD_!ymP_!ym_g!ymC!'+g%S9h!ym<]Q9g!ym:!'-^%2!'-G$S9i!ym5g!ym/g!sv&!ym3!wg0_!wg``!wgD`!wgD`!wgP`!wg_jQ9Wf1!wg51S!$|{$!wm&a!wm'k!wm<^Q9j!wm:_!wm&^!wm&l!wm+1!wm'j!wm/j!sv&!wm1!~TAa!t2&`!~T9`!~TIb!~TEc!~TEmf0!ye,a!ye`b!yeDb!yeDb!yePb!ye_nQ9Wf3!ye86!ye-!'4}%S9o!ye<a!v]&b!v]`c!v]Dc!v]Dc!v]Pc!v]_p!|O:!'9^%2!'9G$S9q!{F+4!|O'p!|O/p!sS%!|O3!w[57!w[-e!w['r!w[<b!w[&c!w[`d!w[Dd!w[Dd!w[Pd!w[_s!w[:c!w[&b!w[&t!w[+5!w['s!w[/s!sS%!w[0!#5&@e!t0&d!#5&8d!#5&Hf!#5&Dgf1O2S9u!#5,@vf0!yV39!yV$9uO3S9w!yM<e!yM&f!yM`g!yMDg!yMDg!yMPg!yM_x!yM:f!xC&e!yM&y!xF+8!yM'x!yM/!xx&!yM1!v|/f!v|&g!v|`h!v|Dh!v|Dh!v|Ph!v|_z!v|:!'@o%2!'@X$S9{!v|+!%#I&9z!v|/!u-$f!v|/!}IAi!t-&h!}I9h!}IIj!}IEk!#?MD|f0!xt,h!xt&i!xt`j!xtDj!xtDj!xtPj!xt_}!xt:j!wl&i!xt&~!wo+!%&$&!vK%j!vK`k!vKDk!vKDk!vKPk!vK^:0!{^-:0!v=%!{^0!vd3!'?7%2!'>x$S:1!vd+=Q1WQ8uO1S:2!sH,O3S:3f0!$8#%!su%!s[3!wA+k!wA`l!wADl!wADl!wAPl!wA_4Q8v!wA+4!vP&oQ9@!~d$!wF;l!wF&k!#3r0>Q!w;%!s=%!#3%&ef0O1S:5Q:3g04jSS:6Q16f0O1Q16f1O1!#4A&6f2O1f1!#TD$!%hb$3f3f2O2!s/%!#D3$:!+pK%!sI,2f1!sI%2f0O2!sc&6f3O1!sA$!tU&S:8Q:7!sB&4O1!,EH$!sB%g04k1!#eh%3f0n20!$+t&12!s-%0i2K2b!#59$Ki2L2b!&L/$Li2M1n!s1$MS:9Q!uR4:8pB112K!s+$L!s+$MS::f0Q1<Q1TQ1<Q8u!+X:$:;Q:2Q49Q1qQ8uO!%BM&!+iW$:;!uZ$!s1$2O2O3d!$0V%=S:<!#A,&!su,Q1V!s2%O2dO3Q:!vX$=Q!&Jt$:2Q1=!xD5n!xD&m!|d&>!xG+@f0!s?,!%Lo%>f1Q:;f0O6S:?!ss5m!ss&l!y91?Q:;!s=,O3S:@g051DS:A!#:z=!'?y%2!'?y82!'?yH30O2O1S:B!#:}?3!'?|AS:Cf@Q78!#3L&!vC-!t\&!vD'S:D!t_,1Sf@Q3bO2!#<b5o!#<b$S:E!sV3eO2S:F!+`+$:G!t~01SfB!#M9+30!u+5S:HO2S:IO2S:JQ:9Q!z413]!z4&KQ9R!z4&3]!z43K!z4+9R!z42L!z40!su$!z4&3]!z4%9RO3S:Mg03JjS:N!z9$K!z9730!yw%o!xN1B!#3V%o!z60Q:<Q:=Q!sv&;!sv81Q:K!s~$!{1&O!sz+C!t8$!s?&!sy,LQ:M!|+&9R!sy82!s_%1!tq1D!{6%!s=&!|%+3Q:Kf0O6!y<'!tN-!sW&!tO'f0i2N4Hms!%V2$N!v|%Q:2f0O6!s3&9R!s3,S:PQ78Q:EQ:Ig0579S:Q!yG+!%GB$3a!wQ'5Q3a!wQ%3geS:RO2S:S!#;3/n!#;3_o!#;3Co!#;3Co!#;3Oo!$eS&:T!#;6WUg057WS:VQ9?Q:R!~8$1Q1WQ90O1S:Wf<Q:RO1S:X!#wa%:WO2S:Y!&Xq':SQ:W!&HF$!sD$!wB$RQ1=!#fW$!#3y11!~9%!y+%S:Z!&H:,!&Po+30O1O2S:[!$V6$:\!&Gk%!t-&W!&JC&!&QU%f0!&Q=-31O!$z`%31O!&Q=-!&HE-!sK$!s?&90!s:,!$@{,00!uw$]O!&IH1:!t[8f0!snB^!|i,Y!&S_+:\!u100!u1+0!u1=0!u1+S:_fLO6Q4fg05JEQ:[!sA&S:`g05K\Q:!%3pCGQ!%3y5?O3S:aQ4FO2S:bQ!%^MCL!$}GZ!%38K17O2S:cQ4O!%38%!%tn+!%3&c4O!srm:c!srJ!%+]p!&%^J!$tZ@!&?u4:!#<v$dO2Q45!%G>%55!wL$S:e!ua'!s|@:eQ45Q:d!$\}'!$|dY!%51M1!&_b%5CQ!$|I$!%5/&Ef8Q!%5&&Q1!,S]$G!&i=&SO2S:fO1Q1XQ1Xf4Q24O2f5O2S:gO2Q1QQ:gQ:fO!%n-1!s+2!%5fC!%5c332!%5Z&!s0%!$w>%fqfufyp+02dO:!$P//2S:h!#6}+WQ:BO3eQ1SfAQ3bO2S:if0O6i2O1Q!sX$OQ78Q:GQ:H!#7K%!#W]$n!#B,%j!#7X/!#4V'S:kp+02iQ:Ff8Q3e!&f&$Q3iQ3eQ3q!vc%O6!#Bb$f:f1g051^S:lf1Q3qQ3qQ4;f0O5O2i2P2Hr!s|$Pi2Q2r!#Q-$Q!$u|&!#=~-i2R4__rc!s4$!$'|$Ni2S4Hinv!s4$S!&K+$n211100001012!#6j%!sF$=i2T4Hfr!#KT$T!sTEU3H!+{3%U!sSC!s+$3!sL'0!sL-12I000i2V1e!u0$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpins!s5$Zi2[4Hsc!$e\$[i2\3Hs!v&%\i2]2BR!s2$]!tW$?Q!&\F%jQ3rO3g05M1!&^G'!#:L&!&^4-z!sN$!xL%!sF'!&]h-|!sF6!&]V-}!sF-f0Q4rQ!&Mb%Q!&IO%Q!&F6&t!&/A,!&?H'!%dj&!%d|'61Q4:Q62Q!&<o/:m!$8E'3S:nO3S:oO3S:pQ!&0@1:o!%u&-!&05Q6RQ6UQ!&,jM!%684:a!&,gB!%?8,!%?j9LO4S:q!%?m-!%H@P!&';D!&&%D!%>`,4[O8S:r!#7DvE!%pH$!$]T$!#7J$O2Q4]Q7~Q!&z#&S:s!#6LV!%}E4!%};7Np+02H!%?p1!%p&$6leQ!%{y2:n!yu0!%{nP6oQ6pQ!%zqM!yu%:bQ4HO!%yj>!yC$!%F92!#BP-S:t!yKD!%x1C!%@X,!x|~2f0O2Q6zO2S:uQ4^Q!xmb|p!%uu>!xm?|eQ!%t[/!#42+f0Q6~!%t32:mO4eQ!%s~+Q!%sy9:pO3O4S:veQ:vQ!%st$!%sd':mQ75O3S:w!%s;5:wO4S:xeQ:xQ!%jY'7LQ7eQ!%\=/!%V[F!%?'3!%M9;!#4G&5!s<'Kf5!#4<-!#4|?5!&;A%5O2O4!si,L!si25!t::6W!sO1!#5TF!#FcV6_Q4>Q!&;7+6c!#HzD!%W0D!%V[[!%Ed<86!%E~Q:O6Q!%VF;!%E{Ti2^4__x5!s4$^!~56B!%F%@!&%m+!#Gm%Q6i!#H]%!%E{&Ef;Q!%Evb^!~s5!s+$H!#H6-84!~i&ZO!%QT,!%W2@E!%W4+=!#3:/!%W4P!||1!&CVD!#=hD!%Vkf!&=q,!%L5n!uv96h!xi,!%Kp-!%Kao!#>G4!%KB:|p!%KB4;!xP6!%WE0!%Sa3!uV,!%WQ,!#<kO83!#<Gs:uQ1Ef4Q!%``,Qf2!%Op$:y!w5&:y!#<Ud!%O5:!vm%8!vm2!%FR/!%@J%Q!%=x%!%&A$8mQ8lQ!$x_+Q!$xZ-4:Q!$xZ+:zQ!$wa3!$u:;Q8tQ!$tK9!$t>4!$t6'!$t-'!$s~'!$sv'!$sn'!$sf'!$s^+!$pw&!$sN=!$sF'!$s>'!$s6'!$s-'!$r~'!$rv'!$rn'!$rf'!$r^4!$rV'!$rN'!$rF'6<Q!$qV]:{!#{F&Q9AQ9EQ9FQ!$cu,9KO9S:|Q:wQ49Q!$aH3!s@$O4S:}!$aH&Q!$aC1!x>%!$`{/:}!$`{%!$`h<Q9TQ9UQ9VQ:|O1S:~!$]t7Q9XQ9YQ:~O!$]`';0Q!$]I3Q!$]D0:|!$-#'!$]&7Q9^!tD%;1!$3c'!$\x$Q9a!s@&2!$Wt7O!$\n39cQ!u20;0Q!$YmB!tm/!$YS7!te-!$YS%!t]:Q!$W[09g!tZ5!$TZA!tZ/!$T@7!tZ-!$T@%!tZ4!tL'jQ:~!$QV,;0Q!$Q9B!tL/!$Pw7!tL-!$Pw%!tL2Q!$O#&9nQ:~!$L=,;0Q!$Kx?9p!tL0!$Ht7!tL-!$Ht%!tL3!t:,!$HW>9s!t:0!$ES7!t:-!$ES%!t:0Q!$CX&;0Q!$CD?9x!t:0!$@@7!t:-!$@@%!t:1!$@@09z!sx0!$=<7!sx-!$=<%!sx-Q!$;D29}!sx0!$8@4:0!sx-!$5V&!sx/:5Q:3!#{}&?Q:@Q!$&L$!$$Y&:DQ:JQ!#yO,Q!#yJ$!#xz':UQ:VQ:{!#v0/:TO1S;3Q!#v%';3O2!#u~-;3!#u~'!&Ak,!#rT$!'P]$;4Q!#uj'!#uM-!sU/1!sU-5Q!#tO33r!s],;5Q!#t#,!'QZ&30O1O1Q!#sC%:`Q!#gu,;4!#gu%!#gk$pB!#gf6:jQ!#gC?!,cU0!,cG'!,c4'3mQ!,bU+S;!-Cb%!#gr-Q:lf1Q;6!#gm-!u<$P!s+$!#ga7!s+$!#gY%!s+$S!#fNGT!sLH!#gBc!tl$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$!#fa%!'F]%1!%<'$f0!&XW%?!s+$>i2_3Hrm!s3$_i2`4G26'!s4$`!$FY@O!#AY%N!$'B0!$2]&N!|6'!$FY@PO!$FYCQ!$FYBei2a7Rhold6!x;%ai2b5!s7$!sI$bi2c5Rbit!&p\$c!w#+0!wM9i2d5Routp!s5$d!sUEe4!sU$B012e!x+7!sT1f3Ri!$:;$f!sSEg3Rpl!s3$g!sSEh4Rl!$B/%h!sTEi4Rpt!s4%i!sTEj3Rnh!s3$j!sSEk4Rhv!s4%k!sTEl4Rnx!s4%l!sT?!#r:$m6Fdist!'_?$mi2n5Flen!s5%n!|pCi2o6Fcode!xy%o!sVEp5Fwork!s5$p!sUEq5Fnex!xz%q!sUEr4Ffl!#Xm$r!sTEs5Fsan!%XY$s!sUEt3F!z#&t!sSEu4Fba!|>%u!sTEv5Fjta!w;%v!sUEw7Fm1622!%z:$w!sWEx6Fnlen!wl%x!sVEy!xs$!sU%y!sUEz6Fflus!{6%z!sVE{3Fs!#y1${!sS?!z_%|6Mmap_!#7H$|i2}!s6%P!s6$}i2~!s6%S!s6$~i30!s6%ZpB2130i31!s6%f!s6$1i326Mleftc!s6$2i335Mou!s5&3i343Mfr!s3$4i353Mzs!s3$5i364Mout!s4$6i374Minp!s4$7i384Mwin!s4$8i396M!{{&2139i3:5M!{[%213:i3;5M!v|%213;i3<3M!#yG$3<i3=4Mrod!s4$=i3>3CSb!s3$>i3?5Csp47!s5$?i3@3CP!v3$3@i3A3CI!s3%Ai3B3CI!v=$3Bi3C3CS!s@%Ci3D3CS!s@%Di3E3CSI!s3$Ei3F3CZ!sM%Fi3G3CZO!s3$Gi3H3CZ!sM%Hi3I3CZ!w0$3Ii3J3Cf!sZ%Ji3K3Cf!t%%Ki3L3Cf!sZ%Li3M3Cf!sZ%Mi3N3Cf!wa%Ni3O3Co!sg%Oi3P3Co!sg%Pi3Q3Co!sg%Qi3R3Co!sg%Ri3S3Co!sg%Si3T7Cno!'|g&3Ti3U6Chook!vz%Ui3V5CTOT!yb$3Vi3W6C!zg&213Wi3X3CWB!s3$Xi3Y3CP!sP%Yi3Z3CI!s3%Zi3[2C!tN%[i3\3CZ!tu%\i3]3Cs!xr%]i3^4Cre!tX%^i3_3G!#[y$3_i3`3G!}c%3`i3a3G11!s3$ai3b2G2!s2$bi3c4H!sg$013ci3d2RI!s2$di3e2HM!s2$ei3f1!s1%f!|O$J!s+$!$%c$Ai3g1!}k$3go").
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
